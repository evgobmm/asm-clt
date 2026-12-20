module

public import ASMPoint.FluxContacts
public import ASMPoint.SubAnchor

/-! Moments of sums over the moves meeting a square, weighted by the mass
at the selected root. These bounds require no independence between sites. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Charges

variable {n k A r : ℕ} {W : ASM n} {p : Lattice} {x : States W} {e f u : Rises W}
    {B : Background} {z : Plane} {α : Fin k → Weights} {C c : ℝ}

def mean (α : Fin k → Weights) (F : Labels W) :=
  (∑ e, sigma α n (root e) * F e) / (Fintype.card (States W) : ℝ)

theorem mean_congr {F G : Labels W} (h : ∀ e, sigma α n (root e) ≠ 0 → F e = G e) :
    mean α F = mean α G := by
  refine congrArg (· / _) (sum_congr rfl fun e _ => ?_)
  by_cases hv : sigma α n (root e) = 0
  · rw [hv,zero_mul,zero_mul]
  rw [h e hv]

theorem mean_mono {F G : Labels W} (h : ∀ e, sigma α n (root e) ≠ 0 → F e ≤ G e) :
    mean α F ≤ mean α G := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun e _ => ?_) (Nat.cast_nonneg _)
  by_cases hv : sigma α n (root e) = 0
  · rw [hv,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h e hv) (sigma_nn ..)

theorem mean_nn (α : Fin k → Weights) {F : Labels W} (h : ∀ e, 0 ≤ F e) : 0 ≤ mean α F :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sigma_nn ..) (h _)) (Nat.cast_nonneg _)

theorem mean_add (α : Fin k → Weights) (F G : Labels W) :
    mean α (fun e => F e + G e) = mean α F + mean α G :=
  by simp only [mean,mul_add,sum_add_distrib,add_div]

theorem mean_scale (α : Fin k → Weights) (a : ℝ) (F : Labels W) :
    mean α (fun e => a * F e) = a * mean α F := by
  simp only [mean,← mul_div_assoc,mul_sum]
  exact congrArg (· / _) (sum_congr rfl fun e _ => mul_left_comm ..)

theorem mean_root (α : Fin k → Weights) (F : Labels W) :
    mean α F = ∑ p ∈ sites n, sigma α n p * (𝔼 x : States W, ∑ e ∈ atRoot x p, F e) := by
  rw [mean,Taylor.roots_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  simp only [mul_sum]
  exact congrArg (· / _) (sum_congr rfl fun x _ =>
    sum_congr rfl fun e he => by rw [(mem_atRoot.mp he).2])

def charge (r j : ℕ) (e : Rises W) := (net W).mass e * reach e.lo (root e) r j

def cost (A : ℕ) (C c : ℝ) (j : ℕ) :=
  4^2 * (8^2 * Edge.budgetCost A ((2+(0+1))*2) C c)
    + 8^2 * Edge.budgetCost A ((2+j)*2) C c

theorem cost_nn (A j : ℕ) (hC : 0 ≤ C) (c : ℝ) :
    0 ≤ cost A C c j :=
  add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (Edge.budgetCost_nonneg _ _ hC _))) (mul_nonneg (by norm_num)
    (Edge.budgetCost_nonneg _ _ hC _))

theorem charge_moment (hs : ∀ y ∈ Sweep.square p r, Edge.RunTail (sites n) W y A C c)
    (j : ℕ) :
    (𝔼 x : States W, ∑ e ∈ atRoot x p, charge r j e) ≤ area r * cost A C c j := by
  let M := fun x : States W => Sublinear.pile (p,x) 0 0
  let U := fun (y : Lattice) (x : States W) => ∑ u ∈ Edge.through x y, (#u.support:ℝ)^j
  have he (x : States W) : ∑ e ∈ atRoot x p, charge r j e =
      ∑ y ∈ Sweep.square p r, M x * U y x := by
    rw [← mul_sum]
    simp only [M,Sublinear.pile,add_zero,pow_zero,mul_one,sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [charge,(mem_atRoot.mp he).1,(mem_atRoot.mp he).2]
    rfl
  simp_rw [he]
  rw [expect_sum_comm,← area_eq p r,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  apply le_trans (b:=𝔼 x : States W, (M x ^ 2 + U y x ^ 2))
  · exact expect_le_expect fun x _ => by
      linarith only [sq_nonneg (M x - U y x),sq_nonneg (M x + U y x)]
  rw [expect_add_distrib]
  have hm := Sublinear.pile_moment (V:=W) (A:=A) (C:=C) (c:=c) (p:=p) (t:=0) (by rw [add_zero]; exact hs p (square_center ..)) 0 2
  exact add_le_add hm ((hs y hy).through_moment j 2)

structure Control (B : Background) (α : Fin k → Weights) where
  A : ℕ
  C : ℝ
  c : ℝ
  M : ℝ
  Apos : 0 < A
  Cpos : 0 < C
  Mpos : 0 < M
  total : ∀ᶠ n in atTop, ∑ p ∈ sites n, sigma α n p ≤ M
  runs : ∀ r : ℕ, ∀ᶠ n in atTop, ∀ p, sigma α n p ≠ 0 → ∀ y ∈ Sweep.square p r,
    Edge.RunTail (sites n) (B n) y A C c
  interior : ∀ r : ℕ, ∀ᶠ n in atTop, ∀ p, sigma α n p ≠ 0 →
    Sweep.square p (r+1) ⊆ Moves.box n

theorem control (hz : z ∈ liquid) (ha : ∀ i, Medium.Weight z (α i)) (B : Background) :
    Nonempty (Control B α) := by
  obtain ⟨A,C,c,hA,hC,_,ht⟩ := Sublinear.nearby_runs hz ha B
  obtain ⟨M,hM,hm⟩ := Sublinear.active_bound ha
  refine ⟨⟨A,C,c,M,hA,hC,hM,hm,fun r => ?_,fun r => ?_⟩⟩
  · filter_upwards [eventually_all.mpr (fun t : ↥(Sweep.square 0 r) => ht t)] with
      n hn p hp y hy
    simpa only [add_sub_cancel] using hn ⟨y-p,by simpa [radius] using hy⟩ p hp
  filter_upwards [mixture_full ha B r] with n hn p hp
  exact (mem_mixture.mp (hn p ((sigma_nn ..).lt_of_ne hp.symm))).2.2

def Control.chargeCost (T : Control B α) (j : ℕ) := T.M * cost T.A T.C T.c j

theorem Control.charge_nn (T : Control B α) (j : ℕ) : 0 ≤ T.chargeCost j :=
  mul_nonneg T.Mpos.le (cost_nn _ _ T.Cpos.le _)

theorem Control.charges (T : Control B α) (r j : ℕ) : ∀ᶠ n in atTop,
    mean α (charge (W:=B n) r j) ≤ area r * T.chargeCost j := by
  filter_upwards [T.total,T.runs r] with n hn ht
  rw [mean_root]
  apply le_trans (b:=∑ p ∈ sites n, sigma α n p * (area r * cost T.A T.C T.c j))
  · refine sum_le_sum fun p _ => ?_
    by_cases hp : sigma α n p = 0
    · rw [hp,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (charge_moment (ht p hp) j) (sigma_nn ..)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hn
    (mul_nonneg (area_pos r).le (cost_nn _ _ T.Cpos.le _))).trans_eq (mul_left_comm ..)

def budget (A : ℕ) (e : Rises W) := (Edge.budget A e.lo.val (root e) : ℝ)

theorem budget_one (ha : 0 < A) (e : Rises W) : 1 ≤ budget A e :=
  Nat.one_le_cast.mpr (budget_high ha _ _)

theorem size_le (ha : 0 < A) (e : Rises W) : (#e.support:ℝ) ≤ budget A e :=
  Nat.cast_le.mpr (Edge.length_le_budget ha (Edge.mem_through.mpr ⟨Or.inl rfl,rooted e⟩))

def Control.powerCost (T : Control B α) (j : ℕ) := Edge.budgetCost T.A (12+j) T.C T.c * T.M

theorem Control.power_nn (T : Control B α) (j : ℕ) : 0 ≤ T.powerCost j :=
  mul_nonneg (Edge.budgetCost_nonneg _ _ T.Cpos.le _) T.Mpos.le

theorem Control.powers (T : Control B α) (j : ℕ) : ∀ᶠ n in atTop,
    mean α (fun e : Rises (B n) => budget T.A e ^ j) ≤ T.powerCost j := by
  filter_upwards [T.total,T.runs 0] with n hn ht
  refine (Taylor.root_budget T.Apos T.Cpos.le (j:=j)
    (fun p hp => ht p hp p (square_center ..)) (sigma_nn α n) ?_).trans
    (mul_le_mul_of_nonneg_left hn (Edge.budgetCost_nonneg _ _ T.Cpos.le _))
  intro e
  split
  · exact (mul_comm ..).le
  next h => rw [not_ne_iff.mp h,zero_mul]

end Charges
end AlternatingHeight.Point.Cell
