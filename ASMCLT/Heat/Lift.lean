module

public import ASMCLT.Heat.LiftBudgetCount
public import ASMCLT.Heat.LiftNet

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Embed Edge

section
/-! Transfer a small nonnegative board weight to the square of a board derivative. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
variable {R : Rank (Board (sites n) W)} {L α η : ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "bₙ" => (n:ℝ)^2

def charge (R : Rank V) (H : V → ℝ) (x : V) := bₙ * pointCost R H x

theorem charge_nonneg (R : Rank V) (H : V → ℝ) (x : V) : 0 ≤ charge R H x :=
  mul_nonneg (sq_nonneg _) (pointCost_nonneg ..)

theorem charge_sum (R : Rank V) (H q : V → ℝ) :
    ∑ x, q x * charge R H x = bₙ * ∑ e : E, (q e.hi + q e.lo) * moveCost R H e := by
  simp only [charge,pointCost,sum_filter,mul_left_comm (q _) bₙ,← mul_sum]
  congr 1
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h (x : V) : (if Incident x e then q x * moveCost R H e else 0) =
      (if e.hi = x then q x * moveCost R H e else 0) +
      (if e.lo = x then q x * moveCost R H e else 0) := by
    by_cases he : e.hi = x
    · have hl : e.lo ≠ x := fun h => e.lt.ne (h.trans he.symm)
      simp [Incident,he,hl]
    simp [Incident,he]
  simp only [h,sum_add_distrib,add_mul]
  simp

theorem sum_apply (R : Rank V) (H q : V → ℝ) :
    ∑ x, q x * R.graph.A bₙ H x =
      bₙ * ∑ e : E, R.moveRate e * ((q e.hi - q e.lo) * (H e.hi - H e.lo)) := by
  simp only [Network.A_apply,Network.lap,mul_left_comm (q _) bₙ,← mul_sum,R.graph.adjoint]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have := R.graph.len_pos e
  change R.graph.mult e * R.graph.len e * ((q e.hi - q e.lo)/R.graph.len e) *
    ((H e.hi - H e.lo)/R.graph.len e) = R.graph.mult e / R.graph.len e * _
  field_simp

theorem charge_bound {H : V → ℝ} (hH : ∀ x, |H x| ≤ L)
    (hAH : ∀ x, |R.graph.A bₙ H x| ≤ L) : (𝔼 x, charge R H x) ≤ 2 * L^2 := by
  have eq : (𝔼 x, charge R H x) = 2 * 𝔼 x, H x * R.graph.A bₙ H x := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,sum_apply,
      ← mul_div_assoc]
    have hu := charge_sum R H (fun _ => 1)
    simp only [one_mul,moveCost,← mul_sum] at hu
    rw [hu]
    simp only [sq,mul_assoc]
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact expect_le univ_nonempty fun x _ => (le_abs_self _).trans (by
    rw [abs_mul,sq L]
    exact mul_le_mul (hH x) (hAH x) (abs_nonneg _) ((abs_nonneg _).trans (hH x)))
end

section
/-! The product rule across a single edge and after summation over boards. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
variable {R : Rank (Board (sites n) W)} {L α η : ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "bₙ" => (n:ℝ)^2

def above (a t : ℝ) := if a < t then (1:ℝ) else 0

theorem above_nonneg (a t : ℝ) : 0 ≤ above a t := by
  unfold above
  split <;> norm_num

private theorem cutoff_sq (a x y : ℝ) :
    (max (x-a) 0 - max (y-a) 0)^2 ≤ (above a x + above a y) * (x-y)^2 := by
  have h : |max (x-a) 0 - max (y-a) 0| ≤ |x-y| := by
    apply (abs_max_sub_max_le_abs ..).trans
    simp
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at he
  by_cases hx : a < x
  · exact he.trans (le_mul_of_one_le_left (sq_nonneg _) (by
      rw [show above a x = 1 from ite_eq_left hx]; exact le_add_of_nonneg_right (above_nonneg ..)))
  by_cases hy : a < y
  · simpa [above,hx,hy] using he
  simp [above,hx,hy,max_eq_right (sub_nonpos.mpr (not_lt.mp hx)),
    max_eq_right (sub_nonpos.mpr (not_lt.mp hy))]

private theorem young (x y a u v : ℝ) (hu : |u| ≤ L) (hv : |v| ≤ L) (t : ℝ) :
    t * ((max (x-a) 0 + max (y-a) 0) * (u-v)^2) ≤
      2*t*((max (x-a) 0 * u - max (y-a) 0 * v) * (u-v)) +
      t^2*((1+1) * (u-v)^2) + L^2*((above a x+above a y) * (x-y)^2) := by
  let d := max (x-a) 0 - max (y-a) 0
  have h : (u+v)^2 ≤ 4*L^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le u v).trans (add_le_add hu hv)) 2
    rw [sq_abs] at hh
    exact hh.trans_eq (by ring)
  have hh : ((u+v) * d)^2 ≤ 4*L^2*((above a x+above a y)*(x-y)^2) := by
    rw [mul_pow]
    exact mul_le_mul h (cutoff_sq a x y) (sq_nonneg _) (by positivity)
  have hs := sq_nonneg (2*t*(u-v)+(u+v)*d)
  unfold d at hs hh
  linarith only [hh,hs,sq_nonneg (t*(u-v))]

theorem cutoff_sum (R : Rank V) (H T : V → ℝ) (hH : ∀ x, |H x| ≤ L) (a t : ℝ) :
    let U := fun x => max (T x - a) 0
    t * (∑ x, U x * charge R H x) ≤
      2*t*(∑ x, U x * H x * R.graph.A bₙ H x) +
      t^2*(∑ x, 1 * charge R H x) + L^2*(∑ x, above a (T x) * charge R T x) := by
  intro U
  rw [charge_sum,sum_apply,charge_sum,charge_sum]
  simp only [mul_left_comm _ bₙ,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := mul_le_mul_of_nonneg_left
    (young (T e.hi) (T e.lo) a _ _ (hH e.hi) (hH e.lo) t) (R.moveRate_pos e).le
  unfold U moveCost
  linarith only [h]
end

section
/-! A surplus vanishing in board mean continues to vanish after tilting
by the energy density of a bounded function with bounded generator. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
variable {R : Rank (Board (sites n) W)} {L α η : ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "bₙ" => (n:ℝ)^2

private theorem rare_scalar (x a y : ℝ) (ht : 0 < η) :
    η^3 * (above (a+η) x * y) ≤ max (x-a) 0 + η^5 * y^2 := by
  unfold above
  split
  next h =>
    rw [one_mul]
    linarith only [h,ht,show 0 ≤ η^5*y^2 by positivity,le_max_left (x-a) 0,mul_nonneg ht.le (sq_nonneg (1-η^2*y))]
  rw [zero_mul,mul_zero]
  exact add_nonneg (le_max_right _ _) (by positivity)

private theorem plain_scalar (x a u v y : ℝ) (ht : 0 < η) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (hy : 0 ≤ y) :
    η*(max (x-a) 0 * y) + 2*η*(max (x-(a+η)) 0 * u * v) ≤
      η*(max (x-(a+η)) 0 * y) + η^2*y + 2*η*L^2*max (x-a) 0 := by
  have hh : max (x-a) 0 ≤ max (x-(a+η)) 0 + η :=
    max_le (by linarith only [le_max_left (x-(a+η)) 0]) (add_nonneg (le_max_right _ _) ht.le)
  have hv' : u * v ≤ L^2 := by
    rw [sq]
    exact (le_abs_self _).trans ((abs_mul ..).trans_le
      (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)))
  have hc : max (x-(a+η)) 0 * (u*v) ≤ max (x-a) 0 * L^2 :=
    (mul_le_mul_of_nonneg_left hv' (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hy) ht.le,
    mul_le_mul_of_nonneg_left hc ht.le]

private theorem weighted_sum (R : Rank V) (H T : V → ℝ) (hH : ∀ x, |H x| ≤ L)
    (hAH : ∀ x, |R.graph.A bₙ H x| ≤ L) (a : ℝ) (ht : 0 < η) :
    η^4 * (∑ x, max (T x - a) 0 * charge R H x) ≤
      (1+2*η^4)*L^2*(∑ x, max (T x - a) 0) +
      η^5*(2 * (∑ x, charge R H x) + L^2*(∑ x, charge R T x ^ 2)) := by
  have h₁ := sum_le_sum (s := univ) (fun x _ => plain_scalar (T x) a _ _ _ ht
    (hH x) (hAH x) (charge_nonneg R H x))
  have h₂ := cutoff_sum R H T hH (a+η) η
  have h₃ := sum_le_sum (s := univ) (fun x _ => rare_scalar (T x) a (charge R T x) ht)
  simp only [sum_add_distrib,← mul_sum,one_mul] at h₁ h₂ h₃
  linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg L)]

theorem weighted_bound (R : Rank V) (H T : V → ℝ) (hH : ∀ x, |H x| ≤ L)
    (hAH : ∀ x, |R.graph.A bₙ H x| ≤ L) (a : ℝ) (ht : 0 < η)
    (hT : (𝔼 x, charge R T x ^ 2) ≤ C) :
    η^4 * (𝔼 x, max (T x - a) 0 * charge R H x) ≤
      (1+2*η^4)*L^2*(𝔼 x, max (T x - a) 0) + η^5*(2 * (2 * L^2) + L^2*C) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (charge_bound hH hAH) (by norm_num))
      (mul_le_mul_of_nonneg_left hT (sq_nonneg _))) (pow_nonneg ht.le 5)))
  simp only [Fintype.expect_eq_sum_div_card,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (weighted_sum R H T hH hAH a ht) (by positivity)
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Edge

section
/-! Pointwise estimate for the gradient of a spatial moment.
-/

variable {n A : ℕ} {W : ASM n} {K : Set Plane} {g : Plane → ℝ} {B : ℝ}
    {x y : Board (sites n) W} {e : Edge (Board (sites n) W)}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "R" => Board.rank (sites n) W

private theorem near_change (hA : 0 < A) (e : E) (p : Lattice) :
    |(budget A e.hi.val p:ℝ)^62 - (budget A e.lo.val p:ℝ)^62| ≤
      nearWeight A 62 e.hi p e + nearWeight A 62 e.lo p e := by
  rcases lt_trichotomy (budget A e.lo.val p) (budget A e.hi.val p) with h|h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h.le) 62))]
    refine (sub_le_self _ (by positivity)).trans ?_
    rw [nearWeight,ite_eq_left (budget_near hA (Or.inr rfl) (Or.inl rfl) h)]
    exact le_add_of_nonneg_right (near_nonneg ..)
  · rw [h,sub_self,abs_zero]
    exact add_nonneg (near_nonneg ..) (near_nonneg ..)
  rw [abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h.le) 62))]
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [add_comm,nearWeight,ite_eq_left (budget_near hA (Or.inl rfl) (Or.inr rfl) h)]
  exact le_add_of_nonneg_right (near_nonneg ..)

private theorem jump_sum (hA : 0 < A) (_hB : 0 ≤ B) (hg : ∀ z, |g z| ≤ B) (e : E)
    (T : Finset Lattice) :
    (∑ p ∈ T, (((budget A e.hi.val p:ℝ)^62 - (budget A e.lo.val p:ℝ)^62) *
      g (meshPoint n p)))^2 ≤
      2*B^2 * ∑ p ∈ T, (nearWeight A 148 e.hi p e + nearWeight A 148 e.lo p e) := by
  have h := abs_sum_le_sum_abs (fun p => ((budget A e.hi.val p:ℝ)^62 -
    (budget A e.lo.val p:ℝ)^62) * g (meshPoint n p)) T
  have hh := h.trans (sum_le_sum (s := T) fun p _ =>
    (abs_mul ..).trans_le (mul_le_mul (near_change hA e p) (hg _) (abs_nonneg _)
      (add_nonneg (near_nonneg ..) (near_nonneg ..))))
  rw [← sum_mul,sum_add_distrib] at hh
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hs
  rw [sum_add_distrib]
  refine hs.trans ?_
  rw [mul_comm _ (B^2),mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [near_sites hA T e.hi e, near_sites hA T e.lo e,
      sq_nonneg ((∑ p ∈ T, nearWeight A 62 e.hi p e) -
        ∑ p ∈ T, nearWeight A 62 e.lo p e)]) (sq_nonneg B)

private theorem jump_cost (hA : 0 < A) (hB : 0 ≤ B) (hg : ∀ z, |g z| ≤ B) (e : E)
    (K : Set Plane) :
    moveCost (R) (weightedBudget K A g) e ≤
      8*B^2 / ((n:ℝ)^2)^2 * ∑ p ∈ meshRegion n K,
        (nearWeight A 148 e.hi p e + nearWeight A 148 e.lo p e) := by
  have hL : 1 ≤ (R).graph.len e := by
    rw [(bulk_four W).len]
    exact_mod_cast (show 1 ≤ #e.support from e.support_pos)
  have hr : (R).moveRate e ≤ 4 := (div_le_self ((R).graph.mult_pos _).le hL).trans
    ((bulk_four W).mult e)
  simp only [moveCost,weightedBudget,← sub_div,← sum_sub_distrib,← sub_mul,div_pow]
  refine (mul_le_mul hr (div_le_div_of_nonneg_right
    (jump_sum hA hB hg e (meshRegion n K)) (sq_nonneg _)) (by positivity)
      (by norm_num)).trans_eq ?_
  ring

def nearbyCost (A j : ℕ) (x : V) (p : Lattice) :=
  ∑ e : E with Incident x e, (nearWeight A j e.hi p e + nearWeight A j e.lo p e)

private theorem nearbyCost_sq (hA : 0 < A) (x : V) (p : Lattice) :
    nearbyCost A 148 x p ^ 2 ≤ 2 * nearbyCost A 320 x p := by
  unfold nearbyCost
  rw [sum_add_distrib,sum_add_distrib]
  have hh := near_marks hA x p true
  have hl := near_marks hA x p false
  simp only [side_true,side_false] at hh hl
  linarith only [hh,hl,sq_nonneg ((∑ e : E with Incident x e, nearWeight A 148 e.hi p e) -
    ∑ e : E with Incident x e, nearWeight A 148 e.lo p e)]

theorem budget_square (hn : 0 < n) (hA : 0 < A) (hB : 0 ≤ B) (hg : ∀ z, |g z| ≤ B)
    (x : V) (K : Set Plane) :
    ((n:ℝ)^2 * pointCost (R) (weightedBudget K A g) x)^2 ≤
      (128 * B^4 / (n:ℝ)^2) * ∑ p ∈ meshRegion n K, nearbyCost A 320 x p := by
  let T := meshRegion n K
  have ht : (#T:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (show T ⊆ sites n from filter_subset _ _))).trans
      (Outer.card_sites_le n)
  have hs := sum_le_sum (s := univ.filter (Incident x)) (fun e _ => jump_cost hA hB hg e K)
  rw [← mul_sum,sum_comm (t := meshRegion n K)] at hs
  have hx : pointCost (R) (weightedBudget K A g) x ≤
      8*B^2 / ((n:ℝ)^2)^2 * ∑ p ∈ T, nearbyCost A 148 x p := hs
  have hh : (∑ p ∈ T, nearbyCost A 148 x p)^2 ≤
      (n:ℝ)^2 * (2 * ∑ p ∈ T, nearbyCost A 320 x p) := by
    have h₁ : (∑ _p ∈ T, (1:ℝ)) ≤ (n:ℝ)^2 := by simpa using ht
    have h₂ := sum_le_sum (s := T) fun p _ => nearbyCost_sq hA x p
    rw [← mul_sum] at h₂
    refine le_trans ?_ (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pointCost_nonneg _ _ _) hx 2)
    (sq_nonneg _)).trans ?_
  rw [mul_pow (8*B^2 / ((n:ℝ)^2)^2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  unfold T
  field_simp
  ring
end

section
/-! Second moment of board energies of spatial averages.
-/

variable {n A : ℕ} {W : ASM n} {K : Set Plane} {g : Plane → ℝ} {B C c : ℝ} {p : Lattice}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "R" => Board.rank (sites n) W

private theorem near_weighted (hA : 0 < A) (x : V) (p : Lattice) :
    ∑ e : E with Incident x e, nearWeight A 320 x p e ≤ (budget A x.val p:ℝ)^332 := by
  have hb : 1 ≤ budget A x.val p := le_trans (by decide) (budget_lower hA _ _)
  have hc := (Close.refl x).card_load hA hb (le_self_pow₀ hb (by decide : 2 ≠ 0))
  simp only [nearWeight,← sum_filter,sum_const,nsmul_eq_mul]
  refine le_trans ?_ (show load A x.val p * (budget A x.val p:ℝ)^320 =
      (budget A x.val p:ℝ)^332 by rw [load,← pow_add]).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Nat.cast_le.mpr (card_le_card fun e he => (mem_filter.mp he).2)).trans hc

theorem near_average (hA : 0 < A) (ht : RunTail (sites n) W p A C c) :
    (𝔼 x : V, nearbyCost A 320 x p) ≤ 2*budgetCost A 332 C c := by
  let f (x : V) (e : E) := nearWeight A 320 x p e
  have he : (∑ x : V, nearbyCost A 320 x p) =
      2*∑ x : V, ∑ e : E with Incident x e, f x e := by
    rw [← endpoint_sum]
    unfold nearbyCost
    simp only [sum_filter]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun e _ => (incident_sum e (fun _ => f e.hi e + f e.lo e)).trans
      (two_mul _).symm
  rw [Fintype.expect_eq_sum_div_card,he,mul_div_assoc,← Fintype.expect_eq_sum_div_card]
  exact mul_le_mul_of_nonneg_left ((expect_le_expect fun x _ => near_weighted hA x p).trans
    (ht.moment _)) (by norm_num)

theorem budget_fourth (hA : 0 < A) (hC : 0 < C)
    (hr : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
      RunTail (sites n) W p A C c)
    (g : Plane → ℝ) (hB : 0 ≤ B) (hg : ∀ z, |g z| ≤ B) (W : ∀ n, ASM n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop,
      (𝔼 x : Board (sites n) (W n), ((n:ℝ)^2 * pointCost (Board.rank (sites n) (W n))
        (weightedBudget K A g) x)^2) ≤ L := by
  have hp := budgetCost_nonneg A 332 hC.le c
  refine ⟨128 * B^4 * (2 * budgetCost A 332 C c),by positivity,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with n ht hn
  refine (expect_le_expect fun x _ => budget_square hn hA hB hg x K).trans ?_
  rw [← mul_expect,expect_sum_comm]
  have hv := sum_le_sum (s := meshRegion n K) fun p h =>
    near_average hA (ht p (mem_filter.mp h).2 (W n))
  rw [sum_const,nsmul_eq_mul] at hv
  have hm : (#(meshRegion n K):ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (Outer.card_sites_le n)
  refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hm
    (by positivity))) (by positivity)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Embed Edge

section
/-! The positive-part law tilted by the energy of one board statistic. -/

variable {n A r k : ℕ} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend
variable {L α η : ℝ}

def excess (K : Set Plane) (A : ℕ) (D : ℝ) (g : Plane → ℝ) {W : ASM n}
    (x : Board (sites n) W) :=
  max (weightedBudget K A g x - D * meshMass g n) 0

theorem excess_nonneg (K : Set Plane) (A : ℕ) (D : ℝ) (g : Plane → ℝ) {W : ASM n}
    (x : Board (sites n) W) : 0 ≤ excess K A D g x := le_max_right _ _

theorem budget_tilt {g : Plane → ℝ} (hk : IsCompact K) (hu : K ⊆ liquid)
    (hA : 0 < A) (hC : 0 < C) (hr : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
      RunTail (sites n) W p A C c)
    (hg : Continuous g) (hs : tsupport g ⊆ K) (hp : ∀ z, 0 ≤ g z)
    (W : ∀ n, ASM n) (H : ∀ n, Board (sites n) (W n) → ℝ)
    (hH : ∀ᶠ n in atTop, ∀ x, |H n x| ≤ L)
    (hAH : ∀ᶠ n in atTop, ∀ x,
      |(Board.rank (sites n) (W n)).graph.A ((n:ℝ)^2) (H n) x| ≤ L) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      excess K A (budgetCost A 62 C c) g x *
        charge (Board.rank (sites n) (W n)) (H n) x) atTop (𝓝 0) := by
  obtain ⟨B,hb⟩ := hg.bounded_above_of_compact_support (hk.of_isClosed_subset isClosed_closure hs)
  obtain ⟨M,hM,hg'⟩ := budget_fourth hA hC hr g ((norm_nonneg _).trans (hb 0))
    (by simpa [Real.norm_eq_abs] using hb) W
  let D := budgetCost A 62 C c
  let Q := 2 * (2 * L^2) + L^2*M
  have hQ : 0 ≤ Q := by unfold Q; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε/(Q+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(Q+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hw := (budget_pospart hk hu hA hr hg hs hp W).const_mul ((1+2*t^4)*L^2)
  rw [mul_zero] at hw
  filter_upwards [hg',hH,hAH,hw.eventually_lt_const (pow_pos ht 5)] with n hn h₁ h₂ hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg fun _ _ =>
    mul_nonneg (excess_nonneg ..) (charge_nonneg ..))]
  apply lt_of_mul_lt_mul_left _ (pow_nonneg ht.le 4)
  refine (weighted_bound _ _ _ h₁ h₂ (D*meshMass g n) ht hn).trans_lt ?_
  rw [← ht']
  exact (add_lt_add_left hv _).trans_eq (by unfold Q; ring)
end

section
/-! Extending a finite family of comparisons to all coefficient vectors. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
variable {R : Rank (Board (sites n) W)} {L α η : ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "bₙ" => (n:ℝ)^2
open Descend
variable {ι : Type} [Fintype ι] {D M b : ℝ} {g h v : Plane → ℝ}

private theorem mass_up (hh : ∀ z, h z ≤ g z + b * v z) :
    meshMass h n ≤ meshMass g n + b * meshMass v n := by
  unfold meshMass
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => hh _) (sq_nonneg _)

private theorem weighted_up (x : V) (hh : ∀ z, g z ≤ h z + b * v z) :
    weightedBudget K A g x ≤ weightedBudget K A h x + b * weightedBudget K A v x := by
  unfold weightedBudget
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  rw [mul_left_comm b,← mul_add]
  exact mul_le_mul_of_nonneg_left (hh _) (by positivity)

private theorem excess_le_field (x : V) (hD : 0 ≤ D) (hb : 0 < b)
    (he : ∀ z, |g z - h z| ≤ b * v z) (hm : meshMass v n ≤ M) :
    weightedBudget K A g x ≤ D * meshMass g n +
      (2*b*D*M + (excess K A D h x + b * excess K A D v x)) := by
  have hw : weightedBudget K A g x ≤ weightedBudget K A h x + b * weightedBudget K A v x :=
    weighted_up x (fun z => by linarith only [(abs_le.mp (he z)).2])
  have hj : meshMass h n ≤ meshMass g n + b*meshMass v n := mass_up fun z => by
    linarith only [(abs_le.mp (he z)).1]
  have hh (u) : weightedBudget K A u x - D * meshMass u n ≤ excess K A D u x :=
    le_max_left _ _
  linarith only [hw,hh h,mul_le_mul_of_nonneg_left (hh v) hb.le,
    mul_le_mul_of_nonneg_left hj hD,mul_le_mul_of_nonneg_left hm (mul_nonneg hb.le hD)]

def allowance (K : Set Plane) (A : ℕ) (D b : ℝ) (f : ι → Plane → ℝ)
    (U : Finset (ι → ℝ)) (x : V) :=
  (∑ y ∈ U, excess K A D (fieldSq f y) x) + b * excess K A D (control f) x

theorem field_bound (x : V) (f : ι → Plane → ℝ) (hD : 0 ≤ D) (hb : 0 < b)
    (hm : meshMass (control f) n ≤ M) {U : Finset (ι → ℝ)}
    (hU : ∀ t : ι → ℝ, (∀ i, |t i| ≤ 1) → ∃ y ∈ U,
      ∀ z, |fieldSq f t z - fieldSq f y z| ≤ b * control f z) (t : ι → ℝ) :
    weightedBudget K A (fieldSq f t) x ≤ D * meshMass (fieldSq f t) n +
      (2*b*D*M + allowance K A D b f U x) * ∑ i, (t i)^2 := by
  let s := ∑ i, (t i)^2
  have hs (i) : (t i)^2 ≤ s :=
    single_le_sum (f := fun i => (t i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hs' : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs'.eq_or_lt with he|he
  · have h (i) : t i = 0 := by nlinarith only [he,hs i]
    simp [fieldSq,h,weightedBudget,meshMass]
  let u (i) := t i / Real.sqrt s
  have hu (i) : |u i| ≤ 1 := by
    unfold u
    rw [abs_div,abs_of_pos (Real.sqrt_pos.2 he),div_le_one (Real.sqrt_pos.2 he)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hs i)
  have hu' (z) : fieldSq f t z = fieldSq f u z * s := by
    have hx : (∑ i, t i * f i z) = (∑ i, u i * f i z) * Real.sqrt s := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      unfold u
      have := Real.sqrt_pos.2 he
      field_simp
    rw [fieldSq,fieldSq,hx,mul_pow,Real.sq_sqrt hs']
  obtain ⟨y,hy,hz⟩ := hU u hu
  have h : weightedBudget K A (fieldSq f u) x ≤ D * meshMass (fieldSq f u) n +
      (2*b*D*M + allowance K A D b f U x) := by
    refine (excess_le_field x hD hb hz hm).trans (add_le_add le_rfl
      (add_le_add le_rfl (add_le_add ?_ le_rfl)))
    exact single_le_sum (f := fun y => excess K A D (fieldSq f y) x)
      (fun y _ => excess_nonneg ..) hy
  have hw : weightedBudget K A (fieldSq f t) x = weightedBudget K A (fieldSq f u) x * s := by
    simp only [weightedBudget,hu',div_mul_eq_mul_div,sum_mul,mul_assoc]
  have hi : meshMass (fieldSq f t) n = meshMass (fieldSq f u) n * s := by
    simp only [meshMass,hu',div_mul_eq_mul_div,sum_mul]
  rw [hw,hi,← mul_assoc]
  simpa only [add_mul] using mul_le_mul_of_nonneg_right h hs'
end

section
/-! Apply the uniform comparison to the vector of differences across each move. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
variable {R : Rank (Board (sites n) W)} {L α η : ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "bₙ" => (n:ℝ)^2
open Descend
variable {ι : Type} [Fintype ι] {D M b : ℝ} {g h v : Plane → ℝ}

def evalAt (f : ι → Plane → ℝ) (H : ι → V → ℝ) (z : Plane) (y : V) :=
  (∑ i, H i y • f i) z

def changeAt (H : ι → V → ℝ) (e : E) (i : ι) := H i e.hi - H i e.lo

theorem move_eval (f : ι → Plane → ℝ) (H : ι → V → ℝ) (R : Rank V)
    (e : E) (z : Plane) :
    moveCost R (evalAt f H z) e = R.moveRate e * fieldSq f (changeAt H e) z := by
  simp only [moveCost,evalAt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fieldSq,
    changeAt,sub_mul,sum_sub_distrib]

private theorem scale_field (hn : 0 < n) (x : V) {J : ℝ} {f : ι → Plane → ℝ}
    (h : ∀ t, weightedBudget K A (fieldSq f t) x ≤
      D * meshMass (fieldSq f t) n + J * ∑ i, (t i)^2)
    (H : ι → V → ℝ) (R : Rank V) (e : E) :
    ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
      moveCost R (evalAt f H (meshPoint n p)) e ≤
    D * (∑ p ∈ sites n, moveCost R (evalAt f H (meshPoint n p)) e) +
      J * (∑ i, bₙ * moveCost R (H i) e) := by
  have he := h (changeAt H e)
  have hp : 0 < bₙ := by positivity
  unfold weightedBudget meshMass at he
  rw [← mul_div_assoc,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'] at he
  simp only [move_eval,mul_left_comm ((budget _ _ _:ℝ)^62) (R.moveRate e),← mul_sum]
  simp only [moveCost,← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (R.moveRate_pos e).le).trans_eq ?_
  unfold changeAt
  ring

theorem charge_compare (hn : 0 < n) (x : V) {J : ℝ} {f : ι → Plane → ℝ}
    (h : ∀ t, weightedBudget K A (fieldSq f t) x ≤
      D * meshMass (fieldSq f t) n + J * ∑ i, (t i)^2)
    (H : ι → V → ℝ) (R : Rank V) :
    ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
      pointCost R (evalAt f H (meshPoint n p)) x ≤
    D * (∑ p ∈ sites n, pointCost R (evalAt f H (meshPoint n p)) x) +
      J * (∑ i, charge R (H i) x) := by
  have he := sum_le_sum (s := univ.filter (Incident x))
    (fun e _ => scale_field hn x h H R e)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  simp only [pointCost,charge,mul_sum]
  simp only [mul_sum] at he
  rw [sum_comm] at he
  conv_rhs => lhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  exact he
end

section
/-! Uniform convergence of the excess term against finitely many energies. -/

variable {n A r k : ℕ} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend
variable {L α η : ℝ}
variable {ι : Type} [Fintype ι]

theorem allowance_zero (hk : IsCompact K) (hu : K ⊆ liquid)
    (hA : 0 < A) (hC : 0 < C) (hr : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
      RunTail (sites n) W p A C c)
    (f : ι → Plane → ℝ) (hf : ∀ i, Effective.Test K (f i)) (W : ∀ n, ASM n)
    (H : ι → ∀ n, Board (sites n) (W n) → ℝ)
    (hH : ∀ᶠ n in atTop, ∀ i x, |H i n x| ≤ L)
    (hAH : ∀ᶠ n in atTop, ∀ i x,
      |(Board.rank (sites n) (W n)).graph.A ((n:ℝ)^2) (H i n) x| ≤ L)
    (b : ℝ) (U : Finset (ι → ℝ)) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      allowance K A (budgetCost A 62 C c) b f U x *
        ∑ i, charge (Board.rank (sites n) (W n)) (H i n) x) atTop (𝓝 0) := by
  let D := budgetCost A 62 C c
  let T (i : ι) (n : ℕ) := charge (Board.rank (sites n) (W n)) (H i n)
  have hh (i : ι) (g : Plane → ℝ) (hg : Continuous g) (hs : tsupport g ⊆ K) (hp : ∀ z, 0 ≤ g z) :
      Tendsto (fun n => 𝔼 x, excess K A D g x * T i n x) atTop (𝓝 0) :=
    budget_tilt hk hu hA hC hr hg hs hp W (H i) (hH.mono fun _ h => h i) (hAH.mono fun _ h => h i)
  have ha (i : ι) :
      Tendsto (fun n => 𝔼 x, allowance K A D b f U x * T i n x) atTop (𝓝 0) := by
    have h₁ := tendsto_finsetSum U (fun y _ => hh i _ (field_cont hf y) (field_support hf y)
      (field_nonneg f y))
    have h₂ := (hh i _ (control_cont hf) (control_support hf) (control_nonneg f)).const_mul b
    simpa only [allowance,add_mul,sum_mul,mul_assoc,expect_add_distrib,expect_sum_comm,
      ← mul_expect,sum_const_zero,mul_zero,zero_add] using h₁.add h₂
  simpa only [mul_sum,expect_sum_comm,sum_const_zero,T,D] using tendsto_finsetSum univ
    (fun i _ => ha i)
end

section
/-! Budget-weighted gradient comparisons for board-dependent test functions. -/

variable {n A r k : ℕ} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend
variable {L α η : ℝ}
variable {ι : Type} [Fintype ι]

theorem budget_board (hk : IsCompact K) (hu : K ⊆ liquid)
    (hA : 0 < A) (hC : 0 < C) (hr : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
      RunTail (sites n) W p A C c)
    (f : ι → Plane → ℝ) (hf : ∀ i, Effective.Test K (f i)) (W : ∀ n, ASM n)
    (H : ι → ∀ n, Board (sites n) (W n) → ℝ)
    (hH : ∀ᶠ n in atTop, ∀ i x, |H i n x| ≤ L)
    (hAH : ∀ᶠ n in atTop, ∀ i x,
      |(Board.rank (sites n) (W n)).graph.A ((n:ℝ)^2) (H i n) x| ≤ L)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop,
      (𝔼 x : Board (sites n) (W n), ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
        pointCost (Board.rank (sites n) (W n)) (fun y =>
          (∑ i, H i n y • f i) (meshPoint n p)) x) ≤
      budgetCost A 62 C c * (𝔼 x : Board (sites n) (W n), ∑ p ∈ sites n,
        pointCost (Board.rank (sites n) (W n)) (fun y =>
          (∑ i, H i n y • f i) (meshPoint n p)) x) + δ := by
  let D := budgetCost A 62 C c
  have hD : 0 ≤ D := budgetCost_nonneg _ _ hC.le _
  obtain ⟨M,hM,hm⟩ := control_bound hk hf
  let Y := (Fintype.card ι:ℝ) * (2*L^2)
  have hY : 0 ≤ Y := by unfold Y; positivity
  let b := δ/(4*D*M*Y+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b*(4*D*M*Y+1) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨U,hU⟩ := field_net f hb
  have he := allowance_zero hk hu hA hC hr f hf W H hH hAH b U
  filter_upwards [hH,hAH,eventually_gt_atTop 0,he.eventually_lt_const (half_pos hd)]
    with n h₁ h₂ hn he'
  let R := Board.rank (sites n) (W n)
  let G : ι → Board (sites n) (W n) → ℝ := fun i => H i n
  have ht : (𝔼 x, ∑ i, charge R (G i) x) ≤ Y := by
    rw [expect_sum_comm]
    exact (sum_le_sum (s := univ) fun i _ => charge_bound (h₁ i) (h₂ i)).trans_eq
      (by rw [sum_const,nsmul_eq_mul,card_univ])
  have h := expect_le_expect (s := univ) fun x _ =>
    charge_compare (K := K) (A := A) hn x (field_bound x f hD hb (hm n) hU) G R
  simp only [add_mul,expect_add_distrib,← mul_expect] at h
  refine h.trans (add_le_add le_rfl ?_)
  linarith only [he',hb,hb',mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2*b*D*M by positivity)]
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Lower-endpoint sampling of a smooth finite-rank field has controlled
marked energy, uniformly over all finite presentations. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n : ℕ} {W : ASM n} {K : Set Plane}

private theorem point_sum (J : Board (sites n) W → Plane → ℝ) :
    (𝔼 x : Board (sites n) W, ∑ p ∈ sites n,
      pointCost (Board.rank (sites n) W) (fun y => J y (meshPoint n p)) x) =
    2 * (normalizer (sites n) W * ∑ p ∈ sites n,
      (Board.rank (sites n) W).graph.energy (fun y => J y (meshPoint n p))) := by
  rw [Fintype.expect_eq_sum_div_card,sum_comm]
  simp_rw [pointCost_sum]
  rw [← mul_sum,div_eq_inv_mul,normalizer,mul_left_comm]

theorem lift_bound (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι] (f : ι → Plane → ℝ),
      (∀ i, Effective.Test K (f i)) → ∀ (W : ∀ n, ASM n)
      (R : ∀ n, Rank (Board (sites n) (W n))) {ε : ℝ}, (∀ᶠ n in atTop, Bulk (R n) ε) →
      ∀ (H : ι → ∀ n, Board (sites n) (W n) → ℝ) {L : ℝ},
      (∀ᶠ n in atTop, ∀ i x, |H i n x| ≤ L) →
      (∀ᶠ n in atTop, ∀ i x, |(Board.rank (sites n) (W n)).graph.A (diffusive n)
        (H i n) x| ≤ L) → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ n in atTop, let J := fun x => ∑ i, H i n x • f i
        normalizer (sites n) (W n) * (R n).graph.form (R n).z (R n).coeff (lift (R n) J) ≤
        D * ((𝔼 x, ∑ p ∈ sites n, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 +
          normalizer (sites n) (W n) * ∑ p ∈ sites n,
            (Board.rank (sites n) (W n)).graph.energy (fun x => J x (meshPoint n p))) + δ := by
  have hr (x) (hx : x ∈ K) := SmoothGrid.liquid_regular (hu hx)
  obtain ⟨A,C,c,hA,hC,_,ht⟩ :=
    (IsCompact_runs hk hr).interior hk (fun x hx => (hr x hx).1)
  have hd : 0 < budgetCost A 62 C c :=
    mul_pos (by positivity) (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)))
  refine ⟨65536 * budgetCost A 62 C c,by positivity,?_⟩
  intro ι _ f hf W R ε h H L hH hAH δ hδ
  obtain ⟨Z,B,hZ⟩ := lift_regular hf L
  have h₀ := ht.mono fun n hn p hp => (hn p hp).2
  have ha : 0 < δ / 98304 := by positivity
  have hs := SpatialBoard.budget_gradient hk hu hA hC h₀ f hf W H hH
    (Z^2 + A^4*B^2) ha
  have hb := SpatialBoard.budget_board hk hu hA hC h₀ f hf W H hH hAH ha
  filter_upwards [eventually_ge_atTop A,ht,h,hs,hb,hH] with n hn hT hR hS hB hX
  let J := fun x => ∑ i, H i n x • f i
  have hu' (x) := hZ (fun i => H i n x) (fun i => hX i x)
  have hj (x) : Effective.Test K (J x) := sum_test hk hf _
  have hm (p) (hp : p ∈ meshRegion n K) := (hT p (mem_filter.mp hp).2).1
  have hh := lift_finite hR hA hn hm hj (fun x => (hu' x).1) (fun x => (hu' x).2)
  have hP := point_sum J
  rw [hP] at hB
  refine (hh.trans (add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num))
    (mul_le_mul_of_nonneg_left hB (by norm_num)))).trans_eq ?_
  dsimp only [J]
  ring

end AlternatingHeight.Heat.Edge
