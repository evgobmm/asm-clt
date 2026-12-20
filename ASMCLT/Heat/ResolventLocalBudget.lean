module

public import ASMCLT.Heat.ArcLabel
public import ASMCLT.Heat.ThinLength
public import ASMCLT.Heat.ExteriorDefs

@[expose] public section

noncomputable section
/-! Estimate the variance of arbitrary coefficients supported in the arctic bands,
the centre square and the frozen set. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Outer

open Moves Contour

variable {n : ℕ} {p : Lattice} {r A : ℝ}

def fringe (n : ℕ) (r : ℝ) :=
  central n r ∪ Reflection.rules.biUnion (fun T => T.free n (band n r))

private def charge (W : ASM n) : (Lattice → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ e : Edge (Board (sites n) W), (Board.rank (sites n) W).graph.mult e *
    ∑ p ∈ sites n, u p * deltaAt e.lo.val e.hi.val p
  map_add' u v := by simp only [Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' a u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, ← mul_sum,
      mul_left_comm _ a]

private theorem charge_mono (W : ASM n) {u v : Lattice → ℝ}
    (h : ∀ p ∈ sites n, u p ≤ v p) : charge W u ≤ charge W v := by
  apply sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ ((Board.rank (sites n) W).graph.mult_pos e).le
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (h p hp)
    (sub_nonneg.mpr (Int.cast_le.mpr (e.lt.le p (Moves.subset hp))))

set_option maxHeartbeats 500000 in
theorem fringe_energy (hn : 0 < n) (hr : 0 < r) (W : ASM n)
    {w : Lattice → ℝ} (ha : ∀ p ∈ sites n, |w p| ≤ A)
    (hs : ∀ p ∈ sites n, p ∉ fringe n r → w p = 0) :
    (Board.rank (sites n) W).graph.energy (Board.linear w) ≤
      A^2 * (10 * (n:ℝ) * depth n r * Fintype.card (Board (sites n) W)) := by
  let I (B : Finset Lattice) (p : Lattice) : ℝ := if p ∈ B then 1 else 0
  let F (T : Reflection) := I (T.free n (band n r))
  let V := I (central n r) + ∑ T ∈ Reflection.rules, F T
  have hv (p : Lattice) : 0 ≤ V p := by
    simp only [V, Pi.add_apply, Finset.sum_apply]
    exact add_nonneg (by unfold I; split <;> norm_num)
      (sum_nonneg fun _ _ => by unfold F I; split <;> norm_num)
  have hu (p : Lattice) (hp : p ∈ fringe n r) : 1 ≤ V p := by
    simp only [V, Pi.add_apply, Finset.sum_apply]
    have hh (T : Reflection) (_ : T ∈ Reflection.rules) : 0 ≤ F T p := by
      unfold F I
      split <;> norm_num
    rcases mem_union.mp hp with h|h
    · exact le_add_of_le_of_nonneg (by simp [I,h]) (sum_nonneg hh)
    obtain ⟨T,hT,ht⟩ := mem_biUnion.mp h
    apply le_add_of_nonneg_of_le (by unfold I; split <;> norm_num)
    exact (show 1 ≤ F T p by simp [F,I,ht]).trans (single_le_sum hh hT)
  have hq : charge W (fun p => w p ^ 2) ≤ charge W (A^2 • V) := by
    apply charge_mono
    intro p hp
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : p ∈ fringe n r
    · exact (sq_le_sq.mpr ((ha p hp).trans (le_abs_self _))).trans
        (le_mul_of_one_le_right (sq_nonneg _) (hu p h))
    rw [hs p hp h, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (hv p)
  let B := 2 * (n:ℝ) * depth n r * Fintype.card (Board (sites n) W)
  have hF : (∑ T ∈ Reflection.rules, charge W (F T)) ≤ ∑ _T ∈ Reflection.rules, B := by
    apply sum_le_sum
    intro T hT
    obtain ⟨G,h⟩ := reflected_label hn hr hT
    exact Board.thin_mass W h
  obtain ⟨G,h⟩ := central_label hn hr
  have hI : charge W (I (central n r)) ≤ B := Board.thin_mass W (.inl h)
  apply (Board.energy_linear _ rfl w).trans
  apply hq.trans
  rw [map_smul, smul_eq_mul, show V = _ from rfl, map_add, map_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (add_le_add hI hF).trans_eq (by rw [Reflection.rules_sum]; unfold B; ring)

theorem card_sites_le (n : ℕ) : ((sites n).card : ℝ) ≤ (n:ℝ)^2 := by
  suffices (sites n).card ≤ n^2 by exact_mod_cast this
  rw [sites, card_Icc_prod, Int.card_Icc, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- A uniform pointwise second moment bound suffices for the discarded frozen sites. -/
private theorem frozen_sq (W : ASM n) {u : Lattice → ℝ} (hr : 0 < r)
    (ha : ∀ p ∈ sites n, |u p| ≤ A)
    (hs : ∀ p ∈ sites n, u p ≠ 0 → Quiet n p r) :
    ∃ c : ℝ, (∑ x : Board (sites n) W, (Board.linear u x - c)^2) ≤
      (n:ℝ)^4 * A^2 * r * Fintype.card (Board (sites n) W) := by
  let Z := (Fintype.card (Board (sites n) W) : ℝ)
  have h (p : Lattice) : ∃ c : ℝ, p ∈ sites n →
      (∑ x : Board (sites n) W, (u p * (table x.val p : ℝ) - c)^2) ≤ A^2 * r * Z := by
    by_cases hp : p ∈ sites n ∧ u p ≠ 0
    · obtain ⟨a,hq⟩ := hs p hp.1 hp.2
      refine ⟨u p * a, fun _ => ?_⟩
      simp only [← mul_sub, mul_pow, ← mul_sum]
      rw [show Z = (Fintype.card (ASM n) : ℝ) by unfold Z; rw [Fintype.card_congr (Board.full W)]]
      rw [mul_assoc]
      apply mul_le_mul (sq_le_sq.mpr ((ha p hp.1).trans (le_abs_self _))) _
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      rw [← (Board.full W).sum_comp] at hq
      exact hq
    · refine ⟨0, fun hp' => ?_⟩
      simp [show u p = 0 from by_contra fun he => hp ⟨hp',he⟩]
      unfold Z
      positivity
  choose c hc using h
  refine ⟨∑ p ∈ sites n, c p, ?_⟩
  let g (x : Board (sites n) W) (p : Lattice) := u p * (table x.val p : ℝ) - c p
  have hq (x : Board (sites n) W) :
      (Board.linear u x - ∑ p ∈ sites n, c p)^2 ≤ (n:ℝ)^2 * ∑ p ∈ sites n, g x p ^2 := by
    rw [Board.linear, ← sum_sub_distrib]
    have h₁ : (∑ _p ∈ sites n, (1:ℝ)) ≤ (n:ℝ)^2 := by simpa using card_sites_le n
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (sum_nonneg (fun _ _ => sq_nonneg _)))
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  apply (sum_le_sum (s := univ) (fun x _ => hq x)).trans
  rw [← mul_sum, sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hc) (sq_nonneg (n:ℝ))).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_sites_le n)
    (show 0 ≤ A^2 * r * Z by unfold Z; positivity)) (sq_nonneg (n:ℝ))).trans_eq
  unfold Z
  ring

private theorem split_sq {V : Type} [Fintype V] [Nonempty V] (X U Y : V → ℝ)
    (hx : ∑ x, X x = 0)
    (h : ∀ x y, X y - X x = U y - U x + (Y y - Y x)) :
    (∑ x, X x ^ 2) ≤ 2 * ((∑ x, U x ^ 2) + ∑ x, Y x ^ 2) := by
  obtain ⟨y⟩ := ‹Nonempty V›
  let c := X y - U y - Y y
  rw [← sum_add_distrib, mul_sum]
  calc
    _ = ∑ x, (X x ^ 2 - 2*c * X x) := by
      rw [sum_sub_distrib, ← mul_sum, hx, mul_zero, sub_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [show c = X x - U x - Y x by unfold c; linarith only [h x y]]
      nlinarith only [sq_nonneg (X x - U x - Y x), sq_nonneg (U x - Y x)]

private theorem estimate (W : ASM n) (hn : 0 < n) (hr : 0 < r)
    (hd : (depth n r : ℝ) ≤ 5*r*n) (f : Test) (u w : Lattice → ℝ)
    (hu : ∀ p ∈ sites n, |u p| ≤ A)
    (hs : ∀ p ∈ sites n, u p ≠ 0 → Quiet n p r)
    (hw : ∀ p ∈ sites n, |w p| ≤ A)
    (hb : ∀ p ∈ sites n, p ∉ fringe n r → w p = 0)
    (he : ∀ p ∈ sites n, node n f p = u p + w p) :
    variance n f ≤ 921602 * A^2 * r := by
  obtain ⟨c,hc⟩ := frozen_sq W hr hu hs
  let Z := (Fintype.card (Board (sites n) W) : ℝ)
  let a := (∑ x : Board (sites n) W, Board.linear w x) / Z
  let X (x : Board (sites n) W) := (n:ℝ)^2 * Board.observable f x
  let Y (x : Board (sites n) W) := Board.linear u x - c
  let F (x : Board (sites n) W) := Board.linear w x - a
  have hz : 0 < Z := by unfold Z; positivity
  have hm : ∑ x, F x = 0 := by
    simp only [F, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hz.ne').symm
  have ha := Board.gap F hm
  have hf : (Board.rank (sites n) W).graph.d F =
      (Board.rank (sites n) W).graph.d (Board.linear w) := by
    funext e
    simp only [Rank.d_eq, F, sub_sub_sub_cancel_right]
  rw [Network.energy, hf] at ha
  have ht := ha.trans (mul_le_mul_of_nonneg_left (fringe_energy hn hr W hw hb) (by positivity))
  have hsx : ∑ x, X x = 0 := by simp only [X, ← mul_sum, Board.observable_sum, mul_zero]
  have hsplit : ∀ x y, X y - X x = F y - F x + (Y y - Y x) := by
    intro x y
    simp only [X,Y,F, ← mul_sub, Board.scaled_sub, sub_sub_sub_cancel_right, Board.linear_sub,
      ← sum_add_distrib]
    exact sum_congr rfl fun p hp => by rw [he p hp, add_comm, add_mul]
  have hh := (split_sq X F Y hsx hsplit).trans
    (mul_le_mul_of_nonneg_left (add_le_add ht hc) (by norm_num : (0:ℝ) ≤ 2))
  rw [Board.variance_eq W, div_le_iff₀ hz]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)^4)).mp
  calc
    _ = ∑ x, X x ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold X; ring
    _ ≤ _ := by
      apply hh.trans
      have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ A^2 * (n:ℝ)^3 * Z from by
        positivity)
      unfold Z at h₁
      linarith only [h₁]

def Residual (n : ℕ) (r : ℝ) (f : Test) : Prop :=
  ∀ p ∈ sites n, arctic (fold (meshPoint n p)) < -(r^2) →
    r < dist (meshPoint n p) ((1/2,1/2) : Plane) → node n f p = 0

theorem residual_bound (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ f : Test, Residual n r f → variance n f ≤ 921602 * ‖f‖^2 * r := by
  filter_upwards [eventually_gt_atTop 0, depth_bound hr,
    quiet_frozen (pow_pos hr 2) hr] with n hn hd hq f hf
  obtain ⟨W⟩ := asmNonempty n
  let P (p : Lattice) := r^2 ≤ arctic (fold (meshPoint n p))
  let u (p : Lattice) := if P p then node n f p else 0
  let w (p : Lattice) := if P p then 0 else node n f p
  apply estimate W hn hr hd f u w
  · intro p hp
    unfold u
    split
    · exact node_bound f hp
    · simp
  · intro p hp hu
    exact hq p hp (by_contra fun h => hu (ite_eq_right h))
  · intro p hp
    unfold w
    split
    · simp
    · exact node_bound f hp
  · intro p hp hb
    unfold w P
    split
    · rfl
    · next h =>
      apply hf p hp
      · by_contra! he
        obtain ⟨T,hT,ht⟩ := folded hn p
        apply hb
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨T,hT,mem_image.mpr ⟨T.site n p,?_,T.site_site ..⟩⟩
        apply mem_filter.mpr
        rw [ht]
        exact ⟨T.site_sites.mpr hp, fold_box (node_location hp), abs_le.mpr ⟨he, (lt_of_not_ge h).le⟩⟩
      · exact lt_of_not_ge fun hz => hb (mem_union_left _ (mem_filter.mpr ⟨hp,hz⟩))
  · intro p _
    unfold u w
    split <;> simp

end AlternatingHeight.Heat.Outer

end

noncomputable section
/-! A quantity supported on marks meeting a prescribed compact can be
charged to any such site with a polynomial budget bound. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {K : Set Plane}
    {B C c : ℝ} {p : Lattice} {e : Edge (Board S W)}

theorem length_budget (hA : 0 < A) (hp : p ∈ e.support) :
    (#e.support : ℝ) ≤ budget A e.lo.val p :=
  Nat.cast_le.mpr (length_le_budget hA (mem_through.mpr ⟨Or.inl rfl,hp⟩))

theorem budget_upper (hn : 0 < n) (A : ℕ) (M : ASM n) (p : Lattice) :
    (budget A M p:ℝ) ≤ (384 * A) * n := by
  have h : spanAt A M p + 1 ≤ 3*n := by have := span_le A M p; omega
  unfold budget
  exact_mod_cast (Nat.mul_le_mul_left (128*A) h).trans_eq (by ring)

theorem budget_one (hA : 0 < A) (M : ASM n) (p : Lattice) :
    (1:ℝ) ≤ budget A M p := by
  exact_mod_cast le_trans (by decide : 1 ≤ 128) (budget_lower hA M p)

private theorem charge_cover (hA : 0 < A) (hB : 0 ≤ B) (j : ℕ)
    (w : Edge (Board S W) → ℝ)
    (hw : ∀ e, w e ≠ 0 → ∃ p ∈ e.support, meshPoint n p ∈ K ∧
      w e ≤ B * (budget A e.lo.val p : ℝ)^j) :
    ∑ e, w e ≤ ∑ x : Board S W, ∑ p ∈ (sites n).filter (fun p => meshPoint n p ∈ K),
      (8*B) * (budget A x.val p : ℝ)^(j+2) := by
  let T := (sites n).filter (fun p => meshPoint n p ∈ K)
  let u (x : Board S W) (p : Lattice) (e : Edge (Board S W)) :=
    if e ∈ through x p then B * (budget A x.val p : ℝ)^j else 0
  have hu (x p e) : 0 ≤ u x p e := by unfold u; split <;> positivity
  refine le_trans (b := ∑ x, ∑ p ∈ T, ∑ e, u x p e) ?_ ?_
  · simp_rw [sum_comm (s := T)]
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun e _ => ?_
    by_cases he : w e = 0
    · rw [he]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu ..
    obtain ⟨p,hp,hk,hh⟩ := hw e he
    have ht : p ∈ T := mem_filter.mpr ⟨e.support_site hp,hk⟩
    have hf : e ∈ through e.lo p := mem_through.mpr ⟨Or.inl rfl,hp⟩
    refine le_trans (b := u e.lo p e) (by simpa [u,hf] using hh) ?_
    exact (single_le_sum (f := fun q => u e.lo q e) (fun _ _ => hu ..) ht).trans
      (single_le_sum (f := fun x => ∑ q ∈ T, u x q e)
        (fun _ _ => sum_nonneg fun _ _ => hu ..) (mem_univ e.lo))
  refine sum_le_sum fun x _ => sum_le_sum fun p hp => ?_
  have h : (#(through x p):ℝ) ≤ 8 * (budget A x.val p:ℝ)^2 := by
    exact_mod_cast through_card (x := x) (p := p) (fun _ he => length_le_budget hA he)
  simp only [u,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ B*(budget A x.val p:ℝ)^j)).trans_eq
    (by rw [pow_add]; ring)

theorem charge_bound (hn : 0 < n) (hA : 0 < A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht : ∀ p, meshPoint n p ∈ K → RunTail S W p A C c) (j : ℕ)
    (w : Edge (Board S W) → ℝ)
    (hw : ∀ e, w e ≠ 0 → ∃ p ∈ e.support, meshPoint n p ∈ K ∧
      w e ≤ B * (budget A e.lo.val p : ℝ)^j) :
    ((Fintype.card (Board S W):ℝ)⁻¹ / (n:ℝ)^2) * ∑ e, w e ≤
      8*B * budgetCost A (j+2) C c := by
  let T := (sites n).filter (fun p => meshPoint n p ∈ K)
  have h₁ : (∑ e, w e) ≤ _ := charge_cover hA hB j w hw
  have h₂ : (#T:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (Outer.card_sites_le n)
  have h₃ := budgetCost_nonneg A (j+2) hC c
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card,expect_sum_comm]
  simp_rw [← mul_expect]
  refine (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    ((ht _ (mem_filter.mp hp).2).moment (j+2)) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm _ ((8*B)*_)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end AlternatingHeight.Heat.Edge
