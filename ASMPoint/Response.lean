module

public import ASMPoint.Maximum
public import ASMPoint.Radius
public import ASMCLT.Heat.SpatialBoard
public import ASMCLT.Heat.PhysicalPoissonGap

/-! The full-board Poisson equation. The gradient has bounded marked energy,
and the number of configurations enters only through its logarithm. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

variable {n : ℕ}

abbrev States (W : ASM n) := Board (sites n) W
abbrev Rises (W : ASM n) := Edge (States W)
abbrev rates (W : ASM n) := Board.rank (sites n) W
abbrev net (W : ASM n) := (rates W).graph
abbrev marked (W : ASM n) := (net W).form (rates W).z (rates W).coeff
abbrev action (W : ASM n) := (net W).Mmul (rates W).z (rates W).coeff

variable {W : ASM n}

theorem len_one (e : Rises W) : 1 ≤ (net W).len e := by
  rw [(Edge.bulk_four W).len]
  exact_mod_cast e.support_pos

theorem mass_one (e : Rises W) : 1 ≤ (net W).mass e :=
  one_le_mul_of_one_le_of_one_le ((Edge.bulk_four W).lower e) (len_one e)

theorem board_card (W : ASM n) : Fintype.card (States W) ≤ 3 ^ (n*n) := by
  rw [Fintype.card_congr (Board.full W)]
  apply (Fintype.card_le_of_injective (Subtype.val : ASM n → Fin n → Fin n → Entry)
    Subtype.val_injective).trans
  have h : Fintype.card Entry = 3 := by decide
  simp only [Fintype.card_fun, Fintype.card_fin,h,pow_mul,le_refl]

theorem mass_scale (W : ASM n) (hn : 0 < n) :
    (∑ e, (net W).mass e) < (4 : ℝ)^(2*(n*n)+2) := by
  have h := (Edge.bulk_four W).total
  rw [Network.totalMass] at h
  have hsize : 0 < (n:ℝ)^2 * Fintype.card (States W) := by positivity
  have hcard : (Fintype.card (States W):ℝ) ≤ (3:ℝ)^(n*n) := by exact_mod_cast board_card W
  have hh : (n:ℝ)^2 < (2:ℝ)^(n*n) := by
    rw [sq]
    exact_mod_cast Nat.lt_two_pow_self
  calc
    _ ≤ 6 * ((n:ℝ)^2 * Fintype.card (States W)) := (div_le_iff₀ hsize).mp h
    _ ≤ 6 * ((2:ℝ)^(n*n) * 3^(n*n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hh.le hcard (by positivity) (by positivity)) (by norm_num)
    _ < (4:ℝ)^2 * ((4^2)^(n*n)) := by
      rw [← mul_pow]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)
    _ = _ := by rw [pow_add,← pow_mul,mul_comm]

theorem compare_net (hn : 0 < n) (W : ASM n) :
    Comparison (net W) (rates W).z (rates W).coeff (9216*(n:ℝ)^2) :=
  ⟨Board.marked_gap, (rates W).link_nonneg, (Edge.bulk_four W).kill, by positivity⟩

structure Response (W : ASM n) (F : States W → ℝ) (q : Rises W → ℝ) : Prop where
  potential : ∃ u, (net W).lap u = F ∧ (net W).d u = q

theorem respond {F : States W → ℝ} (h : (𝔼 s, F s) = 0) : ∃ q, Response W F q := by
  rw [Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at h
  obtain ⟨u,hu⟩ := (net W).poisson (rates W).connected F (h.resolve_right (by positivity))
  exact ⟨_,⟨u,hu,rfl⟩⟩

namespace Response

variable {F : States W → ℝ} {q : Rises W → ℝ} (h : Response W F q)
include h

theorem divergence : (net W).div q = F := by
  obtain ⟨u,hu,rfl⟩ := h.potential
  exact hu

theorem energy : marked W q = ∑ s, (F s)^2 := by
  obtain ⟨u,hu,rfl⟩ := h.potential
  rw [marked,(net W).form_d _ _ (rates W).curl,hu]

theorem eqn (e : Rises W) : action W q e = (net W).mass e * (net W).d F e := by
  obtain ⟨u,hu,rfl⟩ := h.potential
  rw [action,(net W).Mmul_d _ _ (rates W).curl,hu]

theorem mass : (∑ e, (net W).mass e * q e^2) ≤ 9216*(n:ℝ)^2 * ∑ s, (F s)^2 := by
  rw [← h.energy]
  exact Board.marked_gap q

theorem sup (hn : 0 < n) {H : ℝ} (hH : 0 < H) (hs : ∀ e, (net W).d F e ≤ H)
    (e : Rises W) : q e ≤ (2*(n:ℝ)^2+2)*(2*(9216*(n:ℝ)^2)*H) := by
  have hm (f : Rises W) : action W q f ≤ (net W).mass f * H := by
    rw [h.eqn]
    exact mul_le_mul_of_nonneg_left (hs _) ((net W).mass_pos _).le
  have hh := (compare_net hn W).sup_bound hH hm (mass_scale W hn) mass_one e
  push_cast at hh
  simpa only [sq] using hh

theorem positive (hn : 0 < n) (hs : ∀ e, 0 ≤ (net W).d F e) (e : Rises W) : 0 ≤ q e := by
  let v : Rises W → ℝ := fun f => -q f
  have hm (f : Rises W) : action W v f ≤ 0 := by
    have he : action W v f = -(action W q f) := by
      simp only [action,Network.Mmul,v,mul_neg,sum_neg_distrib]
    rw [he,h.eqn]
    exact neg_nonpos.mpr (mul_nonneg ((net W).mass_pos _).le (hs _))
  let c := compare_net hn W
  have he : marked W (clip 0 v) ≤ 0 := by
    apply (form_clip _ _ _ c.links c.killing le_rfl v).trans
    exact sum_nonpos fun f _ => mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (hm f)
  have hh := (c.gap (clip 0 v)).trans (mul_nonpos_of_nonneg_of_nonpos c.pos.le he)
  by_contra! hq
  have hc : 0 < clip 0 v e := lt_max_of_lt_left (by unfold v; linarith)
  exact (not_lt.mpr hh) (sum_pos' (fun f _ => mul_nonneg ((net W).mass_pos _).le (sq_nonneg _))
    ⟨e,mem_univ _,mul_pos ((net W).mass_pos _) (sq_pos_of_pos hc)⟩)

end Response
end AlternatingHeight.Point
