module

public import ASMPoint.SubCorrelation
public import ASMPoint.SubCocycle

/-! Identifying a cocycle by reindexing finite weighted sums, with the change of weights going to zero. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane}
  {a : Weights} {Q : Field W} {F G : Obs W} {n : ℕ}

theorem finite_shift (hi : ∀ p, a n p ≠ 0 → p ∈ sites n) (s t : Lattice)
    (hs : ∀ p, a n p ≠ 0 → p+s ∈ sites n) (Q : Field W) (F : Obs W) :
    correlate a Q (s+t) F n = correlate a Q s F n + correlate a Q t (shift (-s) F) n +
      correlate (fun n p => a n (p + -s) - a n p) Q t (shift (-s) F) n := by
  let g := fun p => a n p * difference Q t (shift (-s) F) n (p+s)
  have hp (p : Lattice) :
      difference Q (s+t) F n p = difference Q s F n p + difference Q t (shift (-s) F) n (p+s) := by
    simp only [difference,shift,focus,add_neg_cancel_right,add_assoc p s t]
    ring
  have he (p) (h : g p ≠ 0) : a n p ≠ 0 := left_ne_zero_of_mul h
  have hh := reindex (n:=n) (f:=g) s (fun p h => hi p (he p h)) (fun p h => hs p (he p h))
  simp only [correlate,hp,mul_add,sum_add_distrib]
  rw [hh,add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [g,sub_add_cancel,← sub_eq_add_neg]
  ring

theorem response_cocycle (hω : (ω : Filter ℕ) ≤ atTop)
    (hq : Modest ω Q) (ha : Weight z a) : Cocycle (responseLimit ω a Q) := by
  intro s t F hf
  have hg := (hf.translate (-s)).2.bdd
  have h₀ := correlate_tiny hω ha.wet hq (ha.slow (-s)) (difference_focus ha.focus (-s)) t hg
  have h₁ := correlate_limit hω hq ha s hf.2.bdd
  have h₂ := correlate_limit hω hq ha t hg
  have h₃ := (h₁.add h₂).add h₀
  rw [add_zero] at h₃
  apply tendsto_nhds_unique (correlate_limit hω hq ha (s+t) hf.2.bdd)
  apply h₃.congr'
  filter_upwards [ha.inside.filter_mono hω,(ha.plus s).filter_mono hω] with n hi hs
  exact (finite_shift hi s t hs Q F).symm

theorem finite_linear (a : Weights) (Q : Field W) (t : Lattice)
    (F G : Obs W) (c : ℝ) (n : ℕ) :
    correlate a Q t (fun n X => F n X + c * G n X) n =
      correlate a Q t F n + c * correlate a Q t G n := by
  have lin (p y : Lattice) :
      dual (Q n) (fun x => F n (p,x) + c * G n (p,x)) y =
      dual (Q n) (fun x => F n (p,x)) y + c * dual (Q n) (fun x => G n (p,x)) y := by
    simp only [dual,add_mul,mul_assoc,expect_add_distrib,mul_expect]
  rw [correlate,correlate,correlate,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [difference,lin]
  ring

theorem response_linear (hω : (ω : Filter ℕ) ≤ atTop)
    (hq : Modest ω Q) (ha : Weight z a) (t : Lattice) (hf : Bdd F) (hg : Bdd G) (c : ℝ) :
    responseLimit ω a Q t (fun n X => F n X + c * G n X) =
      responseLimit ω a Q t F + c * responseLimit ω a Q t G := by
  have h := (correlate_limit hω hq ha t hf).add ((correlate_limit hω hq ha t hg).const_mul c)
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact tendsto_nhds_unique (correlate_limit hω hq ha t (hA.affine hB c).bdd)
    (h.congr' (Eventually.of_forall fun n => (finite_linear a Q t F G c n).symm))

theorem correlate_one (a : Weights) (Q : Field W) (t : Lattice) (n : ℕ) :
    correlate a Q t 1 n = slope a Q t n := by
  simp only [correlate,difference,Pi.one_apply,dual_one,slope]

end AlternatingHeight.Point.Cell.Sublinear
