module

public import ASMCLT.Heat.JetReflected
public import ASMCLT.Heat.SparseTailMarks

@[expose] public section

/-! The common covariance and the two exterior responses give
the effective matrix up to a positive scalar for the actual boards. -/

noncomputable section
open ASM.Paper ASM.Paper.Surface Set Filter MeasureTheory
open scoped Classical

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Moves

variable {U : Ultrafilter ℕ} (W : ∀ n, ASM n) {M : Tensor}
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "R₄" => fun n => Board.rank (sites n) (W n)
local notation "H" => matrix stiffness

private theorem ratio_analytic {f : Scalar} (h : AnalyticOnNhd ℝ f punctured) :
    AnalyticOnNhd ℝ (f/full) punctured :=
  fun z hz => (h z hz).div (full_field.analytic z hz) (full_pos hz.1).ne'

theorem reading_frame (hl : (U : Filter ℕ) ≤ atTop)
    (hM : Effective.Represents axes ν liquid M (Edge.physicalForm U R₄)) :
    Activities axes punctured H M full firstPair secondPair := by
  refine ⟨open_punctured,connected_punctured,full_field,fun _ hz => full_pos hz.1,
    first_field,second_field,activity_jet,?_,?_⟩
  · exact Edge.side_solution W .row hl hM open_punctured sdiff_subset
      (ratio_analytic first_field.analytic) EventuallyEq.rfl
  exact Edge.side_solution W .half hl hM open_punctured sdiff_subset
    (ratio_analytic second_field.analytic) EventuallyEq.rfl

theorem reading_sector (hl : (U : Filter ℕ) ≤ atTop)
    (hM : Effective.Represents axes ν liquid M (Edge.physicalForm U R₄))
    (R : Reflection) (hr : R.neg = false) :
    Sector axes punctured (region R) H M full firstPair secondPair
      (Side.B ∘ R.place) (vertical ∘ R.place) := by
  have hs : region R ⊆ punctured := fun _ hz => hz.1
  have hu : region R ⊆ liquid := hs.trans sdiff_subset
  have hd : ∀ z ∈ region R, (R.place z).1 < (R.place z).2 ∧
      (R.place z).1+(R.place z).2 < 1 := fun _ hz => hz.2
  have hf := field_turn R hr
  have hg := slope_turn R
  refine ⟨open_region R,connected_region R hr,hs,hf,hg,free_turn R hr,?_,?_⟩
  · exact Edge.bottom_solution_rotate W R hr hl hM (open_region R) hu hd
      ((ratio_analytic hf.analytic).mono hs) EventuallyEq.rfl
  exact Edge.slope_solution_rotate W R hr hl hM (open_region R) hu hd
    ((ratio_analytic hg.analytic).mono hs) EventuallyEq.rfl

theorem prediction (hl : (U : Filter ℕ) ≤ atTop) : ∃ a > 0, Sparse.Prediction U W a := by
  obtain ⟨M,hM⟩ := Edge.represents hl one_pos
    (Eventually.of_forall fun n => Edge.bulk_four (W n))
  obtain ⟨hw,hp⟩ := Edge.weak_four W hl hM
  let I := {R : Reflection // R.neg = false}
  let s (i : I) := region i.val
  let _ : Fintype Reflection := ⟨{.id,.row,.col,.half,.transpose,.anti},by
    intro i; cases i <;> simp⟩
  have hs (i : I) : ∃ u v, Sector axes punctured (s i) H M full firstPair secondPair u v :=
    ⟨_,_,reading_sector W hl hM i.val i.property⟩
  have hpos : ∀ᵐ z, z ∈ punctured → 0 < M z 1 1 :=
    hp.mono fun _ h hz => h hz.1
  obtain ⟨a,ha,he⟩ := (reading_frame W hl hM).identify physical_model
    (hw.mono sdiff_subset) hpos hs cover_region
  refine ⟨a,ha,M,hM,?_⟩
  filter_upwards [ae_restrict_mem open_punctured.measurableSet,ae_restrict_of_ae he]
    with z hz h i j
  rw [h hz i j,← mul_assoc]
  rfl

end AlternatingHeight.Heat.Radial
