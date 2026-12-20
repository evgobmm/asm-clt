module

public import ASMPoint.Roster

/-! Energy and pairings of conditional labels, with one conditioning center for both ends of a link. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}
variable {e f : Rises W} {e' f' : Rises V}

namespace Ensemble

variable {A : Ensemble W} {H : Data W} {F G : Frame W → ℝ} {s t : ℝ}

variable {R : ℕ}

theorem conditional_sum {ι : Type} (A : Ensemble W) (X : Frame W) (r)
    (I : Finset ι) (f : ι → Frame W → ℝ) :
    A.conditional r X (fun Y => ∑ i ∈ I, f i Y) = ∑ i ∈ I, A.conditional r X (f i) := by
  simp only [conditional,mul_sum,←sum_div]
  rw [sum_comm]

theorem energy_project (hx : X ∈ A.space) (hr : r ≤ A.D) (hR : 2*R ≤ r)
    (H : Data W) :
    insideCost X R r (A.project r H X) ≤ A.conditional r X (fun Y => fullCost Y R (H Y)) := by
  let G (Y : Frame W) := fun e => seen X e H Y
  have inner (Y : Frame W) (hy : Y ∈ A.group r X) :
      insideCost X R r (G Y) = insideCost Y R r (H Y) := by
    have h := matching hr hx hy
    apply h.active_sum hR
    intro e _ e' he
    apply h.room_sum
    intro f _ f' hf
    unfold G
    rw [inner_match h he hf,seen_eq he,seen_eq hf]
  refine le_trans (b:=A.conditional r X (fun Y => insideCost X R r (G Y))) ?_
    (conditional_le hx fun Y hy => (inner Y hy).le.trans (inside_le hR Y (H Y)))
  simp only [insideCost,conditional_sum,conditional_mul]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_left _ (inner_nonneg ..)
  have hs := conditional_sq hx r (fun Y => seen X e H Y - seen X f H Y)
  rw [conditional_sub] at hs
  exact hs

theorem law_project (A : Ensemble W) (hr : r ≤ A.D) (hR : 2*R ≤ r) (H : Data W) :
    A.law (fun X => insideCost X R r (A.project r H X)) ≤
      A.law (fun X => fullCost X R (H X)) :=
  (law_le fun _ hx => energy_project hx hr hR H).trans_eq (A.fold r _)

abbrev Factor {n : ℕ} (W : ASM n) := Frame W → Rises W → Rises W → ℝ

def cross (R r : ℕ) (X : Frame W) (B : Factor W) (Q : Labels W) :=
  ∑ e ∈ active X R, ∑ f ∈ room X r, B X e f * (Q e - Q f)

theorem project_test (hr : r ≤ A.D) (hR : 2*R ≤ r) (H : Data W) (B : Factor W)
    (hb : ∀ X ∈ A.space, ∀ Y ∈ A.group r X, ∀ e ∈ active X R, ∀ f, Inside X r f →
      ∀ e' f', Twin X Y e e' → Twin X Y f f' → B X e f = B Y e' f') :
    A.law (fun X => cross R r X B (A.project r H X)) =
    A.law (fun X => cross R r X B (H X)) := by
  refine Eq.trans ?_ (A.fold r (fun X => cross R r X B (H X)))
  apply law_congr
  intro X hx
  let G (Y : Frame W) := fun e => seen X e H Y
  have pair (Y : Frame W) (hy : Y ∈ A.group r X) :
      cross R r X B (G Y) = cross R r Y B (H Y) := by
    have h := matching hr hx hy
    apply h.active_sum hR
    intro e hu e' he
    apply h.room_sum
    intro f hv f' hf
    unfold G
    rw [hb _ hx _ hy _ hu _ hv _ _ he hf,seen_eq he,seen_eq hf]
  refine Eq.trans (b:=A.conditional r X (fun Y => cross R r X B (G Y))) ?_
    (conditional_congr pair)
  simp only [cross,conditional_sum,conditional_mul,G,conditional_sub,project]

end Ensemble

end Cell
end AlternatingHeight.Point
