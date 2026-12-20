module

public import ASMPoint.SubMatching
public import ASMPoint.ProjectedEnergy

/-! Reindexing both endpoints of a finite link under conditioning. The edge and its partner need only lie in the conditioning window on the support of the kernel. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Ensemble

variable {n L R r : ℕ} {V : ASM n} {X Y : Frame V} {A : Ensemble V}
  {e f : Rises V} {H : Data V}

abbrev Kernel {n : ℕ} (V : ASM n) := Rises V → Rises V → ℝ → ℝ

def totalOver (R : ℕ) (K : Kernel V) (X : Frame V) (q : Labels V) :=
  ∑ e ∈ active X R, ∑ f, K e f (q e - q f)

structure Supported (K : Kernel V) (L R r : ℕ) : Prop where
  width : R+L ≤ r
  off : ∀ e f, ¬FitsPair L e f → ∀ t, K e f t = 0
  copy : ∀ (X Y : Frame V), Match r X Y →
    ∀ e f e' f', e ∈ active X R → Twin X Y e e' → Twin X Y f f' →
      ∀ t, K e f t = K e' f' t

variable {K : Kernel V}

theorem Supported.trim (h : Supported K L R r) (he : e ∈ active X R) (q : Labels V) :
    (∑ f, K e f (q e - q f)) = ∑ f ∈ room X r, K e f (q e - q f) := by
  symm
  apply sum_subset (subset_univ _)
  intro f _ hf
  exact h.off _ _ (fun a => hf (mem_room.mpr (a.see he h.width))) _

theorem Supported.transport (h : Supported K L R r) (hm : Match r X Y) (hR : 2*R ≤ r)
    (H : Data V) :
    totalOver R K X (fun e => seen X e H Y) = totalOver R K Y (H Y) := by
  apply hm.active_sum hR
  intro e he e' ht
  rw [h.trim he (fun g => seen X g H Y),h.trim (ht.active.mp he) (H Y)]
  apply hm.room_sum
  intro f _ f' hf
  rw [seen_eq ht,seen_eq hf,h.copy X Y hm e f e' f' he ht hf]

theorem Supported.conditional (h : Supported K L R r) (hx : X ∈ A.space)
    (hr : r ≤ A.D) (hR : 2*R ≤ r) (H : Data V) :
    A.conditional r X (fun Y => totalOver R K Y (H Y)) =
      ∑ e ∈ active X R, ∑ f, A.conditional r X (fun Y =>
        K e f (seen X e H Y - seen X f H Y)) := by
  refine Eq.trans (b:=A.conditional r X (fun Y => totalOver R K X (fun e => seen X e H Y)))
    (conditional_congr fun Y hy => (h.transport (matching hr hx hy) hR H).symm) ?_
  simp only [totalOver,conditional_sum]

end AlternatingHeight.Point.Cell.Sublinear
