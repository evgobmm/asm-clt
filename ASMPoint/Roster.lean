module

public import ASMPoint.Transport

/-! The window of admissible anchors and its internal links are preserved under tile translations. -/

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
variable {R : ℕ}

def Scope (X : Frame W) (R : ℕ) (e : Rises W) :=
  root e ∈ Sweep.square X.1 R ∧ #e.support ≤ R

def active (X : Frame W) (R : ℕ) :=
  univ.filter fun e : Rises W => e.lo = X.2 ∧ Scope X R e

def room (X : Frame W) (r : ℕ) :=
  univ.filter fun e : Rises W => Inside X r e

theorem mem_active : e ∈ active X R ↔
    e.lo = X.2 ∧ root e ∈ Sweep.square X.1 R ∧ #e.support ≤ R := by
  exact mem_filter.trans (and_iff_right (mem_univ e))

theorem mem_room : e ∈ room X r ↔ Inside X r e := by simp [room]

theorem active_support (he : e ∈ active X R) : e.support ⊆ Sweep.square X.1 (2*R) :=
  support_small (mem_active.mp he).2.1 (by have := (mem_active.mp he).2.2; omega)

theorem active_inside (hr : 2*R ≤ r) (he : e ∈ active X R) : Inside X r e :=
  starts (mem_active.mp he).1 (mem_active.mp he).2.1 (by have := (mem_active.mp he).2.2; omega)

theorem Twin.scope (h : Twin X Y e e') : Scope X R e ↔ Scope Y R e' := by
  simp only [Scope,Green.radius,h.length,h.offset]

theorem Twin.active (h : Twin X Y e e') : e ∈ Cell.active X R ↔ e' ∈ Cell.active Y R := by
  simp only [Cell.active,mem_filter,mem_univ,true_and]
  exact and_congr (h.lo.eq (Copy.origin X Y)) h.scope

theorem Twin.mass (h : Twin X Y e e') : (net W).mass e = (net V).mass e' :=
  congrArg₂ (· * ·) h.mult h.len

theorem Match.active_sum (h : Match r X Y) (hr : 2*R ≤ r)
    {F : Labels W} {G : Labels V}
    (hf : ∀ e ∈ active X R, ∀ f, Twin X Y e f → F e = G f) :
    ∑ e ∈ active X R, F e = ∑ f ∈ active Y R, G f := by
  apply sum_match (Twin X Y)
  · intro e he
    obtain ⟨f,hf⟩ := h.rise (active_inside hr he)
    exact ⟨f,hf.active.mp he,hf⟩
  · intro f hf
    obtain ⟨e,he⟩ := h.symm.rise (active_inside hr hf)
    exact ⟨e,he.active.mp hf,he.symm⟩
  · exact fun _ _ _ a b => (a.eq b).mp rfl
  · exact fun _ _ _ a b => (a.eq b).mpr rfl
  exact fun _ he _ _ h => hf _ he _ h

theorem Match.room_sum (h : Match r X Y) {F : Labels W} {G : Labels V}
    (hf : ∀ e, Inside X r e → ∀ f, Twin X Y e f → F e = G f) :
    ∑ e ∈ room X r, F e = ∑ f ∈ room Y r, G f := by
  apply sum_match (Twin X Y)
  · intro e he
    obtain ⟨f,hf⟩ := h.rise (mem_room.mp he)
    exact ⟨f,mem_room.mpr (hf.inside.mp (mem_room.mp he)),hf⟩
  · intro f hf
    obtain ⟨e,he⟩ := h.symm.rise (mem_room.mp hf)
    exact ⟨e,mem_room.mpr (he.inside.mp (mem_room.mp hf)),he.symm⟩
  · exact fun _ _ _ a b => (a.eq b).mp rfl
  · exact fun _ _ _ a b => (a.eq b).mpr rfl
  exact fun _ he _ _ h => hf _ (mem_room.mp he) _ h

def expense (Q : Labels W) (e : Rises W) :=
  ∑ f, bond e f * (Q e - Q f)^2

def insideCost (X : Frame W) (R r : ℕ) (Q : Labels W) :=
  ∑ e ∈ active X R, ∑ f ∈ room X r, innerLink X r e f * (Q e - Q f)^2

def fullCost (X : Frame W) (R : ℕ) (Q : Labels W) :=
  ∑ e ∈ active X R, expense Q e

theorem expense_nn (Q : Labels W) (e) : 0 ≤ expense Q e :=
  sum_nonneg fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _)

theorem inside_nn (X : Frame W) (R r) (Q : Labels W) :
    0 ≤ insideCost X R r Q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (inner_nonneg ..) (sq_nonneg _)

theorem inside_le (h : 2*R ≤ r) (X : Frame W) (Q : Labels W) :
    insideCost X R r Q ≤ fullCost X R Q := by
  apply sum_le_sum
  intro e he
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (room X r))
    (fun f _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _)))
  exact sum_le_sum fun _ hf => mul_le_mul_of_nonneg_right
    (inner_le (active_inside h he) (mem_room.mp hf)) (sq_nonneg _)

end Cell
end AlternatingHeight.Point
