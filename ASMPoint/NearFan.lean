module

public import ASMPoint.SubJunction
public import ASMPoint.SubCentered

/-! Counting moves in a square by their starting site, direction, and length. -/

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
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}
variable {L j : ℕ} {κ Λ : ℝ}
open Green
namespace Near

def contained (a : States W) (p : Lattice) (L : ℕ) :=
  univ.filter fun u : Rises W => Edge.Incident a u ∧ u.support ⊆ Sweep.square p L

theorem mem_contained : u ∈ contained a p L ↔ Edge.Incident a u ∧ u.support ⊆ Sweep.square p L :=
  mem_filter.trans (and_iff_right (mem_univ u))

def choices (p : Lattice) (L : ℕ) :=
  (Sweep.square p L ×ˢ ({ex,ey,-ex,-ey} : Finset Lattice) ×ˢ Icc 1 (#(Sweep.square p L))).image
    fun x : Lattice × Lattice × ℕ => Heat.segment x.1 x.2.1 x.2.2

theorem choice (he : e.support ⊆ Sweep.square p L) : e.support ∈ choices p L := by
  obtain ⟨q,d,l,g⟩ := e.chain.straight
  have hc := card_le_card he
  rw [Edge.support_eq g] at hc he ⊢
  rw [g.dir.card_segment] at hc
  have hd : d ∈ ({ex,ey,-ex,-ey} : Finset Lattice) := by simpa [UnitDir] using g.dir
  exact mem_image.mpr ⟨(q,d,l),mem_product.mpr ⟨he (segment_start g.pos),
    mem_product.mpr ⟨hd,mem_Icc.mpr ⟨g.pos,hc⟩⟩⟩,rfl⟩

def limit (L : ℕ) : ℝ := 8 * area L ^ 2
theorem limit_nn (L) : 0 ≤ limit L := by unfold limit; positivity

theorem contained_card (a : States W) (p : Lattice) (L : ℕ) :
    (#(contained a p L):ℝ) ≤ limit L := by
  let code (e : Rises W) := (decide (e.hi = a),e.support)
  have hx (e) (he : e ∈ contained a p L) : e.side (code e).1 = a := by
    by_cases h : e.hi = a
    · simp [code,h]
    simp [code,h, (mem_contained.mp he).1.resolve_right h]
  have hc : #(contained a p L) ≤ #((univ : Finset Bool) ×ˢ choices p L) := by
    refine card_le_card_of_injOn code ?_ ?_
    · exact fun e he => mem_product.mpr ⟨mem_univ _,choice (mem_contained.mp he).2⟩
    intro e he f hf eq
    have hs := hx e he
    rw [eq] at hs
    exact Edge.eq_of_support (hs.trans (hx f hf).symm) (congrArg Prod.snd eq)
  have hd : #({ex,ey,-ex,-ey} : Finset Lattice) ≤ 4 := by decide
  rw [card_product,card_univ,Fintype.card_bool] at hc
  refine le_trans (Nat.cast_le.mpr (hc.trans (Nat.mul_le_mul_left 2 card_image_le))) ?_
  rw [card_product,card_product,Nat.card_Icc,limit,← area_eq p L]
  have ht : #(Sweep.square p L) + 1 - 1 = #(Sweep.square p L) := by omega
  rw [ht]
  push_cast
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show (#({ex,ey,-ex,-ey} : Finset Lattice):ℝ) ≤ 4 by exact_mod_cast hd)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Near

end Cell
end AlternatingHeight.Point
