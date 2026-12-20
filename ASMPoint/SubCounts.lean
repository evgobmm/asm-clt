module

public import ASMPoint.SubMovement
public import ASMPoint.FluxFinite

/-! Uniform bounds for a fixed observation radius. A filling is recovered from its local tile and any point of the tile whose height is prescribed. This includes frames intersecting the board boundary. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L : ℕ} {V : ASM n} {X : Frame V} {a b : States V}

def tileCode (X : Frame V) (L : ℕ) (a : States V) :=
  localTile (reset X a) (L+1)

theorem core_code_inj (ha : Core X L a) (hb : Core X L b)
    (he : tileCode X L a = tileCode X L b) : a = b := by
  apply diff_inj (X:=X)
  funext p
  by_cases hp : p ∈ Sweep.square 0 L
  · by_cases hx : X.1+p ∈ Moves.box n
    · let q : Lattice := (min (n:ℤ) (X.1.1 + L + 1),X.1.2 + p.2)
      have h₁ : q ∈ Moves.box n ∧ q ∈ Sweep.square X.1 (L+1) ∧
          (q ∉ Moves.sites n ∨ q ∉ Sweep.square X.1 L) := by
        simp only [q,Moves.in_box,Moves.interior,Sweep.mem_square,abs_le,
          Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add] at hp hx ⊢
        omega
      have hq : table a.val q = table b.val q := by
        rcases h₁.2.2 with hq|hq
        · exact (a.fixed _ h₁.1 hq).symm.trans (b.fixed _ h₁.1 hq)
        exact (ha _ h₁.1 hq).symm.trans (hb _ h₁.1 hq)
      have hv := read_eq (p:=q-X.1) he (by simpa [Sweep.mem_square] using h₁.2.1)
      have hu := read_eq he (square_sub 0 (Nat.le_succ L) hp)
      simp only [read,reset,add_sub_cancel] at hv hu
      rw [diff,diff,ite_eq_left hx,ite_eq_left hx]
      omega
    rw [diff,diff,ite_eq_right hx,ite_eq_right hx]
  rw [core_iff.mp ha _ hp,core_iff.mp hb _ hp]

theorem tile_finite (L : ℕ) : Finite (Tile L) :=
  Finite.of_injective board (Function.LeftInverse.injective (restrict_board (r:=L)))

theorem count_le {ι β : Type} [Finite β] {s : Finset ι} (f : ι → β)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) : #s ≤ Nat.card β := by
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card,← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun i : ↥s => f i.val)
    (fun i j he => Subtype.ext (hf _ i.2 _ j.2 he))

abbrev Shapes (L : ℕ) := Tile (2*(L+1))

def roomSize (L : ℕ) := Nat.card (Shapes L × Shapes L)
def diagramSize (L : ℕ) := Nat.card (Shapes L × Shapes L × Shapes L × Shapes L)

theorem room_size (X : Frame V) (L : ℕ) : #(room X L) ≤ roomSize L := by
  let _ : Finite (Shapes L) := tile_finite _
  apply count_le (fun e => (tileCode X L e.lo, tileCode X L e.hi))
  intro e he f hf h
  have hi := mem_room.mp he
  have hj := mem_room.mp hf
  exact Edge.ext (core_code_inj hi.1 hj.1 (Prod.mk.inj h).1)
    (core_code_inj hi.2 hj.2 (Prod.mk.inj h).2)

theorem diagram_size (X : Frame V) (L : ℕ) : #(smallDiagrams X L) ≤ diagramSize L := by
  let _ : Finite (Shapes L) := tile_finite _
  apply count_le (fun i => (tileCode X L i.x, tileCode X L i.v,
    tileCode X L i.y, tileCode X L i.w))
  intro i hi j hj h
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  simp only [Prod.mk.injEq] at h
  exact Diagram.ext (core_code_inj h₁.1 h₂.1 h.1)
    (core_code_inj h₁.left h₂.left h.2.1) (core_code_inj h₁.2 h₂.2 h.2.2.1)
    (core_code_inj h₁.right h₂.right h.2.2.2)

end AlternatingHeight.Point.Cell.Sublinear
