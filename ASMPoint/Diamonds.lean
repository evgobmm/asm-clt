module

public import ASMPoint.Copies

/-! Order diamonds and direct splittings survive resampling. The two middle vertices may exchange places. -/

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
  {i j : Diagram (States W)} {i' j' : Diagram (States V)}

theorem Copy.lattice (ha : Copy X Y a a') (hb : Copy X Y b b') :
    Copy X Y (a ⊔ b) (a' ⊔ b') ∧ Copy X Y (a ⊓ b) (a' ⊓ b') := by
  have aux {n : ℕ} {W : ASM n} (X : Frame W) (a b : States W) :
      diff X (a ⊔ b) = diff X a ⊔ diff X b ∧ diff X (a ⊓ b) = diff X a ⊓ diff X b := by
    constructor <;> funext p <;> simp only [diff,Pi.sup_apply,Pi.inf_apply] <;> split
    · rw [Board.table_sup _ _ ‹_›]
      omega
    · simp
    · rw [Board.table_inf _ _ ‹_›]
      omega
    simp
  unfold Copy at *
  rw [(aux X a b).1,(aux Y a' b').1,(aux X a b).2,(aux Y a' b').2,ha,hb]
  exact ⟨rfl,rfl⟩

def Enclosed (X : Frame W) (r : ℕ) (i : Diagram (States W)) :=
  Core X r i.x ∧ Core X r i.y

theorem Enclosed.left (h : Enclosed X r i) : Core X r i.v :=
  core_order h.1 h.2 i.path.1.1.le i.path.2.1.le

theorem Enclosed.right (h : Enclosed X r i) : Core X r i.w := by
  rcases i.other with ⟨hw,_⟩|hw
  · rw [hw]
    exact h.1
  exact core_order h.1 h.2 hw.1.1.le hw.2.1.le

structure Parallel (X : Frame W) (Y : Frame V) (i : Diagram (States W))
    (j : Diagram (States V)) : Prop where
  x : Copy X Y i.x j.x
  y : Copy X Y i.y j.y
  middles : (Copy X Y i.v j.v ∧ Copy X Y i.w j.w) ∨
    (Copy X Y i.v j.w ∧ Copy X Y i.w j.v)

theorem Parallel.symm (h : Parallel X Y i i') : Parallel Y X i' i :=
  ⟨h.x.symm,h.y.symm,h.middles.imp (fun t => ⟨t.1.symm,t.2.symm⟩)
    fun t => ⟨t.2.symm,t.1.symm⟩⟩

theorem Parallel.enclosed (h : Parallel X Y i i') :
    Enclosed X r i ↔ Enclosed Y r i' := and_congr h.x.core h.y.core

theorem Parallel.unique (h : Parallel X Y i i') (g : Parallel X Y i j') : i' = j' := by
  have ht : ∃ v, Copy X Y i.v v ∧ (i'.v = v ∨ i'.w = v) := by
    rcases h.middles with h|h
    · exact ⟨i'.v,h.1,.inl rfl⟩
    exact ⟨i'.w,h.1,.inr rfl⟩
  obtain ⟨v,hv,hh⟩ := ht
  have hv' := lt_of_le_not_ge ((h.x.le hv).mp i.path.1.1.le)
    (mt (hv.le h.x).mpr i.path.1.1.not_ge)
  refine Diagram.unique hv' ⟨rfl,rfl,hh⟩
    ⟨(g.x.eq h.x).mp rfl,(g.y.eq h.y).mp rfl,?_⟩
  exact g.middles.imp (fun k => (k.1.eq hv).mp rfl) fun k => (k.1.eq hv).mp rfl

theorem Match.diamond (h : Match r X Y) (hi : Enclosed X r i) :
    ∃ i', Parallel X Y i i' := by
  obtain ⟨x,hx⟩ := h.exists_copy hi.1
  obtain ⟨v,hv⟩ := h.exists_copy hi.left
  obtain ⟨y,hy⟩ := h.exists_copy hi.2
  have hv' : ChainPath x v y :=
    ⟨(hx.chain hv h hi.1 hi.left).mp i.path.1,(hv.chain hy h hi.left hi.2).mp i.path.2⟩
  rcases i.valid with k|k
  · have h' := (hx.chain hy h hi.1 hi.2).mp k.2.1
    exact ⟨Diagram.direct hv' h',hx,hy,Or.inl ⟨hv,k.2.2.symm ▸ hx⟩⟩
  obtain ⟨w,hw⟩ := h.exists_copy hi.right
  have hw' : ChainPath x w y :=
    ⟨(hx.chain hw h hi.1 hi.right).mp k.2.1.1,(hw.chain hy h hi.right hi.2).mp k.2.1.2⟩
  have hd : ChainDiamond x v y w :=
    ⟨hv',hw',mt (hx.chain hy h hi.1 hi.2).mpr k.2.2.1,
      k.2.2.2.imp ((hv.lattice hw).1.eq hy).mp ((hv.lattice hw).2.eq hx).mp⟩
  obtain ⟨j,hj,hk,hm⟩ := Diagram.diamond hd
  refine ⟨j,?_,?_,?_⟩
  · rw [hj]; exact hx
  · rw [hk]; exact hy
  rcases hm with ⟨ht,hu⟩|⟨ht,hu⟩ <;> rw [ht,hu]
  · exact Or.inl ⟨hv,hw⟩
  exact Or.inr ⟨hv,hw⟩

end Cell
end AlternatingHeight.Point
