module

public import ASMPoint.Frame

/-! Surgery on a matching pair of tiles preserves the order and all intervening configurations. -/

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

private def interiorBoard (ha : Core X r a) :
    Board (region (2*(r+1)) (lowerCorner X.1 (r+1))) X.2.val :=
  ⟨a.val, by rw [region_eq]; exact ha⟩

private def enclose (h : Wide Y r)
    (x : Board (region (2*(r+1)) (lowerCorner Y.1 (r+1))) Y.2.val) : States V :=
  ⟨x.val, Y.2.fixed.trans fun t ht ho => x.fixed t ht (fun hm => ho (h.region_subset hm))⟩

private theorem transport_at (h : Wide X r)
    (x : Board (region (2*(r+1)) (lowerCorner X.1 (r+1))) X.2.val)
    {i : Lattice} (hi : i ∈ Moves.box (2*(r+1))) :
    table x.val (lowerCorner X.1 (r+1)+i) -
    table X.2.val (lowerCorner X.1 (r+1)+i) =
    (h.read x).val.valAt i - (localTile X (r+1)).valAt i := by
  rw [h.read_at x hi,localTile,restrict_read _ _ hi]
  omega

theorem Match.exists_copy (h : Match r X Y) (ha : Core X r a) :
    ∃ a', Copy X Y a a' := by
  let x := interiorBoard ha
  let B := h.left.read x
  have hB : ∀ p ∈ latticeBoundary (2*(r+1)) (2*(r+1)), B.val.valAt p = (localTile Y (r+1)).valAt p := by
    rw [←h.eq]
    exact B.property
  obtain ⟨y,hy⟩ := h.right.read_surj Y.2.val ⟨B.val,hB⟩
  have hb : Core Y r (enclose h.right y) := by
    unfold Core
    rw [← region_eq]
    exact y.fixed
  refine ⟨enclose h.right y,?_⟩
  funext p
  by_cases hp : p ∈ Sweep.square 0 r
  · have hx : X.1+p ∈ Sweep.square X.1 r := by simpa [Sweep.mem_square] using hp
    have hz : Y.1+p ∈ Sweep.square Y.1 r := by simpa [Sweep.mem_square] using hp
    let i := p+((r:ℤ)+1,(r:ℤ)+1)
    have hi : i ∈ Moves.box (2*(r+1)) := by
      simp only [Sweep.mem_square,abs_le,Prod.fst_zero,Prod.snd_zero] at hp
      simp only [i,in_box,Prod.fst_add,Prod.snd_add]
      omega
    have f := transport_at h.left x hi
    have g := transport_at h.right y hi
    have hc (q : Lattice) : lowerCorner q (r+1)+i = q+p := by
      ext <;> simp only [i,lowerCorner,Prod.fst_add,Prod.snd_add] <;> omega
    rw [hc,h.eq] at f
    rw [hc,hy] at g
    rw [diff,diff,ite_eq_left (Moves.subset (h.left.sites hx)),
      ite_eq_left (Moves.subset (h.right.sites hz))]
    exact f.trans g.symm
  rw [core_iff.mp ha p hp,core_iff.mp hb p hp]

theorem core_order (ha : Core X r a) (hb : Core X r b) (u : a ≤ c) (v : c ≤ b) :
    Core X r c := by
  rw [core_iff] at ha hb ⊢
  intro p hp
  exact le_antisymm (((diff_le (X:=X)).mpr v p).trans_eq (hb _ hp))
    (((ha _ hp).symm.trans_le (diff_le.mpr u p)))

theorem Copy.chain_fwd (h : Match r X Y) (g : Copy X Y a a') (j : Copy X Y b b')
    (ha : Core X r a) (hb : Core X r b) (hc : ChainBetween a b) : ChainBetween a' b' := by
  refine ⟨lt_of_le_not_ge ((g.le j).mp hc.1.le) (mt (j.le g).mpr hc.1.not_ge),?_⟩
  intro u v au ub av vb
  have hu := core_order (g.core.mp ha) (j.core.mp hb) au ub
  have hv := core_order (g.core.mp ha) (j.core.mp hb) av vb
  obtain ⟨u',ku⟩ := h.symm.exists_copy hu
  obtain ⟨v',kv⟩ := h.symm.exists_copy hv
  have lu : Copy X Y u' u := Eq.symm ku
  have lv : Copy X Y v' v := Eq.symm kv
  exact (hc.2 ((g.le lu).mpr au) ((lu.le j).mpr ub) ((g.le lv).mpr av)
    ((lv.le j).mpr vb)).imp (lu.le lv).mp (lv.le lu).mp

theorem Copy.chain (g : Copy X Y a a') (j : Copy X Y b b') (h : Match r X Y)
    (ha : Core X r a) (hb : Core X r b) : ChainBetween a b ↔ ChainBetween a' b' :=
  ⟨chain_fwd h g j ha hb,chain_fwd h.symm (Eq.symm g) (Eq.symm j) (g.core.mp ha) (j.core.mp hb)⟩

end Cell
end AlternatingHeight.Point
