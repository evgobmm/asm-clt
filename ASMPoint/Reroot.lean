module

public import ASMPoint.Projection

/-! The conditional law commutes with an internal change of configuration. This identity holds at every finite sample size. -/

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

theorem sum_match {ι κ : Type*} {s : Finset ι} {t : Finset κ} (H : ι → κ → Prop)
    {f : ι → ℝ} {g : κ → ℝ} (h : ∀ x ∈ s, ∃ y ∈ t, H x y)
    (k : ∀ y ∈ t, ∃ x ∈ s, H x y)
    (u : ∀ x y z, H x y → H x z → y = z)
    (v : ∀ x y z, H x z → H y z → x = y)
    (p : ∀ x ∈ s, ∀ y ∈ t, H x y → f x = g y) :
    ∑ x ∈ s, f x = ∑ y ∈ t, g y := by
  apply sum_bij (fun x hx => (h x hx).choose)
  · exact fun _ hx => (h _ hx).choose_spec.1
  · intro x hx y hy he
    have hf := (h _ hx).choose_spec.2
    rw [he] at hf
    exact v _ _ _ hf (h _ hy).choose_spec.2
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := k _ hy
    exact ⟨x,hx,u _ _ _ (h x hx).choose_spec.2 hxy⟩
  exact fun x hx => p _ hx _ (h x hx).choose_spec.1 (h x hx).choose_spec.2

theorem core_reset (ha : Core X r a) (hb : Core X r b) : Core (reset X a) r b :=
  Fixed.trans (Fixed.symm ha) hb

theorem inside_reset {e : Rises W} (ha : Core X r a) (he : Inside X r e) :
    Inside (reset X a) r e := ⟨core_reset ha he.1,core_reset ha he.2⟩

variable {e f : Rises W} {e' f' : Rises V}

namespace Ensemble

variable {A : Ensemble W} {H : Data W} {F G : Frame W → ℝ} {s t : ℝ}

def Shifted (X : Frame W) (a : States W) (Y Z : Frame W) :=
  Y.1 = Z.1 ∧ Copy X Y a Z.2

theorem Shifted.flip {Y Z : Frame W} (h : Shifted X a Y Z) :
    Shifted (reset X a) X.2 Z Y := by
  have eq : Cell.reset Y Z.2 = Z := Prod.ext h.1 rfl
  have hh := h.2.reset_base (Copy.origin X Y)
  rw [eq] at hh
  exact ⟨h.1.symm,hh⟩

theorem Shifted.unique {Y Z T : Frame W} (h : Shifted X a Y Z) (k : Shifted X a Y T) :
    Z = T := Prod.ext (h.1.symm.trans k.1) ((h.2.eq k.2).mp rfl)

theorem move (hr : r ≤ A.D) (hx : X ∈ A.space) (ha : Core X r a)
    (Y : Frame W) (hy : Y ∈ A.group r X) :
    ∃ Z ∈ A.group r (reset X a), Shifted X a Y Z := by
  have hm := matching hr hx hy
  obtain ⟨b,hb⟩ := hm.exists_copy ha
  exact ⟨reset Y b,mem.mpr ⟨reset_mem (mem.mp hy).1 _,(hm.reset hb).eq⟩,rfl,hb⟩

theorem sum_reset (hr : r ≤ A.D) (hx : X ∈ A.space) (ha : Core X r a)
    (h : ∀ Y ∈ A.group r X, ∀ b, Copy X Y a b → F Y = G (reset Y b)) :
    ∑ Y ∈ A.group r X, A.weight Y * F Y =
    ∑ Z ∈ A.group r (reset X a), A.weight Z * G Z := by
  apply sum_match (Shifted X a) (move hr hx ha)
  · intro Z hz
    have hl := core_reset ha (core_origin X r)
    obtain ⟨Y,hy,he⟩ := move hr (reset_mem hx a) hl Z hz
    exact ⟨Y,hy,he.flip⟩
  · exact fun _ _ _ g j => g.unique j
  · exact fun _ _ _ g j => g.flip.unique j.flip
  intro Y hy Z _ k
  have ht : reset Y Z.2 = Z := Prod.ext k.1 rfl
  rw [h _ hy _ k.2,ht,weight,weight,k.1]

theorem conditional_reset (hr : r ≤ A.D) (hx : X ∈ A.space) (ha : Core X r a)
    (h : ∀ Y ∈ A.group r X, ∀ b, Copy X Y a b → F Y = G (reset Y b)) :
    A.conditional r X F = A.conditional r (reset X a) G := by
  have ht := sum_reset (F:=fun _ => 1) (G:=fun _ => 1) hr hx ha fun _ _ _ _ => rfl
  simp only [mul_one] at ht
  exact congrArg₂ (· / ·) (sum_reset hr hx ha h) ht

def BySite (H : Data W) := ∀ X a, H (reset X a) = H X

theorem project_reset (hr : r ≤ A.D) (hx : X ∈ A.space) (ha : Core X r a)
    (he : Inside X r e) (h : BySite H) :
    A.project r H X e = A.project r H (reset X a) e := by
  apply conditional_reset hr hx ha
  intro Y hy b hb
  obtain ⟨g,hg⟩ := (matching hr hx hy).rise he
  rw [seen_eq hg,seen_eq (hg.reset_base hb),h]

end Ensemble

end Cell
end AlternatingHeight.Point
