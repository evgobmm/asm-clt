module

public import ASMPoint.View

/-! Bounded tests of the rooted configuration. A local test can depend on the board size, but must read a tile of fixed radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

abbrev Obs (W : ∀ n, ASM n) := ∀ n, Frame (W n) → ℝ

variable {W : ∀ n, ASM n} {F G : Obs W} {A B : ℝ}

/-- Locality concerns comparisons on one board, including frames outside the sampling set. -/
def Local (F : Obs W) : Prop :=
  ∃ r : ℕ, ∀ n (X Y : Frame (W n)), localTile X r = localTile Y r → F n X = F n Y

def Bound (F : Obs W) (A : ℝ) : Prop := ∀ n X, |F n X| ≤ A

def Bdd (F : Obs W) : Prop := ∃ A, Bound F A

def UnitTest (F : Obs W) : Prop := Local F ∧ Bound F 1

def shift (s : Lattice) (F : Obs W) : Obs W := fun n X => F n (focus X s)

theorem shift_shift (s t : Lattice) (F : Obs W) : shift s (shift t F) = shift (s+t) F := by
  funext n X
  simp only [shift,focus,add_assoc]

@[simp] theorem shift_one (s : Lattice) : shift s (1 : Obs W) = 1 := rfl

theorem tile_smaller {n : ℕ} {V : ASM n} {X Y : Frame V} {k r : ℕ}
    (h : localTile X r = localTile Y r) (hk : k ≤ r) :
    localTile X k = localTile Y k :=
  tile_of_read fun _ hp => read_eq h (square_sub 0 hk hp)

theorem tile_shift {n : ℕ} {V : ASM n} {X Y : Frame V} {k : ℕ} {s : Lattice}
    (h : localTile X (rad s + k) = localTile Y (rad s + k)) :
    localTile (focus X s) k = localTile (focus Y s) k := by
  apply tile_of_read
  intro t ht
  have ha := read_eq (p:=s+t) h (by
    simp only [radius,sub_zero] at ht ⊢
    exact (rad_triangle s t).trans (Nat.add_le_add_left ht _))
  have hb := read_eq (p:=s) h (by simp [radius])
  simp only [read,focus,add_assoc] at ha hb ⊢
  omega

theorem Local.const (t : ℝ) : Local (W:=W) (fun _ _ => t) :=
  ⟨0,fun _ _ _ _ => rfl⟩

theorem Local.pair (hf : Local F) (hg : Local G) (f : ℝ → ℝ → ℝ) :
    Local (fun n X => f (F n X) (G n X)) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact ⟨max r k,fun n X Y h => congrArg₂ f (hr n X Y (tile_smaller h (le_max_left ..)))
    (hk n X Y (tile_smaller h (le_max_right ..)))⟩

theorem Local.translate (hf : Local F) (s : Lattice) : Local (shift s F) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨rad s + k,fun n X Y h => hk n (focus X s) (focus Y s) (tile_shift h)⟩

theorem Bound.nonneg (hf : Bound F A) : 0 ≤ A :=
  (abs_nonneg _).trans (hf 0 (0,Classical.arbitrary _))

theorem Bound.bdd (hf : Bound F A) : Bdd F := ⟨A,hf⟩

theorem Bound.translate (hf : Bound F A) (s : Lattice) : Bound (shift s F) A :=
  fun _ _ => hf _ _

theorem Bound.affine (hf : Bound F A) (hg : Bound G B) (t : ℝ) :
    Bound (fun n X => F n X + t * G n X) (A + |t| * B) := fun n X =>
  (abs_add_le ..).trans (add_le_add (hf n X) (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg n X) (abs_nonneg _)))

theorem Bound.product (hf : Bound F A) (hg : Bound G B) :
    Bound (fun n X => F n X * G n X) (A * B) := fun n X => by
  rw [abs_mul]
  exact mul_le_mul (hf n X) (hg n X) (abs_nonneg _) hf.nonneg

theorem Bound.pow (hf : Bound F A) (k : ℕ) :
    Bound (fun n X => F n X ^ k) (A ^ k) := fun n X => by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf n X) k

theorem UnitTest.one : UnitTest (1 : Obs W) :=
  ⟨Local.const 1,fun _ _ => (abs_one (α:=ℝ)).le⟩

theorem UnitTest.translate (hf : UnitTest F) (s : Lattice) : UnitTest (shift s F) :=
  ⟨hf.1.translate s,hf.2.translate s⟩

end AlternatingHeight.Point.Cell.Sublinear
