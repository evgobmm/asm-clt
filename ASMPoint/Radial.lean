module

public import ASMPoint.Path

/-! Square shells, translation and finite summation by parts on the lattice. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green
variable {r d : ℕ} {p q t v : Lattice}

def rad (p : Lattice) := max p.1.natAbs p.2.natAbs

@[simp] theorem rad_zero : rad 0 = 0 := by simp [rad]

@[simp] theorem rad_x : rad ex = 1 := by simp [rad,ex]

@[simp] theorem rad_y : rad ey = 1 := by simp [rad,ey]

@[simp] theorem rad_neg (p : Lattice) : rad (-p) = rad p := by simp [rad]

theorem radius : p ∈ Sweep.square v r ↔ rad (p-v) ≤ r := by
  simp only [Sweep.mem_square,abs_le,rad,Prod.fst_sub,Prod.snd_sub]
  omega

theorem rad_eq : rad p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold rad at h
    exact Prod.ext (by exact (by omega : p.1 = 0)) (by exact (by omega : p.2 = 0))
  rintro rfl
  exact rad_zero

theorem rad_triangle (p q : Lattice) : rad (p+q) ≤ rad p + rad q := by
  simp only [rad,Prod.fst_add,Prod.snd_add]
  omega

theorem radial (p q : Lattice) : rad p ≤ rad q + rad (p-q) := by
  simpa only [sub_add_cancel] using (rad_triangle (p-q) q).trans_eq (Nat.add_comm ..)

theorem rad_sub (p q : Lattice) : rad (p-q) ≤ rad p + rad q := by
  simpa only [rad_neg,sub_eq_add_neg] using rad_triangle p (-q)

theorem rad_swap (p q : Lattice) : rad (p-q) = rad (q-p) := by
  rw [← rad_neg,neg_sub]

theorem rad_change (p q : Lattice) :
    |(rad p:ℝ) - (rad q:ℝ)| ≤ rad (p-q) := by
  have h := radial q p
  rw [rad_swap q] at h
  apply abs_sub_le_iff.mpr
  constructor <;> rw [sub_le_iff_le_add,add_comm]
  · exact_mod_cast radial p q
  · exact_mod_cast h

theorem translated_mem (hp : p ∈ Sweep.square v r) (ht : rad t ≤ d) :
    p+t ∈ Sweep.square v (r+d) := by
  rw [radius,add_sub_right_comm]
  exact (rad_triangle ..).trans (Nat.add_le_add (radius.mp hp) ht)

def CompactAt (f : Lattice → ℝ) (v : Lattice) (d : ℕ) :=
  ∀ p, d < rad (p-v) → f p = 0

theorem sum_inside {f : Lattice → ℝ} (hf : CompactAt f v d) {S : Finset Lattice}
    (hs : Sweep.square v d ⊆ S) :
    ∑ p ∈ S, f p = ∑ p ∈ Sweep.square v d, f p := by
  apply (sum_subset hs _).symm
  exact fun p _ hp => hf p (lt_of_not_ge (mt radius.mpr hp))

theorem shift_sum {f : Lattice → ℝ} (hf : CompactAt f v d) (hr : d+rad t ≤ r) :
    ∑ p ∈ Sweep.square v r, f (p-t) = ∑ p ∈ Sweep.square v r, f p := by
  rw [← sum_image (show Set.InjOn (fun p => p-t) (Sweep.square v r : Set Lattice) from
    fun _ _ _ _ h => sub_left_inj.mp h)]
  refine (sum_inside hf ?_).trans (sum_inside hf (square_sub v (by omega))).symm
  intro p hp
  exact mem_image.mpr ⟨p+t,square_sub v hr (translated_mem hp le_rfl),add_sub_cancel_right ..⟩

theorem parts {f : Lattice → ℝ} (hf : CompactAt f v d) (hr : d+rad t ≤ r)
    (g : Lattice → ℝ) :
    (∑ p ∈ Sweep.square v r, f p * (g (p+t)-g p)) =
      ∑ p ∈ Sweep.square v r, (f (p-t)-f p) * g p := by
  have he : CompactAt (fun p => f p * g (p+t)) v d :=
    fun p hp => by simp only [hf p hp,zero_mul]
  have hh := shift_sum he hr
  simp only [sub_add_cancel] at hh
  simp only [mul_sub,sub_mul,sum_sub_distrib,hh]

end Green
end AlternatingHeight.Point
