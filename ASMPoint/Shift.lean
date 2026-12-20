module

public import ASMPoint.Testing

/-! Translation of a bounded observable over a lattice square. The relative
boundary error is uniform over the center and the observable. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

variable {s t : Finset Lattice} {B : ℝ} {r k : ℕ} {p d : Lattice}

theorem sum_error (h : s ⊆ t) {f : Lattice → ℝ} (hb : ∀ y, |f y| ≤ B) :
    |∑ y ∈ t, f y - ∑ y ∈ s, f y| ≤ ((#t : ℝ) - #s) * B := by
  rw [← sum_sdiff_eq_sub h]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun y _ => hb y)).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]))

def boundaryCost (r k : ℕ) (B : ℝ) : ℝ := 32*(k:ℝ)*B/((r:ℝ)+1)

theorem boundary_small (k : ℕ) (B : ℝ) : Tendsto (fun n => boundaryCost (width n) k B) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one : (width n:ℝ) ≤ (width n:ℝ)+1)) (tendsto_natCast_atTop_atTop.comp width_top))

theorem shift_average (p : Lattice) (hk : k ≤ r) (hd : d ∈ Sweep.square 0 k)
    {f : Lattice → ℝ} (hb : ∀ y, |f y| ≤ B) :
    |(𝔼 y ∈ Sweep.square p r, f (y+d)) - 𝔼 y ∈ Sweep.square p r, f y| ≤
      boundaryCost r k B := by
  let S := Sweep.square p r
  let U := Sweep.square p (r+k)
  let T := S.image (·+d)
  have ha : S ⊆ U := by
    intro y hy
    simp only [S,U,Sweep.mem_square,abs_le] at hy ⊢
    omega
  have ht : T ⊆ U := by
    intro y hy
    obtain ⟨a,h,rfl⟩ := mem_image.mp hy
    rw [add_comm]
    exact Triangle.translate_mem hd h
  have hi : Set.InjOn (·+d) (S:Set Lattice) := (add_left_injective d).injOn
  have h₁ := sum_error ha hb
  have h₂ := sum_error ht hb
  unfold T at h₂
  rw [abs_sub_comm,card_image_of_injOn hi,sum_image hi] at h₂
  have g := (abs_sub_le (∑ y ∈ S, f (y+d)) (∑ y ∈ U, f y) (∑ y ∈ S, f y)).trans
    (add_le_add h₂ h₁)
  have hB := (abs_nonneg _).trans (hb p)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sub_div,abs_div,Nat.abs_cast]
  apply (div_le_div_of_nonneg_right g (by positivity)).trans
  simp only [S,U,Triangle.card_square,boundaryCost]
  push_cast
  have hh : (2*((r:ℝ)+k)+1)^2 - (2*(r:ℝ)+1)^2 ≤ 16*k*((r:ℝ)+1) := by
    have hk' : (k:ℝ) ≤ r := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg r),Nat.cast_nonneg (α:=ℝ) k]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 32*(k:ℝ)*B*((r:ℝ)+1)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ B*((r:ℝ)+1) by positivity)]
    _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) r]

end AlternatingHeight.Point
