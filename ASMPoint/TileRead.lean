module

public import ASMPoint.Tile

/-! A fixed resampling square changes only a bounded number of tile readings.
Averaging its conditional means over all possible centers recovers the original average. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

variable {n r k d : ℕ} {B : ℝ} {F : Tile (2*k) → ℝ} {p y : Lattice}

def window (F : Tile (2*k) → ℝ) (p : Lattice) (r : ℕ) (M : ASM n) :=
  𝔼 y ∈ Sweep.square p r, F (Embed.restrict (2*k) (lowerCorner y k) M)

theorem window_bound (hf : ∀ T, |F T| ≤ B) (p : Lattice) (r : ℕ) (M : ASM n) :
    |window F p r M| ≤ B :=
  (abs_expect_le ..).trans (expect_le (square_ne _ _) fun _ _ => hf _)

theorem unchanged {M : ASM n} (s : Board (region (2*d) (lowerCorner p d)) M)
    (hy : y ∉ Sweep.square p (d+k)) (hf : Fits n (2*k) (lowerCorner y k)) :
    Embed.restrict (2*k) (lowerCorner y k) s.val =
    Embed.restrict (2*k) (lowerCorner y k) M := by
  have hu (t) (ht : t ∈ Moves.box (2*k)) :
      table M (lowerCorner y k + t) = table s.val (lowerCorner y k + t) := by
    apply s.fixed _ (hf t ht)
    intro hx
    apply hy
    have h₁ := Moves.interior.mp (mem_region.mp hx)
    have h₂ := in_box.mp ht
    simp only [lowerCorner, Sweep.mem_square,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,abs_le] at h₁ ⊢
    omega
  have h₀ := hu 0 (box_iff.mpr (box_origin ..))
  rw [add_zero] at h₀
  apply ASM.Paper.Surface.Patch.ext_val
  intro t ht
  have h := box_iff.mpr ht
  rw [restrict_read _ _ h,restrict_read _ _ h,hu _ h,h₀]

def resamplingCost (r k d : ℕ) (B : ℝ) :=
  ((2*((d:ℝ)+k)+1)^2 * (B+B)) / (2*(r:ℝ)+1)^2

theorem cost_small (k d : ℕ) (B : ℝ) :
    Tendsto (fun n => resamplingCost (width n) k d B) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => (width n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp width_top
  have h : Tendsto (fun n => 2*(width n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) (width n)]) hw
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h)

theorem window_change (hb : 0 ≤ B) (hF : ∀ T, |F T| ≤ B)
    (h : ∀ y ∈ Sweep.square p r, Fits n (2*k) (lowerCorner y k))
    {u : Lattice} {M : ASM n} (s : Board (region (2*d) (lowerCorner u d)) M) :
    |window F p r s.val - window F p r M| ≤ resamplingCost r k d B := by
  let Q := Sweep.square p r
  let D := Sweep.square u (d+k)
  unfold window
  rw [← expect_sub_distrib]
  have he (y : Lattice) (hy : y ∈ Q) :
      |F (Embed.restrict (2*k) (lowerCorner y k) s.val) -
        F (Embed.restrict (2*k) (lowerCorner y k) M)| ≤ if y ∈ D then B+B else 0 := by
    split
    · exact (abs_sub ..).trans (add_le_add (hF _) (hF _))
    · next h' => simp only [unchanged s h' (h y hy),sub_self,_root_.abs_zero,le_refl]
  apply (abs_expect_le ..).trans
  apply (expect_le_expect he).trans
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter]
  have hcard : (#(Q ∩ D):ℝ) ≤ (2*((d:ℝ)+k)+1)^2 := by
    apply (Nat.cast_le.mpr (card_le_card (inter_subset_right ..))).trans
    simp only [D, Triangle.card_square]
    push_cast
    exact le_rfl
  rw [resamplingCost,show (#Q:ℝ) = (2*(r:ℝ)+1)^2 by simp [Q,Triangle.card_square]]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)

def offset (k d : ℕ) (c : Lattice) : Lattice :=
  c - Embed.corner (2*d) - ((d:ℤ),(d:ℤ)) + ((k:ℤ),(k:ℤ))

theorem offset_mem (hk : k ≤ d) {c : Lattice} (hc : c ∈ centers (2*d)) :
    offset k d c ∈ Sweep.square 0 (2*d) := by
  simp only [offset, centers, mem_Icc, Prod.le_def, Sweep.mem_square, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, abs_le] at hc ⊢
  omega

theorem window_shift (hF : ∀ T, |F T| ≤ B) (hk : k ≤ d) (hd : 2*d ≤ r)
    (p : Lattice) (M : ASM n) :
    |(𝔼 y ∈ Sweep.square p r, blockMean F (2*d) (lowerCorner y d) M) - window F p r M| ≤
      boundaryCost r (2*d) B := by
  let f (y : Lattice) := F (Embed.restrict (2*k) (lowerCorner y k) M)
  have hne : (centers (2*d)).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (centers_pos _))
  have hs (y c : Lattice) :
      lowerCorner y d + (c - Embed.corner (2*d)) = lowerCorner (y + offset k d c) k := by
    ext <;> simp [offset,lowerCorner] <;> omega
  simp only [blockMean,hs]
  rw [expect_comm,← expect_const hne (window F p r M),← expect_sub_distrib]
  apply (abs_expect_le ..).trans
  exact expect_le hne fun c hc =>
    shift_average p hd (offset_mem hk hc) (f := f) (fun _ => hF _)

end AlternatingHeight.Point
