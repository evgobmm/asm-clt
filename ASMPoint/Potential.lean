module

public import ASMPoint.Polar

/-! The scalar logarithmic test is flat in the core and compactly supported. The same estimate controls rings and long rises meeting the core. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green

variable {n r : ℕ} {v p : Lattice} {L k : ℝ} {w : ℂ}

theorem Geometry.ratio (h : Geometry w L) (hr : 0 < r) (ha : r ≤ rad p)
    (hb : (rad p:ℝ) ≤ k*r) (hk : 1 ≤ k) :
    |log r - ell w p| ≤ L*k := by
  have hp := coord_ne h.im (show p ≠ 0 from mt rad_eq.mpr (by omega))
  have hpos := norm_pos_iff.mpr hp
  have hL := h.pos
  unfold ell
  apply abs_sub_le_iff.mpr
  constructor
  · rw [← log_div (by positivity) hpos.ne']
    apply (log_le_self (by positivity)).trans
    rw [div_le_iff₀ hpos]
    exact (show (r:ℝ) ≤ rad p by exact_mod_cast ha).trans ((h.lower _).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL.le hk) hpos.le))
  rw [← log_div hpos.ne' (by positivity)]
  apply (log_le_self (by positivity)).trans
  rw [div_le_iff₀ (by positivity),mul_assoc]
  exact (h.upper _).trans (mul_le_mul_of_nonneg_left hb hL.le)

def coneLog (w : ℂ) (v : Lattice) (r : ℕ) (p : Lattice) :=
  disc v r p * (log r - ell w (p-v))

def height (w : ℂ) (n : ℕ) (v p : Lattice) :=
  coneLog w v (outer n) p - coneLog w v (width n) p

def Matrix2.potential (M : Matrix2) (n : ℕ) (v p : Lattice) :=
  M.constant * scale n * height M.w n v p

theorem potential_support (M : Matrix2) (n : ℕ) (v : Lattice) :
    CompactAt (M.potential n v) v (2*outer n) := by
  intro p hp
  have hr := width_outer n
  simp only [Matrix2.potential,height,coneLog,disc_compact v (outer n) p hp,
    disc_compact v (width n) p (by omega),zero_mul,sub_zero,mul_zero]

theorem center_value (M : Matrix2) (n : ℕ) (v : Lattice) :
    M.potential n v v = M.constant * scale n * (log (outer n) - log (width n)) := by
  simp only [Matrix2.potential,height,coneLog,disc_base v (outer_pos n),
    disc_base v (width_pos n),one_mul,sub_sub_sub_cancel_right]

theorem center_limit (M : Matrix2) (v : Centers) :
    Tendsto (fun n => scale n * M.potential n (v n) (v n))
      atTop (𝓝 M.constant) := by
  have h := log_ratios.const_mul M.constant
  rw [mul_one] at h
  exact h.congr' (Eventually.of_forall fun n => by simp only [center_value]; ring)

theorem Geometry.tip (h : Geometry w L) (hr : 0 < r)
    (hb : (rad (p-v):ℝ) ≤ k*r) (hk : 1 ≤ k) :
    |coneLog w v r p - (log r - ell w (p-v))| ≤ L*k := by
  have hd : 0 ≤ disc v r p := cone_nonneg ..
  have ht : disc v r p ≤ 1 := cone_le ..
  by_cases ha : rad (p-v) ≤ r
  · have he : disc v r p = 1 := cone_one hr ha
    rw [coneLog,he,one_mul,sub_self,_root_.abs_zero]
    exact mul_nonneg h.pos.le (zero_le_one.trans hk)
  rw [coneLog,← sub_one_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
    (h.ratio hr (le_of_not_ge ha) hb hk)

theorem Geometry.local_log (h : Geometry w L)
    (hb : (rad (p-v):ℝ) ≤ k * width n) (hk : 1 ≤ k) :
    |height w n v p - (log (outer n) - log (width n))| ≤ 2*L*k := by
  have ho := h.tip (outer_pos n) (hb.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast width_outer n) (zero_le_one.trans hk))) hk
  have hi := h.tip (width_pos n) hb hk
  rw [height,show log (outer n) - log (width n) =
    (log (outer n) - ell w (p-v)) - (log (width n) - ell w (p-v)) by ring,
    sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add ho hi).trans_eq (by ring))

end Green
end AlternatingHeight.Point
