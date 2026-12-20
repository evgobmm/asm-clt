module

public import ASMPoint.RingError

/-! The logarithmic weights satisfy the energy estimate in (13.10) and the discrete Taylor estimate (13.14). -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green

variable {n : ℕ} {v t p : Lattice} {M : Matrix2} {w : ℂ} {L : ℝ}

theorem on_band {f : Lattice → ℝ} (he : ∀ p, band n v p = 0 → f p = 0) :
    CompactAt f v (2*outer n) :=
  fun _ hp => he _ (not_ne_iff.mp fun hh => ((band_active hh).2.asymm hp))

theorem Geometry.unit_norm (h : Geometry w L) (ht : UnitDir t) : ‖coord w t‖ ≤ L :=
  (h.upper t).trans_eq (by rw [unit_rad ht]; simp)

theorem active_rad {q : Lattice} (h : band n v p ≠ 0) (ht : UnitDir q) :
    width n ≤ rad (p+q-v) := by
  have hs := (band_active h).1
  have he := radial (p-v) (p+q-v)
  rw [show p-v-(p+q-v) = -q by abel,rad_neg,unit_rad ht] at he
  omega

theorem far_away (h : width n ≤ rad p) : p ≠ 0 := by
  have := width_pos n
  exact mt rad_eq.mpr (by omega)

theorem inside_large : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 2*outer n+1 ≤ n := by
  filter_upwards [log_atTop.eventually (eventually_ge_atTop 1),
    outer_within 1 2 (by decide)] with n hn ho
  exact ⟨hn,by simpa using ho⟩

theorem Matrix2.beta_support (M : Matrix2) (n : ℕ) (v t : Lattice) :
    CompactAt (M.beta n v t) v (2*outer n) := by
  apply on_band
  intro p hp
  simp only [beta,hp,zero_mul,mul_zero]

theorem Matrix2.beta_stable (M : Matrix2) (v : Centers) (ht : UnitDir t) :
    Stable (fun n => M.beta n (v n) t) := by
  obtain ⟨L,h⟩ := geometry M.im_pos
  have hm := M.coef_pos
  have hh := h.pos
  refine ⟨((M.constant * L^2)*4)^2,by positivity,?_⟩
  filter_upwards [inside_large] with n hn
  refine compact_cap (M.beta_support n (v n) t) (major_bound hn.1 (box_subset n hn.2 (v n)) ?_)
  intro p _
  by_cases hb : band n (v n) p = 0
  · simp only [beta,hb,zero_mul,mul_zero,_root_.abs_zero]
    exact mul_nonneg (by positivity) (major_nn ..)
  have hs := scale_nn n
  rw [beta,abs_mul,abs_neg,abs_of_pos hm,abs_mul,abs_of_nonneg hs,abs_mul]
  have hd := h.divide (far_away (band_active hb).1.le) (h.unit_norm ht)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (band_small ..)).trans
      ((Complex.abs_re_le_norm _).trans hd)) hs) hm.le).trans_eq (by unfold major inverse; ring)

theorem inner_remainder {v : Centers} {F : Weights}
    (h : ∀ᶠ n in atTop, ∀ p, band n (v n) p ≠ 0 →
      |F n p| ≤ (L^2/width n) * (L^2*inverse (v n) p)) :
    Tiny (fun n p => scale n * (band n (v n) p * F n p)) := by
  have he := ((errors_zero L).mul_const 4).pow 2
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0)] at he
  apply tiny_of_bound he
  filter_upwards [inside_large,h] with n hn hh
  refine compact_cap (on_band (v:=v n) (n:=n) ?_) (major_bound hn.1
    (box_subset n hn.2 (v n)) (fun p _ => small_piece (hh p)))
  intro p hp
  simp only [hp,zero_mul,mul_zero]

def dxlog (w : ℂ) (v t p : Lattice) := (coord w t / coord w (p-v)).re

theorem log_remainder {v : Centers} (h : Geometry w L) (ht : UnitDir t) :
    Tiny (fun n p => scale n * (band n (v n) p *
      (ell w (p+t-v n) - ell w (p-v n) - dxlog w (v n) t p))) := by
  apply inner_remainder (L:=L)
  filter_upwards [large_width (2*L^2)] with n hn p hp
  have hd := (h.far hn (band_active hp).1.le)
  have hu := h.unit_norm ht
  have hm := coord_ne h.im (far_away (active_rad hp ht))
  refine h.reduce hn hu hp ?_
  rw [add_sub_right_comm] at hm ⊢
  exact ell_error (coord_ne h.im hd.1) hm ((h.divide hd.1 hu).trans hd.2.2.2)

theorem Matrix2.taylor (M : Matrix2) (v : Centers) (ht : UnitDir t) :
    Tiny (fun n p => inc t (M.potential n (v n)) p - M.beta n (v n) t p) := by
  obtain ⟨L,h⟩ := geometry M.im_pos
  have hh := ((h.transition outer_pos v ht).sub (h.transition width_pos v ht)).sub
    (log_remainder (v:=v) h ht)
  apply (hh.scale M.constant).congr
  intro n p
  have h₁ := cone_increment (n:=n) M.w (v n) p t (outer n)
  have h₂ := cone_increment (n:=n) M.w (v n) p t (width n)
  simp only [inc] at h₁ h₂
  simp only [inc,potential,height,beta,dxlog,band]
  linear_combination -M.constant * h₁ + M.constant * h₂

end Green
end AlternatingHeight.Point
