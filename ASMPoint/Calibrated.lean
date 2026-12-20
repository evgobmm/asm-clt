module

public import ASMPoint.CalDiagonal
public import ASMPoint.FluxTaylor
public import ASMPoint.FluxLinear

/-! Calibration of the pointwise flux law by localized resolvent probes.
Any integer direction is allowed. The proof requires no symmetry
assumption on a flux recovered from local tests. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {W : Background} {z ξ : Plane} {t : Lattice}
  {P : ∀ n, Packet (W n)} {δ : ℕ → ℝ} {ω : Ultrafilter ℕ}

theorem flux_components (a : Weights) (Q : Field W) (d : Lattice) (n : ℕ) :
    flux (multiple (d.1:ℝ) a) Q ex n + flux (multiple (d.2:ℝ) a) Q ey n =
      flux a Q d n := by
  simp only [flux,multiple,← add_div,← sum_add_distrib]
  refine congrArg (· / (2 * Fintype.card (States (W n)):ℝ)) ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [co,ex,ey,Int.cast_one,Int.cast_zero]
  ring

namespace Selected

variable (h : Selected z ξ P δ)
include h

theorem derivative (ht : t = ex ∨ t = ey) :
    Tiny (fun n p => inc t (tests P n) p - multiple (axis t ξ) (weights P) n p) := by
  have h₀ := (h.zero.const_mul 2).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at h₀
  exact tiny_of_bound h₀ (h.fits.mono fun _ hn => hn.ready.gradient t ht)

theorem normalized :
    Tendsto (fun n => ∑ p ∈ sites n, weights P n p^2) atTop (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ h.zero
  filter_upwards [h.fits] with n hn
  rw [Real.norm_eq_abs]
  exact hn.ready.norm

theorem mean (ht : t = ex ∨ t = ey) :
    Tendsto (slope (weights P) (responses P) t) atTop (𝓝 (axis t ξ)) := by
  have h₀ := h.zero.const_mul 5
  rw [mul_zero] at h₀
  have he : Tendsto (fun n => slope (weights P) (responses P) t n -
      axis t ξ * ∑ p ∈ sites n, weights P n p^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h₀
    filter_upwards [h.fits] with n hn
    rw [Real.norm_eq_abs]
    exact hn.reading t ht
  simpa only [sub_add_cancel,zero_add,mul_one] using he.add (h.normalized.const_mul (axis t ξ))

theorem work :
    Tendsto (fun n => interaction (responses P n) (fun e => tests P n (root e)))
      atTop (𝓝 (rate z ξ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h₀ := h.zero.const_mul 2
  rw [mul_zero] at h₀
  apply squeeze_zero_norm' _ h₀
  filter_upwards [h.fits] with n hn
  rw [Real.norm_eq_abs]
  exact hn.work

omit h in
theorem current (hl : (ω : Filter ℕ) ≤ atTop) (d : Lattice)
    (hp : Selected z ((d.1 : ℝ),(d.2 : ℝ)) P δ) :
    Tendsto (flux (weights P) (responses P) d) (ω : Filter ℕ)
      (𝓝 (rate z (d.1,d.2))) := by
  have hx := hp.derivative (t := ex) (Or.inl rfl)
  have hy := hp.derivative (t := ey) (Or.inr rfl)
  simp only [axis_x] at hx
  simp only [axis_y] at hy
  have ht := flux_taylor hl (hp.modest hl) hp.tests_focus (weight_multiple hp.good _)
    (weight_multiple hp.good _) hx hy
  simp_rw [flux_components] at ht
  simpa only [sub_sub_cancel,sub_zero] using (hp.work.mono_left hl).sub ht

end Selected
end AlternatingHeight.Point.Cell.Cal

namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green Cal Cal.Selected

theorem calibrated {ω : Ultrafilter ℕ} (hl : (ω : Filter ℕ) ≤ atTop)
    (W : Background) {z : Plane} (hz : z ∈ liquid) :
    Calibrated ω W z (effective hz) := by
  intro d _
  obtain ⟨P,δ,h⟩ := diagonal W hz ((d.1 : ℝ),(d.2 : ℝ))
  refine ⟨weights P,responses P,h.probe hl,?_,?_,?_⟩
  · simpa only [axis_x] using (h.mean (t := ex) (Or.inl rfl)).mono_left hl
  · simpa only [axis_y] using (h.mean (t := ey) (Or.inr rfl)).mono_left hl
  exact (rate_matrix hz _ _) ▸ Selected.current hl d h

end AlternatingHeight.Point.Cell
