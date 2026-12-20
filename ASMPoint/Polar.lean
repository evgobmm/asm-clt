module

public import ASMPoint.PairBounds

/-! A discrete proof of (13.11). The only singular term in the divergence is the jump of the argument across its cut. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real Descend

namespace Green
open scoped Real

variable {n : ℕ} {v p : Lattice} {f : Lattice → ℝ} {X L : ℝ} {w : ℂ}

def eu (w : ℂ) (p : Lattice) := (w / coord w p).im

def ev (w : ℂ) (p : Lattice) := -(1 / coord w p).im

def linear (w : ℂ) (n : ℕ) (v : Lattice) (f : Lattice → ℝ) :=
  ∑ p ∈ box n v, band n v p *
    (eu w (p-v) * inc ex f p + ev w (p-v) * inc ey f p)

theorem Geometry.linearize (h : Geometry w L)
    (he : LocalEnergy n v f X) (hl : 1 ≤ log n) (ho : 2*outer n+1 ≤ n)
    (hL : 2*L^2 ≤ width n) :
    |scale n * (turn w n v f - linear w n v f)| ≤ 2 * (errors L n * 4 * (2*X)) := by
  let E := fun p => fluxX w (p-v) - eu w (p-v)
  let F := fun p => fluxY w (p-v) - ev w (p-v)
  have h₁ := pair_error he (t:=ex) (.inl rfl) hl ho (L:=L) (E:=E) (fun p _ hb => by
    obtain ⟨a,_,b,c⟩ := h.far hL (band_active hb).1.le
    exact h.reduce hL h.norm hb (fluxX_error h.im a b ((h.divide a h.norm).trans c)))
  have h₂ := pair_error he (t:=ey) (.inr (.inl rfl)) hl ho (L:=L) (E:=F) (fun p _ hb => by
    obtain ⟨a,b,_,c⟩ := h.far hL (band_active hb).1.le
    have hi : ‖(1:ℂ)‖ ≤ L := by rw [norm_one]; exact h.one
    exact h.reduce hL hi hb (by rw [show F p = fluxY w (p-v) + (1 / coord w (p-v)).im
      by simp only [F,ev,sub_neg_eq_add]]; exact fluxY_error h.im a b ((h.divide a hi).trans c)))
  rw [two_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le ..).trans (add_le_add h₁ h₂))
  congr 1
  rw [← mul_add,turn,linear,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  simp only [field,E,F,inc]
  ring

theorem linear_evaluation {w : ℂ} (hw : 0 < w.im)
    {v : Centers} {f : ℕ → Lattice → ℝ}
    (h : ∀ᶠ n in atTop, LocalEnergy n (v n) (f n) X) :
    Tendsto (fun n => scale n * (linear w n (v n) (f n) + 2*π * f n (v n)))
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := geometry hw
  have he := (((errors_zero L).mul_const 4).mul_const (2*X)).const_mul 2
  simp only [zero_mul,mul_zero] at he
  have hh : Tendsto (fun n => scale n *
      (turn w n (v n) (f n) - linear w n (v n) (f n))) atTop (𝓝 0) := by
    apply AlternatingHeight.Point.abs_zero he
    filter_upwards [h,large_width (2*L^2),log_atTop.eventually (eventually_ge_atTop 1),
      outer_within 1 2 (by decide)] with n hn hh hl ho
    exact hL.linearize hn hl (by simpa only [Nat.div_one] using ho) hh
  have ht := (angular hw h).sub hh
  rw [sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => by ring)

namespace Matrix2

def beta (M : Matrix2) (n : ℕ) (v t p : Lattice) :=
  -M.constant * (scale n * (band n v p * (coord M.w t / coord M.w (p-v)).re))

def term (M : Matrix2) (n : ℕ) (v : Lattice) (f : Lattice → ℝ) (p : Lattice) :=
  (M.a * M.beta n v ex p + M.b * M.beta n v ey p) * inc ex f p +
  (M.b * M.beta n v ex p + M.d * M.beta n v ey p) * inc ey f p

def pairing (M : Matrix2) (n : ℕ) (v : Lattice) (f : Lattice → ℝ) :=
  ∑ p ∈ box n v, M.term n v f p

theorem pairing_eq (M : Matrix2) (n : ℕ) (v : Lattice) (f : Lattice → ℝ) :
    M.pairing n v f = -(M.constant * M.root) * (scale n * linear M.w n v f) := by
  simp only [pairing,linear,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h := M.flux (p-v)
  simp only [term,beta,coord_x,coord_y]
  change (M.a * (-M.constant * (scale n * (band n v p * M.dx (p-v)))) +
      M.b * (-M.constant * (scale n * (band n v p * M.dy (p-v))))) * _ +
     (M.b * (-M.constant * (scale n * (band n v p * M.dx (p-v)))) +
      M.d * (-M.constant * (scale n * (band n v p * M.dy (p-v))))) * _ = _
  unfold eu ev
  linear_combination - M.constant * scale n * band n v p * inc ex f p * h.1
    - M.constant * scale n * band n v p * inc ey f p * h.2

theorem evaluate (M : Matrix2) {v : Centers} {f : ℕ → Lattice → ℝ}
    (h : ∀ᶠ n in atTop, LocalEnergy n (v n) (f n) X) :
    Tendsto (fun n => M.pairing n (v n) (f n) - scale n * f n (v n))
      atTop (𝓝 0) := by
  have hh := (linear_evaluation M.im_pos h).const_mul (-(M.constant*M.root))
  rw [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [pairing_eq]
  linear_combination -scale n * f n (v n) * M.normalize

end Matrix2
end Green
end AlternatingHeight.Point
