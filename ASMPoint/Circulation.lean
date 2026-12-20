module

public import ASMPoint.Path
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The conjugate angular potential gives an exact unit source on the lattice. Its discrete curl is divergence-free away from the crossing of the branch cut. No continuum flux approximation is needed. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

open scoped Real
namespace Green
open Complex

def coord (w : ℂ) (p : Lattice) : ℂ := p.1 + p.2*w

def angle (w : ℂ) (p : Lattice) := arg (coord w p)

def slit (p : Lattice) : ℝ := if p.2 = 0 ∧ p.1 < 0 then 2*π else 0

def fluxX (w : ℂ) (p : Lattice) := angle w p - angle w (p-ey) - slit p

def fluxY (w : ℂ) (p : Lattice) := angle w (p-ex) - angle w p

variable {w : ℂ} {p : Lattice}

@[simp] theorem coord_re (w : ℂ) (p : Lattice) :
    (coord w p).re = p.1 + p.2*w.re := by simp [coord]

@[simp] theorem coord_im (w : ℂ) (p : Lattice) :
    (coord w p).im = p.2*w.im := by simp [coord]

@[simp] theorem coord_sub (w : ℂ) (p q : Lattice) :
    coord w (p-q) = coord w p - coord w q := by
  simp [coord]
  ring

@[simp] theorem coord_add (w : ℂ) (p q : Lattice) :
    coord w (p+q) = coord w p + coord w q := by
  simp [coord]
  ring

@[simp] theorem coord_x (w : ℂ) : coord w ex = 1 := by simp [coord,ex]

@[simp] theorem coord_y (w : ℂ) : coord w ey = w := by simp [coord,ey]

theorem coord_ne (hw : 0 < w.im) (hp : p ≠ 0) : coord w p ≠ 0 := by
  intro h
  have hy := congrArg Complex.im h
  simp only [coord_im,zero_im,mul_eq_zero,Int.cast_eq_zero,hw.ne',or_false] at hy
  have hx := congrArg Complex.re h
  simp only [coord_re,hy,Int.cast_zero,zero_mul,add_zero,zero_re,Int.cast_eq_zero] at hx
  exact hp (Prod.ext hx hy)

theorem slit_jump (p : Lattice) :
    slit (p-ex) - slit p = if p = 0 then 2*π else 0 := by
  by_cases hp : p = 0
  · simp [hp,slit,ex]
  have hn : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! h
    exact hp (Prod.ext h.1 h.2)
  rw [ite_eq_right hp]
  simp only [slit,ex,Prod.fst_sub,Prod.snd_sub,sub_zero]
  have he : (p.2 = 0 ∧ p.1-1 < 0) ↔ (p.2 = 0 ∧ p.1 < 0) := by omega
  simp only [he,sub_self]

theorem divergence (w : ℂ) (p : Lattice) :
    fluxX w p - fluxX w (p-ex) + (fluxY w p - fluxY w (p-ey)) =
      if p = 0 then 2*π else 0 := by
  unfold fluxX fluxY
  rw [sub_right_comm p ex ey,← slit_jump p]
  ring

theorem angle_pos (hw : 0 < w.im) (hp : 0 < p.2) : 0 < angle w p := by
  have h : 0 < (coord w p).im := by rw [coord_im]; positivity
  exact lt_of_le_of_ne (arg_nonneg_iff.mpr h.le)
    (Ne.symm fun he => h.ne' (arg_eq_zero_iff.mp he).2)

theorem angle_neg (hw : 0 < w.im) (hp : p.2 < 0) : angle w p < 0 :=
  arg_neg_iff.mpr (by rw [coord_im]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hp) hw)

theorem angle_axis (w : ℂ) (hp : p.2 = 0) :
    angle w p = if p.1 < 0 then π else 0 := by
  unfold angle
  split_ifs with h
  · apply arg_eq_pi_iff.mpr
    simp [hp,h]
  apply arg_eq_zero_iff.mpr
  simp [hp,show 0 ≤ p.1 by omega]

theorem same_row (hw : 0 < w.im) (hp : p ≠ 0) :
    -π < fluxY w p ∧ fluxY w p ≤ π := by
  have h₁ : -π < angle w (p-ex) := neg_pi_lt_arg _
  have h₂ : -π < angle w p := neg_pi_lt_arg _
  have h₃ : angle w (p-ex) ≤ π := arg_le_pi _
  have h₄ : angle w p ≤ π := arg_le_pi _
  have h : (p-ex).2 = p.2 := by simp [ex]
  unfold fluxY
  rcases lt_trichotomy p.2 0 with ht|ht|ht
  · have h₅ := angle_neg hw ht
    have h₆ := angle_neg hw (p := p-ex) (h.trans_lt ht)
    constructor <;> linarith
  · have hn : p.1 ≠ 0 := fun he => hp (Prod.ext he ht)
    have he : (p-ex).1 < 0 ↔ p.1 < 0 := by simp only [ex,Prod.fst_sub]; omega
    simp only [angle_axis _ (h.trans ht),angle_axis _ ht,he,sub_self]
    exact ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos.le⟩
  have h₅ := angle_pos hw ht
  have h₆ := angle_pos hw (p := p-ex) (ht.trans_eq h.symm)
  constructor <;> linarith

theorem cross_row (hw : 0 < w.im) (p : Lattice) :
    -π < -fluxX w p ∧ -fluxX w p ≤ π := by
  have h₁ : -π < angle w (p-ey) := neg_pi_lt_arg _
  have h₂ : -π < angle w p := neg_pi_lt_arg _
  have h₃ : angle w (p-ey) ≤ π := arg_le_pi _
  have h₄ : angle w p ≤ π := arg_le_pi _
  have h : (p-ey).2 = p.2-1 := by simp [ey]
  unfold fluxX slit
  rcases lt_trichotomy p.2 0 with ht|ht|ht
  · rw [ite_eq_right (fun h => ht.ne h.1)]
    have h₅ := angle_neg hw ht
    have h₆ := angle_neg hw (p := p-ey) (by omega)
    constructor <;> linarith
  · have h₆ := angle_neg hw (p := p-ey) (by omega)
    rw [angle_axis _ ht]
    by_cases hn : p.1 < 0
    · rw [ite_eq_left hn,ite_eq_left ⟨ht,hn⟩]
      constructor <;> linarith
    rw [ite_eq_right hn,ite_eq_right (fun h => hn h.2)]
    constructor <;> linarith
  rw [ite_eq_right (fun h => ht.ne' h.1)]
  have h₅ := angle_pos hw ht
  have h₆ : 0 ≤ angle w (p-ey) := arg_nonneg_iff.mpr (by
    rw [coord_im]
    exact mul_nonneg (by exact_mod_cast (by omega : 0 ≤ (p-ey).2)) hw.le)
  have h₇ : angle w p < π :=
    arg_lt_pi_iff.mpr (Or.inr (by rw [coord_im]; positivity))
  constructor <;> linarith

end Green
end AlternatingHeight.Point
