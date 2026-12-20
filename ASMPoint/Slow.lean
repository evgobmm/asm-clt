module

public import ASMPoint.Difference

/-! Translation continuity in square sum for the logarithmic weights, as required in (8.16). -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green

variable {n : ℕ} {v p t s : Lattice} {L : ℝ} {w : ℂ} {a : Weights}

def Slow (a : Weights) :=
  ∀ s, Tiny (fun n p => a n (p+s) - a n p)

theorem walk {P : Lattice → Prop} (h : P 0)
    (k : ∀ p, P p → ∀ q, UnitDir q → P (p+q)) : ∀ p, P p := by
  have ha (i : ℤ) : P (i,0) := by
    induction i using Int.induction_on with
    | zero => exact h
    | succ i ih => simpa [ex] using k _ ih ex (.inl rfl)
    | pred i ih => simpa [ex,sub_eq_add_neg] using k _ ih (-ex) (.inr (.inr (.inl rfl)))
  rintro ⟨i,j⟩
  induction j using Int.induction_on with
  | zero => exact ha i
  | succ j ih => simpa [ey] using k _ ih ey (.inr (.inl rfl))
  | pred j ih => simpa [ey,sub_eq_add_neg] using k _ ih (-ey) (.inr (.inr (.inr rfl)))

theorem slow_of_step (h : ∀ s, UnitDir s → Tiny (fun n p => a n (p+s) - a n p)) :
    Slow a := by
  unfold Slow
  apply walk
  · intro ε hε
    refine Eventually.of_forall (fun _ S => ?_)
    simpa using hε.le
  intro p hp q hq
  exact (((h q hq).translate p).add hp).congr fun n u => by
    simp only [add_assoc,sub_add_sub_cancel]

theorem Geometry.change_bound (h : Geometry w L) (ht : UnitDir t) (hs : UnitDir s)
    (hb : band n v p ≠ 0) :
    |dxlog w v t (p+s) - dxlog w v t p| ≤ L^2/width n * (L^2*inverse v p) := by
  have hr := (band_active hb).1.le
  have hq := active_rad hb hs
  have ha := coord_ne h.im (far_away hr)
  have hd := coord_ne h.im (far_away hq)
  have he : coord w t / coord w (p+s-v) - coord w t / coord w (p-v) =
      -(coord w t / coord w (p+s-v) * (coord w s / coord w (p-v))) := by
    field_simp
    rw [add_sub_right_comm p s v,coord_add]
    ring
  rw [dxlog,dxlog,← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [he,norm_neg,norm_mul,inverse,← div_eq_mul_inv]
  have hh := width_pos n
  exact mul_le_mul ((h.divide (far_away hq) (h.unit_norm ht)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by exact_mod_cast hq)))
    (h.divide (far_away hr) (h.unit_norm hs)) (norm_nonneg _) (by positivity)

theorem Geometry.rim (h : Geometry w L) (v : Centers) (ht : UnitDir t) (hs : UnitDir s)
    {r : ℕ → ℕ} (hr : ∀ n, 0 < r n) :
    Tiny (fun n => boundaryTerm n (r n) (v n) s (fun p => dxlog w (v n) t (p+s))) := by
  refine boundary_tiny hr hs (sq_nonneg L) (Eventually.of_forall fun n p hp _ => ?_)
  have hd : 1 ≤ (rad (p+s-v n):ℝ) := by exact_mod_cast (hr n).trans_le hp
  have he : p+s-v n ≠ 0 := mt rad_eq.mpr (by have := hr n; omega)
  exact (Complex.abs_re_le_norm _).trans ((h.divide he (h.unit_norm ht)).trans
    (div_le_self (sq_nonneg _) hd))

theorem Matrix2.slow (M : Matrix2) (v : Centers) (ht : UnitDir t) :
    Slow (fun n => M.beta n (v n) t) := by
  obtain ⟨L,h⟩ := geometry M.im_pos
  apply slow_of_step
  intro s hs
  have ha := h.rim v ht hs outer_pos
  have hb := h.rim v ht hs width_pos
  let F := fun n p => dxlog M.w (v n) t (p+s) - dxlog M.w (v n) t p
  have hc := inner_remainder (L:=L) (v:=v) (F:=F)
    (Eventually.of_forall fun _ _ => h.change_bound ht hs)
  apply (((ha.sub hb).add hc).scale (-M.constant)).congr
  intro n p
  simp only [beta,F,boundaryTerm,dxlog,band]
  ring

end Green
end AlternatingHeight.Point
