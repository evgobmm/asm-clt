module

public import ASMPoint.Array

/-! The discrete product rule at the two cutoffs. On a transition ring the logarithm is bounded in the scale of that ring. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Real

namespace Green

variable {v : Centers} {t p : Lattice} {n r : ℕ} {L : ℝ} {w : ℂ}

theorem scale_nn (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity

theorem active_step {v p : Lattice} (hr : 0 < r) (ht : UnitDir t)
    (h : disc v r (p+t) ≠ disc v r p) :
    r ≤ rad (p-v) ∧ rad (p-v) ≤ 2*r ∧ r ≤ rad (p+t-v) ∧ rad (p+t-v) ≤ 2*r := by
  have ha := active_disc (p:=p+t) (v:=v) hr (unit_rad ht) (by rwa [add_sub_cancel_right])
  have hb := active_disc (p:=p) (v:=v) hr (t:=-t) (by rw [rad_neg,unit_rad ht])
    (by rw [sub_neg_eq_add]; exact h.symm)
  rw [add_sub_cancel_right] at ha
  rw [sub_neg_eq_add] at hb
  exact ⟨ha.1,hb.2.2,hb.1,hb.2.1⟩

def boundaryTerm (n r : ℕ) (v t : Lattice) (F : Lattice → ℝ) (p : Lattice) :=
  scale n * ((disc v r (p+t) - disc v r p) * F p)

theorem boundary_cap {v : Lattice} (hr : 0 < r) (ht : UnitDir t)
    {F : Lattice → ℝ} (hl : 0 ≤ L)
    (h : ∀ p, r ≤ rad (p+t-v) → rad (p+t-v) ≤ 2*r → |F p| ≤ L) :
    Cap (boundaryTerm n r v t F) ((5 * scale n * L)^2) := by
  have hs := scale_nn n
  have hc : CompactAt (boundaryTerm n r v t F) v (2*r) := by
    intro p hp
    have hh := not_ne_iff.mp (fun he => hp.not_ge (active_step (p:=p) (v:=v) hr ht he).2.1)
    simp only [boundaryTerm,hh,sub_self,zero_mul,mul_zero]
  have hb (p) (_ : p ∈ Sweep.square v (2*r)) :
      |boundaryTerm n r v t F p| ≤ scale n * (1/r * L) := by
    rw [boundaryTerm,abs_mul,abs_of_nonneg hs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ hs
    by_cases he : disc v r (p+t) = disc v r p
    · rw [he,sub_self,_root_.abs_zero,zero_mul]; positivity
    obtain ⟨ha,hb⟩ := (active_step hr ht he).2.2
    have hc := disc_change v (p+t) t r
    rw [add_sub_cancel_right,unit_rad ht,Nat.cast_one] at hc
    exact mul_le_mul hc (h p ha hb) (abs_nonneg _) (by positivity)
  refine compact_cap hc ?_
  apply (square_bound hb).trans
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have hx : 2*(2*(r:ℝ))+1 ≤ 5*(r:ℝ) := by linarith only [show (1:ℝ) ≤ r by exact_mod_cast hr]
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ scale n * (1/r * L))).trans_eq
    (by field_simp)

theorem boundary_tiny {r : ℕ → ℕ} (hr : ∀ n, 0 < r n) (ht : UnitDir t)
    {F : Weights} (hl : 0 ≤ L)
    (h : ∀ᶠ n in atTop, ∀ p, r n ≤ rad (p+t-v n) → rad (p+t-v n) ≤ 2*r n → |F n p| ≤ L) :
    Tiny (fun n => boundaryTerm n (r n) (v n) t (F n)) := by
  have he := (((scale_zero.const_mul 5).mul_const L).pow 2)
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] at he
  exact tiny_of_bound he (h.mono fun n hn => boundary_cap (hr n) ht hl hn)

theorem Geometry.transition (h : Geometry w L) {r : ℕ → ℕ} (hr : ∀ n, 0 < r n)
    (v : Centers) (ht : UnitDir t) :
    Tiny (fun n => boundaryTerm n (r n) (v n) t
      (fun p => log (r n) - ell w (p+t-v n))) := by
  apply boundary_tiny hr ht (mul_nonneg h.pos.le (by norm_num : (0:ℝ) ≤ 2))
  exact Eventually.of_forall fun n _ ha hb =>
    h.ratio (hr n) ha (by exact_mod_cast hb) (by norm_num)

theorem cone_increment (w : ℂ) (v p t : Lattice) (r : ℕ) :
    scale n * inc t (coneLog w v r) p =
      boundaryTerm n r v t (fun a => log r - ell w (a+t-v)) p -
        scale n * (disc v r p * (ell w (p+t-v) - ell w (p-v))) := by
  simp only [boundaryTerm,inc,coneLog]
  ring

end Green
end AlternatingHeight.Point
