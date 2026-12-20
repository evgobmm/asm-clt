module

public import ASMPoint.Constitutive

/-! Signed superposition of probes. Universality is only applied to
families with three elements. The individual transverse fluxes need not
have limits. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}
    {a : Weights} {Q : Field B} {u v : ℝ}

def multiple (c : ℝ) (a : Weights) : Weights := fun n p => c * a n p

theorem weight_multiple (h : Medium.Weight z a) (c : ℝ) : Medium.Weight z (multiple c a) := by
  refine ⟨h.wet,?_,?_,?_⟩
  · exact fun U hU => (h.focus U hU).mono fun _ hn p hp =>
      hn p (right_ne_zero_of_mul hp)
  · obtain ⟨K,hK,hk⟩ := h.stable
    exact ⟨c^2*K + 1,by positivity,hk.mono fun _ hn =>
      (hn.scale c).mono (le_add_of_nonneg_right zero_le_one)⟩
  exact fun t => ((h.slow t).scale c).congr fun _ _ => mul_sub ..

theorem Probe.multiple (h : Probe ω z a Q) (c : ℝ) : Probe ω z (Cell.multiple c a) Q := by
  refine ⟨weight_multiple h.weight c,h.modest,?_⟩
  intro b C hb
  have hf := h.flat (fun n e => c * b n e) (|c| * C)
    (hb.mono fun n hn e => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hn e) (abs_nonneg _))
  apply hf.congr' (Eventually.of_forall fun n => ?_)
  refine congrArg (interaction (Q n)) (funext fun e => ?_)
  unfold Cell.multiple
  ring

theorem slope_multiple (a : Weights) (Q : Field B) (t : Lattice) (c : ℝ) (n : ℕ) :
    slope (multiple c a) Q t n = c * slope a Q t n := by
  simp only [slope,multiple,mul_sum,mul_assoc]

theorem flux_multiple (a : Weights) (Q : Field B) (t : Lattice) (c : ℝ) (n : ℕ) :
    flux (multiple c a) Q t n = c * flux a Q t n := by
  simp only [flux,multiple,← mul_div_assoc,mul_sum,mul_assoc]

theorem flux_diag (a : Weights) (Q : Field B) (n : ℕ) :
    flux a Q (ex+ey) n = flux a Q ex n + flux a Q ey n := by
  simp only [flux,← add_div,← sum_add_distrib]
  refine congrArg (· / (2 * Fintype.card (States (B n)):ℝ)) ?_
  refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  simp only [co,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

structure Directional (ω : Ultrafilter ℕ) (B : Background) (z : Plane) (u v : ℝ) where
  a : Weights
  Q : Field B
  probe : Probe ω z a Q
  x : Tendsto (slope a Q ex) (ω : Filter ℕ) (𝓝 u)
  y : Tendsto (slope a Q ey) (ω : Filter ℕ) (𝓝 v)

namespace Directional

def read (P : Directional ω B z u v) (t : Lattice) := flux P.a P.Q t

theorem compare (h : Universal ω B z) (P : Directional ω B z u v)
    (X : Directional ω B z 1 0) (Y : Directional ω B z 0 1)
    {t : Lattice} (ht : t = ex ∨ t = ey) :
    Tendsto (fun n => P.read t n - u * X.read t n - v * Y.read t n)
      (ω : Filter ℕ) (𝓝 0) := by
  let a : Fin 3 → Weights := ![P.a,multiple (-u) X.a,multiple (-v) Y.a]
  let Q : Fin 3 → Field B := ![P.Q,X.Q,Y.Q]
  have hp : ∀ i, Probe ω z (a i) (Q i) := by
    intro i
    fin_cases i
    · exact P.probe
    · exact X.probe.multiple _
    · exact Y.probe.multiple _
  have he (s) (hs : s = ex ∨ s = ey) :
      Tendsto (fun n => ∑ i, slope (a i) (Q i) s n) (ω : Filter ℕ) (𝓝 0) := by
    simp only [Fin.sum_univ_three]
    change Tendsto (fun n => slope P.a P.Q s n +
      slope (multiple (-u) X.a) X.Q s n + slope (multiple (-v) Y.a) Y.Q s n) _ _
    simp only [slope_multiple]
    rcases hs with rfl|rfl
    · simpa only [mul_zero,mul_one,add_zero,add_neg_cancel] using
        ((P.x.add (X.x.const_mul (-u))).add (Y.x.const_mul (-v)))
    simpa only [mul_zero,mul_one,add_zero,add_neg_cancel] using
      ((P.y.add (X.y.const_mul (-u))).add (Y.y.const_mul (-v)))
  have hh := h 3 a Q hp he t ht
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [Fin.sum_univ_three]
  change flux P.a P.Q t n + flux (multiple (-u) X.a) X.Q t n +
    flux (multiple (-v) Y.a) Y.Q t n = _
  simp only [read,flux_multiple,neg_mul,sub_eq_add_neg]

end Directional
end AlternatingHeight.Point.Cell
