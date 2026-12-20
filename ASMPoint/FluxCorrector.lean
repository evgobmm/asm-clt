module

public import ASMPoint.FluxBounded
public import ASMPoint.FluxLinear

/-! A bounded corrector is asymptotically orthogonal to each probe, even
when the weight is taken at the first root on the oriented link. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}
    {a : Weights} {Q b : Field B} {L : ℝ}

theorem slow_regular (h : Medium.Weight z a) : Taylor.Regular z a 0 0 := by
  have hz := weight_multiple h 0
  rw [show multiple 0 a = 0 by ext n p; simp [multiple]] at hz
  refine ⟨h.focus,hz,hz,?_,?_⟩
  · simpa only [inc,Pi.zero_apply,sub_zero] using h.slow ex
  simpa only [inc,Pi.zero_apply,sub_zero] using h.slow ey

theorem Probe.vanish_links (hp : Probe ω z a Q) (hω : (ω : Filter ℕ) ≤ atTop)
    (hb : ∀ᶠ n in (ω : Filter ℕ), ∀ e, |b n e| ≤ L) :
    Tendsto (fun n => (∑ e, ∑ g, a n (root e) * bond e g * (Q n e-Q n g) *
      (b n e-b n g)) / Fintype.card (States (B n))) (ω : Filter ℕ) (𝓝 0) := by
  have h := slow_regular hp.weight
  obtain ⟨C,_,hc⟩ := hp.modest.energy
  have hh := ((((h.wall_zero B).add (h.loss_zero B)).const_mul 8).mul_const C).mul_const (L^2)
  simp only [add_zero,mul_zero,zero_mul] at hh
  have he : Tendsto (fun n => 2 * interaction (Q n) (fun e => a n (root e) * b n e) -
      Taylor.edgePart (Q n) (b n) a) (ω : Filter ℕ) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc,hb,(hh.mono_left hω).eventually_lt_const (pow_pos hε 2)]
      with n hn hm hd
    rw [Real.dist_eq,sub_zero,← Real.sqrt_sq_eq_abs,Real.sqrt_lt' hε]
    exact (Taylor.product_sq hn hm a).trans_lt hd
  simpa only [mul_zero,sub_zero,sub_sub_cancel,Taylor.edgePart] using
    ((hp.flat b L hb).const_mul 2).sub he

end AlternatingHeight.Point.Cell
