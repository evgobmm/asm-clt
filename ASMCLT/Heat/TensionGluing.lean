module

public import ASMCLT.LipEnergy
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
/-! Uniform quadratic support of the surface tension at slopes bounded away
from the boundary of the square. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat

def tension : Plane → ℝ := -entropy

namespace Tension

variable {p q : Plane} {A c C d : ℝ}

def Support (p : Plane) (L : Plane →L[ℝ] ℝ) (c C : ℝ) : Prop :=
  ∀ q ∈ square, c * ‖q-p‖^2 ≤ tension q - tension p - L (q-p) ∧
    tension q - tension p - L (q-p) ≤ C * ‖q-p‖^2

theorem depth_iff : 0 < depth p ↔ p ∈ openSquare := by
  simp only [depth,fold,lt_min_iff,openSquare,mem_prod,mem_Ioo,sub_pos]

theorem continuous_depth : Continuous depth := by unfold depth fold; fun_prop

theorem mem_square (hp : p ∈ openSquare) : p ∈ square :=
  ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩

theorem square_bounds (hp : p ∈ square) : -1 ≤ tension p ∧ tension p ≤ 0 := by
  obtain ⟨a,b⟩ := entropy_bounds (p := p) ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2,hp.2.2⟩
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  change -1 ≤ -entropy p ∧ -entropy p ≤ 0
  constructor <;> linarith

theorem gap_eq (p q : Plane) :
    tension q - tension p - fderiv ℝ tension p (q-p) = gap p q := by
  simp only [tension,Pi.neg_apply,fderiv_neg,neg_apply,gap]
  ring

theorem slope_bound {L : Plane →L[ℝ] ℝ} (hd : 0 < d) (hm : d ≤ depth p)
    (h : ∀ q ∈ square, L (q-p) ≤ tension q - tension p) : ‖L‖ ≤ 2/d := by
  have hp := hd.trans_le hm
  have he (w : Plane) (hw : 2*‖w‖ ≤ d) : L w ≤ 1 := by
    have hq := (depth_shift hp (hw.trans hm)).1
    have hu := h _ hq
    rw [add_sub_cancel_left] at hu
    linarith only [hu,(square_bounds hq).2,(square_bounds (mem_square (depth_iff.mp hp))).1]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  let t := d/(2*‖v‖)
  have ht : 0 < t := by unfold t; positivity
  have hw : 2*‖t • v‖ ≤ d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    field_simp
    exact le_rfl
  have hu : t*‖L v‖ ≤ 1 := by
    rw [Real.norm_eq_abs,← abs_of_pos ht,← abs_mul,← smul_eq_mul,← map_smul,abs_le]
    exact ⟨neg_le.mp (by simpa using he (-(t • v)) (by simpa using hw)),he _ hw⟩
  unfold t at hu
  field_simp at hu ⊢
  linarith

theorem gap_lower (ha : 0 < A) (hm : d ≤ depth p) (hp : ErrorBounds A p)
    (hq : q ∈ square) : d / (8*A) * ‖q-p‖^2 ≤ gap p q := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (gap p q)]
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (hp.2 q hq).1

theorem far_upper {L : Plane →L[ℝ] ℝ} (hd : 0 < d) (hm : d ≤ depth p)
    (h : ‖L‖ ≤ 2/d) (hq : q ∈ square) (hn : d ≤ 2*‖q-p‖) :
    tension q - tension p - L (q-p) ≤ 8/d^2 * ‖q-p‖^2 := by
  have hu := (abs_le.mp (show |L (q-p)| ≤ _ from L.le_of_opNorm_le h (q-p))).1
  have hh := (square_bounds (mem_square (depth_iff.mp (hd.trans_le hm)))).1
  have hv : 1 ≤ 2/d * ‖q-p‖ := by field_simp; exact hn
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2/d * ‖q-p‖ by positivity)
  linarith only [hu,hh,(square_bounds hq).2,hv,hv',
    show 8/d^2 * ‖q-p‖^2 = 2*(2/d * ‖q-p‖)*(2/d * ‖q-p‖) by ring]

theorem support_of_bounds (ha : 0 < A) (hd : 0 < d) (hm : d ≤ depth p)
    (hp : ErrorBounds A p) :
    Support p (fderiv ℝ tension p) (d/(8*A)) (max (4*A/d) (8/d^2)) := by
  have h0 (q : Plane) (hq : q ∈ square) : 0 ≤ gap p q :=
    le_trans (by positivity) (gap_lower ha hm hp hq)
  have hs := slope_bound (L := fderiv ℝ tension p) hd hm (by
    intro q hq
    rw [← sub_nonneg,gap_eq]
    exact h0 q hq)
  intro q hq
  rw [gap_eq]
  refine ⟨gap_lower ha hm hp hq,?_⟩
  rcases le_total (2*‖q-p‖) d with h|h
  · have hh := (depth_shift (hd.trans_le hm) (h.trans hm)).2
    rw [add_sub_cancel] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm (gap p q)]
    exact (mul_le_mul_of_nonneg_right hm (h0 _ hq)).trans ((hp.2 q hq).2 hh)
  rw [← gap_eq]
  exact (far_upper hd hm hs hq h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem support_regular (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : Plane, d ≤ depth p → fold p ∈ quarter →
      ContDiffAt ℝ 2 tension p ∧ Support p (fderiv ℝ tension p) c C := by
  obtain ⟨A,ha,h⟩ := quarter_estimates
  refine ⟨d/(8*A),max (4*A/d) (8/d^2),by positivity,by positivity,?_⟩
  intro p hm hf
  have hp := all_bounds ha h (depth_iff.mp (hd.trans_le hm)) hf
  exact ⟨hp.1.neg,support_of_bounds ha hd hm hp⟩

end Tension
end AlternatingHeight.Heat

end

noncomputable section
open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter
open scoped Topology
namespace AlternatingHeight.Heat.Tension

section
/-! Uniform tangent and Hessian estimates away from the two midlines. -/

variable {p : Plane} {c C d : ℝ}

theorem hessian_eq (p v : Plane) :
    fderiv ℝ (fderiv ℝ tension) p v v = energyAt p v := by
  have e : fderiv ℝ tension = -fderiv ℝ entropy := by
    funext p
    simp only [tension,fderiv_neg,Pi.neg_apply]
  rw [e,fderiv_neg]
  rfl

theorem hessian_bound (hp : p ∈ openSquare) (ht : ContDiffAt ℝ 2 tension p)
    (h : Support p (fderiv ℝ tension p) c C) (v : Plane) :
    2*c * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ tension) p v v ∧
      fderiv ℝ (fderiv ℝ tension) p v v ≤ 2*C * ‖v‖^2 := by
  rw [hessian_eq]
  have he : ContDiffAt ℝ 2 entropy p := by simpa [tension] using ht.neg
  have hs : Tendsto (fun t : ℝ => p + t • v) (𝓝[≠] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0)).smul_const v)
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      2*c * ‖v‖^2 ≤ scaledGap p v t ∧ scaledGap p v t ≤ 2*C * ‖v‖^2 := by
    filter_upwards [self_mem_nhdsWithin,hs.eventually
      ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem hp)] with t ht' hq
    have ht2 := sq_pos_of_ne_zero (show t ≠ 0 from ht')
    have hh := h _ (mem_square hq)
    rw [gap_eq,add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
    rw [scaledGap,le_div_iff₀ ht2,div_le_iff₀ ht2]
    constructor <;> linarith only [hh.1,hh.2]
  exact ⟨ge_of_tendsto (scaled_limit he v) (hb.mono fun _ hh => hh.1),
    le_of_tendsto (scaled_limit he v) (hb.mono fun _ hh => hh.2)⟩

def Bounds (p : Plane) (c C : ℝ) : Prop :=
  ContDiffAt ℝ 2 tension p ∧ Support p (fderiv ℝ tension p) c C ∧
    ∀ v : Plane, 2*c * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ tension) p v v ∧
      fderiv ℝ (fderiv ℝ tension) p v v ≤ 2*C * ‖v‖^2

theorem regular_bounds (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : Plane, d ≤ depth p →
      fold p ∈ quarter → Bounds p c C := by
  obtain ⟨c,C,hc,hC,h⟩ := support_regular hd
  refine ⟨c,C,hc,hC,?_⟩
  intro p hm hf
  obtain ⟨ht,hs⟩ := h p hm hf
  exact ⟨ht,hs,hessian_bound (depth_iff.mp (hd.trans_le hm)) ht hs⟩

theorem local_bounds (hp : p ∈ openSquare) (hf : fold p ∈ quarter) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      ∀ u : Plane, ‖u-p‖ < r → Bounds u c C := by
  have hd := depth_iff.mpr hp
  obtain ⟨c,C,hc,hC,h⟩ := regular_bounds (half_pos hd)
  have ho : IsOpen quarter := isOpen_Ioo.prod isOpen_Ioo
  have ht : Continuous fold := by unfold fold; fun_prop
  have he : ∀ᶠ u in 𝓝 p, depth p / 2 < depth u ∧ fold u ∈ quarter :=
    ((continuous_depth.tendsto p).eventually (lt_mem_nhds (half_lt_self hd))).and
      ((ht.tendsto p).eventually (ho.eventually_mem hf))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,c,C,hr,hc,hC,?_⟩
  intro u hu'
  obtain ⟨ha,hb⟩ := hu (y := u) (by rwa [dist_eq_norm])
  exact h u ha.le hb

theorem compact_margin {K : Set Plane} (hk : IsCompact K) (ho : K ⊆ openSquare) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, d ≤ depth p := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨u,hu,hm⟩ := hk.exists_isMinOn h continuous_depth.continuousOn
  exact ⟨depth u,depth_iff.mpr (ho hu),fun _ hp => hm hp⟩
end

section
/-! Extension of the quadratic support estimates to both midlines of the slope square. -/

abbrev DualPlane := Plane →L[ℝ] ℝ

variable {p : Plane} {L : DualPlane} {c C d : ℝ}

/-- Eliminate the value at the base slope in order to pass to the limit,
without using continuity of the entropy. -/
def Comparison (p : Plane) (L : DualPlane) (c C : ℝ) : Prop :=
  ∀ q ∈ square, ∀ r ∈ square,
    c * ‖q-p‖^2 - C * ‖r-p‖^2 ≤ tension q - tension r - L (q-r)

theorem Support.comparison (h : Support p L c C) : Comparison p L c C := by
  intro q hq r hr
  refine (sub_le_sub (h _ hq).1 (h _ hr).2).trans_eq ?_
  simp only [map_sub]
  ring

theorem Comparison.support (h : Comparison p L c C) (hp : p ∈ square) :
    Support p L c C := by
  intro q hq
  refine ⟨by simpa using h _ hq _ hp,?_⟩
  have hh := h _ hp _ hq
  simp only [sub_self,norm_zero,map_sub] at hh
  rw [map_sub]
  linarith only [hh]

theorem comparison_closed (c C : ℝ) :
    IsClosed {a : Plane × DualPlane | Comparison a.1 a.2 c C} := by
  simp only [Comparison,ofPred_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun _ =>
    isClosed_iInter fun r => isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

def projected (d c C : ℝ) : Set Plane :=
  Prod.fst '' ((square ×ˢ Metric.closedBall (0 : DualPlane) (2/d)) ∩
    {a | Comparison a.1 a.2 c C})

theorem projected_closed (d c C : ℝ) : IsClosed (projected d c C) := by
  have hs : IsCompact square := isCompact_Icc.prod isCompact_Icc
  exact (((hs.prod (isCompact_closedBall _ _)).inter_right
    (comparison_closed c C)).image continuous_fst).isClosed

theorem Support.slope (h : Support p L c C) (hc : 0 ≤ c) (q : Plane) (hq : q ∈ square) :
    L (q-p) ≤ tension q - tension p :=
  sub_nonneg.mp ((mul_nonneg hc (sq_nonneg _)).trans (h _ hq).1)

theorem Support.mem_projected (h : Support p L c C) (hc : 0 ≤ c) (hd : 0 < d)
    (hm : d ≤ depth p) : p ∈ projected d c C := by
  refine ⟨(p,L),⟨⟨mem_square (depth_iff.mp (hd.trans_le hm)),?_⟩,h.comparison⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact slope_bound hd hm (h.slope hc)

theorem projected_support (h : p ∈ projected d c C) :
    ∃ L : DualPlane, Support p L c C := by
  obtain ⟨⟨p',L⟩,⟨hm,hr⟩,he⟩ := h
  change p' = p at he
  subst p'
  exact ⟨L,Comparison.support hr hm.1⟩

theorem eventually_away (x : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t ≠ 1/2 := by
  by_cases hx : x < 1/2
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with t ht
    linarith [ht.2]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : 0 < t := ht
  linarith

theorem fold_regular (hp : p ∈ openSquare) (hx : p.1 ≠ 1/2) (hy : p.2 ≠ 1/2) :
    fold p ∈ quarter := by
  have h {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (he : x ≠ 1/2) :
      min x (1-x) ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨lt_min hx.1 (sub_pos.mpr hx.2),min_lt_iff.mpr ?_⟩
    exact he.lt_or_gt.imp_right (fun _ => by linarith)
  exact ⟨h hp.1 hx,h hp.2 hy⟩

theorem extend (hd : 0 < d) (hc : 0 < c)
    (h : ∀ u : Plane, d ≤ depth u → fold u ∈ quarter →
      Support u (fderiv ℝ tension u) c C)
    (hm : d < depth p) : ∃ L : DualPlane, Support p L c C := by
  have hl : Tendsto (fun t : ℝ => p + (t,t)) (𝓝[>] 0) (𝓝 p) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa [show ((0,0) : Plane) = 0 from rfl] using (show Continuous (fun t : ℝ => p + (t,t)) by fun_prop).tendsto 0
  apply projected_support (d := d)
  apply (projected_closed d c C).mem_of_tendsto hl
  filter_upwards [((continuous_depth.tendsto p).comp hl).eventually
    (lt_mem_nhds hm),eventually_away p.1,eventually_away p.2] with t hu hx hy
  have hu' : d < depth (p+(t,t)) := hu
  have hf := fold_regular (depth_iff.mp (hd.trans hu')) hx hy
  exact (h _ hu'.le hf).mem_projected hc.le hd hu'.le

theorem Support.hasFDerivAt (h : Support p L c C) (hp : p ∈ openSquare)
    (hc : 0 < c) (hC : 0 < C) : HasFDerivAt tension L p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [ho.eventually_mem hp,Metric.ball_mem_nhds p (div_pos hε hC)] with q hq ht
  have hh := h q (mem_square hq)
  rw [Real.norm_eq_abs,abs_of_nonneg ((mul_nonneg hc.le (sq_nonneg _)).trans hh.1)]
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hC] at ht
  apply hh.2.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (norm_nonneg _)

/-- Uniform tangent bounds on the whole interior, including the midlines. -/
theorem interior_support (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : Plane, d ≤ depth p →
      DifferentiableAt ℝ tension p ∧ Support p (fderiv ℝ tension p) c C := by
  obtain ⟨c,C,hc,hC,h⟩ := support_regular (half_pos hd)
  refine ⟨c,C,hc,hC,?_⟩
  intro p hm
  obtain ⟨L,hs⟩ := extend (C := C) (half_pos hd) hc (fun u hu hf => (h u hu hf).2)
    ((half_lt_self hd).trans_le hm)
  have ht := hs.hasFDerivAt (depth_iff.mp (hd.trans_le hm)) hc hC
  exact ⟨ht.differentiableAt,by rwa [ht.fderiv]⟩
end

end AlternatingHeight.Heat.Tension

end

noncomputable section
/-! Local Lipschitz and strong monotonicity of the gradient, including the midlines. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter
open scoped Topology NNReal

namespace AlternatingHeight.Heat.Tension

variable {p q : Plane} {L M : DualPlane} {c C d : ℝ}

theorem Support.test (h : Support p L c C) (g : Support q M c C)
    (hc : 0 ≤ c) (hp : p ∈ square) (w : Plane) (hw : p+w ∈ square) :
    (M-L) w ≤ C * ‖w‖^2 + C * ‖q-p‖^2 := by
  have hu := (h _ hw).2
  rw [add_sub_cancel_left] at hu
  have hv := (g _ hp).2
  rw [norm_sub_rev p q] at hv
  have hl := g.slope hc _ hw
  rw [show p+w-q = w+(p-q) by abel,map_add] at hl
  rw [sub_apply]
  linarith only [hu,hv,hl]

theorem Support.near (h : Support p L c C) (g : Support q M c C)
    (hc : 0 < c) (hC : 0 < C) (hp : 0 < depth p) (hn : 2*‖q-p‖ ≤ depth p) :
    ‖M - L‖ ≤ 2*C * ‖q-p‖ := by
  have he (w : Plane) (hw : ‖w‖ = ‖q-p‖) : (M-L) w ≤ 2*C*‖q-p‖^2 := by
    have hz := (depth_shift hp (show 2*‖w‖ ≤ depth p by rwa [hw])).1
    have hh := h.test g hc.le (mem_square (depth_iff.mp hp)) w hz
    rw [hw] at hh
    linarith only [hh]
  by_cases hpq : q = p
  · subst q
    rw [← (h.hasFDerivAt (depth_iff.mp hp) hc hC).fderiv,
      ← (g.hasFDerivAt (depth_iff.mp hp) hc hC).fderiv,sub_self,norm_zero]
    positivity
  have hnq := norm_sub_pos_iff.mpr hpq
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hv' := norm_pos_iff.mpr hv
  let t := ‖q-p‖/‖v‖
  have ht : 0 < t := div_pos hnq hv'
  have hw : ‖t • v‖ = ‖q-p‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ _ hv'.ne'
  have hu : t*‖(M-L) v‖ ≤ 2*C*‖q-p‖^2 := by
    rw [Real.norm_eq_abs,← abs_of_pos ht,← abs_mul,← smul_eq_mul,← map_smul,abs_le]
    exact ⟨neg_le.mp (by simpa only [map_neg] using he (-(t • v)) (by simpa using hw)),he _ hw⟩
  unfold t at hu
  field_simp at hu ⊢
  linarith only [hu]

theorem Support.lipschitz (h : Support p L c C) (g : Support q M c C)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (hp : d ≤ depth p) (hq : d ≤ depth q) :
    ‖M - L‖ ≤ max (2*C) (8/d^2) * ‖q-p‖ := by
  rcases le_total (2*‖q-p‖) d with hn|hn
  · exact (h.near g hc hC (hd.trans_le hp) (hn.trans hp)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (slope_bound hd hq (g.slope hc.le))
    (slope_bound hd hp (h.slope hc.le))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  field_simp
  linarith only [hn]

theorem interior_gradient (hd : 0 < d) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ tension) {p | d ≤ depth p} := by
  obtain ⟨c,C,hc,hC,h⟩ := interior_support hd
  refine ⟨⟨max (2*C) (8/d^2),by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro q hq p hp
  rw [dist_eq_norm,dist_eq_norm]
  exact (h p hp).2.lipschitz (h q hq).2 hc hC hd hp hq

theorem interior_C1 (hp : p ∈ openSquare) : ContDiffAt ℝ 1 tension p := by
  have hd := depth_iff.mpr hp
  obtain ⟨K,hK⟩ := interior_gradient (half_pos hd)
  obtain ⟨c,C,_,_,h⟩ := interior_support (half_pos hd)
  have hm : {u | depth p/2 ≤ depth u} ∈ 𝓝 p :=
    ((continuous_depth.tendsto p).eventually (lt_mem_nhds (half_lt_self hd))).mono
      fun _ hu => hu.le
  exact contDiffAt_one_iff.mpr
    ⟨_,_,hm,hK.continuousOn,fun u hu => (h u hu).1.hasFDerivAt⟩

end AlternatingHeight.Heat.Tension

end

noncomputable section
/-! Transfer seam limits to arbitrary sign choices by reflecting the
symmetric second difference of the entropy. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Tension

private def signChoice (b : Bool) (x : ℝ) := if b then -x else x

private def twist (b : Bool × Bool) (v : Plane) : Plane :=
  (signChoice b.1 v.1, signChoice b.2 v.2)

private theorem min_line {x : ℝ} (hx : min x (1-x) < 1/2) (v : ℝ) :
    ∃ b : Bool, ∀ᶠ t in 𝓝 (0:ℝ),
      min (x+t*v) (1-(x+t*v)) = min x (1-x) + t * signChoice b v := by
  have hc : Tendsto (fun t : ℝ => x+t*v) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const v).const_add x
  rcases min_lt_iff.mp hx with h|h
  · refine ⟨false,?_⟩
    filter_upwards [hc.eventually_lt_const h] with t ht
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    rfl
  · refine ⟨true,?_⟩
    filter_upwards [hc.eventually_const_lt (show 1/2 < x by linarith)] with t ht
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    simp [signChoice]
    ring

variable {p : Plane}

private theorem entropy_line (hp : p ∈ openSquare) (hf : fold p ∈ quarter) (v : Plane) :
    ∃ b : Bool × Bool, ∀ᶠ t in 𝓝 (0:ℝ),
      entropy (p + t • v) = entropy (fold p + t • twist b v) := by
  obtain ⟨a,ha⟩ := min_line (x := p.1) hf.1.2 v.1
  obtain ⟨b,hb⟩ := min_line (x := p.2) hf.2.2 v.2
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).smul_const v).const_add p
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  refine ⟨(a,b),?_⟩
  filter_upwards [ha,hb,ht.eventually (ho.eventually_mem hp)] with t ha hb hu
  rw [← (fold_box (mem_square hu)).2]
  exact congrArg entropy (Prod.ext ha hb)

private def symmetric (p v : Plane) (t : ℝ) :=
  (2 * entropy p - entropy (p + t • v) - entropy (p + (-t) • v)) / t^2

private theorem symmetric_limit (hp : ContDiffAt ℝ 2 entropy p) (v : Plane) :
    Tendsto (symmetric p v) (𝓝[≠] 0) (𝓝 (energyAt p v)) := by
  have h := ((scaled_limit hp v).add (scaled_limit hp (-v))).div_const 2
  rw [show energyAt p (-v) = energyAt p v by simp [energyAt],add_self_div_two] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [scaledGap, gap, symmetric, add_sub_cancel_left, smul_neg, neg_smul, map_neg]
  ring

private theorem folded_energy (hp : p ∈ openSquare) (hf : fold p ∈ quarter) (v : Plane) :
    ∃ b : Bool × Bool, energyAt p v = energyAt (fold p) (twist b v) := by
  obtain ⟨b,hb⟩ := entropy_line hp hf v
  obtain ⟨A,ha,h⟩ := quarter_estimates
  obtain ⟨_,_,ht⟩ := depth_estimates
  have h₁ := symmetric_limit (all_bounds ha h hp hf).1 v
  have h₂ := symmetric_limit (ht _ hf).1 (twist b v)
  refine ⟨b,tendsto_nhds_unique (h₁.congr' ?_) h₂⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hb,hn.eventually hb] with t ht ht'
  simp only [symmetric,ht,ht',(fold_box (mem_square hp)).2]

theorem all_energy_limit (h : ∀ p ∈ openSquare, p.1 = 1/2 ∨ p.2 = 1/2 →
    ∃ A C : ℝ, ∀ v : Plane, Tendsto (fun q => energyAt (fold q) v)
      (𝓝[{q : Plane | fold q ∈ quarter}] p) (𝓝 (A*v.1^2+C*v.2^2))) :
    ∀ p ∈ openSquare, ∀ v : Plane, ∃ L : ℝ, Tendsto (fun q => energyAt q v)
      (𝓝[{q : Plane | fold q ∈ quarter}] p) (𝓝 L) := by
  intro p hp v
  by_cases hm : p.1 = 1/2 ∨ p.2 = 1/2
  · obtain ⟨A,C,hl⟩ := h p hp hm
    refine ⟨A*v.1^2+C*v.2^2,?_⟩
    intro s hs
    have he : ∀ᶠ q in 𝓝[{q : Plane | fold q ∈ quarter}] p,
        ∀ b : Bool × Bool, energyAt (fold q) (twist b v) ∈ s := by
      apply eventually_all.mpr
      rintro ⟨a,b⟩
      apply hl (twist (a,b) v)
      cases a <;> cases b <;> simpa [twist,signChoice] using hs
    have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
    change ∀ᶠ q in 𝓝[{q : Plane | fold q ∈ quarter}] p, energyAt q v ∈ s
    filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp)]
      with q he hq hq'
    obtain ⟨b,hb⟩ := folded_energy hq' hq v
    exact hb.symm ▸ he b
  · obtain ⟨A,ha,hA⟩ := quarter_estimates
    obtain ⟨h₁,h₂⟩ := not_or.mp hm
    have hc := (all_bounds ha hA hp (fold_regular hp h₁ h₂)).1
    have hc' : ContinuousAt (fun q => energyAt q v) p :=
      ((((hc.fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)).clm_apply
        continuousAt_const).clm_apply continuousAt_const).neg
    exact ⟨_,hc'.tendsto.mono_left nhdsWithin_le_nhds⟩

end AlternatingHeight.Heat.Tension

end

noncomputable section
open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Set Filter
open scoped Topology
namespace AlternatingHeight.Heat.Tension

section
/-! Polarization recovers the operator limit on approach through the
four open quarters. Relative continuity on this dense set then extends. -/

variable {p : Plane}

def regularSlopes : Set Plane := {q | fold q ∈ quarter}

theorem regular_neBot (hp : p ∈ openSquare) : (𝓝[regularSlopes] p).NeBot := by
  have hl : Tendsto (fun t : ℝ => p + (t,t)) (𝓝[>] 0) (𝓝 p) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa [show ((0,0) : Plane) = 0 from rfl] using
      (show Continuous (fun t : ℝ => p + (t,t)) by fun_prop).tendsto 0
  have he : Tendsto (fun t : ℝ => p + (t,t)) (𝓝[>] 0) (𝓝[regularSlopes] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl,?_⟩
    filter_upwards [hl.eventually ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem hp),
      eventually_away p.1,eventually_away p.2] with t hu hx hy
    exact fold_regular hu hx hy
  exact he.neBot

theorem continuous_of_regular {Y : Type*} [MetricSpace Y] {F : Plane → Y}
    (h : ∀ q ∈ openSquare, Tendsto F (𝓝[regularSlopes] q) (𝓝 (F q)))
    (hp : p ∈ openSquare) : ContinuousAt F p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (h _ hp) _ (half_pos hε))
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).eventually_mem hp,ht.eventually_nhds] with q hq hh
  have := regular_neBot hq
  have hu := (h _ hq).dist (tendsto_const_nhds (x := F p))
  exact lt_of_le_of_lt (le_of_tendsto hu
    ((eventually_nhdsWithin_iff.mpr hh).mono fun _ he => he.le)) (half_lt_self hε)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem limit_linear {L : Plane → Plane →L[ℝ] Y} {l : Filter Plane}
    (h : ∀ v : Plane, ∃ y, Tendsto (fun q => L q v) l (𝓝 y)) :
    ∃ T, Tendsto L l (𝓝 T) := by
  obtain ⟨x,hx⟩ := h (1,0)
  obtain ⟨y,hy⟩ := h (0,1)
  let A := ContinuousLinearMap.smulRightL ℝ Plane Y (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B := ContinuousLinearMap.smulRightL ℝ Plane Y (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨A x + B y, ?_⟩
  apply (((A.continuous.tendsto x).comp hx).add ((B.continuous.tendsto y).comp hy)).congr'
  filter_upwards with q
  apply ContinuousLinearMap.ext
  intro v
  change v.1 • L q (1,0) + v.2 • L q (0,1) = L q v
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem regular_C2 (hp : p ∈ openSquare) (hf : p ∈ regularSlopes) :
    ContDiffAt ℝ 2 tension p := by
  obtain ⟨r,c,C,hr,_,_,h⟩ := local_bounds hp hf
  exact (h p (by simpa using hr)).1

theorem hessian_limit (hp : p ∈ openSquare) (h : ∀ v : Plane, ∃ C : ℝ,
    Tendsto (fun q => energyAt q v) (𝓝[regularSlopes] p) (𝓝 C)) :
    ∃ A, Tendsto (fderiv ℝ (fderiv ℝ tension)) (𝓝[regularSlopes] p) (𝓝 A) := by
  apply limit_linear
  intro u
  apply limit_linear
  intro v
  obtain ⟨a,ha⟩ := h (u+v)
  obtain ⟨b,hb⟩ := h u
  obtain ⟨c,hc⟩ := h v
  refine ⟨(a-b-c)/2,?_⟩
  apply (((ha.sub hb).sub hc).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)] with q hq hq'
  have hs := (regular_C2 hq' hq).isSymmSndFDerivAt (by simp) u v
  simp only [← hessian_eq,map_add,add_apply,hs]
  ring
end

section
/-! A short segment from a regular slope to a fixed interior point
stays off both midlines up to its last endpoint. This suffices to
differentiate across the midlines by the one-variable mean value bound. -/

variable {p q : Plane} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Plane → Y} {A : Plane →L[ℝ] Y}

private theorem axis (x : ℝ) : ∀ᶠ y in 𝓝 x, min y (1-y) < 1/2 →
    ∀ t ∈ Ico (0:ℝ) 1, y + t*(x-y) ≠ 1/2 := by
  rcases lt_trichotomy x (1/2) with h|h|h
  · filter_upwards [gt_mem_nhds h] with y hy _ t ht
    apply ne_of_lt
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hy),
      mul_nonneg ht.1 (sub_pos.mpr h).le]
  · subst x
    filter_upwards with y hy t ht he
    have hz : (1-t)*(y-1/2) = 0 := by linarith
    have := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr ht.2).ne'
    rcases min_lt_iff.mp hy with h|h <;> linarith
  filter_upwards [lt_mem_nhds h] with y hy _ t ht
  apply ne_of_gt
  linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hy),
    mul_nonneg ht.1 (sub_pos.mpr h).le]

private theorem segment_bound {ε : ℝ}
    (hc : ∀ u ∈ openSquare, ContinuousAt F u)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, q + t • (p-q) ∈ openSquare)
    (hd : ∀ t ∈ Ico (0:ℝ) 1, DifferentiableAt ℝ F (q+t • (p-q)) ∧
        ‖fderiv ℝ F (q+t • (p-q)) - A‖ ≤ ε) :
    ‖F q - F p - A (q-p)‖ ≤ ε * ‖q-p‖ := by
  let z (t : ℝ) := q + t • (p-q)
  let g (t : ℝ) := F (z t) - A (z t)
  let g' (t : ℝ) := (fderiv ℝ F (z t) - A) (p-q)
  have hz (t) : HasDerivAt z (p-q) t := by
    simpa [z] using (((hasDerivAt_id' t).smul_const (p-q)).const_add q)
  have hg : ContinuousOn g (Icc 0 1) := by
    intro t ht
    have hv : ContinuousAt F (z t) := hc _ (hs _ ht)
    exact ((hv.comp (hz t).continuousAt).sub
      (A.continuous.continuousAt.comp (hz t).continuousAt)).continuousWithinAt
  have he (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g (g' t) (Ici t) t := by
    have hv : DifferentiableAt ℝ F (z t) := (hd _ ht).1
    exact ((hv.hasFDerivAt.sub A.hasFDerivAt).comp_hasDerivAt t (hz t)).hasDerivWithinAt
  have hb (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖g' t‖ ≤ ε * ‖p-q‖ :=
    (fderiv ℝ F (z t) - A).le_of_opNorm_le (hd _ ht).2 (p-q)
  have H := norm_image_sub_le_of_norm_deriv_right_le_segment hg he hb 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [g,z,one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,mul_one] at H
  rw [norm_sub_rev,norm_sub_rev p q] at H
  rw [map_sub,show F q - F p - (A q-A p) = F q - A q - (F p - A p) by abel]
  exact H

private theorem regular_bound (hp : p ∈ openSquare) (hc : ∀ u ∈ openSquare, ContinuousAt F u)
    (hd : ∀ u ∈ openSquare, u ∈ regularSlopes → DifferentiableAt ℝ F u)
    (h : Tendsto (fderiv ℝ F) (𝓝[regularSlopes] p) (𝓝 A)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[regularSlopes] p, ‖F q - F p - A (q-p)‖ ≤ ε * ‖q-p‖ := by
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp ((ho.eventually_mem hp).and
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h ε hε)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds p hr,
    (continuous_fst.tendsto p).eventually (axis p.1),
    (continuous_snd.tendsto p).eventually (axis p.2)] with q hq hx hy hreg
  have hb (t) (ht : t ∈ Icc (0:ℝ) 1) : dist (q+t • (p-q)) p < r := by
    rw [dist_eq_norm,show q+t • (p-q)-p = (1-t) • (q-p) by module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [Metric.mem_ball,dist_eq_norm] at hq
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)) hq
  refine segment_bound hc (fun t ht => (hu (hb t ht)).1) ?_
  intro t ht
  obtain ⟨hp',hw⟩ := hu (hb t ⟨ht.1,ht.2.le⟩)
  have hr' : q+t • (p-q) ∈ regularSlopes :=
    fold_regular hp' (hx hreg.1.2 t ht) (hy hreg.2.2 t ht)
  exact ⟨hd _ hp' hr',by rw [← dist_eq_norm]; exact (hw hr').le⟩

theorem hasFDerivAt_of_regular (hp : p ∈ openSquare)
    (hc : ∀ u ∈ openSquare, ContinuousAt F u)
    (hd : ∀ u ∈ openSquare, u ∈ regularSlopes → DifferentiableAt ℝ F u)
    (h : Tendsto (fderiv ℝ F) (𝓝[regularSlopes] p) (𝓝 A)) : HasFDerivAt F A p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := eventually_nhdsWithin_iff.mp (regular_bound hp hc hd h hε)
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).eventually_mem hp,
    ht.eventually_nhds] with q hq hh
  have := regular_neBot hq
  have h₁ : ContinuousAt (fun z => ‖F z - F p - A (z-p)‖) q :=
    (((hc q hq).sub continuousAt_const).sub
      (A.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))).norm
  have h₂ : ContinuousAt (fun z => ε * ‖z-p‖) q := by fun_prop
  exact le_of_tendsto_of_tendsto h₁.continuousWithinAt h₂.continuousWithinAt
    (eventually_nhdsWithin_iff.mpr hh)

theorem contDiffAt_one_of_regular (hc : ∀ u ∈ openSquare, ContinuousAt F u)
    (hd : ∀ u ∈ openSquare, u ∈ regularSlopes → DifferentiableAt ℝ F u)
    (h : ∀ u ∈ openSquare, ∃ A, Tendsto (fderiv ℝ F) (𝓝[regularSlopes] u) (𝓝 A))
    (hp : p ∈ openSquare) : ContDiffAt ℝ 1 F p := by
  have he (u) (hu : u ∈ openSquare) :
      HasFDerivAt F (fderiv ℝ F u) u ∧
      Tendsto (fderiv ℝ F) (𝓝[regularSlopes] u) (𝓝 (fderiv ℝ F u)) := by
    obtain ⟨A,hA⟩ := h u hu
    have h' := hasFDerivAt_of_regular hu hc hd hA
    rw [h'.fderiv]
    exact ⟨h',hA⟩
  refine contDiffAt_one_iff.mpr ⟨fderiv ℝ F,openSquare,
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp,?_,fun u hu => (he u hu).1⟩
  exact fun _ hu => (continuous_of_regular (fun u h => (he u h).2) hu).continuousWithinAt

theorem interior_C2_of_limits (h : ∀ u : Plane, u ∈ openSquare → ∀ v : Plane, ∃ C : ℝ,
    Tendsto (fun q => energyAt q v) (𝓝[{q : Plane | fold q ∈ quarter}] u) (𝓝 C))
    (hp : p ∈ openSquare) : ContDiffAt ℝ 2 tension p := by
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨fderiv ℝ tension,
    ⟨openSquare,(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp,
      fun _ hu => ((interior_C1 hu).differentiableAt one_ne_zero).hasFDerivAt⟩,?_⟩
  refine contDiffAt_one_of_regular ?_ ?_ (fun u hu => hessian_limit hu (h u hu)) hp
  · intro u hu
    exact ((interior_C1 hu).fderiv_right (m := 0) (by simp)).continuousAt
  intro u hu hr
  exact ((regular_C2 hu hr).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
end

end AlternatingHeight.Heat.Tension
