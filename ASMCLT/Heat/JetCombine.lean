module

public import ASMCLT.Heat.JetCylinder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Algebra.Field.Periodic

@[expose] public section

noncomputable section
/-! Weak angular boundary measures determine both the values and
angular derivatives of each fixed smoothing kernel at the rim. -/

open MeasureTheory Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {u : Scalar} {k : ℝ → ℝ} {x y r : ℝ} {S : Set ℝ}

theorem level_cont (hu : AnalyticOnNhd ℝ u cylinder) (hy : 0 < y) :
    Continuous fun x => u (x,y) :=
  continuous_iff_continuousAt.mpr fun x => (hu (x,y) hy).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl

theorem dx_analytic (hu : AnalyticOnNhd ℝ u cylinder) : AnalyticOnNhd ℝ (dx u) cylinder :=
  fun z hz => ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Point)).analyticAt _).comp (hu z hz).fderiv

theorem angular_ibp (hk : Kernel k r) (hu : AnalyticOnNhd ℝ u cylinder)
    (hy : 0 < y) (x : ℝ) :
    dx (blur k r u) (x,y) = -blur (deriv k) r u (x,y) := by
  have h : -r ≤ r := neg_le_self hk.radius.le
  have hd (t : ℝ) : HasDerivAt (fun t => u (x+t,y)) (dx u (x+t,y)) t := by
    simpa [Function.comp_def] using
      (deriv_x (hu (x+t,y) hy).differentiableAt).comp t ((hasDerivAt_id' t).const_add x)
  have hc := (level_cont hu hy).comp (continuous_const.add continuous_id : Continuous fun t => x+t)
  have hg := (level_cont (dx_analytic hu) hy).comp
    (continuous_const.add continuous_id : Continuous fun t => x+t)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -r) (b := r) hk.smooth.continuous.continuousOn hc.continuousOn
    (fun t _ => (hk.smooth.differentiable (by decide) t).hasDerivAt)
    (fun t _ => hd t) (hk.smooth.continuous_deriv_one.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    hk.outside r (le_abs_self _),hk.outside (-r) (by simpa using le_abs_self r)] at hi
  rw [dx,blur_d hk.smooth.continuous hu (show (x,y) ∈ cylinder from hy)]
  simpa [blur,dx,Function.comp_def] using hi

theorem translate (hk : ∀ t, r ≤ |t| → k t = 0)
    (hs : Icc (x-r) (x+r) ⊆ S) (u : Scalar) (y : ℝ) :
    blur k r u (x,y) = ∫ t in S, k (t-x) * u (t,y) := by
  have hz (t : ℝ) (ht : t ∉ Icc (-r) r) : k t • u ((x,y)+(t,0)) = 0 := by
    rw [hk t (le_of_not_ge fun h => ht (abs_le.mp h)),zero_smul]
  have hw (t : ℝ) (ht : t ∉ S) : k (t-x) * u (t,y) = 0 := by
    have hx : r ≤ |t-x| := le_of_not_ge fun h =>
      ht (hs ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩)
    rw [hk _ hx,zero_mul]
  rw [blur,setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hw,
    ← integral_add_left_eq_self (μ := volume) (fun t => k (t-x)*u (t,y)) x]
  simp [Prod.mk_add_mk]

structure WeakRim (u : Scalar) (S : Set ℝ) (L : (ℝ → ℝ) → ℝ) : Prop where
  compact : IsCompact S
  total : ∃ M, ∀ᶠ y in 𝓝[>] (0:ℝ), (∫ t in S, |u (t,y)|) ≤ M
  trace : ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun y => ∫ t in S, f t * u (t,y)) (𝓝[>] 0) (𝓝 (L f))

variable {L : (ℝ → ℝ) → ℝ}

theorem WeakRim.joint (h : WeakRim u S L) (hu : AnalyticOnNhd ℝ u cylinder)
    (hk : Continuous k) (x : ℝ) :
    Tendsto (fun p : Point => ∫ t in S, k (t-p.2) * u (t,p.1))
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (L fun t => k (t-x))) := by
  obtain ⟨M,hM⟩ := h.total
  have h₁ := (h.trace (fun t => k (t-x)) (hk.comp (continuous_id.sub continuous_const))).comp
    (tendsto_fst : Tendsto Prod.fst (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝[>] (0:ℝ)))
  rw [Metric.tendsto_nhds] at h₁ ⊢
  intro ε hε
  let δ := (ε/2)/(|M|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ b in 𝓝 x, ∀ t ∈ S, |k (t-b) - k (t-x)| < δ := by
    apply h.compact.eventually_forall_of_forall_eventually
    intro t _
    exact (show Continuous (fun p : Point => |k (p.2-p.1) - k (p.2-x)|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  have hi : ∀ᶠ p : Point in 𝓝[>] 0 ×ˢ 𝓝 x, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [h₁ _ (half_pos hε),hi,tendsto_snd.eventually he,tendsto_fst.eventually hM]
    with p hp hy hb hm
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt ?_ hp).trans_le (add_halves ε).le)
  rw [Real.dist_eq]
  change |(∫ t in S, k (t-p.2) * u (t,p.1)) - ∫ t in S, k (t-x) * u (t,p.1)| ≤ ε/2
  have hc := level_cont hu hy
  have hg (b : ℝ) : IntegrableOn (fun t => k (t-b) * u (t,p.1)) S :=
    ((hk.comp (continuous_id.sub continuous_const)).mul hc).continuousOn.integrableOn_compact h.compact
  rw [← integral_sub (hg _) (hg _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hc.abs.continuousOn.integrableOn_compact h.compact).const_mul δ) ?_).trans ?_
  · filter_upwards [ae_restrict_mem h.compact.measurableSet] with t ht
    rw [← sub_mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb t ht).le (abs_nonneg _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hm.trans ((le_abs_self M).trans (le_add_of_nonneg_right
    zero_le_one))) hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem WeakRim.limits (h : WeakRim u S L) (hu : AnalyticOnNhd ℝ u cylinder)
    (hk : Kernel k r) {x : ℝ} (hs : ∀ᶠ z in 𝓝 x, Icc (z-r) (z+r) ⊆ S) :
    Tendsto (fun p : Point => blur k r u (p.2,p.1))
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (L fun t => k (t-x))) ∧
    Tendsto (fun p : Point => dx (blur k r u) (p.2,p.1))
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (-L fun t => deriv k (t-x))) := by
  constructor
  · exact (h.joint hu hk.smooth.continuous x).congr' ((tendsto_snd.eventually hs).mono
      fun p hp => (translate hk.outside hp u p.1).symm)
  apply (h.joint hu hk.smooth.continuous_deriv_one x).neg.congr'
  have hi : ∀ᶠ p : Point in 𝓝[>] 0 ×ˢ 𝓝 x, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [tendsto_snd.eventually hs,hi] with p hp hy
  rw [angular_ibp hk hu hy,translate (fun t ht => (hk.support ht).2) hp]

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
open Set Filter
open scoped Topology
namespace AlternatingHeight.Heat.Effective.Rigid.Jet

section
/-! One possibly positive contact atom and a nonpositive remainder
give a single rise and fall at every small positive transition band.
No information about derivatives of the original rim density is used. -/

structure Peak (L : (ℝ → ℝ) → ℝ) (c A D : ℝ) : Prop where
  gap : 0 < D
  localize : ∀ f, (∀ t, D ≤ |t-c| → f t = 0) → L f = A * f c
  rest : ∀ f, (∀ t, 0 ≤ f t) → f c = 0 → L f ≤ 0

variable {L : (ℝ → ℝ) → ℝ} {c A D r a b x : ℝ} {p : Gate} {k : ℝ → ℝ}

theorem Peak.sign (h : Peak L c A D) (hk : Kernel k r) (hr : 2*r ≤ D)
    (hh : 0 < A → 2*r*p.hi < A) (hp : 0 < p.lo)
    (hb : (L fun t => k (t-x)) ∈ Icc p.lo p.hi) :
    (x ≤ c → 0 < -(L fun t => deriv k (t-x))) ∧
    (c ≤ x → -(L fun t => deriv k (t-x)) < 0) := by
  have hl := hp.trans_le hb.1
  have ht : |c-x| < r := lt_of_not_ge fun hx =>
    hl.not_ge (h.rest _ (fun _ => hk.nonneg _) (hk.outside _ hx))
  have he (t : ℝ) (hy : D ≤ |t-c|) : r ≤ |t-x| := by
    have := abs_sub_le t x c
    rw [abs_sub_comm x c] at this
    linarith
  rw [h.localize _ (fun t hy => hk.outside _ (he t hy))] at hb hl
  have ha : 0 < A := lt_of_not_ge fun hn =>
    hl.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (hk.nonneg _))
  have hn : c ≠ x := by
    intro hcx
    rw [hcx,sub_self] at hb
    linarith only [mul_le_mul_of_nonneg_left hk.peak ha.le, hh ha,
      mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 2*r by linarith [hk.radius])]
  rw [h.localize _ (fun t hy => (hk.support (he t hy)).2)]
  exact ⟨fun hx => neg_pos.mpr (mul_neg_of_pos_of_neg ha
    (hk.right _ ht (sub_pos.mpr (hx.lt_of_ne hn.symm)))),
    fun hx => neg_neg_of_pos (mul_pos ha (hk.left _ ht (sub_neg.mpr (hx.lt_of_ne hn))))⟩

private theorem band_eventually {α : Type} {l : Filter α} {f : α → ℝ} {x : ℝ} {P : α → Prop}
    (hf : Tendsto f l (𝓝 x))
    (h : x ∈ Icc p.lo p.hi → ∀ᶠ t in l, P t) :
    ∀ᶠ t in l, p.band (f t) → P t := by
  by_cases hx : x ∈ Icc p.lo p.hi
  · exact (h hx).mono fun _ ht _ => ht
  exact (hf.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)).mono
    fun _ ht hb => False.elim (ht ⟨hb.1.le,hb.2.le⟩)

theorem compact_forall {α : Type} {l : Filter α} {K : Set ℝ} (hk : IsCompact K)
    {P : α → ℝ → Prop} (h : ∀ x ∈ K, ∀ᶠ t in l ×ˢ 𝓝 x, P t.1 t.2) :
    ∀ᶠ y in l, ∀ x ∈ K, P y x := by
  have hp : ∀ᶠ t in l ×ˢ 𝓝ˢ K, P t.1 t.2 := hk.mem_prod_nhdsSet_of_forall h
  exact hp.curry.mono fun _ hy => hy.self_of_nhdsSet

theorem WeakRim.rim {u : Scalar} (h : WeakRim u (Icc (a-D) (b+D)) L)
    (hu : AnalyticOnNhd ℝ u cylinder) (hc : c ∈ Icc a b) (hl : Peak L c A D)
    (hk : Kernel k r) (hr : 2*r ≤ D)
    (hh : 0 < A → 2*r*p.hi < A) (hp : 0 < p.lo) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      (∀ x ∈ Icc a c, p.band (blur k r u (x,y)) → 0 ≤ dx (blur k r u) (x,y)) ∧
      (∀ x ∈ Icc c b, p.band (blur k r u (x,y)) → dx (blur k r u) (x,y) ≤ 0) := by
  have hs (x : ℝ) (hx : x ∈ Icc a b) :
      ∀ᶠ z in 𝓝 x, Icc (z-r) (z+r) ⊆ Icc (a-D) (b+D) := by
    filter_upwards [Ioo_mem_nhds (show a-D+r < x by linarith [hx.1,hk.radius])
      (show x < b+D-r by linarith [hx.2,hk.radius])] with t ht
    exact Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
  apply Eventually.and
  · apply compact_forall isCompact_Icc
    intro x hx
    obtain ⟨hv,hd⟩ := h.limits hu hk (hs x ⟨hx.1,hx.2.trans hc.2⟩)
    exact band_eventually hv fun hb =>
      (hd.eventually (lt_mem_nhds ((hl.sign hk hr hh hp hb).1 hx.2))).mono fun _ ht => ht.le
  apply compact_forall isCompact_Icc
  intro x hx
  obtain ⟨hv,hd⟩ := h.limits hu hk (hs x ⟨hc.1.trans hx.1,hx.2⟩)
  exact band_eventually hv fun hb =>
    (hd.eventually (gt_mem_nhds ((hl.sign hk hr hh hp hb).2 hx.1))).mono fun _ ht => ht.le
end

section
/-! Nonconstant solutions with only one potentially positive contact
in a period have no critical zero in that period. -/

variable {u v ρ : Scalar} {a b c A D : ℝ} {z : Point} {L : (ℝ → ℝ) → ℝ}

theorem Stream.admits (s : Stream u v ρ (b-a)) (hz : z ∈ cylinder) (hx : z.1 ∈ Ioo a b)
    (hc : c ∈ Icc a b) (h : WeakRim u (Icc (a-D) (b+D)) L)
    (hl : Peak L c A D) : Admits u v z := by
  have hy : 0 < z.2 := hz
  let S := Ioo a b ×ˢ Ioo (z.2/2) (2*z.2)
  have hs : S ∈ 𝓝 z := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx,by linarith,by linarith⟩
  obtain ⟨M,hm,hm'⟩ := s.center.avoid s.first
  refine ⟨S,hs,M,hm,?_⟩
  intro p hp hp' K hS hk ε hε
  have hK : K ⊆ cylinder := fun _ hx => (half_pos hy).trans (hS hx).2.1
  have hr₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < A → 2*r*p.hi < A := by
    by_cases ha : 0 < A
    · have hh : ∀ᶠ r in 𝓝 (0:ℝ), 2*r*p.hi < A :=
        (show Continuous (fun r : ℝ => 2*r*p.hi) by fun_prop).continuousAt.eventually
          (gt_mem_nhds (by simpa using ha))
      exact (eventually_nhdsWithin_of_eventually_nhds hh).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ ht => (ha ht).elim
  obtain ⟨r,hr,hr',hu,hv⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos hl.gap) :
    ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo (0:ℝ) (D/2)) (hr₁.and
      ((narrow s.first hk hK hε).and (narrow s.second hk hK hε)))).exists
  obtain ⟨k,hk'⟩ := kernel hr.1
  obtain ⟨y,hy',h₁,h₂⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos hy) :
    ∀ᶠ y in 𝓝[>] 0, y ∈ Ioo (0:ℝ) (z.2/2))
      (h.rim s.first hc hl hk' (by linarith [hr.2]) hr' hp)).exists
  obtain ⟨Y,hY,h₃⟩ := ((eventually_gt_atTop (2*z.2)).and (hm' p hp hp' hk')).exists
  let B : Box := ⟨(a,y),(b,Y),hc.1.trans hc.2,by dsimp; linarith [hy'.2]⟩
  have hb : B.carrier ⊆ cylinder := fun _ ht => hy'.1.trans_le ht.1.2
  refine ⟨blur k r u,blur k r v,B,c,?_,fun _ ht => blur_smooth hk'.smooth.continuous
    s.first (hb ht) r,fun _ ht => blur_smooth hk'.smooth.continuous s.second (hb ht) r,
    fun _ ht => s.jac_sign hk' (hb ht),?_,fun t ht => ⟨hu k hk' t ht,hv k hk' t ht⟩⟩
  · intro t ht
    obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := hS ht
    exact ⟨⟨ht₁.le,hy'.2.le.trans ht₃.le⟩,⟨ht₂.le,ht₄.le.trans hY.le⟩⟩
  refine ⟨?_,fun x _ => h₃ x,hc,h₁,h₂⟩
  intro t ht
  have ha : (a,t) ∈ cylinder := hy'.1.trans_le ht.1
  have he : (a,t) + (b-a,0) = (b,t) := by ext <;> simp
  have hw {f : Scalar} (hf : Period f (b-a)) : f (b,t) = f (a,t) := he ▸ hf _ ha
  exact ⟨hw (s.first_period.blur k r),hw (s.second_period.blur k r),
    hw (s.first_period.blur k r).dy_period⟩

theorem cylinder_connected : IsPreconnected cylinder := by
  have h : Convex ℝ cylinder := by
    intro x hx y hy a b ha hb he
    change 0 < a*x.2+b*y.2
    rcases ha.eq_or_lt with hz | hp
    · rw [← hz,show b = 1 by linarith,zero_mul,one_mul,zero_add]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb (le_of_lt hy))
  exact h.isPreconnected

theorem Stream.no_critical (s : Stream u v ρ (b-a)) (hz : z ∈ cylinder) (hx : z.1 ∈ Ioo a b)
    (hc : c ∈ Icc a b) (h : WeakRim u (Icc (a-D) (b+D)) L)
    (hl : Peak L c A D) (hn : ∃ f, Continuous f ∧ L f ≠ 0) (h0 : u z = 0) :
    fderiv ℝ u z ≠ 0 := by
  apply (s.admits hz hx hc h hl).regular (s.first _ hz) (s.second _ hz) (s.radial _ hz)
    (s.pos _ hz) _ _ h0
  · filter_upwards [cylinder_open.mem_nhds hz] with x ht
    exact s.equations x ht
  intro he
  have hzero := s.first.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    cylinder_connected hz he
  obtain ⟨f,hf,hf'⟩ := hn
  apply hf'
  refine tendsto_nhds_unique (h.trace f hf) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hu (x : ℝ) : u (x,y) = 0 := (hzero (show (x,y) ∈ cylinder from hy)).trans h0
  simp [hu]
end

section
/-! The radial current of an analytic solution has an analytic
primitive on the universal cover. A period shift of the primitive
is constant, since its derivative is periodic. -/

structure Conductivity (ρ : Scalar) : Prop where
  analytic : AnalyticOnNhd ℝ ρ cylinder
  pos : ∀ z ∈ cylinder, 0 < ρ z
  radial : ∀ z ∈ cylinder, ∀ t, ρ (z+(t,0)) = ρ z
  bounded : ∃ M, ∀ᶠ y in atTop, ρ (0,y) ≤ M

def Harmonic (ρ u : Scalar) := ∀ z ∈ cylinder, dx (ρ * dx u) z + dy (ρ * dy u) z = 0

variable {u v ρ : Scalar} {z : Point} {P : ℝ}

theorem cylinder_convex : Convex ℝ cylinder := by
  intro x hx y hy a b ha hb he
  change 0 < a*x.2+b*y.2
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz,show b = 1 by linarith,zero_mul,one_mul,zero_add]
    exact hy
  exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb (le_of_lt hy))

private def form (u v : Scalar) (x : Point) : Point →L[ℝ] ℝ :=
  (-v x) • ContinuousLinearMap.fst ℝ ℝ ℝ + u x • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem form_analytic (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) :
    AnalyticAt ℝ (form u v) z :=
  (hv.neg.smul analyticAt_const).add (hu.smul analyticAt_const)

private theorem form_apply (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z)
    (x y : Point) :
    fderiv ℝ (form u v) z x y =
      -(x.1 * dx v z + x.2 * dy v z) * y.1 + (x.1 * dx u z + x.2 * dy u z) * y.2 := by
  have h₁ : HasFDerivAt (form u v) ((-fderiv ℝ v z).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
      + (fderiv ℝ u z).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hv.differentiableAt.hasFDerivAt.neg.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hu.differentiableAt.hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have he (f : Scalar) : fderiv ℝ f z x = x.1 * dx f z + x.2 * dy f z := by
    have hx : x.1 • ((1,0) : Point) + x.2 • ((0,1) : Point) = x := by ext <;> simp
    simpa only [dx,dy,map_add,map_smul,smul_eq_mul] using (congrArg (fderiv ℝ f z) hx).symm
  rw [h₁.fderiv]
  change (-fderiv ℝ v z x) * y.1 + fderiv ℝ u z x * y.2 = _
  rw [he v,he u]

theorem Period.dx_period (h : Period u P) : Period (dx u) P := by
  intro z hz
  have he : (fun x => u (x+(P,0))) =ᶠ[𝓝 z] u := by
    filter_upwards [cylinder_open.mem_nhds hz] with x hx
    exact h x hx
  rw [dx,dx,← fderiv_comp_add_right,he.fderiv_eq]

structure Current (u v ρ : Scalar) (P c : ℝ) : Prop where
  first : AnalyticOnNhd ℝ u cylinder
  second : AnalyticOnNhd ℝ v cylinder
  radial : Conductivity ρ
  period : Period u P
  shift : ∀ z ∈ cylinder, v (z+(P,0)) = v z + c
  equations : ∀ z ∈ cylinder, dy v z = ρ z * dx u z ∧ dx v z = -(ρ z * dy u z)

theorem Harmonic.current (h : Harmonic ρ u) (hr : Conductivity ρ)
    (hu : AnalyticOnNhd ℝ u cylinder) (hp : Period u P) :
    ∃ v c, Current u v ρ P c := by
  let f := ρ * dx u
  let g := ρ * dy u
  have hf : AnalyticOnNhd ℝ f cylinder := fun z hz => (hr.analytic z hz).mul (dx_analytic hu _ hz)
  have hg : AnalyticOnNhd ℝ g cylinder := fun z hz => (hr.analytic z hz).mul
    (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Point)).analyticAt _).comp (hu z hz).fderiv)
  have ha : AnalyticOnNhd ℝ (form f g) cylinder :=
    fun z hz => form_analytic (hf z hz) (hg z hz)
  have hs (z : Point) (hz : z ∈ cylinder) (x y : Point) :
      fderiv ℝ (form f g) z x y = fderiv ℝ (form f g) z y x := by
    rw [form_apply (hf z hz) (hg z hz),form_apply (hf z hz) (hg z hz)]
    have he : dx f z + dy g z = 0 := h z hz
    linear_combination (x.1*y.2-x.2*y.1) * he
  obtain ⟨v,hv⟩ := cylinder_convex.exists_forall_hasFDerivAt_of_fderiv_symmetric cylinder_open
    ha.differentiableOn hs
  have han : AnalyticOnNhd ℝ v cylinder := fun z hz =>
    analytic_primitive (ha z hz) (mem_of_superset (cylinder_open.mem_nhds hz) fun _ ht => hv _ ht)
  have ht (z : Point) (hz : z ∈ cylinder) :
      HasFDerivAt (fun z => v (z+(P,0))) (form f g z) z := by
    apply (hasFDerivAt_comp_add_right _).mpr
    have he := hv _ (shift_mem hz P)
    have hd : form f g (z+(P,0)) = form f g z := by
      simp only [form,f,g,Pi.mul_apply,hr.radial z hz P,hp.dy_period z hz,hp.dx_period z hz]
    rwa [hd] at he
  obtain ⟨c,hc⟩ := cylinder_open.exists_eq_add_of_fderiv_eq cylinder_connected
    (show DifferentiableOn ℝ (fun z => v (z+(P,0))) cylinder from
      fun _ hz => (ht _ hz).differentiableAt.differentiableWithinAt)
    han.differentiableOn (fun z hz => (ht z hz).fderiv.trans (hv z hz).fderiv.symm)
  refine ⟨v,c,hu,han,hr,hp,fun _ hz => hc hz,?_⟩
  intro z hz
  rw [dy,dx,dx,dy,(hv z hz).fderiv]
  simp [form,f,g,dx,dy]
end

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace AlternatingHeight.Heat.Effective.Rigid.Jet

section
/-! A period of the stream is zero. Apply the divergence theorem to
`(v / ρ, u - m)` in unit strips approaching the center. The cap
integrals vanish, but a nonzero period would keep the side flux away
from zero. -/

variable {u v ρ : Scalar} {P c a b : ℝ} (h : Current u v ρ P c)

namespace Current
include h

private theorem quotient (z : Point) (hz : z ∈ cylinder) :
    DifferentiableAt ℝ (v / ρ) z :=
  ((h.second z hz).div (h.radial.analytic z hz) (h.radial.pos z hz).ne').differentiableAt

private theorem divergence (z : Point) (hz : z ∈ cylinder) (m : ℝ) :
    dx (v / ρ) z + dy (fun w => u w - m) z = 0 := by
  rcases z with ⟨x,y⟩
  have hx : HasDerivAt (fun t => (v/ρ) (t,y)) (dx v (x,y) / ρ (x,y)) x := by
    apply ((deriv_x (h.second (x,y) hz).differentiableAt).div_const (ρ (x,y))).congr_of_eventuallyEq
    filter_upwards with t
    have he : ρ (t,y) = ρ (x,y) := by
      simpa [Prod.mk_add_mk] using h.radial.radial _ hz (t-x)
    rw [Pi.div_apply,he]
  have hd := (h.first (x,y) hz).differentiableAt.hasFDerivAt.sub_const m
  rw [(deriv_x (h.quotient _ hz)).unique hx,dy,hd.fderiv,(h.equations _ hz).2]
  change -(ρ (x,y) * dy u (x,y)) / ρ (x,y) + dy u (x,y) = 0
  field_simp [(h.radial.pos _ hz).ne']
  ring

private theorem cap_flux (hp : 0 < P) (ha : 0 < a) (hab : a ≤ b) (m : ℝ) :
    (∫ x in (0:ℝ)..P, u (x,a) - m) - (∫ x in (0:ℝ)..P, u (x,b) - m) =
      (∫ y in a..b, (v / ρ) (P,y)) - (∫ y in a..b, (v / ρ) (0,y)) := by
  let B : Box := ⟨(0,a),(P,b),hp.le,hab⟩
  let g (x : Point) := u x - m
  let F := v / ρ
  have hb : B.carrier ⊆ cylinder := fun _ ht => ha.trans_le ht.1.2
  have hd (z : Point) (hz : z ∈ B.carrier) : DifferentiableAt ℝ g z :=
    (h.first z (hb hz)).differentiableAt.sub_const m
  have hi : Ioo B.a.1 B.b.1 ×ˢ Ioo B.a.2 B.b.2 ⊆ B.carrier :=
    fun _ hx => ⟨⟨hx.1.1.le,hx.2.1.le⟩,⟨hx.1.2.le,hx.2.2.le⟩⟩
  have he : (fun z => fderiv ℝ F z (1,0) + fderiv ℝ g z (0,1)) =ᵐ[volume.restrict B.carrier]
      fun _ => (0:ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz => h.divergence z (hb hz) m
  have hz := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F g _ _ B.a B.b B.le
    (fun z hz => (h.quotient z (hb hz)).continuousAt.continuousWithinAt)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h.quotient z (hb (hi hz))).hasFDerivAt)
    (fun z hz => (hd z (hi hz)).hasFDerivAt)
    ((integrable_zero _ _ _).congr he.symm)
  erw [integral_congr_ae he,integral_zero] at hz
  dsimp only [B,F,g] at hz
  linarith only [hz]

private theorem side_flux (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (v / ρ) (P,y)) - (∫ y in a..b, (v / ρ) (0,y)) =
      c * (∫ y in a..b, (ρ (0,y))⁻¹) := by
  have hi (x : ℝ) : IntervalIntegrable (fun y => (v / ρ) (x,y)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab fun y hy =>
      ((h.quotient (x,y) (ha.trans_le hy.1)).continuousAt.comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  rw [← intervalIntegral.integral_sub (hi _) (hi _),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro y hy
  have hz : ((0,y) : Point) ∈ cylinder := ha.trans_le hy.1
  have hv : v (P,y) = v (0,y) + c := by simpa [Prod.mk_add_mk] using h.shift _ hz
  have hr : ρ (P,y) = ρ (0,y) := by simpa [Prod.mk_add_mk] using h.radial.radial _ hz P
  simp only [Pi.div_apply,hv,hr,div_eq_mul_inv]
  ring

private theorem side_bound {M : ℝ} (ha : 0 < a)
    (hm : ∀ y ≥ a, ρ (0,y) ≤ M) :
    M⁻¹ ≤ (∫ y in a..a+1, (ρ (0,y))⁻¹) := by
  have hab : a ≤ a+1 := by linarith
  have hi : IntervalIntegrable (fun y => (ρ (0,y))⁻¹) volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro y hy
    have hz : ((0,y) : Point) ∈ cylinder := ha.trans_le hy.1
    exact (((h.radial.analytic _ hz).continuousAt.inv₀ (h.radial.pos _ hz).ne').comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have he := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := M⁻¹)) hi fun y hy =>
      inv_anti₀ (h.radial.pos (0,y) (ha.trans_le hy.1)) (hm y hy.1)
  simpa using he

theorem no_period (hp : 0 < P) (hu : Center u) : c = 0 := by
  by_contra hc
  obtain ⟨M,hM⟩ := h.radial.bounded
  obtain ⟨m,hm⟩ := hu
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop 0).and hM).exists
  have hMp := (h.radial.pos (0,q) hq).trans_le hq'
  have h₀ : 0 < |c| * M⁻¹ / (2*P) := by positivity
  obtain ⟨ε,hε,hε'⟩ := exists_between h₀
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (hM.and (hm ε hε)))
  have hab : a ≤ a+1 := by linarith
  have ha' := (ha a le_rfl).1
  have he := (h.cap_flux hp ha' hab m).trans (h.side_flux ha' hab)
  have ht := h.side_bound ha' (fun y hy => (ha y hy).2.1)
  have hb (y : ℝ) (hy : a ≤ y) : |∫ x in (0:ℝ)..P, u (x,y)-m| ≤ ε * P := by
    simpa [Real.norm_eq_abs,abs_of_pos hp] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P)
        (f := fun x => u (x,y)-m) (C := ε) (fun x _ => by
          simpa [Real.norm_eq_abs] using (ha y hy).2.2 x)
  have hj := (abs_sub _ _).trans (add_le_add (hb a le_rfl) (hb _ hab))
  rw [he,abs_mul,abs_of_pos ((inv_pos.mpr hMp).trans_le ht)] at hj
  linarith only [
    (lt_div_iff₀ (by positivity : 0 < 2*P)).mp hε',mul_le_mul_of_nonneg_left ht (abs_nonneg c),hj]

end Current

theorem Harmonic.stream (h : Harmonic ρ u) (hr : Conductivity ρ)
    (hu : AnalyticOnNhd ℝ u cylinder) (hp : Period u P) (hP : 0 < P) (hc : Center u) :
    ∃ v, Stream u v ρ P := by
  obtain ⟨v,c,hv⟩ := h.current hr hu hp
  have he := hv.no_period hP hc
  exact ⟨v,hv.first,hv.second,hr.analytic,hr.pos,hr.radial,hp,
    fun z hz => by rw [hv.shift z hz,he,add_zero],hv.equations,hc⟩

theorem Stream.mass (h : Stream u v ρ P) (hr : Conductivity ρ) (hp : 0 < P)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0:ℝ)..P, u (x,a)) = ∫ x in (0:ℝ)..P, u (x,b) := by
  have hc : Current u v ρ P 0 := ⟨h.first,h.second,hr,h.first_period,
    fun z hz => by rw [h.second_period z hz,add_zero],h.equations⟩
  have he (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) :
      (∫ t in (0:ℝ)..P, u (t,x)) = ∫ t in (0:ℝ)..P, u (t,y) := by
    simpa [sub_eq_zero] using (hc.cap_flux hp hx hy 0).trans (hc.side_flux hx hy)
  rcases le_total a b with hab | hab
  · exact he a b ha hab
  exact (he b a hb hab).symm
end

section
/-! Uniqueness on the cylinder by a cutoff-energy identity.
For periodic conjugates with a constant limit at each end,
a cutoff away from these two values has zero energy. -/

def UniformEnd (u : Scalar) (l : Filter ℝ) (m : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ y in l, ∀ x, |u (x,y)-m| ≤ ε

structure Pair (u v ρ : Scalar) (P : ℝ) : Prop where
  first : ∀ z ∈ cylinder, ContDiffAt ℝ 2 u z
  second : ∀ z ∈ cylinder, ContDiffAt ℝ 2 v z
  pos : ∀ z ∈ cylinder, 0 < ρ z
  first_period : Period u P
  second_period : Period v P
  equations : ∀ z ∈ cylinder, dy v z = ρ z * dx u z ∧ dx v z = -(ρ z * dy u z)

variable {u v ρ : Scalar} {P a b m : ℝ} {q : Point} {g : Gate}

theorem Period.range (h : Period u P) (hp : 0 < P) (a : ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ∃ t ∈ Icc a (a+P), u (t,y) = u (x,y) := by
  have he : Function.Periodic (fun t => u (t,y)) P := fun t => by
    simpa [Prod.mk_add_mk] using h (t,y) hy
  exact show u (x,y) ∈ (fun t => u (t,y)) '' Icc a (a+P) by rw [he.image_Icc hp]; exact ⟨x,rfl⟩

theorem UniformEnd.avoid {l : Filter ℝ} (h : UniformEnd u l m) (hg : m < g.lo ∨ g.hi < m) :
    ∀ᶠ y in l, ∀ x, ¬ g.band (u (x,y)) := by
  rcases hg with hl|hr
  · exact (h _ (sub_pos.mpr hl)).mono fun y hy x hx => by linarith [(abs_le.mp (hy x)).2,hx.1]
  exact (h _ (sub_pos.mpr hr)).mono fun y hy x hx => by linarith [(abs_le.mp (hy x)).1,hx.2]

namespace Pair
variable (h : Pair u v ρ P)
include h

private theorem energy (g : Gate) (hq : q ∈ cylinder) :
    jac (g.step ∘ u) v q = deriv g.step (u q) * ρ q * (dx u q ^ 2 + dy u q ^ 2) := by
  rw [jac,g.xderiv (h.first _ hq),g.yderiv (h.first _ hq),
    (h.equations _ hq).1,(h.equations _ hq).2]
  ring

private theorem flat (hq : q ∈ cylinder) (he : jac (g.step ∘ u) v q = 0) :
    fderiv ℝ (g.step ∘ u) q = 0 := by
  rw [h.energy g hq] at he
  rw [g.step_fderiv (h.first _ hq)]
  rcases mul_eq_zero.mp he with ht|ht
  · rw [(mul_eq_zero.mp ht).resolve_right (h.pos _ hq).ne',zero_smul]
  have hx : fderiv ℝ u q (1,0) = 0 :=
    show dx u q = 0 by nlinarith [sq_nonneg (dy u q)]
  have hy : fderiv ℝ u q (0,1) = 0 :=
    show dy u q = 0 by nlinarith [sq_nonneg (dx u q)]
  have hf : fderiv ℝ u q = 0 := by
    apply ContinuousLinearMap.ext
    intro t
    have hh : t.1 • ((1,0) : Point) + t.2 • ((0,1) : Point) = t := by ext <;> simp
    simpa only [map_add,map_smul,hx,hy,smul_zero,add_zero,zero_apply] using
      (congrArg (fderiv ℝ u q) hh).symm
  rw [hf,smul_zero]

private theorem vanishing (hp : 0 < P) (ha : 0 < a) (ha' : a < q.2)
    (hb : q.2 < b) (h₁ : ∀ x, ¬ g.band (u (x,a))) (h₂ : ∀ x, ¬ g.band (u (x,b))) :
    jac (g.step ∘ u) v q = 0 := by
  let x := q.1-P/2
  let B : Box := ⟨(x,a),(x+P,b),by dsimp; linarith,ha'.le.trans hb.le⟩
  have hs : B.carrier ⊆ cylinder := fun _ hz => ha.trans_le hz.1.2
  have hf := g.cutoff (show Smooth B u from fun _ hz => h.first _ (hs hz))
  have hg : Smooth B v := fun _ hz => h.second _ (hs hz)
  have side : (∫ y in a..b, -(v (x+P,y) * dy (g.step ∘ u) (x+P,y))) =
      ∫ y in a..b, -(v (x,y) * dy (g.step ∘ u) (x,y)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (ha'.le.trans hb.le)]
    intro y hy
    have hx : (x,y) ∈ cylinder := ha.trans_le hy.1
    have ht : Period (g.step ∘ u) P := fun _ hz => congrArg g.step (h.first_period _ hz)
    have he : (x+P,y) = (x,y)+((P,0) : Point) := Prod.ext rfl (add_zero _).symm
    simp only [he,h.second_period _ hx,ht.dy_period _ hx]
  have cap (y : ℝ) (hy : 0 < y) (ht : ∀ t, ¬ g.band (u (t,y))) :
      (∫ t in x..x+P, v (t,y) * dx (g.step ∘ u) (t,y)) = 0 := by
    have hz (t : ℝ) : dx (g.step ∘ u) (t,y) = 0 := by
      rw [g.xderiv (h.first (t,y) hy),not_ne_iff.mp (mt g.band_of_ne (ht t)),zero_mul]
    simp [hz]
  have hi : (∫ t in B.carrier, jac (g.step ∘ u) v t) = 0 := by
    rw [green hf hg]
    dsimp only [B]
    rw [cap a ha h₁,cap b (ha.trans (ha'.trans hb)) h₂,side]
    ring
  have hn : 0 ≤ᵐ[volume.restrict B.carrier] jac (g.step ∘ u) v :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      rw [h.energy g (hs ht)]
      exact mul_nonneg (mul_nonneg (g.slope _) (h.pos _ (hs ht)).le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (jac_integrable hf hg)).mp hi
  have hj : ContinuousOn (jac (g.step ∘ u) v) B.carrier := fun t ht =>
    (((dx_diff (hf t ht)).continuousAt.mul (dy_diff (hg t ht)).continuousAt).sub
    ((dy_diff (hf t ht)).continuousAt.mul (dx_diff (hg t ht)).continuousAt)).continuousWithinAt
  apply Measure.eqOn_open_of_ae_eq (hz.filter_mono (ae_mono (Measure.restrict_mono
    interior_subset le_rfl))) isOpen_interior (hj.mono interior_subset) continuousOn_const
  have hs' : Ioo x (x+P) ×ˢ Ioo a b ⊆ B.carrier :=
    fun _ hx => ⟨⟨hx.1.1.le,hx.2.1.le⟩,⟨hx.1.2.le,hx.2.2.le⟩⟩
  apply interior_maximal hs' (isOpen_Ioo.prod isOpen_Ioo)
  exact ⟨⟨by unfold x; linarith,by unfold x; linarith⟩,ha',hb⟩

private theorem step_fixed (hp : 0 < P) (hr : UniformEnd u (𝓝[>] 0) 0)
    (hc : UniformEnd u atTop m) (hq : q ∈ cylinder)
    (hr' : 0 < g.lo ∨ g.hi < 0) (hc' : m < g.lo ∨ g.hi < m) :
    g.step (u q) = g.step 0 := by
  have hd : DifferentiableOn ℝ (g.step ∘ u) cylinder := fun z hz =>
    ((g.smooth.contDiffAt.comp z (h.first _ hz)).differentiableAt (by decide)).differentiableWithinAt
  have he : EqOn (fderiv ℝ (g.step ∘ u)) 0 cylinder := by
    intro z hz
    have hy : 0 < z.2 := hz
    obtain ⟨a,ha,ha'⟩ := (Eventually.and (show ∀ᶠ a in 𝓝[>] 0, a ∈ Ioo (0:ℝ) z.2 from
      Ioo_mem_nhdsGT hy) (hr.avoid hr')).exists
    obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop z.2).and (hc.avoid hc')).exists
    exact h.flat hz (h.vanishing hp ha.1 ha.2 hb ha' hb')
  have ht : Tendsto (fun y => u (0,y)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (hr _ (half_pos hε)).mono fun _ ht => by
      rw [Real.dist_eq]
      exact (ht 0).trans_lt (half_lt_self hε)
  apply tendsto_nhds_unique _ (g.smooth.continuous.continuousAt.tendsto.comp ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact cylinder_open.is_const_of_fderiv_eq_zero cylinder_connected hd he hq
    (show (0,y) ∈ cylinder from hy)

omit h in
private theorem between (hab : a < b) (m : ℝ) :
    ∃ g : Gate, a < g.lo ∧ g.hi < b ∧ (m < g.lo ∨ g.hi < m) := by
  rcases lt_or_ge m b with hl | hr
  · obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hab hl)
    obtain ⟨t,ht,ht'⟩ := exists_between hs'
    exact ⟨⟨s,t,ht⟩,(max_lt_iff.mp hs).1,ht',Or.inl (max_lt_iff.mp hs).2⟩
  obtain ⟨s,hs,hs'⟩ := exists_between hab
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  exact ⟨⟨s,t,ht⟩,hs,ht',Or.inr (ht'.trans_le hr)⟩

theorem unique (hp : 0 < P) (hr : UniformEnd u (𝓝[>] 0) 0)
    (hc : Center u) (hq : q ∈ cylinder) : u q = 0 := by
  obtain ⟨m,hm⟩ := hc
  rcases lt_trichotomy (u q) 0 with hl|he|hh
  · obtain ⟨g,ha,hb,hg⟩ := between hl m
    have he := h.step_fixed hp hr hm hq (Or.inr hb) hg
    rw [g.low ha.le,g.high hb.le] at he
    exact zero_ne_one he |>.elim
  · exact he
  obtain ⟨g,ha,hb,hg⟩ := between hh m
  have he := h.step_fixed hp hr hm hq (Or.inl ha) hg
  rw [g.high hb.le,g.low ha.le] at he
  exact one_ne_zero he |>.elim

end Pair
end

section
/-! Linear combinations of stream pairs and of weak boundary data. -/

def mix {X : Type} (a b : ℝ) (u v : X → ℝ) (x : X) := a * u x + b * v x

variable {u v U V ρ : Scalar} {P a b : ℝ} {z : Point}

theorem mix_analytic (a b : ℝ) (hu : AnalyticOnNhd ℝ u cylinder)
    (hv : AnalyticOnNhd ℝ v cylinder) : AnalyticOnNhd ℝ (mix a b u v) cylinder :=
  fun z hz => (analyticAt_const.mul (hu z hz)).add (analyticAt_const.mul (hv z hz))

theorem mix_deriv (a b : ℝ) (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) (d : Point) :
    fderiv ℝ (mix a b u v) z d = a * fderiv ℝ u z d + b * fderiv ℝ v z d := by
  have h := (hu.differentiableAt.hasFDerivAt.const_mul a).add
    (hv.differentiableAt.hasFDerivAt.const_mul b)
  change fderiv ℝ ((fun x => a * u x) + fun x => b * v x) z d = _
  rw [h.fderiv]
  rfl

theorem Center.mix (hu : Center u) (hv : Center v) (a b : ℝ) : Center (mix a b u v) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  refine ⟨a*m+b*n,fun ε hε => ?_⟩
  let δ := ε / (|a|+|b|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hm δ hδ,hn δ hδ] with y hy hy' x
  rw [Jet.mix,show a*u (x,y)+b*v (x,y)-(a*m+b*n) = a*(u (x,y)-m)+b*(v (x,y)-n) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have he : (|a|+|b|+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [he,hδ,mul_le_mul_of_nonneg_left (hy x) (abs_nonneg a),
    mul_le_mul_of_nonneg_left (hy' x) (abs_nonneg b)]

theorem Period.mix (h : Period u P) (g : Period v P) (a b : ℝ) : Period (mix a b u v) P :=
  fun z hz => by rw [Jet.mix,Jet.mix,h z hz,g z hz]

theorem Stream.mix (h : Stream u v ρ P) (g : Stream U V ρ P) (a b : ℝ) :
    Stream (mix a b u U) (mix a b v V) ρ P := by
  refine ⟨mix_analytic a b h.first g.first,mix_analytic a b h.second g.second,h.radial,h.pos,
    h.const,h.first_period.mix g.first_period a b,h.second_period.mix g.second_period a b,
    fun z hz => ?_,h.center.mix g.center a b⟩
  have he := h.equations z hz
  have hf := g.equations z hz
  unfold dx dy at *
  simp only [mix_deriv a b (h.first _ hz) (g.first _ hz),
    mix_deriv a b (h.second _ hz) (g.second _ hz),he.1,he.2,hf.1,hf.2]
  constructor <;> ring

variable {S : Set ℝ} {L M : (ℝ → ℝ) → ℝ}

theorem WeakRim.mix (h : WeakRim u S L) (g : WeakRim v S M)
    (hu : AnalyticOnNhd ℝ u cylinder) (hv : AnalyticOnNhd ℝ v cylinder) (a b : ℝ) :
    WeakRim (mix a b u v) S (mix a b L M) := by
  have ht : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  refine ⟨h.compact,?_,?_⟩
  · obtain ⟨A,hA⟩ := h.total
    obtain ⟨B,hB⟩ := g.total
    refine ⟨|a| * A + |b| * B,?_⟩
    filter_upwards [ht,hA,hB] with y hy h₁ h₂
    have ha := ((level_cont hu hy).abs.continuousOn.integrableOn_compact (μ := volume) h.compact).const_mul |a|
    have hb := ((level_cont hv hy).abs.continuousOn.integrableOn_compact (μ := volume) h.compact).const_mul |b|
    have hi := (level_cont (mix_analytic a b hu hv) hy).abs.continuousOn.integrableOn_compact (μ := volume) h.compact
    refine (integral_mono hi (ha.add hb) ?_).trans ?_
    · intro t
      simpa [Jet.mix,abs_mul] using abs_add_le (a * u (t,y)) (b * v (t,y))
    simp only [Pi.add_apply]
    rw [integral_add ha hb,integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg a))
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg b))
  intro f hf
  refine (((h.trace f hf).const_mul a).add ((g.trace f hf).const_mul b)).congr' ?_
  filter_upwards [ht] with y hy
  have ha := ((hf.mul (level_cont hu hy)).continuousOn.integrableOn_compact (μ := volume) h.compact).const_mul a
  have hb := ((hf.mul (level_cont hv hy)).continuousOn.integrableOn_compact (μ := volume) h.compact).const_mul b
  simp only [Pi.mul_apply] at ha hb
  rw [← integral_const_mul,← integral_const_mul,← integral_add ha hb]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Jet.mix]
  ring
end

end AlternatingHeight.Heat.Effective.Rigid.Jet
