module

public import ASMCLT.Heat.JetPullback
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
/-! The stream equations and center control survive averaging with
an arbitrary signed kernel. In particular the second kernel may be
the angular derivative of the first. -/

open Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {u v f g ρ : Scalar} {P r : ℝ} {k : ℝ → ℝ}

theorem Stream.averaged (h : Stream u v ρ P) (hk : Continuous k) (r : ℝ) :
    Pair (blur k r u) (blur k r v) ρ P := by
  refine ⟨fun _ hz => blur_smooth hk h.first hz r,fun _ hz => blur_smooth hk h.second hz r,
    h.pos,h.first_period.blur k r,h.second_period.blur k r,?_⟩
  intro z hz
  have aux {f g : Scalar} {c : ℝ} (he : ∀ t, f (z+(t,0)) = c * g (z+(t,0))) :
      blur k r f z = c * blur k r g z := by
    rw [blur,blur,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [he t,smul_eq_mul,smul_eq_mul,mul_left_comm]
  constructor
  · rw [dx,dy,blur_d hk h.first hz,blur_d hk h.second hz]
    exact aux fun t => (h.equations _ (shift_mem hz t)).1.trans
      (by rw [h.const z hz t]; rfl)
  rw [dx,dy,blur_d hk h.first hz,blur_d hk h.second hz,← neg_mul]
  exact aux fun t => (h.equations _ (shift_mem hz t)).2.trans
    (by rw [h.const z hz t,neg_mul]; rfl)

theorem Pair.add (h : Pair u v ρ P) (j : Pair f g ρ P) :
    Pair (u+f) (v+g) ρ P := by
  refine ⟨fun _ hz => (h.first _ hz).add (j.first _ hz),
    fun _ hz => (h.second _ hz).add (j.second _ hz),h.pos,
    fun z hz => by rw [Pi.add_apply,Pi.add_apply,h.first_period z hz,j.first_period z hz],
    fun z hz => by rw [Pi.add_apply,Pi.add_apply,h.second_period z hz,j.second_period z hz],?_⟩
  intro z hz
  have he := h.equations z hz
  have hf := j.equations z hz
  unfold dx dy at *
  rw [fderiv_add ((h.second _ hz).differentiableAt (by decide))
      ((j.second _ hz).differentiableAt (by decide)),
    fderiv_add ((h.first _ hz).differentiableAt (by decide))
      ((j.first _ hz).differentiableAt (by decide))]
  simp only [add_apply,he.1,he.2,hf.1,hf.2]
  constructor <;> ring

theorem Center.plus (h : Center u) (j : Center f) : Center (u+f) := by
  have he : u+f = Jet.mix 1 1 u f := by funext z; simp [Jet.mix]
  rw [he]
  exact h.mix j _ _

theorem Center.averaged (h : Center u) (hu : AnalyticOnNhd ℝ u cylinder)
    (hk : Continuous k) (r : ℝ) : Center (blur k r u) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨∫ t in Icc (-r) r, k t * m,fun ε hε => ?_⟩
  let M := ∫ t in Icc (-r) r, |k t|
  let δ := ε / (|M|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hi : IntegrableOn k (Icc (-r) r) :=
    hk.continuousOn.integrableOn_compact isCompact_Icc
  filter_upwards [hm δ hδ,eventually_gt_atTop 0] with y hy hy' x
  rw [blur,← integral_sub (blur_int hk hu (show (x,y) ∈ cylinder from hy') r)
    (hi.mul_const m),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.abs.mul_const δ) ?_).trans ?_
  · filter_upwards with t
    rw [smul_eq_mul,← mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Prod.mk_add_mk] using hy (x+t)) (abs_nonneg _)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
open Set Filter
open scoped Topology
namespace AlternatingHeight.Heat.Effective.Rigid.Jet

section
/-! Angular differentiation commutes with the radial stream system.
For a prescribed center limit of a linear combination there is no
need to estimate the derivative at the center separately. -/

variable {P : ℝ} {u v f g ρ : Scalar} {z : Point}

theorem dy_analytic (hu : AnalyticOnNhd ℝ u cylinder) : AnalyticOnNhd ℝ (dy u) cylinder :=
  fun z hz => ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Point)).analyticAt _).comp (hu z hz).fderiv

theorem dx_dy (hu : AnalyticOnNhd ℝ u cylinder) (hz : z ∈ cylinder) :
    dx (dy u) z = dy (dx u) z := by
  have h : ContDiffAt ℝ 2 u z := (hu z hz).contDiffAt
  have hf := (hu z hz).fderiv.differentiableAt
  unfold dx dy
  rw [fderiv_clm_apply hf (differentiableAt_const _),
    fderiv_clm_apply hf (differentiableAt_const _)]
  simpa using (h.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)

structure Conjugate (u v ρ : Scalar) (P : ℝ) : Prop where
  first : AnalyticOnNhd ℝ u cylinder
  second : AnalyticOnNhd ℝ v cylinder
  radial : AnalyticOnNhd ℝ ρ cylinder
  pos : ∀ z ∈ cylinder, 0 < ρ z
  const : ∀ z ∈ cylinder, ∀ t, ρ (z+(t,0)) = ρ z
  first_period : Period u P
  second_period : Period v P
  equations : ∀ z ∈ cylinder, dy v z = ρ z * dx u z ∧ dx v z = -(ρ z * dy u z)

theorem Stream.conjugate (h : Stream u v ρ P) : Conjugate u v ρ P :=
  ⟨h.first,h.second,h.radial,h.pos,h.const,h.first_period,h.second_period,h.equations⟩

theorem Conjugate.stream (h : Conjugate u v ρ P) (hc : Center u) : Stream u v ρ P :=
  ⟨h.first,h.second,h.radial,h.pos,h.const,h.first_period,h.second_period,h.equations,hc⟩

theorem Conjugate.angular (h : Conjugate u v ρ P) : Conjugate (dx u) (dx v) ρ P := by
  refine ⟨dx_analytic h.first,dx_analytic h.second,h.radial,h.pos,h.const,
    h.first_period.dx_period,h.second_period.dx_period,?_⟩
  intro z hz
  have hd : dx ρ z = 0 := by
    rcases z with ⟨x,y⟩
    have he : (fun t => ρ (t,y)) =ᶠ[𝓝 x] fun _ => ρ (x,y) :=
      Eventually.of_forall fun t => by simpa [Prod.mk_add_mk] using h.const _ hz (t-x)
    exact (deriv_x (h.radial _ hz).differentiableAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  have hs : dy v =ᶠ[𝓝 z] ρ * dx u := mem_of_superset (cylinder_open.mem_nhds hz)
    fun x hx => (h.equations x hx).1
  have ht : dx v =ᶠ[𝓝 z] -(ρ * dy u) := mem_of_superset (cylinder_open.mem_nhds hz)
    fun x hx => (h.equations x hx).2
  rw [← dx_dy h.second hz,← dx_dy h.first hz]
  have he (f : Scalar) (hf : AnalyticOnNhd ℝ f cylinder) :
      dx (ρ * f) z = ρ z * dx f z := by
    unfold dx at *
    rw [fderiv_mul (h.radial z hz).differentiableAt (hf z hz).differentiableAt]
    simp [hd]
  rw [← he (dx u) (dx_analytic h.first),← he (dy u) (dy_analytic h.first)]
  unfold dx
  erw [hs.fderiv_eq,ht.fderiv_eq,fderiv_neg]
  exact ⟨rfl,rfl⟩

theorem Conjugate.lin (h : Conjugate u v ρ P) (j : Conjugate f g ρ P) (a b : ℝ) :
    Conjugate (mix a b u f) (mix a b v g) ρ P := by
  refine ⟨mix_analytic a b h.first j.first,mix_analytic a b h.second j.second,h.radial,h.pos,
    h.const,h.first_period.mix j.first_period a b,h.second_period.mix j.second_period a b,
    fun z hz => ?_⟩
  have he := h.equations z hz
  have hf := j.equations z hz
  unfold dx dy at *
  simp only [mix_deriv a b (h.first _ hz) (j.first _ hz),
    mix_deriv a b (h.second _ hz) (j.second _ hz),he.1,he.2,hf.1,hf.2]
  constructor <;> ring

theorem Conjugate.congr (h : Conjugate u v ρ P) (he : EqOn u f cylinder) : Conjugate f v ρ P := by
  have hg (z) (hz : z ∈ cylinder) : u =ᶠ[𝓝 z] f :=
    mem_of_superset (cylinder_open.mem_nhds hz) fun _ hx => he hx
  refine ⟨fun _ hz => (h.first _ hz).congr (hg _ hz),h.second,h.radial,h.pos,h.const,
    fun z hz => ?_,h.second_period,fun z hz => ?_⟩
  · rw [← he (shift_mem hz P),← he hz,h.first_period z hz]
  have hw := h.equations z hz
  unfold dy dx at *
  rwa [← (hg z hz).fderiv_eq]
end

section
/-! A periodic solution and the angular derivative of a second
periodic solution agree when their boundary distributions agree.
Only weak convergence of the original two measures is required. -/

def Match (a b : ℝ) (L M : (ℝ → ℝ) → ℝ) :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → f a = 0 → f b = 0 → L f + M (deriv f) = 0

variable {u v f g ρ : Scalar} {P r a D : ℝ} {k : ℝ → ℝ}
    {L M : (ℝ → ℝ) → ℝ}

private theorem Match.shift (h : Match (a-D) (a+P+D) L M)
    (hk : Kernel k r) (hr : r < D) {x : ℝ} (hx : x ∈ Icc a (a+P)) :
    (L fun t => k (t-x)) + (M fun t => deriv k (t-x)) = 0 := by
  have hd : deriv (fun t => k (t-x)) = fun t => deriv k (t-x) := by
    ext t
    simpa [Function.comp_def] using
      (((hk.smooth.differentiable (by decide) (t-x)).hasDerivAt).comp t
        ((hasDerivAt_id' t).sub_const x)).deriv
  rw [← hd]
  refine h _ (hk.smooth.comp (contDiff_id.sub contDiff_const)) (hk.outside _ ?_) (hk.outside _ ?_)
  · linarith [hx.1,neg_le_abs (a-D-x)]
  linarith [hx.2,le_abs_self (a+P+D-x)]

private theorem joint_blur {S : Set ℝ} {x : ℝ} (h : WeakRim u S L)
    (hu : AnalyticOnNhd ℝ u cylinder) (hk : Continuous k) (hr : ∀ t, r ≤ |t| → k t = 0)
    (hs : ∀ᶠ z in 𝓝 x, Icc (z-r) (z+r) ⊆ S) :
    Tendsto (fun p : Point => blur k r u (p.2,p.1))
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (L fun t => k (t-x))) :=
  (h.joint hu hk x).congr' ((tendsto_snd.eventually hs).mono
      fun p hp => (translate hr hp u p.1).symm)

theorem Match.rim (h : Match (a-D) (a+P+D) L M) (hp : 0 < P)
    (hu : Stream u v ρ P) (hf : Stream f g ρ P)
    (hL : WeakRim u (Icc (a-D) (a+P+D)) L)
    (hM : WeakRim f (Icc (a-D) (a+P+D)) M)
    (hk : Kernel k r) (hr : r < D) :
    UniformEnd (blur k r u + blur (deriv k) r f) (𝓝[>] 0) 0 := by
  intro ε hε
  let U := blur k r u + blur (deriv k) r f
  have ht : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x ∈ Icc a (a+P), |U (x,y)-0| ≤ ε := by
    apply compact_forall isCompact_Icc
    intro x hx
    have hs : ∀ᶠ z in 𝓝 x, Icc (z-r) (z+r) ⊆ Icc (a-D) (a+P+D) := by
      filter_upwards [Ioo_mem_nhds (show a-D+r < x by linarith [hx.1])
        (show x < a+P+D-r by linarith [hx.2])] with t ht
      exact Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
    have h₁ := joint_blur hL hu.first hk.smooth.continuous hk.outside hs
    have h₂ := joint_blur hM hf.first hk.smooth.continuous_deriv_one
      (fun t ht => (hk.support ht).2) hs
    have he := h₁.add h₂
    rw [h.shift hk hr hx] at he
    exact (Metric.tendsto_nhds.mp he ε hε).mono fun _ ht => by
      rw [Real.dist_eq] at ht
      exact ht.le
  have hp' : Period U P := ((hu.averaged hk.smooth.continuous r).add
    (hf.averaged hk.smooth.continuous_deriv_one r)).first_period
  filter_upwards [ht,self_mem_nhdsWithin] with y hy hy' x
  obtain ⟨t,ht,he⟩ := hp'.range hp a hy' x
  change |U (x,y)-0| ≤ ε
  rw [← he]
  exact hy t ht

theorem Match.identify (h : Match (a-D) (a+P+D) L M) (hp : 0 < P) (hD : 0 < D)
    (hu : Stream u v ρ P) (hf : Stream f g ρ P)
    (hL : WeakRim u (Icc (a-D) (a+P+D)) L)
    (hM : WeakRim f (Icc (a-D) (a+P+D)) M) :
    EqOn u (dx f) cylinder := by
  intro z hz
  by_contra he
  let ε := |u z - dx f z|/3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
  have hz' : ({z} : Set Point) ⊆ cylinder := singleton_subset_iff.mpr hz
  obtain ⟨r,hr,h₁,h₂⟩ := (Eventually.and
    (show ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo (0:ℝ) D from Ioo_mem_nhdsGT hD)
    ((narrow hu.first isCompact_singleton hz' hε).and
      (narrow (dx_analytic hf.first) isCompact_singleton hz' hε))).exists
  obtain ⟨k,hk⟩ := kernel hr.1
  have hu' := hu.averaged hk.smooth.continuous r
  have hf' := hf.averaged hk.smooth.continuous_deriv_one r
  have hc := (hu.center.averaged hu.first hk.smooth.continuous r).plus
    (hf.center.averaged hf.first hk.smooth.continuous_deriv_one r)
  have hq := (hu'.add hf').unique hp (h.rim hp hu hf hL hM hk hr.2) hc hz
  have hd : dx (blur k r f) z = blur k r (dx f) z :=
    blur_d hk.smooth.continuous hf.first hz r (1,0)
  have hi : dx (blur k r f) z = -blur (deriv k) r f z :=
    angular_ibp hk hf.first hz z.1
  rw [Pi.add_apply,← neg_neg (blur (deriv k) r f z),← hi,hd] at hq
  have h₃ := abs_le.mp (h₁ k hk z (mem_singleton z))
  have h₄ := abs_le.mp (h₂ k hk z (mem_singleton z))
  have hh : |u z - dx f z| ≤ 2*ε := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold ε at hh hε
  linarith
end

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! The difference of two neighboring two-atom activities is the
angular derivative of the corresponding step-trace slope. -/

open Set MeasureTheory

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

structure Datum (a P D : ℝ) (ρ u : Scalar) (L : (ℝ → ℝ) → ℝ) : Prop where
  stream : ∃ v, Stream u v ρ P
  rim : WeakRim u (Icc (a-D) (a+P+D)) L

def atoms (m x y : ℝ) (f : ℝ → ℝ) := m * (f x + f y)
def segment (x y : ℝ) (f : ℝ → ℝ) := ∫ t in x..y, f t

variable {a P D x y z m : ℝ} {ρ u v p : Scalar} {L M : (ℝ → ℝ) → ℝ}

theorem Datum.mix (hu : Datum a P D ρ u L) (hv : Datum a P D ρ v M) (r s : ℝ) :
    Datum a P D ρ (mix r s u v) (mix r s L M) := by
  obtain ⟨U,hU⟩ := hu.stream
  obtain ⟨V,hV⟩ := hv.stream
  exact ⟨⟨_,hU.mix hV r s⟩,hu.rim.mix hv.rim hU.first hV.first r s⟩

theorem Datum.jump (hp : Datum a P D ρ p (segment x y))
    (hu : Datum a P D ρ u (atoms m x z)) (hv : Datum a P D ρ v (atoms m y z))
    (hP : 0 < P) (hD : 0 < D) :
    ∀ q ∈ cylinder, u q - v q = m * dx p q := by
  have hs := hu.mix hv 1 (-1)
  have ht := hp.mix hp m 0
  have h : Match (a-D) (a+P+D) (Jet.mix 1 (-1) (atoms m x z) (atoms m y z))
      (Jet.mix m 0 (segment x y) (segment x y)) := by
    intro f hf _ _
    have he : (∫ t in x..y, deriv f t) = f y - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hf.differentiable (by decide) t).hasDerivAt)
        (hf.continuous_deriv_one.intervalIntegrable _ _)
    unfold Jet.mix atoms segment
    rw [he]
    ring
  obtain ⟨_,h₁⟩ := hs.stream
  obtain ⟨_,h₂⟩ := ht.stream
  obtain ⟨_,h₃⟩ := hp.stream
  intro q hq
  have hj := h.identify hP hD h₁ h₂ hs.rim ht.rim hq
  rw [dx,mix_deriv m 0 (h₃.first q hq) (h₃.first q hq)] at hj
  simpa [Jet.mix,dx,sub_eq_add_neg] using hj

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! In cyclic order L, B, R, T, four pair activities and two slope
steps determine each single-side solution. The only coefficient
equations required are the finite side identity and the chain rule
for the tangent intercept. -/

open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def Streamed (u ρ : Scalar) (P : ℝ) := ∃ v, Stream u v ρ P

variable {A B C D ρ u v : Scalar} {P : ℝ}

theorem Streamed.congr (h : Streamed u ρ P) (he : EqOn u v cylinder) :
    Streamed v ρ P := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,(hg.conjugate.congr he).stream ?_⟩
  obtain ⟨m,hm⟩ := hg.center
  refine ⟨m,fun ε hε => ?_⟩
  filter_upwards [hm ε hε,eventually_gt_atTop 0] with y hy hy' x
  rw [← he (show (x,y) ∈ cylinder from hy')]
  exact hy x

theorem Streamed.minus (h : Streamed u ρ P) (g : Streamed v ρ P) :
    Streamed (u-v) ρ P := by
  obtain ⟨_,hu⟩ := h
  obtain ⟨_,hv⟩ := g
  have hs : Streamed (mix 1 (-1) u v) ρ P := ⟨_,hu.mix hv 1 (-1)⟩
  exact hs.congr (fun _ _ => by simp [mix,sub_eq_add_neg])

theorem Streamed.left (h : Streamed (u+v) ρ P) (g : Streamed v ρ P) : Streamed u ρ P :=
  (h.minus g).congr (fun _ _ => by simp)

theorem Streamed.right (h : Streamed (u+v) ρ P) (g : Streamed u ρ P) : Streamed v ρ P :=
  (h.minus g).congr (fun _ _ => by simp)

theorem Streamed.analytic (h : Streamed u ρ P) : AnalyticOnNhd ℝ u cylinder :=
  h.choose_spec.first

theorem Streamed.period (h : Streamed u ρ P) : Period u P := h.choose_spec.first_period

variable {a d m l b r t : ℝ} {p q X Y F : Scalar}

theorem atoms_swap (m x y : ℝ) : atoms m x y = atoms m y x := by
  funext f
  unfold atoms
  rw [add_comm]

structure Pairs (A B C D ρ : Scalar) (a P d m l b r t : ℝ) : Prop where
  ab : Datum a P d ρ (A+B) (atoms m l b)
  bc : Datum a P d ρ (B+C) (atoms m b r)
  cd : Datum a P d ρ (C+D) (atoms m r t)
  da : Datum a P d ρ (D+A) (atoms m t l)

structure SlopeData (A B C D ρ p q X Y F : Scalar) (a P d l b r t : ℝ) : Prop where
  horizontal : Datum a P d ρ p (segment b t)
  vertical : Datum a P d ρ q (segment l r)
  intercept : Streamed F ρ P
  center : Center B
  identity : ∀ z ∈ cylinder, B z - C z = X z * (B z-D z) + Y z * (A z-C z)
  chain : ∀ z ∈ cylinder, dx F z = -(X z * dx p z + Y z * dx q z)

theorem Pairs.identify (h : Pairs A B C D ρ a P d m l b r t)
    (j : SlopeData A B C D ρ p q X Y F a P d l b r t)
    (hP : 0 < P) (hd : 0 < d) :
    EqOn (mix (1/2) (-m/2) (B+C) (dx F)) B cylinder := by
  have hab := h.ab
  have hda := h.da
  rw [atoms_swap] at hab hda
  have hx := j.horizontal.jump hab h.da hP hd
  have hy := j.vertical.jump hda h.cd hP hd
  intro z hz
  have h₁ := hx z hz
  have h₂ := hy z hz
  simp only [Pi.add_apply] at h₁ h₂
  rw [mix,Pi.add_apply,j.chain _ hz]
  linarith only [j.identity z hz,congrArg (X z * ·) h₁,congrArg (Y z * ·) h₂]

theorem Pairs.streams (h : Pairs A B C D ρ a P d m l b r t)
    (j : SlopeData A B C D ρ p q X Y F a P d l b r t)
    (hP : 0 < P) (hd : 0 < d) :
    Streamed A ρ P ∧ Streamed B ρ P ∧ Streamed C ρ P ∧ Streamed D ρ P := by
  obtain ⟨g,hg⟩ := j.intercept
  obtain ⟨v,hv⟩ := h.bc.stream
  have hx := hv.conjugate.lin hg.conjugate.angular (1/2) (-m/2)
  have hb : Streamed B ρ P := ⟨_,(hx.congr (h.identify j hP hd)).stream j.center⟩
  have ha := Streamed.left h.ab.stream hb
  exact ⟨ha,hb,Streamed.right h.bc.stream hb,Streamed.left h.da.stream ha⟩

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! For an analytic field on the cylinder, a single open patch
suffices to test the conductivity equation. -/

open Filter Set Module
open MeasureTheory
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial
open Effective Effective.Rigid Effective.Rigid.Jet

variable {Ω : Set Plane} {u v ρ : Scalar} {q : Plane}
    {f : OpenPartialHomeomorph Plane Plane} {B : Plane → Form}

private theorem divergence (ho : IsOpen Ω) (hu : AnalyticOnNhd ℝ u Ω)
    (hv : AnalyticOnNhd ℝ v Ω)
    {X : Vector} (hx : DivFree axes Ω X) (hX : ∀ z ∈ Ω, X z 0 = u z ∧ X z 1 = v z) :
    ∀ z ∈ Ω, dx u z + dy v z = 0 := by
  let D := fun w (_ : Plane) => direction axes w
  have hl (w : Plane) : Local Ω (D w) :=
    fun _ => continuousOn_const.locallyIntegrableOn ho.measurableSet
  let e₁ := axes 0
  let e₂ := axes 1
  have he : ∀ᵐ z, z ∈ Ω → ∀ i, X z i = combine (D e₁) (D e₂) u v z i := by
    refine Eventually.of_forall fun z hz i => ?_
    fin_cases i <;> simp [D,direction,e₁,e₂,combine,(hX _ hz).1,(hX _ hz).2]
  have hz := combination_zero (hl e₁) (hl e₂) (constant_free _ _ _) (constant_free _ _ _)
    hx ho hu hv he
  have hd : (fun z => dx u z + dy v z) =ᵐ[volume.restrict Ω] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem ho.measurableSet] with z ha hb
    simpa only [D,action_direction,e₁,e₂,axes,Basis.finTwoProd_zero,Basis.finTwoProd_one,dx,dy]
      using ha hb
  have hc : ContinuousOn (fun z => dx u z + dy v z) Ω :=
    (show AnalyticOnNhd ℝ _ Ω from fun z hz =>
      (((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).analyticAt _).comp (hu z hz).fderiv).add
        (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).analyticAt _).comp
          (hv z hz).fderiv)).continuousOn
  exact fun _ hz => Measure.eqOn_open_of_ae_eq hd ho hc continuousOn_const hz

theorem extend_equation (hρ : Conductivity ρ) (hu : AnalyticOnNhd ℝ u cylinder)
    (hq : q ∈ cylinder) (he : ∀ᶠ z in 𝓝 q, dx (ρ * dx u) z + dy (ρ * dy u) z = 0) :
    Jet.Harmonic ρ u := by
  have ha := (dx_analytic (hρ.analytic.mul (dx_analytic hu))).add
    (dy_analytic (hρ.analytic.mul (dy_analytic hu)))
  have hw := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    cylinder_convex.isPreconnected hq he
  exact fun _ hz => hw hz

theorem weak_to_strong (hρ : Conductivity ρ) (hu : AnalyticOnNhd ℝ u cylinder)
    (ho : IsOpen Ω) (hs : Ω ⊆ cylinder) (hne : Ω.Nonempty)
    (h : DivFree axes Ω (current ρ u)) : Jet.Harmonic ρ u := by
  obtain ⟨z,hz⟩ := hne
  apply extend_equation hρ hu (hs hz)
  have he := divergence ho ((hρ.analytic.mul (dx_analytic hu)).mono hs)
    ((hρ.analytic.mul (dy_analytic hu)).mono hs) h (fun _ _ =>
      by simp [current,d,Effective.grad,axes,dx,dy])
  exact mem_of_superset (ho.mem_nhds hz) fun _ hx => he _ hx

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! A local analytic stream for the flux suffices for the weak
equation on the whole physical domain. -/

open Filter Set Module
open MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective Effective.Rigid Effective.Rigid.Jet

variable {Ω : Set Plane} {X : Vector} {u : Scalar} {M : Tensor}

def Flow (Ω : Set Plane) (X : Vector) : Prop :=
  ∀ z ∈ Ω, ∃ g : Scalar, AnalyticAt ℝ g z ∧
    ∀ᶠ w in 𝓝 z, X w 0 = dy g w ∧ X w 1 = -dx g w

theorem Flow.local_eq (h : Flow Ω X) {z : Plane} (hz : z ∈ Ω) :
    AnalyticAt ℝ (fun w => X w 0) z ∧ AnalyticAt ℝ (fun w => X w 1) z ∧
      dx (fun w => X w 0) z + dy (fun w => X w 1) z = 0 := by
  obtain ⟨g,hg,he⟩ := h z hz
  have h₀ : (fun w => X w 0) =ᶠ[𝓝 z] dy g := he.mono fun _ hx => hx.1
  have h₁ : (fun w => X w 1) =ᶠ[𝓝 z] -dx g := he.mono fun _ hx => hx.2
  have hd (v : Plane) := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hg.fderiv
  refine ⟨(hd (0,1)).congr h₀.symm,(hd (1,0)).neg.congr h₁.symm,?_⟩
  have hf := hg.fderiv.differentiableAt
  rw [dx,dy,h₀.fderiv_eq,h₁.fderiv_eq,fderiv_neg]
  unfold dx dy
  rw [fderiv_clm_apply hf (differentiableAt_const _),
    fderiv_clm_apply hf (differentiableAt_const _)]
  have h₂ : ContDiffAt ℝ 2 g z := hg.contDiffAt
  simpa [add_neg_eq_zero] using (h₂.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)

theorem Flow.free (h : Flow Ω X) (ho : IsOpen Ω) : DivFree axes Ω X := by
  intro φ hφ
  let D := fun v (_ : Plane) => direction axes v
  have hl (v : Plane) : Local Ω (D v) :=
    fun _ => continuousOn_const.locallyIntegrableOn ho.measurableSet
  let e₁ := axes 0
  let e₂ := axes 1
  have he : ∀ᵐ z, z ∈ Ω → ∀ i, X z i =
      combine (D e₁) (D e₂) (fun w => X w 0) (fun w => X w 1) z i := by
    refine Eventually.of_forall fun z _ i => ?_
    fin_cases i <;> simp [D,direction,e₁,e₂,combine]
  rw [parts (hl e₁) (hl e₂) (constant_free _ _ _) (constant_free _ _ _) ho
    (fun _ hz => (h.local_eq hz).1) (fun _ hz => (h.local_eq hz).2.1) hφ he]
  rw [neg_eq_zero]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ Ω
  · apply mul_eq_zero_of_right
    simpa only [D,action_direction,e₁,e₂,axes,Basis.finTwoProd_zero,Basis.finTwoProd_one,dx,dy]
      using (h.local_eq hz).2.2
  simp [hφ.out hz]

theorem Flow.solution (h : Flow Ω (flux axes M u)) (ho : IsOpen Ω) :
    Solution axes Ω M u := by
  intro φ hφ
  rw [← h.free ho φ hφ]
  apply integral_congr_ae
  filter_upwards with z
  simp only [action,flux,d,dot,Fin.sum_univ_two]
  ring

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The normalized two-component system for a separated angular mode. -/

open Filter
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Modes

def freq (ω : ℝ) (i : ℤ) : ℝ := ω * i.natAbs
def rate (ω : ℝ) (i : ℤ) : ℝ := if i = 0 then 1 else freq ω i

structure Pair (σ : ℝ → ℝ) (ω : ℝ) (Z W : ℤ → ℝ → ℝ) : Prop where
  top : ∀ y : ℝ, 0 < y → ∀ i : ℤ, HasDerivAt (Z i) (rate ω i * ((σ y)⁻¹ * W i y)) y
  bot : ∀ y : ℝ, 0 < y → ∀ i : ℤ, HasDerivAt (W i) (freq ω i * (σ y * Z i y)) y
  bounded : ∀ y : ℝ, 0 < y → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t in 𝓝 y, ∀ i : ℤ, |Z i t| ≤ C ∧ |W i t| ≤ C

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! The increasing quadratic expression for two coupled first order equations.
Applying it in both directions cancels the mixed term at the midpoint. -/

open Filter Set Real
open scoped Topology Classical

namespace AlternatingHeight.Heat.Radial.Modes

private theorem positive {a b : ℝ} (ha : 1/2 ≤ a ∧ a ≤ 2) (hb : 1/2 ≤ b ∧ b ≤ 2)
    (x y : ℝ) :
    0 ≤ (2*x*(a*y)+2*y*(b*x)+16*(a*y*y+x*(b*x))) -
      (x^2+y^2+16*x*y)/8 := by
  have h₂ : (a+b) * (x+y)^2 ≥ 0 := mul_nonneg (by linarith [ha.1,hb.1]) (sq_nonneg _)
  have h₃ : 0 ≤ (4-(a+b)) * (x^2+y^2) :=
    mul_nonneg (by linarith [ha.2,hb.2]) (by positivity)
  linarith only [h₂,h₃, mul_le_mul_of_nonneg_right ha.1 (sq_nonneg y),
    mul_le_mul_of_nonneg_right hb.1 (sq_nonneg x), sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

private theorem half {U V A B : ℝ → ℝ} {L d : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ d)
    (h : ∀ t ∈ Icc 0 d, (1/2 ≤ A t ∧ A t ≤ 2) ∧ (1/2 ≤ B t ∧ B t ≤ 2) ∧
      HasDerivAt U (L * (A t * V t)) t ∧ HasDerivAt V (L * (B t * U t)) t) :
    U 0 ^ 2 + V 0 ^ 2 + 16 * (U 0 * V 0) ≤
      exp (-(L/8)*d) * (U d ^ 2 + V d ^ 2 + 16 * (U d * V d)) := by
  let F := fun t => exp (-(L/8)*t) * (U t ^ 2 + V t ^ 2 + 16 * (U t * V t))
  have hf (t : ℝ) (ht : t ∈ Icc 0 d) : ∃ b : ℝ, HasDerivAt F b t ∧ 0 ≤ b := by
    obtain ⟨ha,hb,hu,hv⟩ := h t ht
    refine ⟨_, (((hasDerivAt_id' t).const_mul (-(L/8))).exp).mul
      (((hu.pow 2).add (hv.pow 2)).add ((hu.mul hv).const_mul 16)), ?_⟩
    push_cast
    convert mul_nonneg (mul_nonneg (exp_pos (-(L/8)*t)).le hl)
      (positive ha hb (U t) (V t)) using 1
    ring
  have hmono : MonotoneOn F (Icc 0 d) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hf t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨b,hb,hp⟩ := hf t (interior_subset ht)
      rwa [hb.deriv])
  simpa [F] using hmono (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd

private theorem terminal {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    x^2 + y^2 + 16*(x*y) ≤ 18*M^2 := by
  have hm := (abs_nonneg x).trans hx
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  linarith [sq_nonneg (x-y)]

private theorem middle {U V A B : ℝ → ℝ} {L d y M : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ d)
    (h : ∀ t ∈ Icc (y-d) (y+d), (1/2 ≤ A t ∧ A t ≤ 2) ∧ (1/2 ≤ B t ∧ B t ≤ 2) ∧
      HasDerivAt U (L * (A t * V t)) t ∧ HasDerivAt V (L * (B t * U t)) t ∧
      |U t| ≤ M ∧ |V t| ≤ M) :
    U y ^ 2 + V y ^ 2 ≤ exp (-(L/8)*d) * (18*M^2) := by
  have hp := exp_pos (-(L/8)*d)
  have h₁ := half (U := fun t => U (y+t)) (V := fun t => V (y+t))
      (A := fun t => A (y+t)) (B := fun t => B (y+t)) hl hd (fun t ht => by
    obtain ⟨ha,hb,hu,hv,-⟩ := h (y+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨ha,hb,?_,?_⟩
    · simpa [Function.comp_def] using! hu.comp t ((hasDerivAt_id' t).const_add y)
    · simpa [Function.comp_def] using! hv.comp t ((hasDerivAt_id' t).const_add y))
  have h₂ := half (U := fun t => U (y-t)) (V := fun t => -V (y-t))
      (A := fun t => A (y-t)) (B := fun t => B (y-t)) hl hd (fun t ht => by
    obtain ⟨ha,hb,hu,hv,-⟩ := h (y-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨ha,hb,?_,?_⟩
    · simpa [Function.comp_def] using! hu.comp t ((hasDerivAt_id' t).const_sub y)
    · simpa [Function.comp_def] using! (hv.comp t ((hasDerivAt_id' t).const_sub y)).neg)
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  have hr := h _ (right_mem_Icc.mpr (by linarith))
  have hl' := h _ (left_mem_Icc.mpr (by linarith))
  have hx := h₁.trans (mul_le_mul_of_nonneg_left
    (terminal hr.2.2.2.2.1 hr.2.2.2.2.2) hp.le)
  have hy := h₂.trans (mul_le_mul_of_nonneg_left
    (terminal hl'.2.2.2.2.1 (by rw [abs_neg]; exact hl'.2.2.2.2.2)) hp.le)
  linarith only [hx,hy]

private theorem decay_of_sq {x q M : ℝ} (hm : 0 < M) (hq : 0 < q)
    (h : x^2 ≤ q^2 * (18*M^2)) : |x| ≤ 5*M*q := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h, sq_nonneg (M*q)]

theorem Pair.decay {σ : ℝ → ℝ} {ω y : ℝ} {Z W : ℤ → ℝ → ℝ}
    (h : Pair σ ω Z W) (hω : 0 < ω) (hy : 0 < y)
    (ha : ContinuousAt σ y) (hp : 0 < σ y) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ i : ℤ,
      |Z i y| ≤ C * (q^3)^i.natAbs ∧ |W i y| ≤ C * (q^3)^i.natAbs := by
  obtain ⟨C,hc,hb⟩ := h.bounded y hy
  let a := σ y
  let A := fun t => a * (σ t)⁻¹
  let B := fun t => σ t / a
  have hA : Tendsto A (𝓝 y) (𝓝 1) := by
    have ht : Tendsto A (𝓝 y) (𝓝 (a * (σ y)⁻¹)) := tendsto_const_nhds.mul (ha.inv₀ hp.ne').tendsto
    simpa [a,hp.ne'] using ht
  have hB : Tendsto B (𝓝 y) (𝓝 1) := by
    simpa [a,hp.ne'] using (ha.div_const a).tendsto
  have hr := Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ)<2)
  obtain ⟨d,hd,hJ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hA.eventually hr).and ((hB.eventually hr).and ((lt_mem_nhds hy).and hb)))
  rw [Real.closedBall_eq_Icc] at hJ
  let q := exp (-(ω*d)/48)
  let M := a*C + C
  have hq : 0 < q := exp_pos _
  have hm : 0 < M := add_pos (mul_pos hp hc) hc
  let K := C + 5*M/a + 5*M
  have ha' : 0 < a := hp
  refine ⟨K,q,by unfold K; positivity,hq,exp_lt_one_iff.mpr (by nlinarith),fun i => ?_⟩
  by_cases hi : i = 0
  · rw [hi,Int.natAbs_zero,pow_zero,mul_one]
    have hK : C ≤ K := by unfold K; exact le_trans (le_add_of_nonneg_right
      (by positivity : 0 ≤ 5*M/a)) (le_add_of_nonneg_right (by positivity))
    exact ⟨(hb.self_of_nhds 0).1.trans hK, (hb.self_of_nhds 0).2.trans hK⟩

  have hn : 0 ≤ freq ω i := mul_nonneg hω.le (Nat.cast_nonneg _)
  have hM := middle (U := fun t => a * Z i t) (V := W i) (A := A) (B := B)
      (y := y) (M := M) hn hd.le (fun t ht => by
    obtain ⟨hat,hbt,ht',hct⟩ := hJ ht
    refine ⟨hat,hbt,?_,?_,?_,?_⟩
    · convert (h.top t ht' i).const_mul a using 1
      simp [A,rate,hi]
      ring
    · convert h.bot t ht' i using 1
      unfold B
      field_simp
    · rw [abs_mul,abs_of_pos ha']
      exact (mul_le_mul_of_nonneg_left (hct i).1 ha'.le).trans (le_add_of_nonneg_right hc.le)
    · exact (hct i).2.trans (le_add_of_nonneg_left (mul_pos ha' hc).le))
  have he : exp (-(freq ω i/8)*d) = ((q^3)^i.natAbs)^2 := by
    unfold q freq
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [he] at hM
  have ht : 0 < (q^3)^i.natAbs := by positivity
  have hz := decay_of_sq hm ht ((le_add_of_nonneg_right (sq_nonneg _)).trans hM)
  have hw := decay_of_sq hm ht ((le_add_of_nonneg_left (sq_nonneg _)).trans hM)
  rw [abs_mul,abs_of_pos ha'] at hz
  constructor
  · have hl : 5*M/a ≤ K := by unfold K; linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right hl ht.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ ha',mul_comm]
    exact hz
  · have hl : 5*M ≤ K := by unfold K; linarith [div_pos (by positivity : 0 < 5*M) ha']
    exact hw.trans (mul_le_mul_of_nonneg_right hl ht.le)

end AlternatingHeight.Heat.Radial.Modes
