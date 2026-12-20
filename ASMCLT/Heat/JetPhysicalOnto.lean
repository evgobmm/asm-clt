module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import ASMCLT.Heat.JetChart
public import ASMCLT.Heat.JetMidLarge

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace AlternatingHeight.Heat.Effective.Rigid.Jet

section
/-! Bounded slopes with step limits have the required weak traces. -/

theorem weak_step {u : Scalar} {x y : ℝ} {S : Set ℝ}
    (hu : AnalyticOnNhd ℝ u cylinder) (hs : IsCompact S) (hxy : x ≤ y) (hi : Ioc x y ⊆ S)
    (hb : ∀ z ∈ cylinder, |u z| ≤ 1)
    (hl : ∀ᵐ t ∂volume.restrict S,
      Tendsto (fun h => u (t,h)) (𝓝[>] 0) (𝓝 ((Ioc x y).indicator (fun _ => (1:ℝ)) t))) :
    WeakRim u S (segment x y) := by
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  refine ⟨hs,?_,?_⟩
  · refine ⟨∫ _ in S, (1:ℝ),ht.mono fun h hh => ?_⟩
    exact integral_mono ((level_cont hu hh).abs.continuousOn.integrableOn_compact hs)
      (integrableOn_const hs.measure_lt_top.ne) (fun t => hb (t,h) hh)
  intro f hf
  have he : segment x y f = ∫ t in S, f t * (Ioc x y).indicator (fun _ => (1:ℝ)) t := by
    have he' (t : ℝ) : f t * (Ioc x y).indicator (fun _ => (1:ℝ)) t = (Ioc x y).indicator f t := by
      by_cases hx : t ∈ Ioc x y <;> simp [hx]
    simp_rw [he']
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hi,segment,
      intervalIntegral.integral_of_le hxy]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |f t|) ?_ ?_
    (hf.abs.continuousOn.integrableOn_compact hs) ?_
  · exact ht.mono fun _ hh => (hf.mul (level_cont hu hh)).aestronglyMeasurable
  · refine ht.mono fun h hh => Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb (t,h) hh)
  exact hl.mono fun t h => h.const_mul (f t)
end

section
/-! Control of boundary integrals from joint decay away from the two contacts. -/

def Away (u : Scalar) (S : Set ℝ) (x y : ℝ) : Prop :=
  ∀ t ∈ S, t ≠ x → t ≠ y →
    Tendsto (fun p : Point => u (p.2,p.1)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 t) (𝓝 0)

variable {u v ρ : Scalar} {a P d x y : ℝ} {S : Set ℝ}

theorem Period.level (h : Period u P) {b : ℝ} (hb : 0 < b) :
    Function.Periodic (fun t => u (t,b)) P := by
  intro t
  simpa using h (t,b) hb

theorem Stream.window (h : Stream u v ρ P) (hc : Conductivity ρ) (hP : 0 < P)
    (hd : 0 < d) (hx : x ∈ Ioo a (a+P)) (hy : y ∈ Ioo a (a+P))
    (hz : Away u (Icc (a-d) (a+P+d)) x y) :
    Tendsto (fun b => ∫ t in Icc (a-d) (a+P+d), u (t,b))
      (𝓝[>] 0) (𝓝 (∫ t in (0:ℝ)..P, u (t,1))) := by
  let S := Icc (a-d) (a+P+d)
  let T := Icc a (a+P)
  let K := S \ Ioo a (a+P)
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have he : S \ T ⊆ K := fun _ ht => ⟨ht.1,fun hx => ht.2 (Ioo_subset_Icc_self hx)⟩
  have ht : T ⊆ S := Icc_subset_Icc (by linarith) (by linarith)
  have hs : MeasurableSet (S \ T) := measurableSet_Icc.diff measurableSet_Icc
  have hu : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ t ∈ K, ‖u (t,b)‖ ≤ 1 := by
    apply compact_forall hK
    intro t ht'
    exact ((hz t ht'.1 (fun e => ht'.2 (e.symm ▸ hx)) (fun e => ht'.2 (e.symm ▸ hy))).norm.eventually
      (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))).mono fun _ hb => hb.le
  have hv : Tendsto (fun b => ∫ t in S \ T, u (t,b)) (𝓝[>] 0) (𝓝 (∫ _ in S \ T, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrableOn_const ((measure_mono he).trans_lt hK.measure_lt_top).ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact (level_cont h.first hb).aestronglyMeasurable
    · exact hu.mono fun _ hb => (ae_restrict_mem hs).mono fun t ht' => hb t (he ht')
    filter_upwards [ae_restrict_mem hs] with t ht'
    have hk := he ht'
    exact (hz t hk.1 (fun e => hk.2 (e.symm ▸ hx)) (fun e => hk.2 (e.symm ▸ hy))).comp
      (tendsto_id.prodMk tendsto_const_nhds)
  rw [integral_zero] at hv
  have hw := hv.add_const (∫ t in (0:ℝ)..P, u (t,1))
  rw [zero_add] at hw
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hi : IntegrableOn (fun t => u (t,b)) S :=
    (level_cont h.first hb).continuousOn.integrableOn_compact isCompact_Icc
  have hp := (h.first_period.level hb).intervalIntegral_add_eq a 0
  rw [zero_add,intervalIntegral.integral_of_le (show a ≤ a+P by linarith),
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),h.mass hc hP hb zero_lt_one] at hp
  rw [setIntegral_sdiff measurableSet_Icc hi ht,hp,sub_add_cancel]

theorem Away.vanish (hz : Away u S x y)
    (hs : IsCompact S) (hu : AnalyticOnNhd ℝ u cylinder) (hn : ∀ z ∈ cylinder, 0 ≤ u z)
    {M : ℝ} (hm : ∀ᶠ b in 𝓝[>] (0:ℝ), (∫ t in S, u (t,b)) ≤ M)
    {f : ℝ → ℝ} (hf : Continuous f) (hx : f x = 0) (hy : f y = 0) :
    Tendsto (fun b => ∫ t in S, f t * u (t,b)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N := ∫ _ in S, (1:ℝ)
  let δ := ε / (|M|+|N|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ t ∈ S, ‖f t * u (t,b)‖ ≤ δ * (u (t,b) + 1) := by
    apply compact_forall hs
    intro t ht
    have hp : ∀ᶠ p : Point in 𝓝[>] 0 ×ˢ 𝓝 t, 0 < p.1 :=
      tendsto_fst.eventually self_mem_nhdsWithin
    have h₁ := (hf.tendsto t).comp (tendsto_snd : Tendsto Prod.snd (𝓝[>] (0:ℝ) ×ˢ 𝓝 t) (𝓝 t))
    by_cases h : f t = 0
    · filter_upwards [hp,h₁.norm.eventually (gt_mem_nhds (by simpa [h] using hδ : ‖f t‖ < δ))]
        with p hb hv
      rw [norm_mul,Real.norm_eq_abs (u _),abs_of_nonneg (hn _ hb)]
      exact mul_le_mul hv.le (le_add_of_nonneg_right zero_le_one) (hn _ hb) hδ.le
    have h₂ := h₁.mul (hz t ht (fun e => h (e.symm ▸ hx)) (fun e => h (e.symm ▸ hy)))
    filter_upwards [hp,h₂.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖f t * 0‖ < δ))]
        with p hb hv
    exact hv.le.trans (le_mul_of_one_le_right hδ.le (le_add_of_nonneg_left (hn _ hb)))
  filter_upwards [hm,he,self_mem_nhdsWithin] with b hb he' hb'
  rw [dist_zero_right]
  have hi : IntegrableOn (fun t => u (t,b)) S :=
    (level_cont hu hb').continuousOn.integrableOn_compact hs
  have hj : IntegrableOn (fun _ => (1:ℝ)) S := integrableOn_const hs.measure_lt_top.ne
  refine (norm_integral_le_of_norm_le ((hi.add hj).const_mul δ)
    ((ae_restrict_mem hs.measurableSet).mono he')).trans_lt ?_
  erw [integral_const_mul,integral_add hi hj]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (show (∫ t in S, u (t,b)) + N < |M|+|N|+1 by
      linarith [le_abs_self M,le_abs_self N]) hδ) ?_
  exact div_mul_cancel₀ _ (by positivity)
end

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! A reflection swapping the two contacts enforces equal masses. -/

open Set MeasureTheory

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

theorem reflected_test {u : Scalar} {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hxy : x ≠ y) (hs : ∀ h : ℝ, 0 < h → ∀ t : ℝ, u (x+y-t,h) = u (t,h)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g x = 1 ∧ g y = -1 ∧
      ∀ h : ℝ, 0 < h → (∫ t in Icc a b, g t * u (t,h)) = 0 := by
  let r := min |y-x| (min (min (x-a) (b-x)) (min (y-a) (b-y)))
  have hr : 0 < r := lt_min (abs_pos.mpr (sub_ne_zero.mpr hxy.symm))
    (lt_min (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)))
  obtain ⟨k,hk⟩ := kernel hr
  have he := hk.outside (y-x) (min_le_left _ _)
  have hp : k 0 ≠ 0 := by
    intro e
    have hl := hk.peak
    rw [e,mul_zero] at hl
    exact one_pos.not_ge hl
  let g := fun t => (k (t-x) - k (y-t)) / k 0
  refine ⟨g,?_,by simp [g,he,hp],by simp [g,he,hp],?_⟩
  · have hc := hk.smooth.continuous
    unfold g
    fun_prop
  intro h hh
  have hw (t : ℝ) (ht : t ∉ Icc a b) : g t * u (t,h) = 0 := by
    have hr₁ : r ≤ min (min (x-a) (b-x)) (min (y-a) (b-y)) := min_le_right _ _
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := (le_min_iff.trans
      (and_congr le_min_iff le_min_iff)).mp hr₁
    have h₅ : r ≤ |t-x| := le_of_not_ge fun hl =>
      ht ⟨by linarith [(abs_le.mp hl).1],by linarith [(abs_le.mp hl).2]⟩
    have h₆ : r ≤ |y-t| := le_of_not_ge fun hl =>
      ht ⟨by linarith [(abs_le.mp hl).2],by linarith [(abs_le.mp hl).1]⟩
    simp [g,hk.outside _ h₅,hk.outside _ h₆]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hw]
  have hi := integral_sub_left_eq_self (fun t => g t * u (t,h)) volume (x+y)
  have hg (t : ℝ) : g (x+y-t) * u (x+y-t,h) = -(g t * u (t,h)) := by
    rw [hs h hh t]
    unfold g
    rw [show x+y-t-x = y-t by ring,show y-(x+y-t) = t-x by ring]
    ring
  simp_rw [hg,integral_neg] at hi
  exact neg_eq_self.mp hi

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Two-atom pair traces follow from joint decay away from the two
contacts and reflection symmetry. -/

open Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {ρ u v : Scalar} {a P d m x y : ℝ}

theorem Stream.atoms (h : Stream u v ρ P) (hc : Conductivity ρ) (hP : 0 < P)
    (hd : 0 < d) (hx : x ∈ Ioo a (a+P)) (hy : y ∈ Ioo a (a+P)) (hxy : x ≠ y)
    (hn : ∀ z ∈ cylinder, 0 ≤ u z) (hz : Away u (Icc (a-d) (a+P+d)) x y)
    (hs : ∀ b : ℝ, 0 < b → ∀ t : ℝ, u (x+y-t,b) = u (t,b))
    (hm : (∫ t in (0:ℝ)..P, u (t,1)) = 2*m) : Datum a P d ρ u (atoms m x y) := by
  let S := Icc (a-d) (a+P+d)
  have hw := h.window hc hP hd hx hy hz
  rw [hm] at hw
  have hb : ∀ᶠ b in 𝓝[>] (0:ℝ), (∫ t in S, u (t,b)) ≤ 2*m+1 :=
    (hw.eventually (gt_mem_nhds (by linarith : 2*m < 2*m+1))).mono fun _ he => he.le
  refine ⟨⟨v,h⟩,isCompact_Icc,⟨2*m+1,?_⟩,?_⟩
  · filter_upwards [hb,self_mem_nhdsWithin] with b hb' hb''
    simpa only [fun t => abs_of_nonneg (hn (t,b) hb'')] using hb'
  obtain ⟨g,hg,hgx,hgy,hgz⟩ := reflected_test
    (a := a-d) (b := a+P+d) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ hxy hs
  intro f hf
  let j := (f x+f y)/2
  let k := (f x-f y)/2
  let w := fun t => f t - j - k*g t
  have hc' : Continuous w := by unfold w; fun_prop
  have he := hz.vanish isCompact_Icc h.first hn hb hc'
    (by simp only [w,hgx,j,k]; ring) (by simp only [w,hgy,j,k]; ring)
  have hi := he.add (hw.const_mul j)
  rw [show 0 + j*(2*m) = Jet.atoms m x y f by unfold j Jet.atoms; ring] at hi
  refine hi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb'
  have hu := level_cont h.first hb'
  have hl : IntegrableOn (fun t => w t * u (t,b)) S :=
    (hc'.mul hu).continuousOn.integrableOn_compact isCompact_Icc
  have hr : IntegrableOn (fun t => u (t,b)) S :=
    hu.continuousOn.integrableOn_compact isCompact_Icc
  have hk : IntegrableOn (fun t => g t * u (t,b)) S :=
    (hg.mul hu).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_const_mul,← integral_add hl (hr.const_mul j)]
  conv_lhs => rw [← add_zero (∫ t in S, w t * u (t,b) + j * u (t,b)),← mul_zero k,← hgz b hb',← integral_const_mul]
  erw [← integral_add (hl.add (hr.const_mul j)) (hk.const_mul k)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.add_apply,w]
  ring

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! It suffices to know that each pair activity decays off its two
contacts. Rotation gives a common mass, without evaluating it. -/

open Set MeasureTheory

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

structure PairData (u ρ : Scalar) (a P d x y : ℝ) : Prop where
  stream : Streamed u ρ P
  away : Away u (Icc (a-d) (a+P+d)) x y
  flip : ∀ b : ℝ, 0 < b → ∀ t : ℝ, u (x+y-t,b) = u (t,b)

variable {A B C D u v ρ p q X Y F : Scalar} {a P d s l b r t : ℝ}

theorem Shift.add (h : Shift s A B) (g : Shift s C D) : Shift s (A+C) (B+D) :=
  fun z hz => by rw [Pi.add_apply,Pi.add_apply,h _ hz,g _ hz]

theorem Shift.section_eq (h : Shift s u v) (hp : Period u P) :
    (∫ x in (0:ℝ)..P, v (x,1)) = ∫ x in (0:ℝ)..P, u (x,1) := by
  have he (x : ℝ) : v (x,1) = u (x+s,1) := by simpa using h (x,1) (zero_lt_one : (0:ℝ) < 1)
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_right (fun t => u (t,1)) s,zero_add,add_comm P s]
  simpa using (hp.level zero_lt_one).intervalIntegral_add_eq s 0

theorem pair_square (hc : Conductivity ρ) (hl : Locations a P d l b r t)
    (ha : PairData (A+B) ρ a P d l b) (hb : PairData (B+C) ρ a P d b r)
    (hr : PairData (C+D) ρ a P d r t) (ht : PairData (D+A) ρ a P d t l)
    (hab : Shift s A B) (hbc : Shift s B C) (hcd : Shift s C D) (hda : Shift s D A)
    (hj : SlopeData A B C D ρ p q X Y F a P d l b r t)
    (hn : ∀ z ∈ cylinder, 0 ≤ A z ∧ 0 ≤ B z ∧ 0 ≤ C z ∧ 0 ≤ D z)
    (hp : 0 < (A+B) (0,1)) :
    ∃ m, Square A B C D ρ a P d m l b r t := by
  have hP := hl.pos
  let m := (∫ x in (0:ℝ)..P, (A+B) (x,1)) / 2
  have hn₁ (z : Point) (hz : z ∈ cylinder) : 0 ≤ (A+B) z :=
    add_nonneg (hn z hz).1 (hn z hz).2.1
  have hm : 0 < m := half_pos (intervalIntegral.integral_pos hP
    (level_cont ha.stream.analytic zero_lt_one).continuousOn (fun _ _ => hn₁ _ (zero_lt_one : (0:ℝ) < 1))
    ⟨0,⟨le_rfl,hP.le⟩,hp⟩)
  have h₁ : (∫ x in (0:ℝ)..P, (A+B) (x,1)) = 2*m := (mul_div_cancel₀ _ two_ne_zero).symm
  have h₂ := ((hab.add hbc).section_eq ha.stream.period).trans h₁
  have h₃ := ((hbc.add hcd).section_eq hb.stream.period).trans h₂
  have h₄ := ((hcd.add hda).section_eq hr.stream.period).trans h₃
  refine ⟨m,Pairs.square ?_ hj hl hm hn⟩
  rcases hl with ⟨hd,_,_,_,_,_⟩
  have hx : l ∈ Ioo a (a+P) := ⟨by linarith,by linarith⟩
  have hy : b ∈ Ioo a (a+P) := ⟨by linarith,by linarith⟩
  have hz : r ∈ Ioo a (a+P) := ⟨by linarith,by linarith⟩
  have hw : t ∈ Ioo a (a+P) := ⟨by linarith,by linarith⟩
  exact ⟨ha.stream.choose_spec.atoms hc hP hd hx hy (by linarith) hn₁ ha.away ha.flip h₁,
    hb.stream.choose_spec.atoms hc hP hd hy hz (by linarith)
      (fun z he => add_nonneg (hn z he).2.1 (hn z he).2.2.1) hb.away hb.flip h₂,
    hr.stream.choose_spec.atoms hc hP hd hz hw (by linarith)
      (fun z he => add_nonneg (hn z he).2.2.1 (hn z he).2.2.2) hr.away hr.flip h₃,
    ht.stream.choose_spec.atoms hc hP hd hw hx (by linarith)
      (fun z he => add_nonneg (hn z he).2.2.2 (hn z he).1) ht.away ht.flip h₄⟩

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! The known conjugate of the integrated moment gives the
conductivity equation on the first quarter. Analytic continuation
and the center estimate give the global periodic stream. -/

open ASM.Paper ASM.Paper.Calibration ASM.Paper.Resolvent ASM.Paper.Stationary
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
private def aux := conjugateMoment ∘ Prod.swap

variable {q : Plane}

private theorem derivative (hq : q ∈ strip) :
    DifferentiableAt ℝ aux q ∧ dx aux q = -(rho * dy intercept) q ∧
      dy aux q = (rho * dx intercept) q := by
  have hs : q.swap ∈ halfStrip := ⟨hq.1.le,abs_lt.mpr hq.2⟩
  have hw : halfStrip ∈ 𝓝 q.swap := by
    filter_upwards [isOpen_parameter.mem_nhds (show parameterStrip q.swap from hq)] with p hp
    exact ⟨hp.1.le,abs_lt.mpr hp.2⟩
  have hd : HasFDerivAt Prod.swap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have h := ((conjugateMoment_deriv hs).hasFDerivAt hw).comp q hd
  have hm := (analyticAt_integratedMoment (p := q.swap)
    ((abs_lt.mpr hq.2).trans (by unfold ASM.Paper.alpha; linarith [Real.pi_pos]))).differentiableAt
  have he := (hm.hasFDerivAt.comp q hd).neg.congr_of_eventuallyEq (f₁ := intercept)
    (mem_of_superset (open_strip.mem_nhds hq) fun _ hp => intercept_strip hp)
  refine ⟨h.differentiableAt,?_⟩
  rw [dx,dy,aux,h.fderiv,Pi.mul_apply,Pi.mul_apply,dy,dx,he.fderiv]
  simp [rho,conjugateForm,form_apply,dB_eq_fderiv hm,dTheta_eq_fderiv hm]

theorem intercept_harmonic : Harmonic rho intercept := by
  have ho : (0,1) ∈ strip := ⟨one_pos,neg_lt_zero.mpr pa,pa⟩
  refine extend_equation conductivity intercept_analytic (strip_cylinder ho) ?_
  filter_upwards [open_strip.mem_nhds ho] with p hp
  have hc := strip_cylinder hp
  have h := open_strip.eventually_mem hp
  have hx : dx aux =ᶠ[𝓝 p] -(rho * dy intercept) :=
    h.mono fun _ hz => (derivative hz).2.1
  have hy : dy aux =ᶠ[𝓝 p] rho * dx intercept :=
    h.mono fun _ hz => (derivative hz).2.2
  have hr := conductivity.analytic p hc
  have ha : ContDiffAt ℝ 2 aux p := c2_of_partials
    (h.mono fun _ hz => (derivative hz).1)
    (((hr.mul (dy_analytic intercept_analytic _ hc)).neg.contDiffAt).congr_of_eventuallyEq hx)
    ((hr.mul (dx_analytic intercept_analytic _ hc)).contDiffAt.congr_of_eventuallyEq hy)
  have hd := (ha.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have he : fderiv ℝ (dy aux) p (1,0) = fderiv ℝ (dx aux) p (0,1) := by
    unfold dx dy
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (ha.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)
  rw [hy.fderiv_eq,hx.fderiv_eq,fderiv_neg,neg_apply] at he
  exact add_eq_zero_iff_eq_neg.mpr he

theorem intercept_stream : Streamed intercept rho (8*a₀) :=
  intercept_harmonic.stream conductivity intercept_analytic intercept_period
    (mul_pos (by norm_num) pa) intercept_center

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! At a seam the analytic tangent-plane phase has a critical
point. Its angular derivative and conjugate have a simple zero by
the half-plane criterion. This rules out a branch of the chart. -/

open ASM.Paper Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

def model (z : Plane) :=
  Effective.Rigid.Jet.mix 1 1 intercept (Effective.Rigid.Jet.mix z.1 z.2 (fun p => (sigma p).1) (fun p => (sigma p).2))

variable {q z : Plane}

theorem model_stream (z : Plane) : Streamed (model z) rho (8*a₀) :=
  ⟨_,intercept_stream.choose_spec.mix
    (slope_first.choose_spec.mix slope_second.choose_spec z.1 z.2) 1 1⟩

theorem model_d (hq : q ∈ cylinder) (z v : Plane) :
    fderiv ℝ (model z) q v = pair (z-physical q) (fderiv ℝ sigma q v) := by
  have hu := slope_first.analytic _ hq
  have hv := slope_second.analytic _ hq
  have hd := (sigma_analytic _ hq).differentiableAt.hasFDerivAt
  rw [model,mix_deriv 1 1 (intercept_analytic _ hq) (mix_analytic z.1 z.2
      slope_first.analytic slope_second.analytic _ hq),
    mix_deriv z.1 z.2 hu hv,hd.fst.fderiv,hd.snd.fderiv,(physical_iff hq).mp rfl v]
  simp [pair]
  ring

private theorem model_critical (hq : q ∈ cylinder) (he : fderiv ℝ physical q = 0) :
    fderiv ℝ (dx (model (physical q))) q = 0 := by
  have hu := (physical_analytic _ hq).differentiableAt
  have hd : HasFDerivAt (fun p => physical q - physical p) (0 : Map) q := by
    simpa only [he,neg_zero] using (hu.hasFDerivAt.const_sub (physical q))
  have hw := (((ContinuousLinearMap.apply ℝ Plane e₁).analyticAt _).comp
    (sigma_analytic _ hq).fderiv).differentiableAt.hasFDerivAt
  have hh := (hd.fst.mul hw.fst).add (hd.snd.mul hw.snd)
  have hh' := hh.congr_of_eventuallyEq (f₁ := dx (model (physical q)))
    ((cylinder_open.eventually_mem hq).mono fun _ hp => model_d hp _ e₁)
  rw [hh'.fderiv]
  simp

theorem sigma_seam_deriv (hq : q ∈ band) (hs : q.1 = a₀) :
    (fderiv ℝ sigma q e₂).2 = 0 ∧ 0 < (fderiv ℝ sigma q e₁).2 := by
  have hd := (joinX_analytic hq).differentiableAt.hasFDerivAt.prodMk
    ((joinY_C1 hq).differentiableAt one_ne_zero).hasFDerivAt
  have he := hd.congr_of_eventuallyEq (f₁ := sigma)
    (mem_of_superset (band_open.mem_nhds hq) fun _ hu => sigma_band hu)
  rw [he.fderiv]
  exact (joinY_seam hq hs).symm

theorem physical_unbranched (hq : q ∈ band) (hs : q.1 = a₀) :
    fderiv ℝ physical q ≠ 0 := by
  have hc : q ∈ cylinder := hq.2
  have hx : (physical q).1 = 1/2 := by
    rw [show q = (a₀,q.2) from Prod.ext hs rfl,physical_seam (show 0 < q.2 from hc)]
  let A := fun p => rho p * (fderiv ℝ sigma p e₂).2
  let B := fun p => (fderiv ℝ sigma p e₁).2
  have hd := (sigma_analytic _ hc).fderiv.continuousAt
  have ha : ContinuousAt A q := (conductivity.analytic _ hc).continuousAt.mul
    (hd.clm_apply continuousAt_const).snd
  have hb : ContinuousAt B q := (hd.clm_apply continuousAt_const).snd
  obtain ⟨ha',hb'⟩ := sigma_seam_deriv hq hs
  let z := physical q
  obtain ⟨v,hv⟩ := model_stream z
  have hu : dx (model z) q = 0 := by simp [dx,model_d hc,z,pair]
  have hw : dx v q = 0 := by rw [(hv.equations q hc).2]; simp [dy,model_d hc,z,pair]
  intro he
  refine hv.conjugate.angular.half_nonzero hc hu hw ha hb (by simp [A,ha']) hb' ?_
    (model_critical hc he)
  filter_upwards [band_open.eventually_mem hq] with p hp hl
  have ht := band_strip hp (hl.trans_eq hs)
  have hp' := strip_cylinder ht
  have hn : 0 < z.1 - (physical p).1 := by
    rw [show z = physical q from rfl,hx,physical_strip ht]
    exact sub_pos.mpr (nw_maps ht).2.1
  rw [(hv.equations _ hp').2,dx,dy,model_d hp',model_d hp']
  apply lt_of_eq_of_lt _ (mul_neg_of_pos_of_neg
    (mul_pos (conductivity.pos p hp') hn) (sigma_det hp'))
  rw [LiquidRegular.det_formula]
  simp only [A,B,pair,Prod.fst_sub,Prod.snd_sub]
  ring

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The physical chart is an analytic local diffeomorphism. -/

open ASM.Paper Filter Set
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

variable {q : Plane}

theorem physical_det (hq : q ∈ cylinder) : 0 < (fderiv ℝ physical q).det := by
  refine sweep (P := fun p => 0 < (fderiv ℝ physical p).det) ?_
    (fun _ hp hs => physical_det_pos hp.2 (physical_unbranched hp hs)) ?_ hq
  · intro p hp
    apply physical_det_pos (strip_cylinder hp)
    have he : forward ∘ physical =ᶠ[𝓝 p] id := by
      filter_upwards [open_strip.mem_nhds hp] with z hz
      rw [Function.comp_apply,physical_strip hz,nw_inverse hz,id]
    have hx : physical p ∈ NW := (physical_strip hp).symm ▸ nw_maps hp
    have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) e₁
    rw [fderiv_comp p (forward_analytic hx).differentiableAt
      (physical_analytic p (strip_cylinder hp)).differentiableAt,fderiv_id] at hh
    intro h
    simp [h] at hh
    exact zero_ne_one (congrArg Prod.fst hh)
  intro p hp
  rw [LiquidRegular.det_formula,LiquidRegular.det_formula,physical_d_next hp,physical_d_next hp]
  simp only [J,Prod.fst_neg,Prod.snd_neg,neg_neg]
  ring_nf

theorem physical_invertible (hq : q ∈ cylinder) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt physical (L : Map) q := by
  let L := (LinearMap.equivOfDetNeZero (fderiv ℝ physical q).toLinearMap
    (physical_det hq).ne').toContinuousLinearEquiv
  exact ⟨L,(physical_analytic _ hq).differentiableAt.hasFDerivAt⟩

theorem physical_nhds (hq : q ∈ cylinder) : Filter.map physical (𝓝 q) = 𝓝 (physical q) := by
  obtain ⟨L,hL⟩ := physical_invertible hq
  exact ((physical_analytic _ hq).contDiffAt.hasStrictFDerivAt' hL
    one_ne_zero).map_nhds_eq_of_equiv

theorem physical_local (hq : q ∈ cylinder) :
    ∃ f : OpenPartialHomeomorph Plane Plane, q ∈ f.source ∧ f.source ⊆ cylinder ∧
      EqOn f physical f.source ∧ ∀ p ∈ f.target, AnalyticAt ℝ f.symm p := by
  obtain ⟨L,hL⟩ := physical_invertible hq
  have hd : ContDiffAt ℝ ω physical q := (physical_analytic _ hq).contDiffAt
  let g := hd.toOpenPartialHomeomorph physical hL (by simp)
  let f := g.restrOpen cylinder cylinder_open
  have hs : f.source ⊆ cylinder := fun _ h => h.2
  refine ⟨f,⟨hd.mem_toOpenPartialHomeomorph_source hL (by simp),hq⟩,hs,fun _ _ => rfl,?_⟩
  intro p hp
  have hr := hs (f.map_target hp)
  obtain ⟨M,hM⟩ := physical_invertible hr
  exact f.analyticAt_symm hp (physical_analytic _ hr) hM.fderiv

end AlternatingHeight.Heat.Radial

end

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Filter Set
open scoped Topology
namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

section
/-! Values of the physical chart on the seams are interior by
openness. The gradient identity therefore extends by continuity
and rotation to the full cylinder. -/

local notation "a₀" => ASM.Paper.alpha
local notation "o₀" => ((1/2,1/2) : Plane)

variable {q z : Plane} {b : ℝ}

theorem physical_band (hq : q ∈ band) : (physical q).2 ∈ Icc (0:ℝ) (1/2) := by
  have : NeBot (𝓝[gap] q) := gap_neBot _
  have ht := (physical_analytic _ (show q ∈ cylinder from hq.2)).continuousAt.snd.tendsto
  apply isClosed_Icc.mem_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := gap)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (band_open.mem_nhds hq),
    self_mem_nhdsWithin] with p hp hg
  rcases lt_or_gt_of_ne (show p.1 ≠ a₀ from hg) with hb|ha
  · have h := band_strip hp hb
    rw [physical_strip h]
    exact Ioo_subset_Icc_self (nw_quarter (nw_maps h)).2
  let r : Plane := (p.1-2*a₀,p.2)
  have hr : r ∈ strip :=
    ⟨hp.2,show -a₀ < p.1-2*a₀ by linarith,
      show p.1-2*a₀ < a₀ by linarith [hp.1.2]⟩
  have he := physical_next (strip_cylinder hr)
  rw [show advance r = p by simp [advance,r],physical_strip hr] at he
  rw [he]
  exact Ioo_subset_Icc_self (nw_quarter (nw_maps hr)).1

theorem mid_mem (hb : 0 < b) : mid b ∈ Ioo (0:ℝ) (1/2) := by
  rw [← interior_Icc,mem_interior_iff_mem_nhds]
  have he : ∀ᶠ y in 𝓝 (physical (a₀,b)), y.2 ∈ Icc (0:ℝ) (1/2) := by
    rw [← physical_nhds (show (a₀,b) ∈ cylinder from hb),eventually_map]
    exact (band_open.eventually_mem (seam_band hb)).mono fun _ hp => physical_band hp
  have ht : Tendsto (fun t => ((physical (a₀,b)).1,t)) (𝓝 (mid b)) (𝓝 (physical (a₀,b))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually he

theorem spin_liquid (hz : z ∈ liquid) : spin z ∈ liquid ∧ spin.symm z ∈ liquid := by
  have he : arctic (fold z.swap) = arctic (fold z) := by simp [arctic,fold]; ring
  have h : z.swap ∈ liquid := ⟨⟨hz.1.2,hz.1.1⟩,he.trans_lt hz.2⟩
  exact ⟨LiquidRegular.flip_liquid true h,LiquidRegular.flip_liquid false h⟩

theorem spin_grad (hz : z ∈ liquid) :
    grad candidate (spin.symm z) = spin (grad candidate z) := by
  have hr := SmoothGrid.liquid_regular hz
  change grad candidate (flipPoint false z.swap) = _
  rw [Reflection.grad_flip _ (Reflection.regular_swap hr),Reflection.grad_swap hr]
  rfl

theorem spin_puncture : spin.symm z ∈ liquid \ {o₀} ↔ z ∈ liquid \ {o₀} := by
  have he : spin.symm z = o₀ ↔ z = o₀ := by
    rw [Equiv.symm_apply_eq,show spin o₀ = o₀ by norm_num [spin]]
  simp only [Set.mem_sdiff,mem_singleton_iff,he]
  exact and_congr ⟨fun h => by simpa using (spin_liquid h).1,fun h => (spin_liquid h).2⟩ Iff.rfl

theorem physical_maps : MapsTo physical cylinder (liquid \ {o₀}) := by
  intro q hq
  refine sweep (P := fun p => physical p ∈ liquid \ {o₀}) ?_ ?_ ?_ hq
  · intro p hp
    rw [physical_strip hp]
    have hx := nw_maps hp
    have hl : nw p ∈ liquid := by
      have hf : fold (nw p) = nw p := by
        rw [fold,min_eq_left (by linarith [hx.2.1]),min_eq_left (by linarith [hx.2.2.2.1])]
      exact ⟨⟨⟨hx.1,by linarith [hx.2.1]⟩,hx.2.2.1,by linarith [hx.2.2.2.1]⟩,
        by rw [hf]; exact hx.2.2.2.2⟩
    exact ⟨hl,
      fun e => hx.2.1.ne (congrArg Prod.fst (show nw p = o₀ from e))⟩
  · rintro ⟨t,b⟩ hp hs
    change t = a₀ at hs
    subst t
    have hb : 0 < b := hp.2
    rw [physical_seam hb]
    exact ⟨(middle_mem true (mid_mem hb)).2,fun e =>
      (mid_mem hb).2.ne (congrArg Prod.snd (show ((1/2,mid b) : Plane) = o₀ from e))⟩
  intro p hp
  rw [physical_next hp]
  exact spin_puncture.symm

theorem physical_grad (hq : q ∈ cylinder) : grad candidate (physical q) = sigma q := by
  have h (p : Plane) (hp : p ∈ strip) : grad candidate (physical p) = sigma p := by
    rw [physical_strip hp,nw_grad hp,sigma_strip hp]
  refine sweep (P := fun p => grad candidate (physical p) = sigma p) h ?_ ?_ hq
  · intro p hp hs
    have hc : p ∈ cylinder := hp.2
    have ht : Tendsto (fun t : ℝ => (t,p.2)) (𝓝[<] p.1) (𝓝 p) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    have hl := (SmoothGrid.liquid_grad_continuous (physical_maps hc).1).comp
      (physical_analytic _ hc).continuousAt
    apply tendsto_nhds_unique ((hl.tendsto.comp ht).congr' _)
      ((sigma_analytic _ hc).continuousAt.tendsto.comp ht)
    filter_upwards [Ioo_mem_nhdsLT (show -a₀ < p.1 by rw [hs]; linarith [pa])] with t ht'
    exact h _ ⟨hc,ht'.1,ht'.2.trans_eq hs⟩
  intro p hp
  have he : physical (advance p) = spin.symm (physical p) := physical_next hp
  rw [he,spin_grad (physical_maps hp).1,sigma_next,spin.injective.eq_iff]
end

section
/-! Coverage of the four physical midlines, including points
arbitrarily close to a contact and to the missing center. -/

local notation "a₀" => ASM.Paper.alpha
local notation "o₀" => ((1/2,1/2) : Plane)

variable {s b : ℝ} {z : Plane}

theorem mid_small (hs : s ∈ Ioo (0:ℝ) (1/2)) : ∃ b : ℝ, 0 < b ∧ mid b < s := by
  have hl (y) (hy : y ∈ Icc s (1/2)) : ((1/2,y) : Plane) ∈ liquid := by
    rcases hy.2.eq_or_lt with rfl|ht
    · norm_num [liquid,openSquare,fold,arctic]
    exact (middle_mem true (show y ∈ Ioo (0:ℝ) (1/2) from ⟨hs.1.trans_le hy.1,ht⟩)).2
  let U (y : ℝ) := (grad candidate (1/2,y)).1
  have hu : ContinuousOn U (Icc s (1/2)) := fun y hy =>
    ((SmoothGrid.liquid_grad_continuous (hl _ hy)).fst.comp (x := y)
      (f := fun y => (1/2,y)) (by fun_prop)).continuousWithinAt
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.2.le) hu
  have hp : 0 < U y := (SmoothGrid.liquid_regular (hl _ hy)).2.2.1.1
  have ht : ContinuousAt (fun b => filling b 0) 0 :=
    (filling_dB (by rw [abs_zero]; exact mul_pos two_pos pa) 0).continuousAt
  obtain ⟨b,hb,hb'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0)
    (ht.eventually (gt_mem_nhds (show filling 0 0 < U y by rw [filling_zero]; exact hp)))).and
    self_mem_nhdsWithin).exists
  refine ⟨b,hb',lt_of_not_ge fun hh => ?_⟩
  have he := physical_grad (show (a₀,b) ∈ cylinder from hb')
  rw [physical_seam hb',sigma_seam (seam_band hb') rfl] at he
  have hm : U y ≤ U (mid b) := hmin ⟨hh,(mid_mem hb').2.le⟩
  exact hb.not_ge (hm.trans_eq (congrArg Prod.fst he))

theorem mid_onto (hs : s ∈ Ioo (0:ℝ) (1/2)) : ∃ b : ℝ, 0 < b ∧ mid b = s := by
  obtain ⟨b,hb,hl⟩ := mid_small hs
  obtain ⟨a,ha,hu⟩ := ((mid_large (sub_pos.mpr hs.2)).and_eventually
    (eventually_gt_atTop (0:ℝ))).exists
  have h : s < mid a := by linarith [(abs_lt.mp ha).1]
  exact (convex_Ioi (𝕜 := ℝ) (0:ℝ)).isPreconnected.intermediate_value
    (a := b) (b := a) hb hu (f := mid)
    (fun _ h => (mid_analytic h).continuousAt.continuousWithinAt) ⟨hl.le,h.le⟩

private theorem first_quarter (hz : z ∈ liquid \ {o₀}) (hx : z.1 ≤ 1/2) (hy : z.2 ≤ 1/2) :
    z ∈ physical '' cylinder := by
  rcases hx.eq_or_lt with hx|hx
  · have h : z.2 < 1/2 := hy.lt_of_ne fun e => hz.2 (Prod.ext hx e)
    obtain ⟨b,hb,he⟩ := mid_onto (show z.2 ∈ Ioo (0:ℝ) (1/2) from ⟨hz.1.1.2.1,h⟩)
    exact ⟨(a₀,b),hb,(physical_seam hb).trans (Prod.ext hx.symm he)⟩
  rcases hy.eq_or_lt with hy|hy
  · obtain ⟨b,hb,he⟩ := mid_onto (show z.1 ∈ Ioo (0:ℝ) (1/2) from ⟨hz.1.1.1.1,hx⟩)
    exact ⟨(-a₀,b),hb,(physical_opposite hb).trans (Prod.ext he hy.symm)⟩
  have hw := nw_mem (show z ∈ quarter from ⟨⟨hz.1.1.1.1,hx⟩,hz.1.1.2.1,hy⟩) hz.1
  exact ⟨forward z,strip_cylinder (in_strip hw),(physical_strip (in_strip hw)).trans (nw_forward hw)⟩

private theorem rotate_image (hz : spin.symm z ∈ physical '' cylinder) :
    z ∈ physical '' cylinder := by
  obtain ⟨q,hq,he⟩ := hz
  let p := q-(2*a₀,0)
  have hp : p ∈ cylinder := by
    change 0 < q.2-0
    rwa [sub_zero]
  have ha : advance p = q := by simp [advance,p]
  have hb : physical (advance p) = spin.symm (physical p) := physical_next hp
  rw [ha,he] at hb
  exact ⟨p,hp,spin.symm.injective hb.symm⟩

theorem physical_onto : SurjOn physical cylinder (liquid \ {o₀}) := by
  intro z hz
  have h₁ := spin_puncture.mpr hz
  have h₂ := spin_puncture.mpr h₁
  have h₃ := spin_puncture.mpr h₂
  rcases le_total z.1 (1/2) with hx|hx <;> rcases le_total z.2 (1/2) with hy|hy
  · exact first_quarter hz hx hy
  · exact rotate_image (first_quarter h₁ (show 1-z.2 ≤ 1/2 by linarith) hx)
  · exact rotate_image (rotate_image (rotate_image
      (first_quarter h₃ (show 1-(1-z.2) ≤ 1/2 by linarith) (show 1-z.1 ≤ 1/2 by linarith))))
  exact rotate_image (rotate_image
    (first_quarter h₂ (show 1-z.1 ≤ 1/2 by linarith) (show 1-z.2 ≤ 1/2 by linarith)))
end

end AlternatingHeight.Heat.Radial
