module

public import ASMCLT.Heat.JetNormalTaylor
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
open Filter Asymptotics
open scoped Classical Topology ContDiff
namespace AlternatingHeight.Heat.Effective.Rigid.Jet

section
/-! At any nonconstant critical point a pair of analytic conjugates has
a monomial leading term after rescaling its imaginary component. -/

local notation "J" => Complex.equivRealProdCLM
local notation "I" => Complex.I

variable {u v ρ : Scalar} {z : Point}

private def arg (z : Point) (t : ℂ) := z + J t

private def pack (u v : Scalar) (z : Point) (c : ℝ) (t : ℂ) : ℂ :=
  ((u (arg z t) - u z : ℝ) : ℂ) + (((v (arg z t) - v z)/c : ℝ) : ℂ) * I

private theorem arg_analytic (z : Point) (t : ℂ) : AnalyticAt ℝ (arg z) t :=
  analyticAt_const.add ((J).analyticAt _)

@[simp] private theorem arg_zero (z : Point) : arg z 0 = z := by simp [arg]

private theorem pack_analytic (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) (c : ℝ) :
    AnalyticAt ℝ (pack u v z c) 0 := by
  have ha := arg_analytic z 0
  have hx := (show AnalyticAt ℝ u (arg z 0) by simpa using hu).comp ha
  have hy := (show AnalyticAt ℝ v (arg z 0) by simpa using hv).comp ha
  unfold pack
  simp only [div_eq_mul_inv]
  apply AnalyticAt.add
  · exact (Complex.ofRealCLM.analyticAt _).comp (hx.sub analyticAt_const)
  · exact ((Complex.ofRealCLM.analyticAt _).comp
      ((hy.sub analyticAt_const).mul analyticAt_const)).mul analyticAt_const

private theorem pack_deriv {t : ℂ} (hu : AnalyticAt ℝ u (arg z t))
    (hv : AnalyticAt ℝ v (arg z t)) (c : ℝ) (w : ℂ) :
    fderiv ℝ (pack u v z c) t w =
      (fderiv ℝ u (arg z t) (J w) : ℂ) + ((fderiv ℝ v (arg z t) (J w)/c : ℝ) : ℂ) * I := by
  have harg : HasFDerivAt (arg z) (J).toContinuousLinearMap t :=
    (J).hasFDerivAt.const_add z
  have hd := (hu.differentiableAt.hasFDerivAt.comp t harg).sub_const (u z)
  have he := ((hv.differentiableAt.hasFDerivAt.comp t harg).sub_const (v z)).mul_const c⁻¹
  have hf := (Complex.ofRealCLM.hasFDerivAt.comp t hd).add
    ((Complex.ofRealCLM.hasFDerivAt.comp t he).mul_const I)
  unfold pack
  simp only [div_eq_mul_inv]
  refine (DFunLike.congr_fun hf.fderiv w).trans ?_
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    ContinuousLinearEquiv.coe_coe,smul_eq_mul,mul_comm]

private def projection : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  let R := Complex.ofRealCLM.comp Complex.reCLM
  R.comp (ContinuousLinearMap.apply ℝ ℂ I) -
    I • R.comp (ContinuousLinearMap.apply ℝ ℂ 1)

private theorem algebra {F : ℂ →L[ℝ] ℂ} {x y a c : ℝ}
    (hx : F 1 = (x:ℂ) + ((-(a*y)/c : ℝ) : ℂ)*I)
    (hy : F I = (y:ℂ) + ((a*x/c : ℝ) : ℂ)*I) :
    defect F = ((1 - a/c : ℝ) : ℂ) * projection F := by
  change F I - I * F 1 = ((1 - a/c : ℝ) : ℂ) *
    (((F I).re : ℂ) - I*((F 1).re : ℂ))
  rw [hx,hy]
  apply Complex.ext <;> simp <;> ring

theorem normal (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) (hρ : AnalyticAt ℝ ρ z)
    (hpos : 0 < ρ z) (h : ∀ᶠ x in 𝓝 z, fderiv ℝ v x (0,1) = ρ x * fderiv ℝ u x (1,0) ∧
      fderiv ℝ v x (1,0) = -(ρ x * fderiv ℝ u x (0,1)))
    (hcrit : fderiv ℝ u z = 0) (hvar : ¬ u =ᶠ[𝓝 z] fun _ => u z) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ A : ℂ, A ≠ 0 ∧
      (fun h : Point => ((u (z+h) - u z : ℝ) : ℂ) + (((v (z+h) - v z)/ρ z : ℝ) : ℂ) * I -
        A * ((h.1 : ℂ) + (h.2 : ℂ) * I)^n) =o[𝓝 0] (fun h : Point => ‖h‖ ^ n) := by
  let a (t : ℂ) := ((1-ρ (arg z t)/ρ z : ℝ) : ℂ)
  let w := pack u v z (ρ z)
  have hs : AnalyticAt ℝ a 0 := by
    have hv := (show AnalyticAt ℝ ρ (arg z 0) by simpa using hρ).comp (arg_analytic z 0)
    unfold a
    simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_const.sub (hv.mul analyticAt_const))
  have ha : a 0 = 0 := by simp [a,hpos.ne']
  have ht : Tendsto (arg z) (𝓝 0) (𝓝 z) := by
    simpa using (arg_analytic z 0).continuousAt.tendsto
  have hp : ∀ᶠ t in 𝓝 0, defect (fderiv ℝ w t) = a t * projection (fderiv ℝ w t) := by
    filter_upwards [ht.eventually hu.eventually_analyticAt,
      ht.eventually hv.eventually_analyticAt,ht.eventually h] with t hu' hv' he
    apply algebra (x := fderiv ℝ u (arg z t) (1,0)) (y := fderiv ℝ u (arg z t) (0,1))
    · unfold w
      rw [pack_deriv hu' hv',show J 1 = (1,0) from rfl,he.2]
    · unfold w
      rw [pack_deriv hu' hv',show J I = (0,1) from rfl,he.1]
  have hw : w 0 = 0 := by simp [w,pack]
  have hc : fderiv ℝ w 0 1 = 0 := by
    have hu' : AnalyticAt ℝ u (arg z 0) := by simpa using hu
    have hv' : AnalyticAt ℝ v (arg z 0) := by simpa using hv
    unfold w
    rw [pack_deriv hu' hv',arg_zero,show J 1 = (1,0) from rfl,h.self_of_nhds.2,hcrit]
    simp
  have hn : ¬ w =ᶠ[𝓝 0] 0 := by
    intro he
    apply hvar
    have hj : Tendsto (fun y => (J).symm (y-z)) (𝓝 z) (𝓝 0) := by
      simpa only [Function.comp_def,Pi.sub_apply,id_eq,sub_self,map_zero] using ((J).symm.continuous.comp (continuous_id.sub (continuous_const : Continuous fun _ : Point => z))).tendsto z
    filter_upwards [hj.eventually he] with y hy
    have hr := congrArg Complex.re hy
    have eq : arg z ((J).symm (y-z)) = y := by
      rw [arg,ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel]
    simpa only [w,pack,eq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Pi.zero_apply,Complex.zero_re,
      sub_eq_zero] using hr
  obtain ⟨n,hn,A,hA,he⟩ := normal_complex (pack_analytic hu hv (ρ z)) hs ha
    projection hp hw hc hn
  refine ⟨n,hn,A,hA,?_⟩
  have hj : Tendsto (J).symm (𝓝 0) (𝓝 0) := by simpa using (J).symm.continuous.tendsto 0
  have hb : (fun x : Point => ‖(J).symm x‖ ^ n) =O[𝓝 0] (fun x : Point => ‖x‖ ^ n) :=
    ((J).symm.toContinuousLinearMap.isBigO_id _).norm_norm.pow n
  have hh := (he.comp_tendsto hj).trans_isBigO hb
  simp only [Function.comp_def,pack,arg,ContinuousLinearEquiv.apply_symm_apply] at hh
  simpa only [Complex.equivRealProdCLM_symm_apply] using hh
end

section
/-! Blow-up convergence of the rescaled profile on a compact set. -/

theorem rescale {n : ℕ} {A : ℂ} {W : Point → ℂ}
    (hW : (fun h : Point => W h - A * (((h.1 : ℂ) + (h.2 : ℂ) * Complex.I))^n) =o[𝓝 0] (fun h : Point => ‖h‖ ^ n))
    {K : Set Point} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ h ∈ K, ‖W (t • h) / (t^n : ℂ) - A * (((h.1 : ℂ) + (h.2 : ℂ) * Complex.I))^n‖ ≤ δ := by
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  let B := max c 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right ..)
  have h₁ : 0 < δ/B^n := by positivity
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hW.bound h₁)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r/B)] with t ht
  intro y hy
  have hty : ‖t • y‖ ≤ t*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_left ((hc _ hy).trans (le_max_left ..)) ht.1.le
  have hd : dist (t • y) (0 : Point) < r := by
    rw [dist_zero_right]
    exact hty.trans_lt ((lt_div_iff₀ hB).mp ht.2)
  have hw := h hd
  have hs : (((t • y).1 : ℂ) + ((t • y).2 : ℂ) * Complex.I) = (t:ℂ) * ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I) := by
    simp
    ring
  rw [hs,mul_pow,Real.norm_of_nonneg (by positivity)] at hw
  have ht₀ : 0 < t := ht.1
  have ht' : (t : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht₀.ne')
  have he : W (t • y) / (t:ℂ)^n - A * (((y.1 : ℂ) + (y.2 : ℂ) * Complex.I))^n =
      (W (t • y) - A*((t:ℂ)^n * (((y.1 : ℂ) + (y.2 : ℂ) * Complex.I))^n)) / (t:ℂ)^n := by
    rw [div_sub' ht']
    ring
  rw [he,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht₀,
    div_le_iff₀ (by positivity)]
  refine hw.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hty n)
    h₁.le).trans_eq ?_)
  rw [mul_pow]
  field_simp
end

section
/-! Two distinct branches over a common value, with transverse horizontal
derivatives. A small common rotation avoids vertical tangencies. -/

open Complex

private theorem tilt_nonzero {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), (c * (1 + (t:ℂ) * I)^m).re ≠ 0 := by
  have hd : HasDerivAt (fun t : ℂ => c * (1 + t * I)^m) (c * m * I) (↑(0:ℝ)) := by
    simpa [mul_assoc] using
      (((((hasDerivAt_id (0:ℂ)).mul_const I).const_add 1).pow m).const_mul c)
  by_cases hx : c.re = 0
  · have hy : c.im ≠ 0 := fun h => hc (Complex.ext hx h)
    have h : (c * m * I).re ≠ 0 := by simp [hy,hm.ne']
    exact hd.real_of_complex.eventually_ne h
  exact eventually_nhdsWithin_of_eventually_nhds
    (hd.real_of_complex.continuousAt.eventually_ne (by simpa using hx))

theorem preimages {A : ℂ} {n : ℕ} (hA : A ≠ 0) (hn : 2 ≤ n) :
    ∃ w r s : ℂ, 0 < w.re ∧ r ≠ s ∧ A * r^n = w ∧ A * s^n = w ∧
      (A * (n : ℂ) * r^(n-1)).re ≠ 0 ∧ (A * (n : ℂ) * s^(n-1)).re ≠ 0 := by
  have hn' : n ≠ 0 := by omega
  let r := A⁻¹ ^ ((n:ℂ)⁻¹)
  have hr : r^n = A⁻¹ := cpow_nat_inv_pow _ hn'
  let ζ := exp (2 * Real.pi * I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn'
  let s := r*ζ
  have hs : s^n = A⁻¹ := by rw [show s = _ from rfl,mul_pow,hz.pow_eq_one,mul_one,hr]
  have hne (x : ℂ) (h : x^n = A⁻¹) : x ≠ 0 := by
    intro he
    rw [he,zero_pow hn'] at h
    exact (inv_ne_zero hA) h.symm
  have hφ (x : ℂ) (h : x^n = A⁻¹) :
      ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),
        (A * (n : ℂ) * (x * (1 + (t:ℂ) * I))^(n-1)).re ≠ 0 := by
    simp_rw [mul_pow x,mul_assoc]
    simpa only [mul_assoc] using tilt_nonzero
      (c := A * (n : ℂ) * x^(n-1))
      (mul_ne_zero (mul_ne_zero hA (Nat.cast_ne_zero.mpr hn')) (pow_ne_zero _ (hne x h)))
      (by omega : 0 < n-1)
  have hp : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), 0 < ((1+(t:ℂ)*I)^n).re := by
    have hc : Continuous (fun t : ℝ => ((1+(t:ℂ)*I)^n).re) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      ((hc.tendsto 0).eventually (lt_mem_nhds (by simp : (0:ℝ) < ((1+((0:ℝ):ℂ)*I)^n).re)))
  obtain ⟨t,ht,hu,hv⟩ := (hp.and ((hφ r hr).and (hφ s hs))).exists
  let d := 1+(t:ℂ)*I
  have hd : d ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp [d] at he'
  refine ⟨d^n,r*d,s*d,ht,?_,?_,?_,hu,hv⟩
  · intro he
    have he' := mul_right_cancel₀ hd he
    apply hz.ne_one hn
    apply mul_left_cancel₀ (hne r hr)
    exact he'.symm.trans (mul_one _).symm
  · rw [mul_pow,hr,← mul_assoc,mul_inv_cancel₀ hA,one_mul]
  · rw [mul_pow,hs,← mul_assoc,mul_inv_cancel₀ hA,one_mul]
end

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! A regular point of a complex polynomial supplies a rectangle
stable under uniform perturbations. Two such rectangles are obtained
over one target with positive real part. -/

open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def coord (z : Point) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

@[simp] theorem coord_re (z : Point) : (coord z).re = z.1 := by simp [coord]
@[simp] theorem coord_im (z : Point) : (coord z).im = z.2 := by simp [coord]

def Stable (B : Box) (H : ℂ → ℂ) (w : ℂ) (δ : ℝ) : Prop :=
  ∀ (U V : Scalar), (∀ z ∈ B.carrier,
    |U z - (H (coord z)).re| ≤ δ ∧ |V z - (H (coord z)).im| ≤ δ) →
    ∀ d, ∀ hd : 0 < d, d ≤ δ →
    ∃ l t, Cross B U V (window w.re hd) (window w.im hd) l t

private theorem aspect {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ η ε : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ε ∧
      |b| * η + 2*ε ≤ |a| ∧ (|a|+|b|)*(2*ε) ≤ (a^2+b^2)*η := by
  have h₁ : ∀ᶠ η : ℝ in 𝓝 0, |b| * η < |a| :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using abs_pos.mpr ha))
  obtain ⟨η,hη,hη',hη''⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds ((show ∀ᶠ t in 𝓝 (0:ℝ), t < 1 from gt_mem_nhds zero_lt_one).and h₁))).exists
  have hp : 0 < (a^2+b^2)*η := mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha)
    (sq_nonneg b)) hη
  have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, |b| * η + 2*ε < |a| :=
    (show Continuous (fun t : ℝ => |b| *η+2*t) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hη''))
  have h₃ : ∀ᶠ ε : ℝ in 𝓝 0, (|a|+|b|)*(2*ε) < (a^2+b^2)*η :=
    (show Continuous (fun t : ℝ => (|a|+|b|)*(2*t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hp))
  obtain ⟨ε,hε,h₂',h₃'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (h₂.and h₃))).exists
  exact ⟨η,ε,hη,hη'.le,hε,h₂'.le,h₃'.le⟩

private theorem add_error {a b c d e : ℝ} (h : |a-b| ≤ e/2) (k : |b-c-d| ≤ e/2) :
    |a-c-d| ≤ e := by
  rw [show a-c-d = (a-b) + (b-c-d) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem regular {H : ℂ → ℂ} {K z w : ℂ} (h : HasDerivAt H K z) (hk : K.re ≠ 0)
    (hw : H z = w) {S : Set ℂ} (hs : S ∈ 𝓝 z) :
    ∃ B : Box, ∃ δ > 0, MapsTo coord B.carrier S ∧ Stable B H w δ := by
  obtain ⟨η,ε,hη,hη',hε,h₁,h₂⟩ := aspect hk K.im
  have h₀ := h.isLittleO.bound (show 0 < ε/4 by positivity)
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs h₀)
  let r := t/3
  have hr : 0 < r := by unfold r; positivity
  have hηr := mul_pos hη hr
  let B := rectangle z.re z.im hr hηr
  have inB (x : Point) (hx : x ∈ B.carrier) : ‖coord x-z‖ ≤ 2*r := by
    obtain ⟨hx₁,hx₂⟩ := rectangle_mem.mp hx
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im,coord_re,coord_im]
    linarith only [hx₁,hx₂,mul_le_mul_of_nonneg_right hη' hr.le]
  have hsub : MapsTo coord B.carrier (Metric.ball z t) := by
    intro x hx
    rw [Metric.mem_ball,dist_eq_norm]
    exact (inB x hx).trans_lt (by unfold r; linarith)
  refine ⟨B,ε*r/2,by positivity,fun _ hx => (ht' (hsub hx)).1,?_⟩
  intro U V huv d hd hd'
  have hp : d ≤ ε*r := by linarith
  refine linear_cross hk hr hηr hd hp (b := K.im) ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right h₁ hr.le]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hr.le]
  intro x hx
  have herr : ‖H (coord x) - w - K * (coord x - z)‖ ≤ ε*r/2 := by
    rw [← hw,mul_comm K]
    exact (ht' (hsub hx)).2.trans
      ((mul_le_mul_of_nonneg_left (inB _ hx) (by positivity : 0 ≤ ε/4)).trans_eq (by ring))
  have h₃ := (Complex.abs_re_le_norm _).trans herr
  have h₄ := (Complex.abs_im_le_norm _).trans herr
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,coord_re,coord_im]
    at h₃ h₄
  exact ⟨add_error (huv x hx).1 h₃,add_error (huv x hx).2 (by rwa [add_comm] at h₄)⟩

theorem Stable.mono {B : Box} {H : ℂ → ℂ} {w : ℂ} {δ ε : ℝ} (h : Stable B H w δ)
    (he : ε ≤ δ) : Stable B H w ε :=
  fun U V hv d hd hd' => h U V
    (fun z hz => ⟨(hv z hz).1.trans he,(hv z hz).2.trans he⟩) d hd (hd'.trans he)

theorem two_regular {A : ℂ} {n : ℕ} (ha : A ≠ 0) (hn : 2 ≤ n) :
    ∃ (C D : Box) (w : ℂ) (δ : ℝ), 0 < δ ∧ δ < w.re ∧ Disjoint C.carrier D.carrier ∧
      Stable C (fun z => A * z^n) w δ ∧ Stable D (fun z => A * z^n) w δ := by
  obtain ⟨w,r,s,hw,hrs,hr,hs,h₁,h₂⟩ := preimages ha hn
  obtain ⟨S,T,hS,hT,hd⟩ := t2_separation_nhds hrs
  have he (z : ℂ) : HasDerivAt (fun z => A * z^n) (A * (n : ℂ) * z^(n-1)) z := by
    simpa [mul_assoc] using (((hasDerivAt_id' z).pow n).const_mul A)
  obtain ⟨C,α,hα,hc,hc'⟩ := regular (he r) h₁ hr hS
  obtain ⟨D,β,hβ,hb,hb'⟩ := regular (he s) h₂ hs hT
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hw (lt_min hα hβ))
  refine ⟨C,D,w,δ,hδ,lt_of_lt_of_le hδ' (min_le_left _ _),?_,hc'.mono
    (hδ'.le.trans ((min_le_right _ _).trans (min_le_left _ _))),hb'.mono
    (hδ'.le.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd (hc hx) (hb hy)

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! The flux bound excludes a critical zero. Only uniform approximation
on a small compact neighborhood of the proposed zero is needed. -/

open Filter Set Asymptotics
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def Admits (u v : Scalar) (z : Point) :=
  ∃ S ∈ 𝓝 z, ∃ L > (0:ℝ), ∀ (p : Gate), 0 < p.lo → p.hi < L →
    ∀ K ⊆ S, IsCompact K → ∀ ε > (0:ℝ),
    ∃ (U V : Scalar) (B : Box) (c : ℝ), K ⊆ B.carrier ∧ Smooth B U ∧ Smooth B V ∧
      (∀ x ∈ B.carrier, 0 ≤ jac U V x) ∧ Bounds B U V p c ∧
      ∀ x ∈ K, |U x-u x| ≤ ε ∧ |V x-v x| ≤ ε

variable {u v ρ : Scalar} {z : Point}

private theorem estimate {x y a b s δ : ℝ} (hs : 0 < s)
    (h : |(x-a)/s-b| ≤ δ/2) (he : |y-x| ≤ δ/2*s) : |(y-a)/s-b| ≤ δ := by
  have he' : |(y-x)/s| ≤ δ/2 := by
    rw [abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr he
  rw [show (y-a)/s-b = (y-x)/s+((x-a)/s-b) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h,he'])

private theorem errors {a b q t d : ℝ} {n : ℕ} {A : ℂ}
    (h : ‖((a : ℂ) + ((b/q : ℝ) : ℂ) * Complex.I) / (t^n : ℂ) - A‖ ≤ d) :
    |a/(t^n) - A.re| ≤ d ∧ |b/(q*t^n) - A.im| ≤ d := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  simp only [← Complex.ofReal_pow,div_eq_mul_inv,← Complex.ofReal_inv,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,sub_zero,
    add_zero,zero_add] at hr hi
  constructor
  · simpa [div_eq_mul_inv] using hr
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hi

private theorem shrink {S K : Set Point} (hs : S ∈ 𝓝 z) (hk : IsCompact K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, MapsTo (fun x => z + t • x) K S := by
  apply eventually_nhdsWithin_of_eventually_nhds
  exact hk.eventually_forall_of_forall_eventually (P := fun t x => z + t • x ∈ S)
    fun x _ => (show Continuous (fun p : ℝ × Point => z + p.1 • p.2) by fun_prop).continuousAt.eventually (by simpa using hs)

theorem Admits.exclude {n : ℕ} {A : ℂ} {q : ℝ} (h : Admits u v z) (hq : 0 < q)
    (hz : u z = 0) (hn : 2 ≤ n) (ha : A ≠ 0)
    (hw : (fun h : Point => ((u (z+h) - u z : ℝ) : ℂ) +
        (((v (z+h) - v z)/q : ℝ) : ℂ) * Complex.I -
        A * ((h.1 : ℂ) + (h.2 : ℂ) * Complex.I)^n) =o[𝓝 0] fun h : Point => ‖h‖ ^ n) :
    False := by
  obtain ⟨C,D,w,δ,hδ,hdw,he,hc,hd⟩ := two_regular ha hn
  obtain ⟨S,hS,L,hL,h⟩ := h
  let K := C.carrier ∪ D.carrier
  have hk : IsCompact K := isCompact_Icc.union isCompact_Icc
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, u z + t^n * (w.re+δ) < L := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (show Continuous (fun t : ℝ => u z + t^n * (w.re+δ)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [hz,zero_pow (show n ≠ 0 by omega)] using hL))
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hl,hs,hw'⟩ :=
    (ht₁.and (ht₀.and ((shrink hS hk).and (rescale hw hk (half_pos hδ))))).exists
  have hp := pow_pos ht n
  have hq' := mul_pos hq hp
  let p := (window w.re hδ).affine (u z) hp
  have hp' : 0 < p.lo := by
    change 0 < u z + t^n*(w.re-δ)
    rw [hz,zero_add]
    exact mul_pos hp (sub_pos.mpr hdw)
  let j := fun x => z + t • x
  let ε := min (δ/2*t^n) (δ/2*(q*t^n))
  have hε : 0 < ε := lt_min (mul_pos (half_pos hδ) hp) (mul_pos (half_pos hδ) hq')
  obtain ⟨U,V,B,c,hb,hu,hv,hj,hs',hx⟩ :=
    h p hp' hl (j '' K) (mapsTo_iff_image_subset.mp hs) (hk.image (by unfold j; fun_prop)) ε hε
  let f := localize U z t (u z) (t^n)
  let g := localize V z t (v z) (q*t^n)
  have hfg (x : Point) (hx' : x ∈ K) :
      |f x - (A * coord x^n).re| ≤ δ ∧ |g x - (A * coord x^n).im| ≤ δ := by
    obtain ⟨h₁,h₂⟩ := errors (hw' x hx')
    obtain ⟨h₃,h₄⟩ := hx (j x) (mem_image_of_mem _ hx')
    exact ⟨estimate hp h₁ (h₃.trans (min_le_left _ _)),
      estimate hq' h₂ (h₄.trans (min_le_right _ _))⟩
  obtain ⟨l,r,sc⟩ := hc f g (fun _ hx => hfg _ (Or.inl hx)) δ hδ le_rfl
  obtain ⟨a,b,sd⟩ := hd f g (fun _ hx => hfg _ (Or.inr hx)) δ hδ le_rfl
  apply hs'.no_two hu hv hj _ _ (Box.disjoint_zoom he z ht)
    (sc.zoom ht hp hq') (sd.zoom ht hp hq')
  · rw [Box.carrier_zoom]
    exact (image_mono subset_union_left).trans hb
  rw [Box.carrier_zoom]
  exact (image_mono subset_union_right).trans hb

theorem Admits.regular (h : Admits u v z)
    (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) (hρ : AnalyticAt ℝ ρ z)
    (hpos : 0 < ρ z) (hs : ∀ᶠ x in 𝓝 z, dy v x = ρ x * dx u x ∧ dx v x = -(ρ x * dy u x))
    (hvar : ¬ u =ᶠ[𝓝 z] fun _ => u z) (hz : u z = 0) : fderiv ℝ u z ≠ 0 := by
  intro hcrit
  obtain ⟨n,hn,A,ha,hw⟩ := normal hu hv hρ hpos hs hcrit hvar
  exact h.exclude hpos hz hn ha hw

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Angular averaging on the open cylinder preserves smoothness and
the stream equations. We use the same real interval of translations
for all heights, with no extension across either end. -/

open Filter Set MeasureTheory Metric
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def cylinder : Set Point := {z | 0 < z.2}
theorem cylinder_open : IsOpen cylinder := isOpen_lt continuous_const continuous_snd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Point → E} {k : ℝ → ℝ} {z : Point} {r : ℝ}

def blur (k : ℝ → ℝ) (r : ℝ) (u : Point → E) (z : Point) :=
  ∫ t in Icc (-r) r, k t • u (z + (t,0))

theorem shift_mem (hz : z ∈ cylinder) (t : ℝ) : z + (t,0) ∈ cylinder := by
  change 0 < z.2 + 0
  rwa [add_zero]

omit [CompleteSpace E] in
theorem blur_int (hk : Continuous k) (hu : AnalyticOnNhd ℝ u cylinder)
    (hz : z ∈ cylinder) (r : ℝ) :
    IntegrableOn (fun t => k t • u (z+(t,0))) (Icc (-r) r) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro t _
  exact (hk.continuousAt.smul ((hu _ (shift_mem hz t)).continuousAt.comp_of_eq
    (continuousAt_const.add (continuousAt_id.prodMk continuousAt_const)) rfl)).continuousWithinAt

theorem blur_deriv (hk : Continuous k) (hu : AnalyticOnNhd ℝ u cylinder)
    (hz : z ∈ cylinder) (r : ℝ) :
    HasFDerivAt (blur k r u) (blur k r (fderiv ℝ u) z) z := by
  obtain ⟨a,ha,ha'⟩ := nhds_basis_closedBall.mem_iff.mp (cylinder_open.mem_nhds hz)
  have hd : AnalyticOnNhd ℝ (fderiv ℝ u) cylinder := fun x hx => (hu x hx).fderiv
  let D := fun (x : Point) (t : ℝ) => k t • fderiv ℝ u (x+(t,0))
  have hc : ContinuousOn (Function.uncurry D) (closedBall z a ×ˢ Icc (-r) r) := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    have ht : Continuous (fun p : Point × ℝ => p.1 + (p.2,0)) := by fun_prop
    exact ((hk.comp continuous_snd).continuousAt.smul
      ((hd _ (shift_mem (ha' hx) t)).continuousAt.comp_of_eq ht.continuousAt rfl)).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z a).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hn := closedBall_mem_nhds z ha
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x t => k t • u (x+(t,0)))
    (F' := D) hn ?_ (blur_int hk hu hz r) (blur_int hk hd hz r).aestronglyMeasurable ?_
    (integrableOn_const (C := C) measure_Icc_lt_top.ne) ?_
  · exact Eventually.mono hn fun x hx => (blur_int hk hu (ha' hx) r).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => hC (x,t) ⟨hx,ht⟩
  exact Eventually.of_forall fun t x hx => ((hasFDerivAt_comp_add_right (t,0)).mpr
    (hu _ (shift_mem (ha' hx) t)).differentiableAt.hasFDerivAt).const_smul (k t)

theorem blur_smooth (hk : Continuous k) (hu : AnalyticOnNhd ℝ u cylinder)
    (hz : z ∈ cylinder) (r : ℝ) : ContDiffAt ℝ 2 (blur k r u) z := by
  have hd : AnalyticOnNhd ℝ (fderiv ℝ u) cylinder := fun x hx => (hu x hx).fderiv
  have he : AnalyticOnNhd ℝ (fderiv ℝ (fderiv ℝ u)) cylinder := fun x hx => (hd x hx).fderiv
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨blur k r (fderiv ℝ u),
    ⟨_,cylinder_open.mem_nhds hz,fun _ hx => blur_deriv hk hu hx r⟩,?_⟩
  exact contDiffAt_one_iff.mpr ⟨blur k r (fderiv ℝ (fderiv ℝ u)),_,cylinder_open.mem_nhds hz,
    fun _ hx => (blur_deriv hk he hx r).continuousAt.continuousWithinAt,
    fun _ hx => blur_deriv hk hd hx r⟩

theorem blur_d (hk : Continuous k) (hu : AnalyticOnNhd ℝ u cylinder)
    (hz : z ∈ cylinder) (r : ℝ) (w : Point) :
    fderiv ℝ (blur k r u) z w = blur k r (fun z => fderiv ℝ u z w) z := by
  have hd : AnalyticOnNhd ℝ (fderiv ℝ u) cylinder := fun x hx => (hu x hx).fderiv
  rw [(blur_deriv hk hu hz r).fderiv,blur,ContinuousLinearMap.integral_apply (blur_int hk hd hz r)]
  rfl

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace AlternatingHeight.Heat.Effective.Rigid.Jet

section
/-! Positive compact averaging kernels with strictly signed derivative
on the two halves of the open support. -/

structure Kernel (k : ℝ → ℝ) (r : ℝ) : Prop where
  radius : 0 < r
  smooth : ContDiff ℝ 1 k
  nonneg : ∀ x, 0 ≤ k x
  mass : (∫ x in Icc (-r) r, k x) = 1
  peak : 1 ≤ 2*r*k 0
  outside : ∀ x, r ≤ |x| → k x = 0
  left : ∀ x, |x| < r → x < 0 → 0 < deriv k x
  right : ∀ x, |x| < r → 0 < x → deriv k x < 0

variable {k : ℝ → ℝ} {r : ℝ}

theorem Kernel.support (h : Kernel k r) {x : ℝ} (hx : r ≤ |x|) :
    k x = 0 ∧ deriv k x = 0 :=
  ⟨h.outside x hx,IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun t => (h.outside x hx).le.trans (h.nonneg t))⟩

private def bump (r x : ℝ) := expNegInvGlue (r^2-x^2)

private theorem bump_diff (r x : ℝ) :
    HasDerivAt (bump r) (((r^2-x^2)⁻¹^2 * bump r x) * (-(2*x))) x := by
  have hg (u : ℝ) :
      HasDerivAt expNegInvGlue (u⁻¹^2 * expNegInvGlue u) u := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u
  have hs : HasDerivAt (fun t => r^2-t^2) (-(2*x)) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_sub (r^2)
  exact (hg _).comp x hs

private theorem bump_pos {x : ℝ} (hx : |x| < r) : 0 < bump r x :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr (sq_lt_sq.mpr (hx.trans_le (le_abs_self r))))

theorem kernel (hr : 0 < r) : ∃ k, Kernel k r := by
  let Z := ∫ x in Icc (-r) r, bump r x
  have hf : ContDiff ℝ 1 (bump r) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hi : IntegrableOn (bump r) (Icc (-r) r) :=
    hf.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hz : 0 < Z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => expNegInvGlue.nonneg (r^2-x^2)) hi).mpr
    refine lt_of_lt_of_le ((Measure.measure_Ioo_pos volume).mpr (neg_lt_self hr)) (measure_mono ?_)
    exact fun x hx => ⟨(bump_pos (abs_lt.mpr hx)).ne',hx.1.le,hx.2.le⟩
  let f := fun x => Z⁻¹*bump r x
  have hd (x : ℝ) : deriv f x = Z⁻¹ * (((r^2-x^2)⁻¹^2 * bump r x) * (-(2*x))) :=
    ((bump_diff r x).const_mul Z⁻¹).deriv
  have hsg {x : ℝ} (hx : |x| < r) : 0 < (r^2-x^2)⁻¹^2 * bump r x := by
    have hp : 0 < r^2-x^2 := sub_pos.mpr (sq_lt_sq.mpr (hx.trans_le (le_abs_self r)))
    exact mul_pos (by positivity) (bump_pos hx)
  refine ⟨f,hr,contDiff_const.mul hf,fun x => mul_nonneg (by positivity)
    (expNegInvGlue.nonneg _),?_,?_,?_,?_,?_⟩
  · unfold f; rw [integral_const_mul]
    exact inv_mul_cancel₀ hz.ne'
  · have hb : Z ≤ 2*r*bump r 0 := by
      have h := setIntegral_mono_on hi
        (integrableOn_const (C := bump r 0) measure_Icc_lt_top.ne) measurableSet_Icc
        (fun x _ => expNegInvGlue.monotone (show r^2-x^2 ≤ r^2-(0:ℝ)^2 by nlinarith [sq_nonneg x]))
      rw [setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self hr.le),smul_eq_mul] at h
      simpa [two_mul] using h
    change 1 ≤ 2*r*(Z⁻¹*bump r 0)
    rw [mul_left_comm,inv_mul_eq_div]
    exact (one_le_div hz).mpr hb
  · intro x hx
    have ht := sq_le_sq.mpr ((abs_of_pos hr).le.trans hx)
    simp [f,bump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)]
  · intro x hx hn
    rw [hd]
    exact mul_pos (by positivity) (mul_pos (hsg hx) (by linarith))
  intro x hx hp
  rw [hd]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (hsg hx) (by linarith))
end

section
/-! Conjugate pairs for a periodic conductivity depending only on the
second coordinate, and approximation by narrow angular averages. -/

def Period (u : Scalar) (L : ℝ) := ∀ z ∈ cylinder, u (z+(L,0)) = u z

def Center (u : Scalar) := ∃ m, ∀ ε > (0:ℝ), ∀ᶠ y in atTop, ∀ x, |u (x,y)-m| ≤ ε

structure Stream (u v ρ : Scalar) (L : ℝ) : Prop where
  first : AnalyticOnNhd ℝ u cylinder
  second : AnalyticOnNhd ℝ v cylinder
  radial : AnalyticOnNhd ℝ ρ cylinder
  pos : ∀ z ∈ cylinder, 0 < ρ z
  const : ∀ z ∈ cylinder, ∀ t, ρ (z+(t,0)) = ρ z
  first_period : Period u L
  second_period : Period v L
  equations : ∀ z ∈ cylinder, dy v z = ρ z * dx u z ∧ dx v z = -(ρ z * dy u z)
  center : Center u

variable {u v ρ : Scalar} {L r a b : ℝ} {k : ℝ → ℝ} {z : Point}

theorem Period.dy_period (h : Period u L) : Period (dy u) L := by
  intro z hz
  have he : (fun x => u (x+(L,0))) =ᶠ[𝓝 z] u := by
    filter_upwards [cylinder_open.mem_nhds hz] with x hx
    exact h x hx
  rw [dy,dy,← fderiv_comp_add_right,he.fderiv_eq]

theorem Period.blur (h : Period u L) (k : ℝ → ℝ) (r : ℝ) : Period (blur k r u) L := by
  intro z hz
  unfold Jet.blur
  apply integral_congr_ae
  filter_upwards with t
  rw [add_right_comm z,h _ (shift_mem hz t)]

theorem Stream.jac_sign (h : Stream u v ρ L) (hk : Kernel k r) (hz : z ∈ cylinder) :
    0 ≤ jac (blur k r u) (blur k r v) z := by
  have aux {f g : Scalar} {c : ℝ} (he : ∀ t, f (z+(t,0)) = c * g (z+(t,0))) :
      blur k r f z = c * blur k r g z := by
    rw [blur,blur,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [he t,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have h₁ : dy (blur k r v) z = ρ z * dx (blur k r u) z := by
    rw [dx,dy,blur_d hk.smooth.continuous h.first hz,blur_d hk.smooth.continuous h.second hz]
    exact aux fun t => (h.equations _ (shift_mem hz t)).1.trans
      (by rw [h.const z hz t]; rfl)
  have h₂ : dx (blur k r v) z = -ρ z * dy (blur k r u) z := by
    rw [dx,dy,blur_d hk.smooth.continuous h.first hz,blur_d hk.smooth.continuous h.second hz]
    exact aux fun t => (h.equations _ (shift_mem hz t)).2.trans
      (by rw [h.const z hz t,neg_mul]; rfl)
  rw [jac,h₁,h₂]
  convert mul_nonneg (h.pos _ hz).le
    (add_nonneg (sq_nonneg (dx (blur k r u) z)) (sq_nonneg (dy (blur k r u) z))) using 1
  ring

theorem Kernel.control (hk : Kernel k r) (hu : AnalyticOnNhd ℝ u cylinder)
    (hz : z ∈ cylinder) {m ε : ℝ}
    (h : ∀ t ∈ Icc (-r) r, |u (z+(t,0))-m| ≤ ε) : |blur k r u z - m| ≤ ε := by
  have hi : IntegrableOn k (Icc (-r) r) :=
    hk.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hm : m = ∫ t in Icc (-r) r, k t * m := by rw [integral_mul_const,hk.mass,one_mul]
  rw [blur,hm,← integral_sub (blur_int hk.smooth.continuous hu hz r) (hi.mul_const m),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const ε) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [smul_eq_mul,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hk.nonneg _)]
    exact mul_le_mul_of_nonneg_left (h t ht) (hk.nonneg t)
  rw [integral_mul_const,hk.mass,one_mul]

theorem narrow {K : Set Point} (hu : AnalyticOnNhd ℝ u cylinder) (hK : IsCompact K)
    (hs : K ⊆ cylinder) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ k, Kernel k r → ∀ z ∈ K, |blur k r u z-u z| ≤ ε := by
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ K, |u (z+(t,0))-u z| < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have ht : ContinuousAt (fun p : ℝ × Point => u (p.2+(p.1,0))) (0,z) :=
      (hu z (hs hz)).continuousAt.comp_of_eq (by fun_prop) (by simp)
    have hg : ContinuousAt (fun p : ℝ × Point => u p.2) (0,z) :=
      (hu z (hs hz)).continuousAt.comp_of_eq continuousAt_snd rfl
    exact (ht.sub hg).abs.eventually (gt_mem_nhds (by simpa [show ((0,0) : Point) = 0 from rfl] using hε))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hc
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr k hk z hz
  refine hk.control hu (hs hz) fun t ht => (hd (y := t) ?_ z hz).le
  rw [Real.dist_eq,sub_zero]
  exact (abs_le.mpr ht).trans_lt hr.2

theorem Center.avoid (h : Center u) (hu : AnalyticOnNhd ℝ u cylinder) :
    ∃ M > (0:ℝ), ∀ p : Gate, 0 < p.lo → p.hi < M → ∀ {r k}, Kernel k r →
      ∀ᶠ y in atTop, ∀ x, ¬ p.band (blur k r u (x,y)) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨if 0 < m then m else 1,by split <;> positivity,?_⟩
  intro p h₁ h₂ r k hk
  have he : ∃ ε > (0:ℝ), ∀ b, |b-m| ≤ ε → ¬ p.band b := by
    split at h₂
    · exact ⟨m-p.hi,sub_pos.mpr h₂,fun b hb hp => by linarith [(abs_le.mp hb).1,hp.2]⟩
    exact ⟨p.lo,h₁,fun b hb hp => by linarith [(abs_le.mp hb).2,hp.1]⟩
  obtain ⟨ε,hε,hε'⟩ := he
  filter_upwards [hm ε hε,eventually_gt_atTop 0] with y hy hy' x
  exact hε' _ (hk.control hu (show (x,y) ∈ cylinder from hy')
    (fun t _ => by simpa [Prod.mk_add_mk] using hy (x+t)))
end

end AlternatingHeight.Heat.Effective.Rigid.Jet
