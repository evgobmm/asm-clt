module

public import ASMCLT.Heat.JetModesDecay
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section
/-! A conjugate pair cannot have a multiple zero when a continuous
linear projection has fixed sign on a half neighborhood. -/

open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

open Complex in
private theorem direction_left {n : ℕ} (hn : 2 ≤ n) {A : ℂ} (ha : A ≠ 0) :
    ∃ w : ℂ, w.re < 0 ∧ 0 < (A*w^n).im := by
  have h : n ≠ 0 := by omega
  let r := (I/A) ^ ((n:ℂ)⁻¹)
  have hr : r^n = I/A := cpow_nat_inv_pow _ h
  let ζ := exp (2 * Real.pi * I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n h
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (r*ζ^k).re ≤ 0 := by
    by_contra! h'
    have hp : 0 < ∑ i ∈ Finset.range n, (r*ζ^i).re :=
      Finset.sum_pos (fun i _ => h' i) (Finset.nonempty_range_iff.mpr h)
    rw [← re_sum,← Finset.mul_sum,hz.geom_sum_eq_zero hn,mul_zero,zero_re] at hp
    exact lt_irrefl _ hp
  have he : A*(r*ζ^k)^n = I := by
    rw [mul_pow,hr,← pow_mul,mul_comm k,pow_mul,hz.pow_eq_one,one_pow,mul_one,
      mul_div_cancel₀ _ ha]
  have hc : Continuous (fun t : ℝ => (A*(r*ζ^k-t)^n).im) := by fun_prop
  have hv : 0 < (A*(r*ζ^k-((0:ℝ):ℂ))^n).im := by simp [he]
  obtain ⟨t,ht,h₁⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := Ioi 0) ((hc.tendsto 0).eventually (lt_mem_nhds hv))).and self_mem_nhdsWithin).exists
  exact ⟨_,by rw [sub_re,ofReal_re]; exact sub_neg.mpr (hk.trans_lt h₁),ht⟩

variable {u v A B ρ : Scalar} {P : ℝ} {q : Point}

private theorem scaled {n : ℕ} {c : ℂ} {W : Point → ℂ}
    (hW : (fun h : Point => W h - c * ((h.1 : ℂ) + (h.2 : ℂ)*Complex.I)^n) =o[𝓝 0]
      (fun h : Point => ‖h‖ ^ n)) (w : ℂ) :
    Tendsto (fun t : ℝ => W (t • (w.re,w.im)) / (t:ℂ)^n) (𝓝[>] 0) (𝓝 (c*w^n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [rescale hW (isCompact_singleton (x := (w.re,w.im))) (half_pos hε)] with t ht
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (by simpa using ht _ (mem_singleton _)) (half_lt_self hε)

theorem Conjugate.half_nonzero (h : Conjugate u v ρ P) (hq : q ∈ cylinder)
    (hu : u q = 0) (hv : v q = 0)
    (ha : ContinuousAt A q) (hb : ContinuousAt B q) (ha' : A q = 0) (hb' : 0 < B q)
    (hs : ∀ᶠ p in 𝓝 q, p.1 < q.1 → A p * u p + B p * v p < 0) :
    fderiv ℝ u q ≠ 0 := by
  let ray (w : ℂ) (t : ℝ) := q+t • (w.re,w.im)
  have ht (w : ℂ) : Tendsto (ray w) (𝓝[>] 0) (𝓝 q) := by
    simpa only [ray,zero_smul,add_zero] using
      ((show Continuous (ray w) by unfold ray; fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hr (w : ℂ) (hw : w.re < 0) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), A (ray w t) * u (ray w t) + B (ray w t) * v (ray w t) < 0 := by
    filter_upwards [(ht w).eventually hs,self_mem_nhdsWithin] with t hh ht'
    exact hh (show q.1+t*w.re < q.1 from add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht' hw))
  have hn : ¬ u =ᶠ[𝓝 q] fun _ => u q := by
    intro he
    have hz := h.first.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      cylinder_convex.isPreconnected hq he
    have hd (p : Point) (hp : p ∈ cylinder) : fderiv ℝ v p = 0 := by
      have hu' : u =ᶠ[𝓝 p] fun _ => u q :=
        (cylinder_open.eventually_mem hp).mono fun _ hx => hz hx
      have h₁ := h.equations p hp
      simp [dx,dy,hu'.fderiv_eq] at h₁
      apply ContinuousLinearMap.ext
      intro x
      have hx : x = x.1 • ((1,0) : Point) + x.2 • ((0,1) : Point) := by ext <;> simp
      rw [hx,map_add,map_smul,map_smul,h₁.1,h₁.2]
      simp
    obtain ⟨c,hc⟩ := cylinder_open.exists_eq_add_of_fderiv_eq cylinder_connected
      h.second.differentiableOn (differentiableOn_const (c := (0:ℝ))) (fun p hp => by simp [hd p hp])
    have hj : c = 0 := by simpa [hv] using (hc hq).symm
    obtain ⟨t,h₁,h₂⟩ := ((hr (-1) (by simp)).and
      ((ht (-1)).eventually (cylinder_open.eventually_mem hq))).exists
    have h₃ : u (ray (-1) t) = 0 := (hz h₂).trans hu
    simp [h₃,hc h₂,hj] at h₁
  intro he
  obtain ⟨n,hn',c,hc,hc'⟩ := normal (h.first q hq) (h.second q hq) (h.radial q hq)
    (h.pos q hq) ((cylinder_open.eventually_mem hq).mono fun _ hp => h.equations _ hp) he hn
  obtain ⟨w,hw,hw'⟩ := direction_left hn' hc
  let W (p : Point) := (u (q+p) : ℂ) + (↑(v (q+p)/ρ q) : ℂ)*Complex.I
  have h₁ := scaled (W := W) (n := n) (c := c)
    (by simpa only [W,hu,hv,sub_zero] using hc') w
  have h₂ := ((ha.tendsto.comp (ht w)).mul (Complex.continuous_re.continuousAt.tendsto.comp h₁)).add
    (((hb.tendsto.comp (ht w)).mul_const (ρ q)).mul
      (Complex.continuous_im.continuousAt.tendsto.comp h₁))
  have hh := h.pos q hq
  have hp : 0 < A q * (c*w^n).re + B q * ρ q * (c*w^n).im := by
    rw [ha',zero_mul,zero_add]
    positivity
  obtain ⟨t,h₃,h₄,h₅⟩ := (((h₂.eventually (lt_mem_nhds hp)).and
    ((hr w hw).and self_mem_nhdsWithin))).exists
  have ht' : 0 < t := h₅
  have ht'' : 0 < t^n := by positivity
  simp only [Function.comp_apply,← Complex.ofReal_pow,div_eq_mul_inv,← Complex.ofReal_inv,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,W,mul_zero,mul_one,zero_add,add_zero,sub_zero,
    ray] at h₃
  have hn'' : 0 < A (ray w t) * u (ray w t) + B (ray w t) * v (ray w t) := by
    unfold ray
    field_simp at h₃
    linarith
  exact lt_asymm hn'' h₄

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Nonnegativity and the two neighboring pair traces isolate each
individual atom, without differentiating any pointwise rim limit. -/

open Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {A B C D : Scalar} {a b c d m : ℝ} {S : Set ℝ}

private theorem int_mul (ha : AnalyticOnNhd ℝ A cylinder) (hs : IsCompact S)
    {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t => f t * A (t,y)) S :=
  (hf.mul (level_cont ha hy)).continuousOn.integrableOn_compact hs

private theorem vanish (hb : AnalyticOnNhd ℝ B cylinder)
    (h : WeakRim B S (atoms m a b)) (hn : ∀ z ∈ cylinder, 0 ≤ A z)
    (hle : ∀ z ∈ cylinder, A z ≤ B z) {f : ℝ → ℝ} (hf : Continuous f)
    (h₁ : f a = 0) (h₂ : f b = 0) :
    Tendsto (fun y => ∫ t in S, f t * A (t,y)) (𝓝[>] 0) (𝓝 0) := by
  have hv := h.trace _ hf.abs
  simp only [atoms,h₁,h₂,abs_zero,add_zero,mul_zero] at hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply norm_integral_le_of_norm_le (int_mul hb h.compact hf.abs hy)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn (t,y) hy)]
  exact mul_le_mul_of_nonneg_left (hle _ hy) (abs_nonneg _)

theorem interpolate (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hdb : d ≠ b) (hdc : d ≠ c) (f : ℝ → ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g a = f a ∧ g d = f d ∧ g b = 0 ∧ g c = 0 := by
  let w := fun t => (t-b)*(t-c)
  have h₁ : w a * (a-d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr had)
  have h₂ : w d * (d-a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hdb) (sub_ne_zero.mpr hdc)) (sub_ne_zero.mpr had.symm)
  refine ⟨fun t => f a * (w t * (t-d) / (w a * (a-d))) +
    f d * (w t * (t-a) / (w d * (d-a))),?_,?_,?_,?_,?_⟩
  · unfold w; fun_prop
  · simp [h₁]
  · simp [h₂]
  · simp [w]
  simp [w]

theorem WeakRim.atom (h : WeakRim (A+B) S (atoms m a b))
    (h₁ : WeakRim (A+D) S (atoms m a d)) (h₂ : WeakRim (B+C) S (atoms m b c))
    (ha : AnalyticOnNhd ℝ A cylinder) (hb : AnalyticOnNhd ℝ B cylinder)
    (hc : AnalyticOnNhd ℝ C cylinder) (hd : AnalyticOnNhd ℝ D cylinder)
    (hn : ∀ z ∈ cylinder, 0 ≤ A z ∧ 0 ≤ B z ∧ 0 ≤ C z ∧ 0 ≤ D z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hdb : d ≠ b) (hdc : d ≠ c) :
    WeakRim A S (fun f => m * f a) := by
  refine ⟨h.compact,?_,?_⟩
  · obtain ⟨M,hM⟩ := h.total
    refine ⟨M,?_⟩
    filter_upwards [hM,self_mem_nhdsWithin] with y hy hy'
    refine (integral_mono ((level_cont ha hy').abs.continuousOn.integrableOn_compact h.compact)
      ((level_cont (ha.add hb) hy').abs.continuousOn.integrableOn_compact h.compact) ?_).trans hy
    intro t
    simp only [abs_of_nonneg (hn (t,y) hy').1,Pi.add_apply]
    exact (le_add_of_nonneg_right (hn (t,y) hy').2.1).trans (le_abs_self _)
  intro f hf
  obtain ⟨g,hg,hga,hgd,hgb,hgc⟩ := interpolate hab hac had hdb hdc f
  have ha₀ := vanish (ha.add hd) h₁ (fun _ hz => (hn _ hz).1)
    (fun _ hz => le_add_of_nonneg_right (hn _ hz).2.2.2) (hf.sub hg)
    (by simp [hga]) (by simp [hgd])
  have hb₀ := vanish (hb.add hc) h₂ (fun _ hz => (hn _ hz).2.1)
    (fun _ hz => le_add_of_nonneg_right (hn _ hz).2.2.1) hg hgb hgc
  have hp := ((h.trace _ hg).sub hb₀).add ha₀
  simp only [atoms,hga,hgb,add_zero,sub_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hi := int_mul (ha.add hb) h.compact hg hy
  have hj := int_mul hb h.compact hg hy
  have hk := int_mul ha h.compact (hf.sub hg) hy
  rw [← integral_sub hi hj]
  erw [← integral_add (hi.sub hj) hk]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Three independent contact atoms give a nonsingular first jet. -/

open Set

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

structure Contact (a b D m x : ℝ) (ρ u : Scalar) : Prop where
  location : x ∈ Icc a b
  stream : ∃ v, Stream u v ρ (b-a)
  trace : WeakRim u (Icc (a-D) (b+D)) (fun f => m * f x)

def charges (x y z A B C : ℝ) (f : ℝ → ℝ) := A*f x + (B*f y + C*f z)

def Oriented (A B C : ℝ) := B ≤ 0 ∧ C ≤ 0 ∨ C ≤ 0 ∧ A ≤ 0 ∨ A ≤ 0 ∧ B ≤ 0

variable {a b D m x y z A B C : ℝ} {ρ u v w : Scalar} {q : Point}

theorem orientation (A B C : ℝ) : Oriented A B C ∨ Oriented (-A) (-B) (-C) := by
  unfold Oriented
  rcases le_total A 0 with ha|ha <;> rcases le_total B 0 with hb|hb <;>
    rcases le_total C 0 with hc|hc <;> simp only [neg_nonpos] <;> tauto

theorem charges_peak (hd : 0 < D) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hxy : D ≤ |x-y|) (hyz : D ≤ |y-z|) (hzx : D ≤ |z-x|)
    (h : Oriented A B C) :
    ∃ c ∈ Icc a b, ∃ M, Peak (charges x y z A B C) c M D := by
  have h₁ := hxy
  have h₂ := hyz
  have h₃ := hzx
  rw [abs_sub_comm] at h₁ h₂ h₃
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · refine ⟨x,hx,A,hd,fun f hf => ?_,fun f hp hf => ?_⟩
    · simp [charges,hf _ h₁,hf _ hzx]
    simp only [charges,hf,mul_zero,zero_add]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h (hp _))
      (mul_nonpos_of_nonpos_of_nonneg k (hp _))
  · refine ⟨y,hy,B,hd,fun f hf => ?_,fun f hp hf => ?_⟩
    · simp [charges,hf _ hxy,hf _ h₂]
    simp only [charges,hf,mul_zero,zero_add]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg k (hp _))
      (mul_nonpos_of_nonpos_of_nonneg h (hp _))
  refine ⟨z,hz,C,hd,fun f hf => ?_,fun f hp hf => ?_⟩
  · simp [charges,hf _ h₃,hf _ hyz]
  simp only [charges,hf,mul_zero,add_zero]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h (hp _))
    (mul_nonpos_of_nonpos_of_nonneg k (hp _))

theorem charges_ne (hd : 0 < D)
    (hxy : D ≤ |x-y|) (hyz : D ≤ |y-z|) (hzx : D ≤ |z-x|)
    (h : ¬(A = 0 ∧ B = 0 ∧ C = 0)) :
    ∃ f, Continuous f ∧ charges x y z A B C f ≠ 0 := by
  obtain ⟨k,hk⟩ := kernel hd
  have he : k 0 ≠ 0 := fun he => by have h := hk.peak; rw [he,mul_zero] at h; linarith
  by_contra! hf
  have hz (q : ℝ) := hf (fun t => k (q-t))
    (hk.smooth.continuous.comp (continuous_const.sub continuous_id))
  have h₁ := hxy
  have h₂ := hyz
  have h₃ := hzx
  rw [abs_sub_comm] at h₁ h₂ h₃
  exact h ⟨by simpa [charges,hk.outside _ hxy,hk.outside _ h₃,he] using hz x,
    by simpa [charges,hk.outside _ h₁,hk.outside _ hyz,he] using hz y,
    by simpa [charges,hk.outside _ hzx,hk.outside _ h₂,he] using hz z⟩

def combination (A B C : ℝ) (u v w : Scalar) := mix A 1 u (mix B C v w)

theorem Contact.regular (hu : Contact a b D m x ρ u) (hv : Contact a b D m y ρ v)
    (hw : Contact a b D m z ρ w) (hm : 0 < m) (hd : 0 < D)
    (hxy : D ≤ |x-y|) (hyz : D ≤ |y-z|) (hzx : D ≤ |z-x|)
    (hq : q ∈ cylinder) (hq' : q.1 ∈ Ioo a b)
    (hn : ¬(A = 0 ∧ B = 0 ∧ C = 0)) (hs : Oriented A B C)
    (h0 : combination A B C u v w q = 0) :
    fderiv ℝ (combination A B C u v w) q ≠ 0 := by
  obtain ⟨U,su⟩ := hu.stream
  obtain ⟨V,sv⟩ := hv.stream
  obtain ⟨W,sw⟩ := hw.stream
  have st := su.mix (sv.mix sw B C) A 1
  have hs' : Oriented (A*m) (B*m) (C*m) := by simpa [Oriented,mul_nonpos_iff,hm.not_ge,hm.le] using hs
  have hn' : ¬(A*m = 0 ∧ B*m = 0 ∧ C*m = 0) := by simpa [hm.ne'] using hn
  obtain ⟨c,hc,M,hM⟩ := charges_peak hd hu.location hv.location hw.location hxy hyz hzx hs'
  have ht := hu.trace.mix (hv.trace.mix hw.trace sv.first sw.first B C)
    su.first (mix_analytic B C sv.first sw.first) A 1
  have ht' : WeakRim (combination A B C u v w) (Icc (a-D) (b+D))
      (charges x y z (A*m) (B*m) (C*m)) := by
    convert ht using 1
    · rfl
    funext f
    unfold charges mix
    ring
  exact st.no_critical hq hq' hc ht' hM (charges_ne hd hxy hyz hzx hn') h0

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! The cyclic determinant of three single-side responses in the
angular cylinder coordinates. -/

open Set Matrix

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def minor (u v w : Scalar) (q : Point) :=
  u q * (dx v q * dy w q - dx w q * dy v q)
  - v q * (dx u q * dy w q - dx w q * dy u q)
  + w q * (dx u q * dy v q - dx v q * dy u q)

variable {a b D m x y z : ℝ} {ρ u v w : Scalar} {q : Point}

private theorem oriented_null {M : Matrix (Fin 3) (Fin 3) ℝ} (h : M.det = 0) :
    ∃ c ≠ 0, M *ᵥ c = 0 ∧ Oriented (c 0) (c 1) (c 2) := by
  obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rcases orientation (c 0) (c 1) (c 2) with hs|hs
  · exact ⟨c,hc,he,hs⟩
  exact ⟨-c,neg_ne_zero.mpr hc,by rw [mulVec_neg,he,neg_zero],hs⟩

private theorem split (L : Point →L[ℝ] ℝ) (t : Point) :
    L t = t.1 * L (1,0) + t.2 * L (0,1) := by
  calc
    _ = L (t.1 • ((1,0) : Point) + t.2 • ((0,1) : Point)) := by
      congr 1
      ext <;> simp
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

theorem Contact.minor_ne (hu : Contact a b D m x ρ u) (hv : Contact a b D m y ρ v)
    (hw : Contact a b D m z ρ w) (hm : 0 < m) (hd : 0 < D)
    (hxy : D ≤ |x-y|) (hyz : D ≤ |y-z|) (hzx : D ≤ |z-x|)
    (hq : q ∈ cylinder) (hq' : q.1 ∈ Ioo a b) :
    minor u v w q ≠ 0 := by
  intro he
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![u q, v q, w q; dx u q, dx v q, dx w q;
    dy u q, dy v q, dy w q]
  have hm' : M.det = 0 := by
    rw [Matrix.det_fin_three]
    change u q * dx v q * dy w q - u q * dx w q * dy v q - v q * dx u q * dy w q +
      v q * dx w q * dy u q + w q * dx u q * dy v q - w q * dx v q * dy u q = 0
    unfold minor at he
    linarith only [he]
  obtain ⟨c,hc,hc',hs⟩ := oriented_null hm'
  have hh : ¬(c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact hc (funext fun i => by fin_cases i <;> assumption)
  have h₁ := congrFun hc' 0
  have h₂ := congrFun hc' 1
  have h₃ := congrFun hc' 2
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,M,dx,dy] at h₁ h₂ h₃
  have ht : combination (c 0) (c 1) (c 2) u v w q = 0 := by
    unfold combination mix
    linarith only [h₁]
  apply hu.regular hv hw hm hd hxy hyz hzx hq hq' hh hs ht
  obtain ⟨_,su⟩ := hu.stream
  obtain ⟨_,sv⟩ := hv.stream
  obtain ⟨_,sw⟩ := hw.stream
  apply ContinuousLinearMap.ext
  intro t
  rw [split _ t,combination]
  simp only [mix_deriv _ _ (su.first _ hq)
    (mix_analytic (c 1) (c 2) sv.first sw.first _ hq),
    mix_deriv _ _ (sv.first _ hq) (sw.first _ hq),_root_.zero_apply]
  linear_combination t.1 * h₂ + t.2 * h₃

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! All four cyclic minors have one sign by angular translation.
Their sum gives the reference activity and two neighboring pair
activities. Pullback under a chart suffices to test the physical jet. -/

open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {A B C D : Scalar} {P : ℝ} {q : Point}

def Shift (P : ℝ) (A B : Scalar) := ∀ z ∈ cylinder, B z = A (z+(P,0))

theorem Shift.deriv (h : Shift P A B) (hq : q ∈ cylinder) :
    fderiv ℝ B q = fderiv ℝ A (q+(P,0)) := by
  have he : B =ᶠ[𝓝 q] fun z => A (z+(P,0)) :=
    mem_of_superset (cylinder_open.mem_nhds hq) fun _ hz => h _ hz
  rw [he.fderiv_eq,fderiv_comp_add_right]

theorem shift_minor (h : Shift P A B) (g : Shift P B C) (k : Shift P C D) :
    Shift P (minor A B C) (minor B C D) := by
  intro q hq
  simp only [minor,dx,dy,h _ hq,g _ hq,k _ hq,h.deriv hq,g.deriv hq,k.deriv hq]

structure Cyclic (A B C D : Scalar) (P : ℝ) : Prop where
  a : AnalyticOnNhd ℝ A cylinder
  b : AnalyticOnNhd ℝ B cylinder
  c : AnalyticOnNhd ℝ C cylinder
  d : AnalyticOnNhd ℝ D cylinder
  ab : Shift P A B
  bc : Shift P B C
  cd : Shift P C D
  da : Shift P D A
  regular : ∀ {q}, q ∈ cylinder → minor A B C q ≠ 0

private theorem minor_cont (ha : AnalyticOnNhd ℝ A cylinder)
    (hb : AnalyticOnNhd ℝ B cylinder) (hc : AnalyticOnNhd ℝ C cylinder) :
    ContinuousOn (minor A B C) cylinder := by
  have hv {f : Scalar} (h : AnalyticOnNhd ℝ f cylinder) : ContinuousOn (dy f) cylinder :=
    fun z hz => (dy_diff (h z hz).contDiffAt).continuousAt.continuousWithinAt
  have ha' := (dx_analytic ha).continuousOn
  have hb' := (dx_analytic hb).continuousOn
  have hc' := (dx_analytic hc).continuousOn
  exact ((ha.continuousOn.mul ((hb'.mul (hv hc)).sub (hc'.mul (hv hb)))).sub
    (hb.continuousOn.mul ((ha'.mul (hv hc)).sub (hc'.mul (hv ha))))).add
    (hc.continuousOn.mul ((ha'.mul (hv hb)).sub (hb'.mul (hv ha))))

private theorem constant_sign {f : Scalar} (hf : ContinuousOn f cylinder)
    (hn : ∀ z ∈ cylinder, f z ≠ 0) (hq : q ∈ cylinder) :
    (∀ z ∈ cylinder, f z < 0) ∨ (∀ z ∈ cylinder, 0 < f z) := by
  have h (x y : Point) (hx : x ∈ cylinder) (hy : y ∈ cylinder)
      (h₁ : f x ≤ 0) (h₂ : 0 ≤ f y) : False := by
    obtain ⟨z,hz,hz'⟩ := cylinder_connected.intermediate_value hx hy hf ⟨h₁,h₂⟩
    exact hn z hz hz'
  rcases lt_or_gt_of_ne (hn _ hq) with hl | hr
  · exact Or.inl fun z hz => lt_of_not_ge (h q z hq hz hl.le)
  exact Or.inr fun z hz => lt_of_not_ge fun he => h z q hz hq he hr.le

theorem Cyclic.sum_ne (h : Cyclic A B C D P) (hq : q ∈ cylinder) :
    minor A B C q + minor B C D q + minor C D A q + minor D A B q ≠ 0 := by
  have hr := shift_mem hq P
  have hs := shift_mem hr P
  have ht := shift_mem hs P
  rw [shift_minor h.cd h.da h.ab _ hq,shift_minor h.bc h.cd h.da _ hq,
    shift_minor h.bc h.cd h.da _ hr,shift_minor h.ab h.bc h.cd _ hq,
    shift_minor h.ab h.bc h.cd _ hr,shift_minor h.ab h.bc h.cd _ hs]
  rcases constant_sign (minor_cont h.a h.b h.c) (fun _ hz => h.regular hz) hq with hs'|hs' <;>
    linarith only [hs' _ hq,hs' _ hr,hs' _ hs,hs' _ ht]

private theorem sum_fderiv {u v : Scalar} (hu : AnalyticAt ℝ u q)
    (hv : AnalyticAt ℝ v q) (t : Point) :
    fderiv ℝ (u+v) q t = fderiv ℝ u q t + fderiv ℝ v q t := by
  rw [fderiv_add hu.differentiableAt hv.differentiableAt]
  rfl

def reference (A B C D : Scalar) := mix 2 2 (A+B) (C+D)

theorem Cyclic.full (h : Cyclic A B C D P) (hq : q ∈ cylinder) :
    minor (reference A B C D) (A+B) (B+C) q ≠ 0 := by
  have ha := h.a _ hq
  have hb := h.b _ hq
  have hc := h.c _ hq
  have hd := h.d _ hq
  convert mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (h.sum_ne hq) using 1
  simp only [minor,reference,dx,dy,mix_deriv 2 2 (ha.add hb) (hc.add hd),
    sum_fderiv ha hb,sum_fderiv hb hc,sum_fderiv hc hd,Pi.add_apply,mix]
  ring

variable {m F G : Scalar} {Φ : Point → Point}

theorem minor_congr (he : A =ᶠ[𝓝 q] m) (hf : B =ᶠ[𝓝 q] F) (hg : C =ᶠ[𝓝 q] G) :
    minor A B C q = minor m F G q := by
  simp only [minor,dx,dy,he.self_of_nhds,hf.self_of_nhds,hg.self_of_nhds,
    he.fderiv_eq,hf.fderiv_eq,hg.fderiv_eq]

def jacobian (e : Axes) (Φ : Point → Point) (q : Point) :=
  det (fun i => e.repr (fderiv ℝ Φ q (1,0)) i) (fun i => e.repr (fderiv ℝ Φ q (0,1)) i)

private theorem comp_deriv (e : Axes) (hΦ : DifferentiableAt ℝ Φ q)
    (hm : DifferentiableAt ℝ m (Φ q)) (t : Point) :
    fderiv ℝ (m ∘ Φ) q t = e.repr (fderiv ℝ Φ q t) 0 * grad e m (Φ q) 0 +
      e.repr (fderiv ℝ Φ q t) 1 * grad e m (Φ q) 1 := by
  rw [fderiv_comp q hm hΦ]
  simpa only [ContinuousLinearMap.comp_apply,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,grad] using
    (congrArg (fderiv ℝ m (Φ q)) (e.sum_repr (fderiv ℝ Φ q t))).symm

private theorem cross_comp (e : Axes) (hΦ : DifferentiableAt ℝ Φ q)
    (hf : DifferentiableAt ℝ F (Φ q)) (hg : DifferentiableAt ℝ G (Φ q)) :
    dx (F ∘ Φ) q * dy (G ∘ Φ) q - dx (G ∘ Φ) q * dy (F ∘ Φ) q =
      jacobian e Φ q * det (grad e F (Φ q)) (grad e G (Φ q)) := by
  simp only [dx,dy,comp_deriv e hΦ hf,comp_deriv e hΦ hg,jacobian,det]
  ring

theorem minor_comp (e : Axes) (hΦ : DifferentiableAt ℝ Φ q)
    (hm : DifferentiableAt ℝ m (Φ q)) (hf : DifferentiableAt ℝ F (Φ q))
    (hg : DifferentiableAt ℝ G (Φ q)) :
    minor (m ∘ Φ) (F ∘ Φ) (G ∘ Φ) q = jacobian e Φ q * firstJet e m F G (Φ q) := by
  rw [minor,cross_comp e hΦ hf hg,cross_comp e hΦ hm hg,cross_comp e hΦ hm hf,firstJet]
  simp only [Function.comp_apply]
  ring

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! A positive one-atom weak limit persists on a smaller window
still containing a neighborhood of the atom. This lets the period
seam move away from any prescribed interior point. -/

open Set Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {u : Scalar} {S : Set ℝ} {x m a b d : ℝ}

theorem WeakRim.restrict_atom (h : WeakRim u S (fun f => m * f x))
    (hu : AnalyticOnNhd ℝ u cylinder) (hn : ∀ z ∈ cylinder, 0 ≤ u z)
    (hs : Icc (a-d) (b+d) ⊆ S) (hx : x ∈ Icc a b) (hd : 0 < d) :
    WeakRim u (Icc (a-d) (b+d)) (fun f => m * f x) := by
  let T := Icc (a-d) (b+d)
  have ht : MeasurableSet T := measurableSet_Icc
  refine ⟨isCompact_Icc,?_,?_⟩
  · obtain ⟨M,hM⟩ := h.total
    refine ⟨M,?_⟩
    filter_upwards [hM,self_mem_nhdsWithin] with y hy hy'
    exact (setIntegral_mono_set
      ((level_cont hu hy').abs.continuousOn.integrableOn_compact h.compact)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (fun _ hx => hs hx))).trans hy
  intro f hf
  let g := fun t => |f t| * (|t-x|/d)
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ : g x = 0 := by simp [g]
  have hg₁ (t : ℝ) (hT : t ∉ T) : |f t| ≤ g t := by
    have he : d ≤ |t-x| := le_of_not_ge fun hm => hT
      ⟨by linarith [hx.1,(abs_le.mp hm).1], by linarith [hx.2,(abs_le.mp hm).2]⟩
    exact le_mul_of_one_le_right (abs_nonneg _) ((one_le_div hd).mpr he)
  have hv := h.trace _ hg
  rw [hg₀,mul_zero] at hv
  have he : Tendsto (fun y => ∫ t in S \ T, f t * u (t,y)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hi : IntegrableOn (fun t => g t * u (t,y)) S :=
      (hg.mul (level_cont hu hy)).continuousOn.integrableOn_compact h.compact
    refine (norm_integral_le_of_norm_le (hi.mono_set sdiff_subset) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (h.compact.measurableSet.diff ht)] with t htt
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn (t,y) hy)]
      exact mul_le_mul_of_nonneg_right (hg₁ _ htt.2) (hn (t,y) hy)
    exact setIntegral_mono_set hi (Eventually.of_forall fun t => mul_nonneg
      (show 0 ≤ g t by unfold g; positivity) (hn (t,y) hy))
      (Eventually.of_forall fun _ hx => hx.1)
  have hi := (h.trace f hf).sub he
  rw [sub_zero] at hi
  refine hi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have ht' : IntegrableOn (fun t => f t * u (t,y)) S :=
    (hf.mul (level_cont hu hy)).continuousOn.integrableOn_compact h.compact
  rw [setIntegral_sdiff ht ht' hs,sub_sub_cancel]

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Assembly in the cyclic order L, B, R, T. A fixed angular period
and a single expanded weak trace window suffice for every point of
the cylinder, including the chosen seam. -/

open Set

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

structure Locations (a P d l b r t : ℝ) : Prop where
  gap : 0 < d
  first : a+d ≤ l
  second : l+d ≤ b
  third : b+d ≤ r
  fourth : r+d ≤ t
  last : t+d ≤ a+P

structure Side (u ρ : Scalar) (a P d m x : ℝ) : Prop where
  stream : Streamed u ρ P
  nonneg : ∀ z ∈ cylinder, 0 ≤ u z
  rim : WeakRim u (Icc (a-d) (a+P+d)) (fun f => m * f x)

structure Square (A B C D ρ : Scalar) (a P d m l b r t : ℝ) : Prop where
  loc : Locations a P d l b r t
  mass : 0 < m
  left : Side A ρ a P d m l
  bottom : Side B ρ a P d m b
  right : Side C ρ a P d m r
  top : Side D ρ a P d m t

variable {A B C D ρ p q X Y F : Scalar} {a P d m l b r t x y w s : ℝ}

theorem Locations.pos (h : Locations a P d l b r t) : 0 < P := by
  rcases h with ⟨_,_,_,_,_,_⟩
  linarith

theorem Pairs.square (h : Pairs A B C D ρ a P d m l b r t)
    (j : SlopeData A B C D ρ p q X Y F a P d l b r t)
    (hs : Locations a P d l b r t) (hm : 0 < m)
    (hn : ∀ z ∈ cylinder, 0 ≤ A z ∧ 0 ≤ B z ∧ 0 ≤ C z ∧ 0 ≤ D z) :
    Square A B C D ρ a P d m l b r t := by
  obtain ⟨sa,sb,sc,sd⟩ := h.streams j hs.pos hs.gap
  have hab := h.ab.rim
  have hbc := h.bc.rim
  have hcd := h.cd.rim
  have hda := h.da.rim
  have h₁ := hab
  have h₂ := hbc
  have h₃ := hcd
  have h₄ := hda
  rw [add_comm A B,atoms_swap] at h₁
  rw [add_comm B C,atoms_swap] at h₂
  rw [add_comm C D,atoms_swap] at h₃
  rw [add_comm D A,atoms_swap] at h₄
  refine ⟨hs,hm,⟨sa,fun _ hz => (hn _ hz).1,?_⟩,⟨sb,fun _ hz => (hn _ hz).2.1,?_⟩,
    ⟨sc,fun _ hz => (hn _ hz).2.2.1,?_⟩,⟨sd,fun _ hz => (hn _ hz).2.2.2,?_⟩⟩
  · apply hab.atom h₄ hbc sa.analytic sb.analytic sc.analytic sd.analytic hn
    all_goals rcases hs with ⟨_,_,_,_,_,_⟩; linarith
  · apply hbc.atom h₁ hcd sb.analytic sc.analytic sd.analytic sa.analytic
      (fun z hz => by obtain ⟨u,v,w,x⟩ := hn z hz; exact ⟨v,w,x,u⟩)
    all_goals rcases hs with ⟨_,_,_,_,_,_⟩; linarith
  · apply hcd.atom h₂ hda sc.analytic sd.analytic sa.analytic sb.analytic
      (fun z hz => by obtain ⟨u,v,w,x⟩ := hn z hz; exact ⟨w,x,u,v⟩)
    all_goals rcases hs with ⟨_,_,_,_,_,_⟩; linarith
  apply hda.atom h₃ hab sd.analytic sa.analytic sb.analytic sc.analytic
    (fun z hz => by obtain ⟨u,v,w,x⟩ := hn z hz; exact ⟨x,u,v,w⟩)
  all_goals rcases hs with ⟨_,_,_,_,_,_⟩; linarith

theorem Side.contact (h : Side A ρ a P d m x) (hd : 0 < d)
    (hx : x ∈ Icc (a+d) (a+P-d)) {w : ℝ} (hw : |w-a| ≤ d/2) :
    Contact w (w+P) (d/2) m x ρ A := by
  have he := abs_le.mp hw
  have hs : x ∈ Icc w (w+P) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨hs,?_,h.rim.restrict_atom h.stream.analytic h.nonneg
    (Icc_subset_Icc (by linarith) (by linarith)) hs (half_pos hd)⟩
  rw [add_sub_cancel_left]
  exact h.stream

private theorem periodic_minor (ha : Period A P) (hb : Period B P) (hc : Period C P) :
    Period (minor A B C) P :=
  fun z hz => by
    simp only [minor,ha z hz,hb z hz,hc z hz,
      ha.dx_period z hz,hb.dx_period z hz,hc.dx_period z hz,
      ha.dy_period z hz,hb.dy_period z hz,hc.dy_period z hz]

private theorem seam (hp : 0 < P) (hd : 0 < d) (hdp : d ≤ P)
    (hx : x ∈ Icc a (a+P)) : ∃ w, |w-a| ≤ d/2 ∧ x ∈ Ioo w (w+P) := by
  rcases le_total x (a+P/2) with h|h
  · exact ⟨a-d/4,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith [hx.1],by linarith⟩
  exact ⟨a+d/4,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith [hx.2]⟩

theorem Square.regular (h : Square A B C D ρ a P d m l b r t)
    {z : Point} (hz : z ∈ cylinder) : minor A B C z ≠ 0 := by
  have hs := h.loc
  have hp := hs.pos
  rcases hs with ⟨hd,h₁,h₂,h₃,h₄,h₅⟩
  have hp' := periodic_minor h.left.stream.period h.bottom.stream.period h.right.stream.period
  obtain ⟨x,hx,he⟩ := hp'.range hp a (show 0 < z.2 from hz) z.1
  obtain ⟨w,hw,hw'⟩ := seam hp hd (by linarith) hx
  have hA := h.left.contact hd ⟨h₁,by linarith⟩ hw
  have hB := h.bottom.contact hd ⟨by linarith,by linarith⟩ hw
  have hC := h.right.contact hd ⟨by linarith,by linarith⟩ hw
  change minor A B C (x,z.2) = minor A B C z at he
  rw [← he]
  exact hA.minor_ne hB hC h.mass (half_pos hd)
    (by linarith [neg_le_abs (l-b)]) (by linarith [neg_le_abs (b-r)])
    (by linarith [le_abs_self (r-l)]) (show (x,z.2) ∈ cylinder from hz) hw'

theorem Square.cyclic (h : Square A B C D ρ a P d m l b r t)
    (hab : Shift s A B) (hbc : Shift s B C) (hcd : Shift s C D) (hda : Shift s D A) :
    Cyclic A B C D s :=
  ⟨h.left.stream.analytic,h.bottom.stream.analytic,h.right.stream.analytic,h.top.stream.analytic,
    hab,hbc,hcd,hda,fun hz => h.regular hz⟩

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! The alternating boundary test annihilates all pair activities,
and a test in an open arc annihilates all atoms. These give the two
remaining independence conditions for the five-field theorem. -/

open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {a P d m l b r t x y w : ℝ} {A B C D ρ u v : Scalar}
    {L M : (ℝ → ℝ) → ℝ} {S : Set ℝ}

theorem WeakRim.common (h : WeakRim u S L) (g : WeakRim v S M)
    (he : EqOn u v cylinder) {f : ℝ → ℝ} (hf : Continuous f) : L f = M f := by
  refine tendsto_nhds_unique (h.trace _ hf) ((g.trace _ hf).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [he (show (t,y) ∈ cylinder from hy)]

private theorem alt_test (h : Locations a P d l b r t) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ l = 1 ∧ φ b = -1 ∧ φ r = 1 ∧ φ t = -1 := by
  rcases h with ⟨_,_,_,_,_,_⟩
  obtain ⟨f,hf,h₁,h₂,h₃,h₄⟩ := interpolate (a := l) (d := r) (b := b) (c := t)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun _ => 1)
  exact ⟨fun x => 2*f x-1,by fun_prop,by norm_num [h₁],by norm_num [h₃],
    by norm_num [h₂],by norm_num [h₄]⟩

private theorem arc_test (h : Locations a P d l b r t) (hs : y ≤ b) (he : r ≤ w) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ l = 0 ∧ φ b = 0 ∧ φ r = 0 ∧ φ t = 0 ∧
      0 < segment y w φ := by
  let φ := fun x => max (0:ℝ) ((x-b)*(r-x))
  rcases h with ⟨_,_,_,_,_,_⟩
  have hf : Continuous φ := by unfold φ; fun_prop
  refine ⟨φ,hf,max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    by simp [φ],by simp [φ],
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)),?_⟩
  apply intervalIntegral.integral_pos (by linarith) hf.continuousOn (fun _ _ => le_max_left _ _)
  exact ⟨(b+r)/2,⟨by linarith,by linarith⟩,
    lt_of_lt_of_le (mul_pos (by linarith : 0 < (b+r)/2-b)
      (by linarith : 0 < r-(b+r)/2)) (le_max_right _ _)⟩

theorem Square.evaluate (h : Square A B C D ρ a P d m l b r t)
    (hu : Side u ρ a P d m x) (hv : WeakRim v (Icc (a-d) (a+P+d)) L)
    {j k s o : ℝ}
    (he : ∀ z ∈ cylinder, v z = j*u z + k*(A+B) z + s*(B+C) z + o*reference A B C D z)
    {φ : ℝ → ℝ} (hf : Continuous φ) :
    L φ = m * (j * φ x + k * (φ l + φ b) + s * (φ b + φ r) +
      2 * o * (φ l + φ b + φ r + φ t)) := by
  have hA := h.left.stream.analytic
  have hB := h.bottom.stream.analytic
  have hC := h.right.stream.analytic
  have hD := h.top.stream.analytic
  have h₁ := h.left.rim.mix h.bottom.rim hA hB (k+2*o) (k+s+2*o)
  have h₂ := h.right.rim.mix h.top.rim hC hD (s+2*o) (2*o)
  have h₃ := h₁.mix h₂ (mix_analytic _ _ hA hB) (mix_analytic _ _ hC hD) 1 1
  have h₄ := hu.rim.mix h₃ hu.stream.analytic
    (mix_analytic _ _ (mix_analytic _ _ hA hB) (mix_analytic _ _ hC hD)) j 1
  rw [hv.common h₄ _ hf]
  · unfold mix
    ring
  intro z hz
  rw [he z hz]
  simp only [reference,mix,Pi.add_apply]
  ring

theorem Square.free (h : Square A B C D ρ a P d m l b r t)
    (hu : Side u ρ a P d m x) (hx : x=l ∨ x=b ∨ x=r ∨ x=t)
    (hv : WeakRim v (Icc (a-d) (a+P+d)) (segment y w)) (hy : y ≤ b) (hw : r ≤ w) :
    FreeRatios cylinder (reference A B C D) (A+B) (B+C) u v := by
  constructor
  · intro k s o he
    obtain ⟨φ,hφ,h₁,h₂,h₃,h₄⟩ := alt_test h.loc
    have hq := h.evaluate hu hu.rim (j := 0) (k := k) (s := s) (o := o)
      (fun z hz => by simpa only [zero_mul,zero_add] using he z hz) hφ
    rcases hx with rfl|rfl|rfl|rfl <;> rw [h₁,h₂,h₃,h₄] at hq <;> linarith only [hq,h.mass]
  intro j k s o he
  obtain ⟨φ,hφ,h₁,h₂,h₃,h₄,h₅⟩ := arc_test h.loc hy hw
  have hq := h.evaluate hu hv he hφ
  rcases hx with rfl|rfl|rfl|rfl <;> rw [h₁,h₂,h₃,h₄] at hq <;> linarith only [hq,h₅]

theorem physical_free {Ω : Set Point} {Φ : Point → Point} {m' F G U V : Scalar}
    {c e : ℝ} (h : FreeRatios cylinder (reference A B C D) (A+B) (B+C) u v)
    (hΦ : MapsTo Φ cylinder Ω)
    (hm : EqOn (m' ∘ Φ) (reference A B C D) cylinder)
    (hf : EqOn (F ∘ Φ) (A+B) cylinder) (hg : EqOn (G ∘ Φ) (B+C) cylinder)
    (hu : ∀ z ∈ cylinder, U (Φ z) = c * u z) (hv : ∀ z ∈ cylinder, V (Φ z) = e * v z)
    (hc : c ≠ 0) (he : e ≠ 0) : FreeRatios Ω m' F G U V := by
  constructor
  · intro j k o hr
    apply h.1 (j/c) (k/c) (o/c)
    intro z hz
    have hx := hr _ (hΦ hz)
    rw [hu z hz,← Function.comp_apply (f := F) (g := Φ),hf hz,
      ← Function.comp_apply (f := G) (g := Φ),hg hz,
      ← Function.comp_apply (f := m') (g := Φ),hm hz] at hx
    field_simp
    linarith only [hx]
  intro j k s o hr
  apply h.2 (j*c/e) (k/e) (s/e) (o/e)
  intro z hz
  have hx := hr _ (hΦ hz)
  rw [hu z hz,hv z hz,← Function.comp_apply (f := F) (g := Φ),hf hz,
    ← Function.comp_apply (f := G) (g := Φ),hg hz,
    ← Function.comp_apply (f := m') (g := Φ),hm hz] at hx
  field_simp
  linarith only [hx]

end AlternatingHeight.Heat.Effective.Rigid.Jet
