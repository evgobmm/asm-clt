module

public import ASMCLT.Heat.RigidFlux
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Basic
public import ASMLimitShape.LeadingJets
public import ASMLimitShape.ComplexMultilinear
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

noncomputable section
/-! The Jacobian of the two scalar cutoffs is the divergence of
`(-Q ∂y P, Q ∂x P)`. Rectangles suffice both locally and globally. -/

open MeasureTheory Set
open scoped ContDiff

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def dx (f : Scalar) (z : Point) := fderiv ℝ f z (1,0)
def dy (f : Scalar) (z : Point) := fderiv ℝ f z (0,1)
def jac (P Q : Scalar) (z : Point) := dx P z * dy Q z - dy P z * dx Q z

structure Box where
  a : Point
  b : Point
  le : a ≤ b

def Box.carrier (B : Box) := Icc B.a B.b

def Smooth (B : Box) (P : Scalar) := ∀ z ∈ B.carrier, ContDiffAt ℝ 2 P z

variable {B C : Box} {P Q : Scalar} {z : Point}

theorem Smooth.mono (h : Smooth B P) (hs : C.carrier ⊆ B.carrier) : Smooth C P :=
  fun z hz => h z (hs hz)

theorem dx_diff (h : ContDiffAt ℝ 2 P z) : DifferentiableAt ℝ (dx P) z :=
  ((h.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := ((1,0) : Point)))).differentiableAt
    (by decide)

theorem dy_diff (h : ContDiffAt ℝ 2 P z) : DifferentiableAt ℝ (dy P) z :=
  ((h.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := ((0,1) : Point)))).differentiableAt
    (by decide)

private theorem divergence (h : ContDiffAt ℝ 2 P z) (g : ContDiffAt ℝ 2 Q z) :
    fderiv ℝ (fun z => -(Q z * dy P z)) z (1,0) +
    fderiv ℝ (fun z => Q z * dx P z) z (0,1) = jac P Q z := by
  have h₂ := h.isSymmSndFDerivAt (by simp)
  have hf := (h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hg := g.differentiableAt (by decide)
  have he : dx (dy P) z = dy (dx P) z := by
    unfold dx dy
    rw [fderiv_clm_apply hf (differentiableAt_const _),
        fderiv_clm_apply hf (differentiableAt_const _)]
    simpa using h₂.eq (1,0) (0,1)
  change fderiv ℝ (-(Q * dy P)) z (1,0) + fderiv ℝ (Q * dx P) z (0,1) = _
  rw [fderiv_neg,fderiv_mul hg (dy_diff h),fderiv_mul hg (dx_diff h)]
  simp only [neg_apply,add_apply,
    smul_apply,smul_eq_mul]
  unfold jac dx dy at *
  rw [he]
  ring

theorem jac_integrable (h : Smooth B P) (g : Smooth B Q) :
    IntegrableOn (jac P Q) B.carrier := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro z hz
  exact (((dx_diff (h z hz)).continuousAt.mul (dy_diff (g z hz)).continuousAt).sub
    ((dy_diff (h z hz)).continuousAt.mul (dx_diff (g z hz)).continuousAt)).continuousWithinAt

theorem green (h : Smooth B P) (g : Smooth B Q) :
    (∫ z in B.carrier, jac P Q z) =
      (((∫ x in B.a.1..B.b.1, Q (x, B.b.2) * dx P (x, B.b.2)) -
         ∫ x in B.a.1..B.b.1, Q (x, B.a.2) * dx P (x, B.a.2)) +
         ∫ y in B.a.2..B.b.2, -(Q (B.b.1,y) * dy P (B.b.1,y))) -
         ∫ y in B.a.2..B.b.2, -(Q (B.a.1,y) * dy P (B.a.1,y)) := by
  let f (z : Point) := -(Q z * dy P z)
  let k (z : Point) := Q z * dx P z
  have hf : ∀ z ∈ B.carrier, DifferentiableAt ℝ f z := fun z hz =>
    (((g z hz).differentiableAt (by decide)).mul (dy_diff (h z hz))).neg
  have hk : ∀ z ∈ B.carrier, DifferentiableAt ℝ k z := fun z hz =>
    ((g z hz).differentiableAt (by decide)).mul (dx_diff (h z hz))
  have hm : Ioo B.a.1 B.b.1 ×ˢ Ioo B.a.2 B.b.2 ⊆ B.carrier :=
    fun _ hx => ⟨⟨hx.1.1.le,hx.2.1.le⟩,⟨hx.1.2.le,hx.2.2.le⟩⟩
  have he : (fun z => fderiv ℝ f z (1,0) + fderiv ℝ k z (0,1)) =ᵐ[volume.restrict B.carrier]
      jac P Q :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz => divergence (h z hz) (g z hz)
  exact (integral_congr_ae he.symm).trans
    (integral_divergence_prod_Icc_of_hasFDerivAt_of_le f k _ _ B.a B.b B.le
      (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hk z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hf z (hm hz)).hasFDerivAt) (fun z hz => (hk z (hm hz)).hasFDerivAt)
      ((jac_integrable h g).congr he.symm))

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! A real primitive of an analytic one-form is analytic. Integrating
the convergent series along a radius divides its degree-n coefficient
by n+1 and appends one argument. -/

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

private theorem integrate_series {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hc : Summable fun n => ‖c n‖)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasSum (fun n => t^n*c n) (g t)) :
    HasSum (fun n : ℕ => (n+1:ℝ)⁻¹*c n) (∫ t in (0:ℝ)..1, g t) := by
  let F := fun (n : ℕ) (t : ℝ) => t^n*c n
  have hi (n) : IntegrableOn (F n) (Icc (0:ℝ) 1) :=
    (show Continuous (F n) by unfold F; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hs : Summable fun n => ∫ t in Icc (0:ℝ) 1, ‖F n t‖ := by
    refine .of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hc
    have hu := integral_mono_ae (hi n).norm
      (integrableOn_const (C := ‖c n‖) (μ := volume) measure_Icc_lt_top.ne)
      ((ae_restrict_mem measurableSet_Icc).mono (fun t (ht : t ∈ Icc (0:ℝ) 1) =>
        show ‖F n t‖ ≤ ‖c n‖ by
          unfold F; rw [norm_mul,norm_pow,Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)))
    simpa [setIntegral_const,Real.volume_real_Icc_of_le zero_le_one] using hu
  have hx := hasSum_integral_of_summable_integral_norm hi hs
  have he (n) : (∫ t in Icc (0:ℝ) 1, F n t) = (n+1:ℝ)⁻¹*c n := by
    rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),
      ← intervalIntegral.integral_of_le zero_le_one]
    simp [F,intervalIntegral.integral_mul_const,integral_pow]
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  simp only [he] at hx
  convert hx using 1
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => (hg _ ht).tsum_eq.symm)

abbrev Form := Point →L[ℝ] ℝ
private abbrev Series := FormalMultilinearSeries ℝ Point Form

private def scaled (p : Series) : Series := fun n => (n+1:ℝ)⁻¹ • p n

private theorem scaled_radius {p : Series} {R : ℝ≥0} (h : ↑R < p.radius) :
    ↑R ≤ (scaled p).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  refine .of_nonneg_of_le (by intro n; positivity) ?_ (p.summable_norm_mul_pow h)
  intro n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [scaled,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))

private theorem integrate_on_line {p : Series} {f : Scalar} {g : Point → Form} {z h : Point}
    (hc : Summable fun n => ‖p n fun _ => h‖)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (g (z+t • h)) (z+t • h) ∧
      ContinuousAt g (z+t • h) ∧
      HasSum (fun n => p n fun _ => t • h) (g (z+t • h))) :
    HasSum (fun n => ((scaled p).unshift (f z)) n fun _ => h) (f (z+h)) := by
  let c := fun n => (p n fun _ => h) h
  have hc' : Summable fun n => ‖c n‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (p n fun _ => h).le_opNorm h)
      (hc.mul_right ‖h‖)
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasSum (fun n => t^n*c n) (g (z+t • h) h) := by
    have hd := (ContinuousLinearMap.apply ℝ ℝ h).hasSum (hs t ht).2.2
    have hm (n : ℕ) : (p n fun _ => t • h) = t^n • (p n fun _ => h) := by
      simpa using (p n).map_smul_univ (fun _ => t) (fun _ => h)
    simp only [hm] at hd
    exact hd
  have i := integrate_series hc' ht
  have hi : IntervalIntegrable (fun t : ℝ => g (z+t • h) h) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    exact (((hs t ht).2.1.comp_of_eq
      (show ContinuousAt (fun t : ℝ => z+t • h) t by fun_prop) rfl).clm_apply
      continuousAt_const).continuousWithinAt
  have he : (∫ t in (0:ℝ)..1, g (z+t • h) h) = f (z+h)-f z := by
    have hv (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => f (z+t • h)) (g (z+t • h) h) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have h₁ : HasDerivAt (fun t : ℝ => z+t • h) h t := by
        simpa using ((hasDerivAt_id' t).smul_const h).const_add z
      exact (hs t ht).1.comp_hasDerivAt t h₁
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hv hi
  rw [he] at i
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
  exact i

theorem analytic_primitive {f : Scalar} {g : Point → Form} {z : Point}
    (hg : AnalyticAt ℝ g z) (hf : ∀ᶠ x in 𝓝 z, HasFDerivAt f (g x) x) :
    AnalyticAt ℝ f z := by
  obtain ⟨p,R,hp⟩ := hg
  have hes : ∀ᶠ h : Point in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1,
      HasFDerivAt f (g (z+t • h)) (z+t • h) ∧ ContinuousAt g (z+t • h) ∧
      HasSum (fun n => p n fun _ => t • h) (g (z+t • h)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have h₁ : Tendsto (fun x : Point × ℝ => x.2 • x.1) (𝓝 (0,t)) (𝓝 0) := by
      simpa using (show Continuous (fun x : Point × ℝ => x.2 • x.1) by fun_prop).tendsto (0,t)
    have h₂ : Tendsto (fun x : Point × ℝ => z+x.2 • x.1) (𝓝 (0,t)) (𝓝 z) := by
      simpa using h₁.const_add z
    exact (h₂.eventually hf).and ((h₂.eventually hp.analyticAt.eventually_analyticAt).mono
      (fun _ h => h.continuousAt) |>.and (h₁.eventually hp.eventually_hasSum))
  obtain ⟨s,hs,h⟩ := EMetric.mem_nhds_iff.mp hes
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hs hp.radius_pos)
  have hr₀ := hr'.trans_le (min_le_right _ _)
  refine ⟨(scaled p).unshift (f z),↑r,by rw [FormalMultilinearSeries.radius_unshift]
                                         exact scaled_radius hr₀,hr,?_⟩
  intro y hy
  exact integrate_on_line (p.summable_norm_apply (Metric.eball_subset_eball hr₀.le hy))
    (h (Metric.eball_subset_eball (hr'.le.trans (min_le_left _ _)) hy))

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! A successful crossing contributes one unit of Jacobian integral.
At most one crossing fits in a periodic strip with a single positive
bump at the lower edge and constant cutoff at the upper edge. -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {B C D : Box} {P Q : Scalar} {l r x y : ℝ}

theorem Box.xy (B : Box) (hx : x ∈ Icc B.a.1 B.b.1) (hy : y ∈ Icc B.a.2 B.b.2) :
    (x,y) ∈ B.carrier := ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩

theorem deriv_x (h : DifferentiableAt ℝ P (x,y)) :
    HasDerivAt (fun t => P (t,y)) (dx P (x,y)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

private theorem line_cont (h : Smooth B P) (hx : x ∈ Icc B.a.1 B.b.1)
    (hy : y ∈ Icc B.a.2 B.b.2) : ContinuousAt (fun t => dx P (t,y)) x :=
  (dx_diff (h _ (B.xy hx hy))).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl

theorem line_int (h : Smooth B P) (hy : y ∈ Icc B.a.2 B.b.2)
    (hl : B.a.1 ≤ l) (hr : r ≤ B.b.1) (ho : l ≤ r) :
    (∫ x in l..r, dx P (x,y)) = P (r,y) - P (l,y) := by
  have hs : Icc l r ⊆ Icc B.a.1 B.b.1 := Icc_subset_Icc hl hr
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P (t,y))
  · rw [uIcc_of_le ho]
    exact fun t ht => deriv_x ((h _ (B.xy (hs ht) hy)).differentiableAt (by decide))
  exact ContinuousOn.intervalIntegrable_of_Icc ho
    fun t ht => (line_cont h (hs ht) hy).continuousWithinAt

structure Sheet (B : Box) (P Q : Scalar) (l r : ℝ) : Prop where
  range : (r - l) ^ 2 = 1
  left : ∀ y ∈ Icc B.a.2 B.b.2, P (B.a.1,y) = l ∧ dy P (B.a.1,y) = 0
  right : ∀ y ∈ Icc B.a.2 B.b.2, P (B.b.1,y) = r ∧ dy P (B.b.1,y) = 0
  low : ∀ x ∈ Icc B.a.1 B.b.1, Q (x,B.a.2) * dx P (x,B.a.2) = l * dx P (x,B.a.2)
  high : ∀ x ∈ Icc B.a.1 B.b.1, Q (x,B.b.2) * dx P (x,B.b.2) = r * dx P (x,B.b.2)

private theorem cap_eq (h : Smooth B P) (s : Sheet B P Q l r)
    (hy : y ∈ Icc B.a.2 B.b.2) {v : ℝ}
    (hv : ∀ x ∈ Icc B.a.1 B.b.1, Q (x,y) * dx P (x,y) = v * dx P (x,y)) :
    (∫ x in B.a.1..B.b.1, Q (x,y) * dx P (x,y)) = v * (r - l) := by
  rw [intervalIntegral.integral_congr (g := fun x => v * dx P (x,y))
    (by rw [uIcc_of_le B.le.1]; exact fun _ hx => hv _ hx),
    intervalIntegral.integral_const_mul, line_int h hy le_rfl le_rfl B.le.1,
    (s.right _ hy).1,(s.left _ hy).1]

theorem Sheet.one (s : Sheet B P Q l r) (h : Smooth B P) (g : Smooth B Q) :
    (∫ z in B.carrier, jac P Q z) = 1 := by
  have hs : (∫ y in B.a.2..B.b.2, -(Q (B.b.1,y) * dy P (B.b.1,y))) =
      ∫ y in B.a.2..B.b.2, -(Q (B.a.1,y) * dy P (B.a.1,y)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le B.le.2]
    intro y hy
    simp [(s.right _ hy).2,(s.left _ hy).2]
  rw [green h g, cap_eq h s (right_mem_Icc.mpr B.le.2) s.high,
    cap_eq h s (left_mem_Icc.mpr B.le.2) s.low,hs,add_sub_cancel_right,← s.range]
  ring

structure Strip (B : Box) (P Q : Scalar) (c : ℝ) : Prop where
  p : ∀ z, P z ∈ Icc (0 : ℝ) 1
  q : ∀ z, Q z ∈ Icc (0 : ℝ) 1
  periodic : ∀ y ∈ Icc B.a.2 B.b.2,
    Q (B.b.1,y) * dy P (B.b.1,y) = Q (B.a.1,y) * dy P (B.a.1,y)
  center : ∀ x ∈ Icc B.a.1 B.b.1, dx P (x,B.b.2) = 0
  peak : c ∈ Icc B.a.1 B.b.1
  left : ∀ x ∈ Icc B.a.1 c, 0 ≤ dx P (x,B.a.2)
  right : ∀ x ∈ Icc c B.b.1, dx P (x,B.a.2) ≤ 0

variable {c : ℝ}

private theorem cap_int (h : Smooth B P) (g : Smooth B Q) (hy : y ∈ Icc B.a.2 B.b.2)
    (hl : B.a.1 ≤ l) (hr : r ≤ B.b.1) (ho : l ≤ r) :
    IntervalIntegrable (fun x => Q (x,y) * dx P (x,y)) volume l r := by
  apply ContinuousOn.intervalIntegrable_of_Icc ho
  intro x hx
  have hx' := Icc_subset_Icc hl hr hx
  have hg : ContinuousAt (fun t => Q (t,y)) x :=
    (g _ (B.xy hx' hy)).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  exact (hg.mul (line_cont h hx' hy)).continuousWithinAt

theorem Strip.upper (s : Strip B P Q c) (h : Smooth B P) (g : Smooth B Q) :
    (∫ z in B.carrier, jac P Q z) ≤ 1 := by
  have hs : (∫ y in B.a.2..B.b.2, -(Q (B.b.1,y) * dy P (B.b.1,y))) =
      ∫ y in B.a.2..B.b.2, -(Q (B.a.1,y) * dy P (B.a.1,y)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le B.le.2]
    exact fun y hy => congrArg Neg.neg (s.periodic y hy)
  have ht : (∫ x in B.a.1..B.b.1, Q (x,B.b.2) * dx P (x,B.b.2)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    rw [uIcc_of_le B.le.1]
    intro x hx
    simp [s.center x hx]
  have hy := left_mem_Icc.mpr B.le.2
  have hl := cap_int h g hy le_rfl s.peak.2 s.peak.1
  have hr := cap_int h g hy s.peak.1 le_rfl s.peak.2
  have h₁ : 0 ≤ ∫ x in B.a.1..c, Q (x,B.a.2) * dx P (x,B.a.2) :=
    intervalIntegral.integral_nonneg s.peak.1 fun x hx => mul_nonneg (s.q _).1 (s.left x hx)
  have hd : IntervalIntegrable (fun x => dx P (x,B.a.2)) volume c B.b.1 :=
    ContinuousOn.intervalIntegrable_of_Icc s.peak.2 fun _ hx =>
      (line_cont h ⟨s.peak.1.trans hx.1,hx.2⟩ hy).continuousWithinAt
  have h₂ := intervalIntegral.integral_mono_on s.peak.2 hd hr fun x hx =>
    by simpa only [one_mul] using mul_le_mul_of_nonpos_right (s.q (x,B.a.2)).2 (s.right x hx)
  rw [line_int h hy s.peak.1 le_rfl s.peak.2] at h₂
  rw [green h g,ht,hs,add_sub_cancel_right,← intervalIntegral.integral_add_adjacent_intervals hl hr]
  linarith only [h₁,h₂,(s.p (c,B.a.2)).2,(s.p (B.b.1,B.a.2)).1]

theorem Strip.no_two (s : Strip B P Q c) (h : Smooth B P) (g : Smooth B Q)
    (hj : ∀ z ∈ B.carrier, 0 ≤ jac P Q z)
    (hc : C.carrier ⊆ B.carrier) (hd : D.carrier ⊆ B.carrier) (he : Disjoint C.carrier D.carrier)
    {a b : ℝ} (sc : Sheet C P Q l r) (sd : Sheet D P Q a b) : False := by
  have hi := jac_integrable h g
  have hh := setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Icc).mono (fun z hz => hj z hz))
    (Eventually.of_forall (fun _ hx => union_subset hc hd hx))
  rw [setIntegral_union he measurableSet_Icc (hi.mono_set hc) (hi.mono_set hd),
    sc.one (h.mono hc) (g.mono hc),sd.one (h.mono hd) (g.mono hd)] at hh
  exact not_le_of_gt (by norm_num : (1 : ℝ) < 1 + 1) (hh.trans (s.upper h g))

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Smooth cutoffs of two real functions preserve the sign of their
Jacobian. Saturation includes the endpoints of the transition interval. -/

open Set Filter
open scoped ContDiff

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

structure Gate where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Gate

def step (p : Gate) (x : ℝ) := Real.smoothTransition ((x-p.lo)/(p.hi-p.lo))

def hit (p : Gate) (x v : ℝ) := (x ≤ p.lo ∧ v = 0) ∨ (p.hi ≤ x ∧ v = 1)

def band (p : Gate) (x : ℝ) := p.lo < x ∧ x < p.hi

variable (p q : Gate) {x v : ℝ} {U V : Scalar} {z : Point}

theorem range (x : ℝ) : p.step x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem low (h : x ≤ p.lo) : p.step x = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr p.lt.le)

theorem high (h : p.hi ≤ x) : p.step x = 1 :=
  Real.smoothTransition.one_of_one_le <| (one_le_div (sub_pos.mpr p.lt)).mpr
    (sub_le_sub_right h _)

theorem smooth : ContDiff ℝ 2 p.step :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem slope (x : ℝ) : 0 ≤ deriv p.step x := by
  apply Monotone.deriv_nonneg
  intro x y h
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h _)
    (sub_nonneg.mpr p.lt.le))

theorem hit_eq (h : p.hit x v) : p.step x = v ∧ deriv p.step x = 0 := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact ⟨p.low h,IsLocalMin.deriv_eq_zero
      (Eventually.of_forall fun y => (p.low h).le.trans (p.range y).1)⟩
  exact ⟨p.high h,IsLocalMax.deriv_eq_zero
      (Eventually.of_forall fun y => (p.range y).2.trans (p.high h).ge)⟩

theorem band_of_ne (h : deriv p.step x ≠ 0) : p.band x :=
  ⟨lt_of_not_ge fun hl => h (p.hit_eq (v := 0) (.inl ⟨hl,rfl⟩)).2,
   lt_of_not_ge fun hr => h (p.hit_eq (v := 1) (.inr ⟨hr,rfl⟩)).2⟩

theorem cutoff {B : Box} (h : Smooth B U) : Smooth B (p.step ∘ U) :=
  fun z hz => p.smooth.contDiffAt.comp z (h z hz)

theorem step_fderiv (h : ContDiffAt ℝ 2 U z) :
    fderiv ℝ (p.step ∘ U) z = deriv p.step (U z) • fderiv ℝ U z :=
  (((p.smooth.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt z
    (h.differentiableAt (by decide)).hasFDerivAt).fderiv

theorem xderiv (h : ContDiffAt ℝ 2 U z) :
    dx (p.step ∘ U) z = deriv p.step (U z) * dx U z := by
  rw [dx,p.step_fderiv h]; rfl

theorem yderiv (h : ContDiffAt ℝ 2 U z) :
    dy (p.step ∘ U) z = deriv p.step (U z) * dy U z := by
  rw [dy,p.step_fderiv h]; rfl

theorem sign (hu : ContDiffAt ℝ 2 U z) (hv : ContDiffAt ℝ 2 V z)
    (h : 0 ≤ jac U V z) : 0 ≤ jac (p.step ∘ U) (q.step ∘ V) z := by
  convert mul_nonneg (mul_nonneg (p.slope (U z)) (q.slope (V z))) h using 1
  rw [jac,p.xderiv hu,p.yderiv hu,q.xderiv hv,q.yderiv hv,jac]
  ring

end Gate

structure Cross (B : Box) (U V : Scalar) (p q : Gate) (l r : ℝ) : Prop where
  range : (r - l) ^ 2 = 1
  left : ∀ y ∈ Icc B.a.2 B.b.2, p.hit (U (B.a.1,y)) l
  right : ∀ y ∈ Icc B.a.2 B.b.2, p.hit (U (B.b.1,y)) r
  low : ∀ x ∈ Icc B.a.1 B.b.1, p.band (U (x,B.a.2)) → q.hit (V (x,B.a.2)) l
  high : ∀ x ∈ Icc B.a.1 B.b.1, p.band (U (x,B.b.2)) → q.hit (V (x,B.b.2)) r

structure Bounds (B : Box) (U V : Scalar) (p : Gate) (c : ℝ) : Prop where
  periodic : ∀ y ∈ Icc B.a.2 B.b.2,
    U (B.b.1,y) = U (B.a.1,y) ∧ V (B.b.1,y) = V (B.a.1,y) ∧
    dy U (B.b.1,y) = dy U (B.a.1,y)
  center : ∀ x ∈ Icc B.a.1 B.b.1, ¬ p.band (U (x,B.b.2))
  peak : c ∈ Icc B.a.1 B.b.1
  left : ∀ x ∈ Icc B.a.1 c, p.band (U (x,B.a.2)) → 0 ≤ dx U (x,B.a.2)
  right : ∀ x ∈ Icc c B.b.1, p.band (U (x,B.a.2)) → dx U (x,B.a.2) ≤ 0

variable {B : Box} {U V : Scalar} {p q : Gate} {l r c : ℝ}

private theorem hor {z : Point} (h : ContDiffAt ℝ 2 U z)
    (ha : p.band (U z) → q.hit (V z) l) :
    (q.step ∘ V) z * dx (p.step ∘ U) z = l * dx (p.step ∘ U) z := by
  by_cases hd : deriv p.step (U z) = 0
  · simp [p.xderiv h,hd]
  rw [Function.comp_apply,(q.hit_eq (ha (p.band_of_ne hd))).1]

theorem Cross.sheet (s : Cross B U V p q l r) (h : Smooth B U) :
    Sheet B (p.step ∘ U) (q.step ∘ V) l r := by
  refine ⟨s.range,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨ha,hb⟩ := p.hit_eq (s.left y hy)
    exact ⟨ha,by rw [p.yderiv (h _ (B.xy (left_mem_Icc.mpr B.le.1) hy)),hb,zero_mul]⟩
  · intro y hy
    obtain ⟨ha,hb⟩ := p.hit_eq (s.right y hy)
    exact ⟨ha,by rw [p.yderiv (h _ (B.xy (right_mem_Icc.mpr B.le.1) hy)),hb,zero_mul]⟩
  · exact fun x hx => hor (h _ (B.xy hx (left_mem_Icc.mpr B.le.2))) (s.low x hx)
  exact fun x hx => hor (h _ (B.xy hx (right_mem_Icc.mpr B.le.2))) (s.high x hx)

theorem Bounds.strip (s : Bounds B U V p c) (h : Smooth B U) (q : Gate) :
    Strip B (p.step ∘ U) (q.step ∘ V) c := by
  refine ⟨fun _ => p.range _,fun _ => q.range _,?_,?_,s.peak,?_,?_⟩
  · intro y hy
    obtain ⟨ha,hb,hc⟩ := s.periodic y hy
    rw [Function.comp_apply,Function.comp_apply,
      p.yderiv (h _ (B.xy (right_mem_Icc.mpr B.le.1) hy)),
      p.yderiv (h _ (B.xy (left_mem_Icc.mpr B.le.1) hy)),ha,hb,hc]
  · intro x hx
    rw [p.xderiv (h _ (B.xy hx (right_mem_Icc.mpr B.le.2))),
      not_ne_iff.mp (mt p.band_of_ne (s.center x hx)),zero_mul]
  · intro x hx
    rw [p.xderiv (h _ (B.xy ⟨hx.1,hx.2.trans s.peak.2⟩ (left_mem_Icc.mpr B.le.2)))]
    rcases (p.slope (U (x,B.a.2))).eq_or_lt with hz | ht
    · rw [← hz,zero_mul]
    exact mul_nonneg ht.le (s.left x hx (p.band_of_ne ht.ne'))
  intro x hx
  rw [p.xderiv (h _ (B.xy ⟨s.peak.1.trans hx.1,hx.2⟩ (left_mem_Icc.mpr B.le.2)))]
  rcases (p.slope (U (x,B.a.2))).eq_or_lt with hz | ht
  · rw [← hz,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (s.right x hx (p.band_of_ne ht.ne'))

theorem Bounds.no_two (s : Bounds B U V p c) (h : Smooth B U) (g : Smooth B V)
    (hj : ∀ z ∈ B.carrier, 0 ≤ jac U V z)
    {C D : Box} (hc : C.carrier ⊆ B.carrier) (hd : D.carrier ⊆ B.carrier)
    (he : Disjoint C.carrier D.carrier)
    {a b : ℝ} (sc : Cross C U V p q l r) (sd : Cross D U V p q a b) : False :=
  (s.strip h q).no_two (p.cutoff h) (q.cutoff g)
    (fun z hz => p.sign q (h z hz) (g z hz) (hj z hz))
    hc hd he (sc.sheet (h.mono hc)) (sd.sheet (h.mono hd))

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! A map close to a regular complex linear map crosses a thin
axis-parallel rectangle. Its derivative need not be near the model.
The imaginary constraint on the horizontal sides is used only when
the real coordinate is near the target. -/

open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

def window (x : ℝ) {d : ℝ} (hd : 0 < d) : Gate :=
  ⟨x-d,x+d,by linarith⟩

private def endpoint (a : ℝ) : ℝ := if 0 < a then 1 else 0

variable {a b r s d x y u v e : ℝ}

private theorem captured (ha : a ≠ 0) (hd : 0 < d)
    (h : |a| * d ≤ a * (u - x)) : (window x hd).hit u (endpoint a) := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · rw [abs_of_neg hn] at h
    refine Or.inl ⟨?_,ite_eq_right hn.not_gt⟩
    change u ≤ x-d
    apply le_of_mul_le_mul_right _ (neg_pos.mpr hn)
    linarith
  rw [abs_of_pos hp] at h
  refine Or.inr ⟨?_,ite_eq_left hp⟩
  change x+d ≤ u
  apply le_of_mul_le_mul_right _ hp
  linarith

private theorem abs_mul_bound {t : ℝ} (a : ℝ) (h : |x| ≤ t) : |a * x| ≤ |a| * t :=
  (abs_mul a x).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg a))

private theorem vertical (ha : a ≠ 0) (hd : 0 < d) (he : d ≤ e)
    (hm : |b| * s + 2*e ≤ |a| * r) (hy : |y| ≤ s)
    (hu : |u-x - (a*r - b*y)| ≤ e) :
    (window x hd).hit u (endpoint a) := by
  apply captured ha hd
  have h : |u-x-a*r| ≤ |a| *r-d := calc
    _ = |(u-x-(a*r-b*y)) - b*y| := by ring_nf
    _ ≤ |u-x-(a*r-b*y)| + |b*y| := abs_sub _ _
    _ ≤ _ := by linarith only [hu,abs_mul_bound b hy,he,hm]
  have hh := (abs_le.mp (abs_mul_bound a h)).1
  rw [mul_sub,← mul_assoc,← sq, sq_abs] at hh
  linarith

private theorem horizontal (ha : a ≠ 0) (hd : 0 < d) (he : d ≤ e)
    (hm : (|a|+|b|)*(2*e) ≤ (a^2+b^2)*s)
    (hu : |u-x - (a*r - b*s)| ≤ e) (hv : |v-y - (b*r + a*s)| ≤ e)
    (hb : (window x hd).band u) : (window y hd).hit v (endpoint a) := by
  apply captured ha hd
  change x-d < u ∧ u < x+d at hb
  have hw : |u-x| ≤ e := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [hm,(abs_le.mp (abs_mul_bound a hv)).1,(abs_le.mp (abs_mul_bound b hu)).2,
    (abs_le.mp (abs_mul_bound b hw)).1, mul_le_mul_of_nonneg_left he (abs_nonneg a)]

def rectangle (x y : ℝ) (hr : 0 < r) (hs : 0 < s) : Box :=
  ⟨(x-r,y-s),(x+r,y+s),⟨by dsimp; linarith,by dsimp; linarith⟩⟩

theorem rectangle_mem {hr : 0 < r} {hs : 0 < s} {z : Point} :
    z ∈ (rectangle x y hr hs).carrier ↔ |z.1-x| ≤ r ∧ |z.2-y| ≤ s := by
  change ((x-r ≤ z.1 ∧ y-s ≤ z.2) ∧ z.1 ≤ x+r ∧ z.2 ≤ y+s) ↔ _
  rw [abs_le,abs_le]
  constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem linear_cross {U V : Scalar} {p q : ℝ} (ha : a ≠ 0)
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < d) (he : d ≤ e)
    (hm : |b| * s + 2*e ≤ |a| * r) (hn : (|a|+|b|)*(2*e) ≤ (a^2+b^2)*s)
    (h : ∀ z ∈ (rectangle x y hr hs).carrier,
      |U z-p - (a*(z.1-x) - b*(z.2-y))| ≤ e ∧
      |V z-q - (b*(z.1-x) + a*(z.2-y))| ≤ e) :
    ∃ l t, Cross (rectangle x y hr hs) U V (window p hd) (window q hd) l t := by
  refine ⟨endpoint (-a),endpoint a,?_,?_,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne ha with h | h
    · simp [endpoint,h.not_gt,neg_pos.mpr h]
    simp [endpoint,h,not_lt.mpr (neg_nonpos.mpr h.le)]
  · intro t ht
    have hy : |t-y| ≤ s := by
      change y-s ≤ t ∧ t ≤ y+s at ht
      rw [abs_le]; constructor <;> linarith
    apply vertical (r := r) (b := -b) (neg_ne_zero.mpr ha) hd he (by simpa using hm)
      (show |-(t-y)| ≤ s by rwa [abs_neg])
    have hu := (h (x-r,t) (rectangle_mem.mpr ⟨by simp [abs_of_pos hr],hy⟩)).1
    dsimp [rectangle] at *
    convert hu using 2
    ring
  · intro t ht
    have hy : |t-y| ≤ s := by
      change y-s ≤ t ∧ t ≤ y+s at ht
      rw [abs_le]; constructor <;> linarith
    apply vertical ha hd he hm hy
    simpa [rectangle] using (h (x+r,t) (rectangle_mem.mpr ⟨by simp [abs_of_pos hr],hy⟩)).1
  · intro t ht
    have hx : |t-x| ≤ r := by
      change x-r ≤ t ∧ t ≤ x+r at ht
      rw [abs_le]; constructor <;> linarith
    obtain ⟨hu,hv⟩ := h (t,y-s) (rectangle_mem.mpr ⟨hx,by simp [abs_of_pos hs]⟩)
    apply horizontal (r := -(t-x)) (b := -b) (s := s) (neg_ne_zero.mpr ha) hd he
      (by simpa using hn)
    · dsimp [rectangle] at *
      convert hu using 2
      ring
    dsimp [rectangle] at *
    convert hv using 2
    ring
  intro t ht
  have hx : |t-x| ≤ r := by
    change x-r ≤ t ∧ t ≤ x+r at ht
    rw [abs_le]; constructor <;> linarith
  obtain ⟨hu,hv⟩ := h (t,y+s) (rectangle_mem.mpr ⟨hx,by simp [abs_of_pos hs]⟩)
  apply horizontal (r := t-x) ha hd he hn
  · simpa [rectangle] using hu
  simpa [rectangle] using hv

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Positive scalings of the two axes in the target and a dilation
of the domain transport crossing data between scales. -/

open Set

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {t s b x y a : ℝ}

private theorem interval_change (ht : 0 < t) {l r : ℝ} :
    y ∈ Icc (x + t*l) (x + t*r) ↔ ∃ a ∈ Icc l r, x + t*a = y := by
  constructor
  · intro h
    exact ⟨(y-x)/t,⟨(le_div_iff₀ ht).mpr (by linarith [h.1]),
      (div_le_iff₀ ht).mpr (by linarith [h.2])⟩, by field_simp; ring⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨by gcongr; exact ha.1, by gcongr; exact ha.2⟩

def Box.zoom (B : Box) (z : Point) (ht : 0 < t) : Box :=
  ⟨z + t • B.a,z + t • B.b,add_le_add le_rfl (smul_le_smul_of_nonneg_left B.le ht.le)⟩

theorem Box.carrier_zoom (B : Box) (z : Point) (ht : 0 < t) :
    (B.zoom z ht).carrier = (fun x => z + t • x) '' B.carrier := by
  ext x
  change ((z.1+t*B.a.1 ≤ x.1 ∧ z.2+t*B.a.2 ≤ x.2) ∧
    x.1 ≤ z.1+t*B.b.1 ∧ x.2 ≤ z.2+t*B.b.2) ↔ _
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    obtain ⟨a,ha,ha'⟩ := (interval_change ht).mp ⟨h₁,h₃⟩
    obtain ⟨b,hb,hb'⟩ := (interval_change ht).mp ⟨h₂,h₄⟩
    exact ⟨(a,b),B.xy ha hb,Prod.ext ha' hb'⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨(add_le_add le_rfl (smul_le_smul_of_nonneg_left hv.1 ht.le) :
    z + t • B.a ≤ z + t • v), add_le_add le_rfl (smul_le_smul_of_nonneg_left hv.2 ht.le)⟩

theorem Box.disjoint_zoom {B C : Box} (h : Disjoint B.carrier C.carrier)
    (z : Point) (ht : 0 < t) : Disjoint (B.zoom z ht).carrier (C.zoom z ht).carrier := by
  rw [carrier_zoom,carrier_zoom]
  exact disjoint_image_of_injective (fun _ _ he => smul_right_injective Point ht.ne'
    (add_left_cancel he)) h

def Gate.affine (p : Gate) (a : ℝ) (hs : 0 < s) : Gate :=
  ⟨a + s*p.lo,a + s*p.hi,by gcongr; exact p.lt⟩

theorem Gate.hit_affine {p : Gate} (hs : 0 < s) (h : p.hit ((x-a)/s) y) :
    (p.affine a hs).hit x y := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact Or.inl ⟨show x ≤ a+s*p.lo by linarith [(div_le_iff₀ hs).mp h],rfl⟩
  exact Or.inr ⟨show a+s*p.hi ≤ x by linarith [(le_div_iff₀ hs).mp h],rfl⟩

theorem Gate.band_affine {p : Gate} (hs : 0 < s) (h : (p.affine a hs).band x) :
    p.band ((x-a)/s) := by
  change a+s*p.lo < x ∧ x < a+s*p.hi at h
  exact ⟨(lt_div_iff₀ hs).mpr (by linarith),(div_lt_iff₀ hs).mpr (by linarith)⟩

def localize (U : Scalar) (z : Point) (t a s : ℝ) (x : Point) := (U (z+t • x) - a)/s

theorem Cross.zoom {B : Box} {p q : Gate} {U V : Scalar} {z : Point} {s' l r : ℝ}
    (h : Cross B (localize U z t a s) (localize V z t b s') p q l r)
    (ht : 0 < t) (hs : 0 < s) (hs' : 0 < s') :
    Cross (B.zoom z ht) U V (p.affine a hs) (q.affine b hs') l r := by
  refine ⟨h.range,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := (interval_change (x := z.2) (l := B.a.2) (r := B.b.2) ht).mp hy
    exact Gate.hit_affine hs (h.left u hu)
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := (interval_change (x := z.2) (l := B.a.2) (r := B.b.2) ht).mp hy
    exact Gate.hit_affine hs (h.right u hu)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (interval_change (x := z.1) (l := B.a.1) (r := B.b.1) ht).mp hx
    exact fun hb => Gate.hit_affine hs' (h.low u hu (Gate.band_affine hs hb))
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (interval_change (x := z.1) (l := B.a.1) (r := B.b.1) ht).mp hx
  exact fun hb => Gate.hit_affine hs' (h.high u hu (Gate.band_affine hs hb))

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! The first nonzero jet of a real analytic map is holomorphic whenever
its Cauchy--Riemann defect is a product of a vanishing analytic function
and a linear projection of the differential. -/

open Filter Asymptotics
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

open ASM.Paper.Critical

local notation "D" => (ℂ →L[ℝ] ℂ)
variable {w a : ℂ → ℂ} {n : ℕ}

def defect : D →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ Complex.I -
    Complex.I • ContinuousLinearMap.apply ℝ ℂ 1

private theorem low_jet (hw : AnalyticAt ℝ w 0) (P : D →L[ℝ] ℂ)
    (h : ∀ j ≤ n, iteratedFDeriv ℝ j w 0 = 0) {j : ℕ} (hj : j < n) :
    iteratedFDeriv ℝ j (P ∘ fderiv ℝ w) 0 = 0 := by
  have he : iteratedFDeriv ℝ j (fderiv ℝ w) 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro m
    apply ContinuousLinearMap.ext
    intro v
    have he := DFunLike.congr_fun (h (j+1) hj) (Fin.snoc m v)
    simpa [iteratedFDeriv_succ_apply_right] using he
  rw [P.iteratedFDeriv_comp_left (hw.fderiv.contDiffAt (n := ω)) (by simp),he]
  exact ContinuousMultilinearMap.ext fun m => map_zero P

private theorem defect_jet (hw : AnalyticAt ℝ w 0) (ha : AnalyticAt ℝ a 0)
    (ha₀ : a 0 = 0) (P : D →L[ℝ] ℂ)
    (h : ∀ j ≤ n, iteratedFDeriv ℝ j w 0 = 0) :
    iteratedFDeriv ℝ n (fun t => a t * P (fderiv ℝ w t)) 0 = 0 := by
  have hd := (P.analyticAt _).comp hw.fderiv
  obtain ⟨U,hU,hopen,hmem⟩ := eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and hd.eventually_analyticAt)
  have hs : ContDiffOn ℝ n a U := fun x hx => (hU x hx).1.contDiffAt.contDiffWithinAt
  have ht : ContDiffOn ℝ n (P ∘ fderiv ℝ w) U :=
    fun x hx => (hU x hx).2.contDiffAt.contDiffWithinAt
  have hh := norm_iteratedFDerivWithin_mul_le hs ht hopen.uniqueDiffOn hmem
    (n := n) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hopen hmem] at hh
  rw [Finset.sum_eq_zero,norm_le_zero_iff] at hh
  · exact hh
  intro i hi₀
  have := Finset.mem_range.mp hi₀
  by_cases hi : i = 0
  · subst i
    have h₀ : iteratedFDeriv ℝ 0 a 0 = 0 := by ext m; simp [ha₀]
    rw [h₀,norm_zero,mul_zero,zero_mul]
  rw [low_jet hw P h (by omega : n-i < n),norm_zero,mul_zero]

private theorem top_jet (hw : AnalyticAt ℝ w 0) (ha : AnalyticAt ℝ a 0)
    (ha₀ : a 0 = 0) (P : D →L[ℝ] ℂ)
    (hp : ∀ᶠ t in 𝓝 0, defect (fderiv ℝ w t) = a t * P (fderiv ℝ w t))
    (h : ∀ j ≤ n, iteratedFDeriv ℝ j w 0 = 0) (m : Fin (n+1) → ℂ) :
    iteratedFDeriv ℝ (n+1) w 0 m =
      (∏ i, m i) * iteratedFDeriv ℝ (n+1) w 0 (fun _ => 1) := by
  apply monomial _ (fun v σ => hw.contDiffAt.iteratedFDeriv_comp_perm v σ) _ m
  intro v
  have he : defect ∘ fderiv ℝ w =ᶠ[𝓝 0] (fun t => a t * P (fderiv ℝ w t)) := hp
  have hg := (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  rw [defect_jet hw ha ha₀ P h,
      defect.iteratedFDeriv_comp_left (hw.fderiv.contDiffAt (n := ω)) (by simp)] at hg
  have hu := DFunLike.congr_fun hg v
  simp only [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact sub_eq_zero.mp hu

theorem normal_complex (hw : AnalyticAt ℝ w 0) (ha : AnalyticAt ℝ a 0)
    (ha₀ : a 0 = 0) (P : D →L[ℝ] ℂ)
    (hp : ∀ᶠ t in 𝓝 0, defect (fderiv ℝ w t) = a t * P (fderiv ℝ w t))
    (hw₀ : w 0 = 0) (hcrit : fderiv ℝ w 0 1 = 0) (hvar : ¬ w =ᶠ[𝓝 0] 0) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ A : ℂ, A ≠ 0 ∧
      (fun t : ℂ => w t - A*t^n) =o[𝓝 0] (fun t : ℂ => ‖t‖^n) := by
  have ex := nonzero_jet hw hvar
  have hh := Nat.find_spec ex
  have hz (j) (hj : j < Nat.find ex) : iteratedFDeriv ℝ j w 0 = 0 :=
    not_ne_iff.mp (Nat.find_min ex hj)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    rw [e] at hh
    exact hh (ContinuousMultilinearMap.ext fun _ => hw₀))
  rw [hn] at hh hz
  have hm := top_jet (n := n) hw ha ha₀ P hp (fun j hj => hz j (by omega))
  let b := iteratedFDeriv ℝ (n+1) w 0 (fun _ => 1)
  have hb : b ≠ 0 := by
    intro he
    apply hh
    unfold b at he
    exact ContinuousMultilinearMap.ext fun v => (hm v).trans (by rw [he,mul_zero]; rfl)
  have hn₂ : 2 ≤ n+1 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      refine (hb ?_).elim
      change iteratedFDeriv ℝ 1 w 0 (fun _ => 1) = 0
      rw [iteratedFDeriv_one_apply]
      exact hcrit
    · omega
  obtain ⟨p,r,hp⟩ := hw
  let A := b / ((n+1).factorial : ℂ)
  have hf : ((n+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine ⟨n+1,hn₂,A,div_ne_zero hb hf,?_⟩
  have hs (t : ℂ) : p.partialSum (n+1+1) t = A*t^(n+1) := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
    have he (j : ℕ) (hj : j ∈ Finset.range (n+1)) : p j (fun _ => t) = 0 := by
      have hd := diagonal_coefficient hp j t
      rw [hz j (Finset.mem_range.mp hj),zero_apply] at hd
      exact (mul_eq_zero.mp hd.symm).resolve_left (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
    rw [Finset.sum_eq_zero he,zero_add]
    have hd := diagonal_coefficient hp (n+1) t
    rw [hm,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
    rw [show A = b / _ from rfl,div_mul_eq_mul_div,eq_div_iff hf]
    exact (mul_comm ..).trans (hd.symm.trans (mul_comm ..))
  have ht := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (n+1+1)
  simp only [zero_add,hs] at ht
  exact ht.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self _))

end AlternatingHeight.Heat.Effective.Rigid.Jet
