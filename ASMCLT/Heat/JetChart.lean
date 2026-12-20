module

public import ASMCLT.Heat.JetFree

@[expose] public section

noncomputable section
/-! Interchange the quantifiers in the local translation identity,
then glue the almost everywhere constants on the connected region. -/

open Filter Set MeasureTheory Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective.Rigid

variable {Ω : Set Point} {z : Point} {r : ℝ} {g t : Scalar}

theorem ball_constant (hg : Integrable g) (hm : Measurable g)
    (hw : WeakConst (ball z (3*r)) g) (hr : 0 < r) :
    ∃ c, ∀ᵐ x, x ∈ ball z r → g x = c := by
  let p (a x : Point) := a ∈ ball 0 (2*r) → x ∈ ball z r → g (x+a) = g x
  have hp : MeasurableSet {q : Point × Point | p q.1 q.2} := by
    let U := ball (0 : Point) (2*r) ×ˢ ball z r
    have h1 : MeasurableSet U := measurableSet_ball.prod measurableSet_ball
    have h2 : MeasurableSet {q : Point × Point | g (q.2 + q.1) = g q.2} :=
      measurableSet_eq_fun (hm.comp (measurable_snd.add measurable_fst)) (hm.comp measurable_snd)
    convert h1.compl.union h2 using 1
    ext x
    simp only [p,U,mem_ofPred_eq,mem_union,mem_compl_iff,mem_prod]
    tauto
  have hs : ∀ᵐ x, ∀ᵐ a, p a x := by
    apply (Measure.ae_ae_comm hp).mp
    filter_upwards with a
    by_cases ha : a ∈ ball (0:Point) (2*r)
    · exact (translation hg hw ha).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ha h).elim
  obtain ⟨x,hx,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos (μ := volume) z hr).ne' (ae_restrict_of_ae hs)
  refine ⟨g x,?_⟩
  have hh := (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae h
  filter_upwards [hh] with y hy hy'
  have hd : y - x ∈ ball (0 : Point) (2*r) := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    apply (dist_triangle y z x).trans_lt
    rw [dist_comm z x,two_mul]
    exact add_lt_add hy' hx
  simpa using (hy hd hx)

theorem WeakConst.local_constant (h : WeakConst Ω t) (ho : IsOpen Ω)
    (hi : LocallyIntegrableOn t Ω) (hz : z ∈ Ω) :
    ∃ r > 0, ball z r ⊆ Ω ∧ ∃ c, ∀ᵐ x, x ∈ ball z r → t x = c := by
  obtain ⟨R,hR,hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let r := R/3
  have hr : 0 < r := by unfold r; positivity
  have he : 3*r = R := by unfold r; ring
  have hb : ball z r ⊆ ball z (3*r) := ball_subset_ball (by linarith)
  have hb' : ball z (3*r) ⊆ Ω := by rw [he]; exact ball_subset_closedBall.trans hR'
  have h1 := (hi.integrableOn_compact_subset hR' (isCompact_closedBall z R)).integrable_indicator
    measurableSet_closedBall
  let g := h1.aestronglyMeasurable.mk _
  have hg : Integrable g := h1.congr h1.aestronglyMeasurable.ae_eq_mk
  have h2 : ∀ᵐ x, x ∈ ball z (3*r) → t x = g x := by
    filter_upwards [h1.aestronglyMeasurable.ae_eq_mk] with x hx hx'
    rw [he] at hx'
    rw [indicator_of_mem (ball_subset_closedBall hx')] at hx
    exact hx
  have hw : WeakConst (ball z (3*r)) g := by
    intro φ hφ w
    rw [← h φ (hφ.mono hb') w]
    apply integral_congr_ae
    filter_upwards [h2] with x hx
    by_cases h' : x ∈ ball z (3*r)
    · rw [hx h']
    have h3 : fderiv ℝ φ x w = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x w) fun hy =>
        h' (hφ.2.2 (tsupport_fderiv_apply_subset ℝ w hy))
    simp [h3]
  obtain ⟨c,hc⟩ := ball_constant hg h1.aestronglyMeasurable.measurable_mk hw hr
  exact ⟨r,hr,hb.trans hb',c,(h2.and hc).mono fun _ hx hy => (hx.1 (hb hy)).trans (hx.2 hy)⟩

theorem WeakConst.constant (h : WeakConst Ω t) (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hi : LocallyIntegrableOn t Ω) : ∃ c, ∀ᵐ x, x ∈ Ω → t x = c := by
  choose r hr hs c hc' using fun x hx => h.local_constant ho hi (z := x) hx
  let b := fun x => if hx : x ∈ Ω then c x hx else 0
  have he (x) (hx : x ∈ Ω) : ∀ᶠ y in 𝓝 x, b y = b x := by
    filter_upwards [ball_mem_nhds _ (hr x hx)] with y hy
    have hy' := hs x hx hy
    have hb : volume (ball x (r x hx) ∩ ball y (r y hy')) ≠ 0 :=
      (isOpen_ball.inter isOpen_ball).measure_ne_zero volume
        ⟨y,hy,mem_ball_self (hr _ hy')⟩
    obtain ⟨z,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hb
      (ae_restrict_of_ae ((hc' x hx).and (hc' y hy')))
    simp only [b,dite_eq_left hx,dite_eq_left hy']
    exact (hz'.2 hz.2).symm.trans (hz'.1 hz.1)
  have hd (x) (hx : x ∈ Ω) : HasFDerivAt b (0 : Point →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (b x) x).congr_of_eventuallyEq (he x hx)
  obtain ⟨C,hC⟩ := ho.exists_is_const_of_fderiv_eq_zero hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).fderiv)
  refine ⟨C,ae_local fun x hx => ⟨ball x (r x hx),ball_mem_nhds _ (hr x hx),?_⟩⟩
  have h1 : c x hx = C := by simpa only [b,dite_eq_left hx] using hC _ hx
  exact (hc' x hx).mono fun _ hy h' => (hy h').trans h1

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology
namespace AlternatingHeight.Heat.Effective.Rigid

section
/-! Five-field rigidity. The frame consists of two activity ratios.
The two additional solutions may vary with the sector. The boundary
independence test uses the full connected liquid, while the two
additional equations for the rough operator need only hold on their
sector. -/

structure Field (e : Axes) (Ω : Set Point) (M : Tensor) (f : Scalar) : Prop where
  analytic : AnalyticOnNhd ℝ f Ω
  harmonic : Solution e Ω M f

structure Activities (e : Axes) (Ω : Set Point) (M N : Tensor) (m F G : Scalar) : Prop where
  isOpen : IsOpen Ω
  connected : IsConnected Ω
  reference : Field e Ω M m
  positive : ∀ x ∈ Ω, 0 < m x
  left : Field e Ω M F
  right : Field e Ω M G
  rank : ∀ x ∈ Ω, firstJet e m F G x ≠ 0
  ratios : Coordinates e Ω N (F/m) (G/m)

structure Sector (e : Axes) (Ω Λ : Set Point) (M N : Tensor) (m F G u v : Scalar) : Prop where
  isOpen : IsOpen Λ
  connected : IsConnected Λ
  inside : Λ ⊆ Ω
  first : Field e Ω M u
  second : Field e Ω M v
  free : FreeRatios Ω m F G u v
  ratios : Coordinates e Λ N (u/m) (v/m)

variable {e : Axes} {Ω Λ : Set Point} {M N : Tensor} {m F G u v : Scalar}
    (h : Activities e Ω M N m F G)

namespace Activities
include h

theorem frame : Frame e Ω (F/m) (G/m) :=
  frame_of_jet h.isOpen h.reference.analytic h.positive h.left.analytic h.right.analytic h.rank

theorem ratio (hm : Model Ω M) (hu : Field e Ω M u) :
    Field e Ω (weighted m M) (u/m) :=
  ⟨fun _ hx => (hu.analytic _ hx).div (h.reference.analytic _ hx) (h.positive _ hx).ne',
   ratio_solution h.isOpen hm h.reference.analytic h.positive hu.analytic
    h.reference.harmonic hu.harmonic⟩

theorem coords (hm : Model Ω M) :
    Coordinates e Ω (weighted m M) (F/m) (G/m) :=
  ⟨(h.ratio hm h.left).harmonic,(h.ratio hm h.right).harmonic⟩

theorem sector (hm : Model Ω M) (hn : WeakMatrix Ω N) (hs : Sector e Ω Λ M N m F G u v) :
    ∀ᵐ z, z ∈ Λ → ∀ i j, N z i j = scale (weighted m M) N z * weighted m M z i j := by
  have hu := h.ratio hm hs.first
  have hv := h.ratio hm hs.second
  have he := h.frame.mono hs.isOpen hs.inside
  have hf := (Free.ratio hs.free h.positive).restrict h.connected.isPreconnected
    hs.inside hs.isOpen hs.connected.nonempty h.frame.left h.frame.right hu.analytic hv.analytic
  exact he.scalar hs.connected.isPreconnected
    ((hm.weighted h.reference.analytic h.positive).mono hs.inside) (hn.mono hs.inside)
    ((h.coords hm).mono hs.inside) (h.ratios.mono hs.inside)
    (hu.analytic.mono hs.inside) (hv.analytic.mono hs.inside) hf
    (fun _ hφ => hu.harmonic _ (hφ.mono hs.inside)) hs.ratios.left
    (fun _ hφ => hv.harmonic _ (hφ.mono hs.inside)) hs.ratios.right

/-- The constant is common to all sectors, including across the
measure-zero complement of their union. -/
theorem identify {I : Type*} [Countable I] {s : I → Set Point}
    (hm : Model Ω M) (hn : WeakMatrix Ω N)
    (hp : ∀ᵐ x, x ∈ Ω → 0 < N x 1 1)
    (hs : ∀ i, ∃ u v, Sector e Ω (s i) M N m F G u v)
    (hc : ∀ᵐ x, x ∈ Ω → ∃ i, x ∈ s i) :
    ∃ c > 0, ∀ᵐ x, x ∈ Ω → ∀ i j, N x i j = c * (m x ^ 2 * M x i j) := by
  choose u v h₁ using hs
  have he : ∀ᵐ z, z ∈ Ω → ∀ i j, N z i j =
      scale (weighted m M) N z * weighted m M z i j := by
    filter_upwards [hc,ae_all_iff.mpr fun i => h.sector hm hn (h₁ i)] with z hz h₂ hΩ
    obtain ⟨i,hi⟩ := hz hΩ
    exact h₂ i hi
  have hw := hm.weighted h.reference.analytic h.positive
  have hd := h.frame.scale_const hw hn (h.coords hm) h.ratios he
  obtain ⟨c,hc⟩ := hd.constant h.isOpen h.connected.isPreconnected (scale_local h.isOpen hw hn)
  refine ⟨c,?_,?_⟩
  · obtain ⟨x,hx,h₃⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (h.isOpen.measure_ne_zero volume h.connected.nonempty) (ae_restrict_of_ae (hp.and hc))
    rw [← h₃.2 hx]
    exact div_pos (h₃.1 hx) (hw.pos x hx).snd
  filter_upwards [he,hc] with x hx h₂ hΩ i j
  rw [hx hΩ,h₂ hΩ]
  rfl

end Activities
end

section
/-! Convert patchwise weak readings to the harmonic hypotheses in the
five-field theorem. All tests and equations here are in physical
coordinates. Compact cutoffs avoid any regularity at the liquid rim. -/

variable {e : Axes} {Ω Λ U : Set Point} {M N : Tensor} {a b f u : Scalar} {V : Vector}

theorem finite_patch (hk : IsCompact (closure U)) : IsFiniteMeasure (volume.restrict U) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩

theorem smooth_patch (e : Axes) (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (hu : IsOpen U) (hk : IsCompact (closure U)) (hs : closure U ⊆ Ω) :
    Sobolev e (volume.restrict U) U f (grad e f) := by
  have := finite_patch hk
  obtain ⟨χ,hχ,hc,-⟩ := cutoff ho hk hs
  have h1 := (test_mul hχ hf).sobolev e (μ := volume) (Ω := U)
  have h2 (x : Point) (hx : x ∈ U) : χ*f =ᶠ[𝓝 x] f := by
    filter_upwards [hu.mem_nhds hx] with y hy
    exact show χ y * f y = f y by rw [hc _ (subset_closure hy),one_mul]
  have ht := ae_restrict_mem (μ := volume) hu.measurableSet
  have he : χ*f =ᵐ[volume.restrict U] f := ht.mono fun x hx => (h2 x hx).eq_of_nhds
  have hd (i : Fin 2) : ∀ᵐ x ∂volume.restrict U, grad e (χ*f) x i = grad e f x i :=
    ht.mono fun x hx => d_congr e (h2 x hx) i
  refine ⟨h1.value.ae_eq he,fun i => (h1.field i).ae_eq (hd i),?_⟩
  intro φ hφ i
  rw [integral_congr_ae ((hd i).mono fun x hx => congrArg (φ x * ·) hx.symm),
      integral_congr_ae (he.symm.mono fun x hx => congrArg (grad e φ x i * ·) hx)]
  exact h1.parts φ hφ i

theorem solution_patch (hu : IsOpen U) (hk : IsCompact (closure U))
    (h : Sobolev e (volume.restrict U) U u V)
    (hf : Sobolev e (volume.restrict U) U f (grad e f))
    (he : u =ᵐ[volume.restrict U] f) (hv : Harmonic e (volume.restrict U) U N V) :
    Solution e U N f := by
  have := finite_patch hk
  intro φ hφ
  have h1 : V =ᵐ[volume.restrict U] grad e f := by
    filter_upwards [ae_restrict_mem hu.measurableSet,
      ae_all_iff.mpr fun i => h.unique hf hu he i] with z hz hi
    exact funext fun i => hi i hz
  rw [← hv _ hφ]
  unfold integralForm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (f := fun z => dot (N z) (grad e φ z) (grad e f z))
    (fun x hx => by simp [dot,fun i => (hφ.grad e i).out hx])]
  exact integral_congr_ae (h1.symm.mono fun z hz => congrArg (dot (N z) (grad e φ z)) hz)

theorem solution_local (ho : IsOpen Ω)
    (h : ∀ U : Set Point, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      Solution e U N f) : Solution e Ω N f := by
  intro φ hφ
  obtain ⟨U,hu,hU,hs,hk⟩ :=
    exists_open_between_and_isCompact_closure hφ.2.1 ho hφ.2.2
  exact h U hu hk hs _ ⟨hφ.1,hφ.2.1,hU⟩

theorem solution_sub_const (h : Solution e Ω N f) (r : ℝ) :
    Solution e Ω N (fun z => f z - r) := by
  have he : grad e (fun z => f z - r) = grad e f := by
    funext x i
    rw [grad,grad,fderiv_sub_const]
  unfold Solution
  rw [he]
  exact h
end

section
/-! Apply five-field rigidity to a matrix obtained by the marked
recovery theorem. An exterior score is specified by its covariance
limits and the vanishing of its mixed energy on interior tests. -/

variable {e : Axes} {Ω Λ U : Set Point} {N : Tensor} {a f u : Scalar} {V : Vector}
    {P : Scalar → Scalar → ℝ}

theorem weak_matrix (hr : Represents e (volume.restrict Λ) Ω N P)
    (ho : IsOpen Ω) (hs : Ω ⊆ Λ) : WeakMatrix Ω N := by
  refine ⟨Eventually.of_forall fun z _ => hr.symm z 1 0,?_⟩
  intro i j x hx
  obtain ⟨U,hU,hx',ht,hk⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨C,hc⟩ := hr.coeff hU hk ht
  rw [Measure.restrict_restrict_of_subset (subset_closure.trans (ht.trans hs))] at hc
  have := finite_patch hk
  exact ⟨U,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hx' rfl)),
    (hc.mem i j).integrable (by simp)⟩

theorem positive_of_controls (ho : IsOpen Ω)
    (hc : ∀ U : Set Point, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ∃ L, 0 ≤ L ∧ Controls (volume.restrict U) N L) :
    ∀ᵐ z, z ∈ Ω → 0 < N z 1 1 := by
  apply ae_local
  intro z hz
  obtain ⟨U,hU,hx',ht,hk⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := z)) ho (singleton_subset_iff.mpr hz)
  obtain ⟨L,hL,h⟩ := hc U hU hk ht
  refine ⟨U,hU.mem_nhds (hx' rfl),(ae_restrict_iff' hU.measurableSet).mp ?_⟩
  filter_upwards [h] with x hx
  have h1 := hx 1 ![0,1]
  simp [quad,Fin.sum_univ_two] at h1
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h1) hL

variable {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → Type*} [∀ n, Fintype (T n)]
    {m q : ∀ n, T n → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)}
    {v : Scalar →ₗ[ℝ] (∀ n, T n → ℝ)} {E : ℝ}
end

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! Transfer the analytic independence tests to physical coordinates.
The reference activity may be rescaled by any nonzero constant. -/

open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

structure Chart (Ω : Set Point) (Φ : Point → Point) (A B C D m F G : Scalar) (c : ℝ) : Prop where
  into : MapsTo Φ cylinder Ω
  onto : SurjOn Φ cylinder Ω
  smooth : ∀ z ∈ cylinder, DifferentiableAt ℝ Φ z
  scale : c ≠ 0
  normal : ∀ z ∈ cylinder, m (Φ z) = c * reference A B C D z
  left : EqOn (F ∘ Φ) (A+B) cylinder
  right : EqOn (G ∘ Φ) (B+C) cylinder

variable {Ω : Set Point} {Φ : Point → Point} {A B C D m F G u v U V : Scalar}
    {c s : ℝ} {e : Axes} {M N : Tensor}

theorem Chart.rank (h : Chart Ω Φ A B C D m F G c) (hc : Cyclic A B C D s)
    (e : Axes) (hm : AnalyticOnNhd ℝ m Ω) (hf : AnalyticOnNhd ℝ F Ω)
    (hg : AnalyticOnNhd ℝ G Ω) : ∀ x ∈ Ω, firstJet e m F G x ≠ 0 := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := h.onto hx
  let R := reference A B C D
  have hr : AnalyticAt ℝ R q := mix_analytic 2 2 (hc.a.add hc.b) (hc.c.add hc.d) q hq
  have em : m ∘ Φ =ᶠ[𝓝 q] mix c 0 R R := by
    filter_upwards [cylinder_open.mem_nhds hq] with z hz
    simp [h.normal z hz,mix,R]
  have ef : F ∘ Φ =ᶠ[𝓝 q] A+B := mem_of_superset (cylinder_open.mem_nhds hq) fun _ hz => h.left hz
  have eg : G ∘ Φ =ᶠ[𝓝 q] B+C := mem_of_superset (cylinder_open.mem_nhds hq) fun _ hz => h.right hz
  have he : minor (mix c 0 R R) (A+B) (B+C) q = c * minor R (A+B) (B+C) q := by
    simp only [minor,dx,dy,mix_deriv c 0 hr hr,mix]
    ring
  rw [← minor_congr em ef eg,minor_comp e (h.smooth _ hq) (hm _ hx).differentiableAt
    (hf _ hx).differentiableAt (hg _ hx).differentiableAt] at he
  exact right_ne_zero_of_mul (he.symm ▸ mul_ne_zero h.scale (hc.full hq) :
    jacobian e Φ q * firstJet e m F G (Φ q) ≠ 0)

theorem Chart.free (h : Chart Ω Φ A B C D m F G c)
    (hf : FreeRatios cylinder (reference A B C D) (A+B) (B+C) u v)
    {a b : ℝ} (hu : ∀ z ∈ cylinder, U (Φ z) = a * u z) (hv : ∀ z ∈ cylinder, V (Φ z) = b * v z)
    (ha : a ≠ 0) (hb : b ≠ 0) : FreeRatios Ω m F G U V := by
  let m' := fun x => m x / c
  have hm : EqOn (m' ∘ Φ) (reference A B C D) cylinder := by
    intro z hz
    simp [m',h.normal z hz,h.scale]
  have hr := physical_free hf h.into hm h.left h.right hu hv ha hb
  have he (j : ℝ) (x : Point) : j*c*m' x = j*m x := by
    have hn := h.scale
    unfold m'
    field_simp
  constructor
  · intro j k o hh
    exact hr.1 j k (o*c) fun x hx => by rw [he]; exact hh x hx
  intro j k l o hh
  exact hr.2 j k l (o*c) fun x hx => by rw [he]; exact hh x hx

end AlternatingHeight.Heat.Effective.Rigid.Jet
