module

public import ASMCLT.Heat.RecoveryProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

noncomputable section
/-! Recover the complete energy on an increasing open exhaustion.
Approximation is performed in each restricted measure. No boundary
condition on the limiting response or its gradient is imposed. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology ENNReal

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [Fintype D] [MeasurableSpace X] {μ : Measure X}
    {A : X → D → D → ℝ} {V : X → D → ℝ} {C B ε : ℝ}

theorem Coeff.quad_error (ha : Coeff μ A C) (hv : Fields μ V)
    (he : ∀ i, (∫ x, (V x i)^2 ∂μ) ≤ ε^2) :
    integralForm μ A V V ≤ (Fintype.card D : ℝ)^2 * C * ε^2 := by
  have hi (i : D) : Integrable (fun x => V x i ^ 2) μ := by
    simp only [sq]
    exact (hv i).integrable_mul (hv i)
  have ht (i j : D) : Integrable (fun x => A x i j * (V x i * V x j)) μ :=
    ((hv i).integrable_mul (hv j)).mul_of_top_right (ha.mem i j)
  have hb (i j : D) : (∫ x, A x i j * (V x i * V x j) ∂μ) ≤ C * ε^2 := by
    have h : ∀ᵐ x ∂μ, A x i j * (V x i * V x j) ≤ C/2 * (V x i ^ 2 + V x j ^ 2) := by
      filter_upwards [ha.bound] with x hx
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul]
      apply (mul_le_mul_of_nonneg_right (hx i j) (by positivity : 0 ≤ |V x i| * |V x j|)).trans
      have hz := mul_nonneg ha.pos (sq_nonneg (|V x i| - |V x j|))
      rw [sub_sq,sq_abs,sq_abs] at hz
      linarith only [hz]
    have hij : Integrable (fun x => (V x i)^2 + (V x j)^2) μ := (hi i).add (hi j)
    apply (integral_mono_ae (ht i j) (hij.const_mul (C/2)) h).trans
    rw [integral_const_mul,integral_add (hi i) (hi j)]
    exact (mul_le_mul_of_nonneg_left (add_le_add (he i) (he j)) (div_nonneg ha.pos (by norm_num))).trans_eq
      (by ring)
  unfold integralForm dot
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ht i j]
  apply le_trans (b := ∑ _ : D, ∑ _ : D, C * ε^2)
  · refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ht i j]
    exact sum_le_sum fun j _ => hb i j
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem exhaust_bound {s : ℕ → Set X} {f : X → ℝ}
    (hs : ∀ i, MeasurableSet (s i)) (hm : Monotone s)
    (hp : ∀ᵐ x ∂μ, 0 ≤ f x) (hi : ∀ i, IntegrableOn f (s i) μ)
    (hb : ∀ i, (∫ x in s i, f x ∂μ) ≤ B) :
    IntegrableOn f (⋃ i, s i) μ ∧ (∫ x in ⋃ i, s i, f x ∂μ) ≤ B := by
  have ht : IntegrableOn f (⋃ i, s i) μ := by
    refine ⟨AEStronglyMeasurable.iUnion fun n => (hi n).1,?_⟩
    unfold HasFiniteIntegral
    rw [setLIntegral_iUnion_of_directed _ hm.directed_le]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := B))
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (hb n)
    exact le_of_eq (integral_congr_ae ((ae_restrict_of_ae hp).mono fun x hx =>
      Real.norm_of_nonneg hx))
  exact ⟨ht, le_of_tendsto (tendsto_setIntegral_of_monotone hs hm ht) (Eventually.of_forall hb)⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [FiniteDimensional ℝ X]
    [IsFiniteMeasure μ] {Ω : Set X}

theorem DualBound.sharp (h : DualBound μ Ω A V B) (ho : IsOpen Ω)
    (ht : ∀ᵐ x ∂μ, x ∈ Ω) (ha : Coeff μ A C) (hv : Fields μ V) :
    integralForm μ A V V ≤ B := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hz := ((h0.pow 2).const_mul ((Fintype.card D : ℝ)^2 * C)).const_add B
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at hz
  apply ge_of_tendsto hz
  have ht0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht0] with t ht'
  obtain ⟨F,hF,hx⟩ := vector_l2 ho ht hv ht'
  have he := ha.quad_error (hv.sub hF.mem) hx
  rw [ha.quad_sub_eq hv hF.mem] at he
  linarith only [he,h _ hF]

variable {q : (X → ℝ) → (X → ℝ) → ℝ} {e : Basis D ℝ X} {U : Set X}

omit [FiniteDimensional ℝ X] [IsFiniteMeasure μ] in
theorem Represents.coeff (h : Represents e μ Ω A q) (ho : IsOpen U)
    (hk : IsCompact (closure U)) (hU : closure U ⊆ Ω) :
    ∃ C : ℝ, Coeff (μ.restrict U) A C := by
  obtain ⟨C,hC⟩ := h.bound _ hU hk
  refine ⟨max C 0,le_max_right _ _,fun i j => (h.measurable i j).restrict,?_,h.symm⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hC] with x hx hc
  exact fun i j => (hc (subset_closure hx) i j).trans (le_max_left _ _)

theorem Represents.recover {s : ℕ → Set X} (h : Represents e μ Ω A q)
    (ho : ∀ n, IsOpen (s n)) (hm : Monotone s) (hΩ : Ω = ⋃ n, s n)
    (hk : ∀ n, IsCompact (closure (s n))) (hs : ∀ n, closure (s n) ⊆ Ω)
    (hv : ∀ n, Fields (μ.restrict (s n)) V)
    (hd : ∀ n, DualBound (μ.restrict (s n)) (s n) A V B) :
    IntegrableOn (fun x => quad (A x) (V x)) Ω μ ∧
    (∫ x in Ω, quad (A x) (V x) ∂μ) ≤ B := by
  choose C ha using fun n => h.coeff (ho n) (hk n) (hs n)
  rw [hΩ]
  exact exhaust_bound (fun n => (ho n).measurableSet) hm (h.pos.mono fun x hx => hx _)
    (fun n => (ha n).integ (hv n) (hv n))
    (fun n => (hd n).sharp (ho n) (ae_restrict_mem (ho n).measurableSet) (ha n) (hv n))

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Weak compactness of readings and passage to the limit in the
matrix pairing. The ultrafilter can be chosen independently of that
used for board sizes or for extracting the matrix. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology InnerProductSpace

namespace AlternatingHeight.Heat.Effective

variable {X D ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} {U : Ultrafilter ι} {C B : ℝ}
    {v : ι → X → ℝ} {u : X → ℝ}

def Weak (μ : Measure X) (l : Filter ι) (v : ι → X → ℝ) (u : X → ℝ) : Prop :=
  ∀ g, MemLp g 2 μ → Tendsto (fun i => ∫ x, g x * v i x ∂μ)
    l (𝓝 (∫ x, g x * u x ∂μ))

theorem weak_extract (hv : ∀ i, MemLp (v i) 2 μ)
    (hb : ∀ᶠ i in (U : Filter ι), (∫ x, v i x ^ 2 ∂μ) ≤ C) :
    ∃ u, MemLp u 2 μ ∧ Weak μ (U : Filter ι) v u ∧ (∫ x, u x ^ 2 ∂μ) ≤ C := by
  let w := fun i => (hv i).toLp _
  have hw (i : ι) : ‖w i‖ ^ 2 = ∫ x, v i x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae ((hv i).coeFn_toLp.mono fun x hx =>
      by simp only [w,hx,sq,Real.inner_apply])
  have h1 : ∀ᶠ i in (U : Filter ι), ‖w i‖ ≤ √C :=
    hb.mono fun i hi => Real.le_sqrt_of_sq_le ((hw i).trans_le hi)
  obtain ⟨y,hy⟩ := weak_limit h1
  have h2 : Weak μ (U : Filter ι) v y := by
    intro g hg
    have h := hy (hg.toLp g)
    have he : ⟪y,hg.toLp g⟫_ℝ = ∫ x, g x * y x ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx =>
        by simp only [hx,Real.inner_apply,mul_comm])
    rw [he] at h
    apply h.congr
    intro i
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,(hv i).coeFn_toLp] with x hx hx'
    simp only [w,hx,hx',Real.inner_apply,mul_comm]
  refine ⟨y,Lp.memLp _,h2,?_⟩
  have h3 : Tendsto (fun i => ⟪w i,y⟫_ℝ) (U : Filter ι) (𝓝 (‖y‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hy _
  have h4 : ‖y‖ ^ 2 ≤ C := by
    have ht := (h3.const_mul 2).sub_const (‖y‖^2)
    rw [two_mul,add_sub_cancel_right] at ht
    apply le_of_tendsto ht
    filter_upwards [hb] with i hi
    rw [← hw] at hi
    linarith only [hi,sq_nonneg (‖w i‖ - ‖y‖),
      (le_abs_self _).trans (abs_real_inner_le_norm (w i) y)]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def] at h4
  simpa only [Real.inner_apply,sq] using h4

def WeakField (μ : Measure X) (l : Filter ι) (v : ι → X → D → ℝ) (V : X → D → ℝ) :=
  ∀ a, Weak μ l (fun i x => v i x a) (fun x => V x a)

variable {W : ι → X → D → ℝ} {V : X → D → ℝ}

theorem weak_field_extract (hv : ∀ i, Fields μ (W i))
    (hb : ∀ a, ∀ᶠ i in (U : Filter ι), (∫ x, W i x a ^ 2 ∂μ) ≤ C) :
    ∃ V, Fields μ V ∧ WeakField μ (U : Filter ι) W V ∧ ∀ a, (∫ x, V x a ^ 2 ∂μ) ≤ C := by
  choose v hm ht ha using fun a => weak_extract (fun i => hv i a) (hb a)
  exact ⟨fun x a => v a x,hm,ht,ha⟩

variable [Fintype D] {A : X → D → D → ℝ} {F : X → D → ℝ}

theorem Coeff.form_eq (ha : Coeff μ A C) (hf : Fields μ F) (hv : Fields μ V) :
    integralForm μ A F V = ∑ i, ∑ j, ∫ x, A x i j * F x i * V x j ∂μ := by
  have hi (i j : D) : Integrable (fun x => A x i j * (F x i * V x j)) μ :=
    ((hf i).integrable_mul (hv j)).mul_of_top_right (ha.mem i j)
  unfold integralForm dot
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [mul_assoc]

theorem WeakField.form (h : WeakField μ l W V) (ha : Coeff μ A C) (hf : Fields μ F)
    (hw : ∀ i, Fields μ (W i)) (hv : Fields μ V) :
    Tendsto (fun i => integralForm μ A F (W i)) l (𝓝 (integralForm μ A F V)) := by
  simp_rw [ha.form_eq hf hv,fun i => ha.form_eq hf (hw i)]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    h j _ ((ha.mem i j).mul (hf i))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [IsFiniteMeasure μ] {Ω : Set X}

theorem WeakField.dual [l.NeBot] (h : WeakField μ l W V) (ha : Coeff μ A C)
    (hw : ∀ i, Fields μ (W i)) (hv : Fields μ V) {R : ι → ℝ} (hr : Tendsto R l (𝓝 B))
    (hd : ∀ᶠ i in l, DualBound μ Ω A (W i) (R i)) :
    DualBound μ Ω A V B := by
  intro F hf
  exact le_of_tendsto_of_tendsto (((h.form ha hf.mem hw hv).const_mul 2).sub_const _)
    hr (hd.mono fun _ hi => hi F hf)

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! The local Sobolev data of a marked reading. We use the
distributional gradient, tested in each direction of the basis. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} {μ : Measure X}
    {u v g : X → ℝ} {V W : X → D → ℝ} {e : Basis D ℝ X}

structure Sobolev (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X)
    (u : X → ℝ) (V : X → D → ℝ) : Prop where
  value : MemLp u 2 μ
  field : Fields μ V
  parts : ∀ φ, Test Ω φ → ∀ i,
    (∫ x, φ x * V x i ∂μ) = -(∫ x, grad e φ x i * u x ∂μ)

omit [MeasurableSpace X] [BorelSpace X] in
theorem Test.out (h : Test Ω g) {x : X} (hx : x ∉ Ω) : g x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hs => hx (h.2.2 hs)

theorem Test.sobolev (e : Basis D ℝ X) [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
    [IsFiniteMeasure (μ.restrict Ω)] {Λ : Set X} (h : Test Λ u) :
    Sobolev e (μ.restrict Ω) Ω u (Effective.grad e u) := by
  refine ⟨h.mem,h.fields e,?_⟩
  intro φ hφ i
  have ht := hφ.grad e i
  have hd := h.grad e i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ.out hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [ht.out hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((ht.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport ht.2.1.mul_right)
    ((hφ.1.continuous.mul hd.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    ((hφ.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    (fun x _ => hφ.1.differentiable (by simp) x)
    (fun x _ => h.1.differentiable (by simp) x)

variable [IsFiniteMeasure μ]

theorem Sobolev.mul (h : Sobolev e μ Ω u V) (hg : Test Ω g) :
    Sobolev e μ Ω (u*g) (prodField e u V g) := by
  have hv : MemLp (u*g) 2 μ := h.value.mul
    (hg.1.continuous.memLp_top_of_hasCompactSupport hg.2.1 μ)
  refine ⟨hv,prodField_mem e h.value h.field hg,?_⟩
  intro φ hφ i
  have hm := h.parts (φ*g) (hφ.mul hg.1) i
  let a := fun x => φ x * grad e g x i * u x
  let b := fun x => grad e φ x i * (u*g) x
  let c := fun x => (φ*g) x * V x i
  have ia : Integrable a μ := (hφ.mul (hg.grad e i).1).mem.integrable_mul h.value
  have ib : Integrable b μ := (hφ.grad e i).mem.integrable_mul hv
  have ic : Integrable c μ := (hφ.mul hg.1).mem.integrable_mul (h.field i)
  have h1 : (∫ x, grad e (φ*g) x i * u x ∂μ) =
      (∫ x, a x ∂μ) + ∫ x, b x ∂μ := by
    rw [← integral_add ia ib]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [grad_mul e hφ.1 hg.1,a,b,Pi.mul_apply]
    ring
  have h2 : (∫ x, φ x * prodField e u V g x i ∂μ) =
      (∫ x, a x ∂μ) + ∫ x, c x ∂μ := by
    rw [← integral_add ia ic]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [prodField,a,c,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h2]
  rw [h1] at hm
  change (∫ x, c x ∂μ) = _ at hm
  rw [hm]
  change _ = -(∫ x, b x ∂μ)
  ring

variable [FiniteDimensional ℝ X]

theorem Sobolev.unique (h : Sobolev e μ Ω u V) (h' : Sobolev e μ Ω v W)
    (ho : IsOpen Ω) (hu : u =ᵐ[μ] v) (i : D) :
    ∀ᵐ x ∂μ, x ∈ Ω → V x i = W x i := by
  have hi : Integrable (fun x => V x i - W x i) μ :=
    ((h.field i).sub (h'.field i)).integrable (by norm_num)
  have hz (φ : X → ℝ) (hφ : Test Ω φ) : (∫ x, φ x * (V x i - W x i) ∂μ) = 0 := by
    have hv : Integrable (fun x => φ x * V x i) μ := hφ.mem.integrable_mul (h.field i)
    have hw : Integrable (fun x => φ x * W x i) μ := hφ.mem.integrable_mul (h'.field i)
    simp only [mul_sub,integral_sub hv hw,h.parts φ hφ i,h'.parts φ hφ i]
    exact sub_eq_zero.mpr (congrArg Neg.neg (integral_congr_ae
      (hu.mono fun x hx => congrArg (grad e φ x i * ·) hx)))
  filter_upwards [ae_zero_of_tests ho hi hz] with x hx
  exact fun hm => sub_eq_zero.mp (hx hm)

end AlternatingHeight.Heat.Effective

end

noncomputable section
open Finset Filter MeasureTheory Module
open scoped Classical Topology
namespace AlternatingHeight.Heat.Effective

section
/-! Local weak limits of spatial approximants and clipped responses.
Only the reading formula, with a positive measurable weight m, is
needed to identify the limit. No derivatives of m enter this step. -/

variable {X D ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} {μ : Measure X} [IsFiniteMeasure μ]
    {u y m : X → ℝ} {v : ι → X → ℝ} {V : X → D → ℝ} {W : ι → X → D → ℝ}
    {e : Basis D ℝ X} {U : Ultrafilter ι} {l : Filter ι} {B C L : ℝ}

/-- Positive activity and ordinary weak convergence of the weighted readings. -/
structure Reads (μ : Measure X) (Ω : Set X) (l : Filter ι)
    (m : X → ℝ) (v : ι → X → ℝ) (u : X → ℝ) : Prop where
  weight : MemLp m ⊤ μ
  pos : ∀ᵐ x ∂μ, 0 < m x
  tests : ∀ φ, Test Ω φ → Tendsto (fun i => ∫ x, φ x * m x * v i x ∂μ)
    l (𝓝 (∫ x, φ x * m x * u x ∂μ))

theorem Reads.identify [l.NeBot] (h : Reads μ Ω l m v u) (ho : IsOpen Ω)
    (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hu : MemLp u 2 μ)
    (hy : MemLp y 2 μ) (hw : Weak μ l v y) : y =ᵐ[μ] u := by
  have hi : Integrable (fun x => m x * (y x - u x)) μ :=
    ((hy.sub hu).integrable (by norm_num)).mul_of_top_right h.weight
  have hs (φ : X → ℝ) (hφ : Test Ω φ) :
      (∫ x, φ x * (m x * (y x - u x)) ∂μ) = 0 := by
    have hf : MemLp (fun x => φ x * m x) 2 μ := hφ.mem.mul h.weight
    have hi₁ : Integrable (fun x => φ x * m x * y x) μ := hf.integrable_mul hy
    have hi₂ : Integrable (fun x => φ x * m x * u x) μ := hf.integrable_mul hu
    simp only [← mul_assoc,mul_sub,integral_sub hi₁ hi₂]
    exact sub_eq_zero.mpr (tendsto_nhds_unique (hw _ hf) (h.tests φ hφ))
  filter_upwards [ht,h.pos,ae_zero_of_tests ho hi hs] with x hx hp h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h0 hx)).resolve_left hp.ne')

omit [FiniteDimensional ℝ X] in
theorem weak_sobolev [l.NeBot] (h : ∀ i, Sobolev e μ Ω (v i) (W i))
    (hu : MemLp u 2 μ) (hv : Fields μ V) (ht : Weak μ l v u) (hw : WeakField μ l W V) :
    Sobolev e μ Ω u V := by
  refine ⟨hu,hv,?_⟩
  intro φ hφ a
  apply tendsto_nhds_unique (hw a _ hφ.mem)
  apply (ht _ (hφ.grad e a).mem).neg.congr
  exact fun i => ((h i).parts φ hφ a).symm

theorem Reads.gradient (h : Reads μ Ω (U : Filter ι) m v u) (ho : IsOpen Ω)
    (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hu : MemLp u 2 μ) (hw : ∀ i, Sobolev e μ Ω (v i) (W i))
    (h0 : ∀ᶠ i in (U : Filter ι), (∫ x, v i x ^ 2 ∂μ) ≤ B)
    (h1 : ∀ a, ∀ᶠ i in (U : Filter ι), (∫ x, W i x a ^ 2 ∂μ) ≤ L) :
    ∃ V, Sobolev e μ Ω u V ∧ WeakField μ (U : Filter ι) W V ∧
      ∀ a, (∫ x, V x a ^ 2 ∂μ) ≤ L := by
  obtain ⟨y,hy,hv,-⟩ := weak_extract (fun i => (hw i).value) h0
  have he := h.identify ho ht hu hy hv
  have ht' : Weak μ (U : Filter ι) v u := by
    intro g hg
    have hz := integral_congr_ae (f := fun x => g x * y x) (g := fun x => g x * u x)
      (he.mono fun x hx => congrArg (g x * ·) hx)
    rw [← hz]
    exact hv _ hg
  obtain ⟨V,hV,hW,hL⟩ := weak_field_extract (fun i => (hw i).field) h1
  exact ⟨V,weak_sobolev hw hu hV ht' hW,hW,hL⟩

theorem Reads.known_gradient (h : Reads μ Ω (U : Filter ι) m v u) (ho : IsOpen Ω)
    (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hu : Sobolev e μ Ω u V) (hw : ∀ i, Sobolev e μ Ω (v i) (W i))
    (h0 : ∀ᶠ i in (U : Filter ι), (∫ x, v i x ^ 2 ∂μ) ≤ B)
    (h1 : ∀ a, ∀ᶠ i in (U : Filter ι), (∫ x, W i x a ^ 2 ∂μ) ≤ L) :
    WeakField μ (U : Filter ι) W V := by
  obtain ⟨Z,hZ,hW,-⟩ := h.gradient ho ht hu.value hw h0 h1
  intro a g hg
  have he : ∀ᵐ x ∂μ, g x * V x a = g x * Z x a :=
    (ht.and (hu.unique hZ ho EventuallyEq.rfl a)).mono fun x hx =>
      congrArg (g x * ·) (hx.2 hx.1)
  rw [integral_congr_ae he]
  exact hW a g hg

variable [Fintype D] {A : X → D → D → ℝ} {R : ι → ℝ} {E : ℝ}

theorem Reads.recover (h : Reads μ Ω (U : Filter ι) m v u) (ho : IsOpen Ω)
    (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hu : Sobolev e μ Ω u V) (hw : ∀ i, Sobolev e μ Ω (v i) (W i))
    (h0 : ∀ᶠ i in (U : Filter ι), (∫ x, v i x ^ 2 ∂μ) ≤ B)
    (h1 : ∀ a, ∀ᶠ i in (U : Filter ι), (∫ x, W i x a ^ 2 ∂μ) ≤ L)
    (ha : Coeff μ A C) (hr : Tendsto R (U : Filter ι) (𝓝 E))
    (hd : ∀ᶠ i in (U : Filter ι), DualBound μ Ω A (W i) (R i)) :
    DualBound μ Ω A V E :=
  (h.known_gradient ho ht hu hw h0 h1).dual ha (fun i => (hw i).field) hu.field hr hd

theorem Reads.pairing (h : Reads μ Ω (U : Filter ι) m v u) (ho : IsOpen Ω)
    (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hu : Sobolev e μ Ω u V) (hw : ∀ i, Sobolev e μ Ω (v i) (W i))
    (h0 : ∀ᶠ i in (U : Filter ι), (∫ x, v i x ^ 2 ∂μ) ≤ B)
    (h1 : ∀ a, ∀ᶠ i in (U : Filter ι), (∫ x, W i x a ^ 2 ∂μ) ≤ L)
    (ha : Coeff μ A C) {f : X → ℝ} (hf : Test Ω f) :
    Tendsto (fun i => integralForm μ A (grad e f) (W i)) (U : Filter ι)
      (𝓝 (integralForm μ A (grad e f) V)) :=
  (h.known_gradient ho ht hu hw h0 h1).form ha (hf.fields e) (fun i => (hw i).field) hu.field
end

section
/-! Recover the pointwise lower bound from the gradient estimates
of spatial readings. We keep each coordinate separately throughout,
so the constant used to bound its L² norm is unchanged. -/

variable {X D ι : Type*} [MeasurableSpace X] {μ : Measure X} {U : Ultrafilter ι}
    {l : Filter ι} {v : ι → X → ℝ} {u : X → ℝ} {L C B : ℝ}

theorem Weak.square_le [l.NeBot] (h : Weak μ l v u) (hv : ∀ i, MemLp (v i) 2 μ)
    (hu : MemLp u 2 μ) {b : ι → ℝ} (ht : Tendsto b l (𝓝 L))
    (hb : ∀ᶠ i in l, (∫ x, v i x ^ 2 ∂μ) ≤ b i) :
    (∫ x, u x ^ 2 ∂μ) ≤ L := by
  have hh := ((h u hu).const_mul 2).sub_const (∫ x, u x ^ 2 ∂μ)
  simp only [← sq,two_mul,add_sub_cancel_right] at hh
  apply le_of_tendsto_of_tendsto hh ht
  filter_upwards [hb] with i hi
  have hi' : Integrable (fun x => u x * v i x) μ := hu.integrable_mul (hv i)
  apply le_trans _ hi
  rw [← two_mul,← integral_const_mul,← integral_sub (hi'.const_mul 2) hu.integrable_sq]
  apply integral_mono ((hi'.const_mul 2).sub' hu.integrable_sq) (hv i).integrable_sq
  intro x
  dsimp only
  linarith only [sq_nonneg (v i x - u x)]

variable [Fintype D] {A : X → D → D → ℝ} {V : X → D → ℝ}

def Controls (μ : Measure X) (A : X → D → D → ℝ) (L : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∀ a, ∀ ξ, (ξ a)^2 ≤ L * quad (A x) ξ

theorem Controls.gradient (h : Controls μ A L) (ha : Coeff μ A C)
    (hv : Fields μ V) (a : D) :
    (∫ x, V x a ^ 2 ∂μ) ≤ L * integralForm μ A V V := by
  unfold integralForm
  rw [← integral_const_mul]
  exact integral_mono_ae (hv a).integrable_sq ((ha.integ hv hv).const_mul L)
    (h.mono fun x hx => hx a (V x))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [BorelSpace X] [IsFiniteMeasure μ] {Ω : Set X} {e : Basis D ℝ X}

theorem controls_of_energy (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (hi : ∀ i j, Integrable (fun x => A x i j) μ)
    (h : ∀ f, Test Ω f → ∀ a, (∫ x, grad e f x a ^ 2 ∂μ) ≤ L * energy e μ A f) :
    Controls μ A L := by
  apply ae_all_iff.mpr
  intro a
  let P := fun x i j => L * A x i j - if i = a ∧ j = a then 1 else 0
  have hp (i j : D) : Integrable (fun x => P x i j) μ :=
    ((hi i j).const_mul L).sub' (integrable_const _)
  have he (x : X) (ξ : D → ℝ) : quad (P x) ξ = L * quad (A x) ξ - (ξ a)^2 := by
    simp only [quad,P,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
    simp [ite_and,ite_mul,sq]
  have hy (f : X → ℝ) (hf : Test Ω f) : 0 ≤ energy e μ P f := by
    unfold energy
    simp_rw [he]
    rw [integral_sub ((grad_integrable e hi hf).const_mul L)
      ((hf.grad e a).mem.integrable_sq), integral_const_mul]
    exact sub_nonneg.mpr (h f hf a)
  filter_upwards [ht,ae_positive e ho hp hy] with x hx h1
  intro ξ
  exact sub_nonneg.mp ((he x ξ) ▸ h1 hx ξ)

variable {m : X → ℝ} {W : ι → X → D → ℝ}

theorem Reads.clip_bound {E : ℝ} (h : Reads μ Ω (U : Filter ι) m v u)
    (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hu : Sobolev e μ Ω u V)
    (hw : ∀ i, Sobolev e μ Ω (v i) (W i))
    (h0 : ∀ᶠ i in (U : Filter ι), (∫ x, v i x ^ 2 ∂μ) ≤ B)
    (ha : Coeff μ A C) (hk : Controls μ A L) (hL : 0 ≤ L)
    (hd : ∀ᶠ i in (U : Filter ι), DualBound μ Ω A (W i) E) :
    DualBound μ Ω A V E := by
  apply h.recover (L := L*E) ho ht hu hw h0 _ ha (tendsto_const_nhds (x := E)) hd
  intro a
  filter_upwards [hd] with i hi
  exact (hk.gradient ha (hw i).field a).trans
    (mul_le_mul_of_nonneg_left (hi.sharp ho ht ha (hw i).field) hL)
end

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! A reading is identified by testing against every spatial label.
Multiplication of a reading by another spatial label just multiplies
its continuum value by the corresponding smooth function. -/

open Finset Filter MeasureTheory Module
open scoped Topology Classical

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [Fintype D] {μ : Measure X} {Ω : Set X} {f g u a : X → ℝ}
    {e : Basis D ℝ X} {A : X → D → D → ℝ} {V : X → D → ℝ}
    {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ n, Fintype (T n)]
    {m : ∀ n, T n → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)}
    {w : ∀ n, T n → T n → ℝ} {b q : ∀ n, T n → ℝ}
    {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)} {B C : ℝ}

def Reading (μ : Measure X) (Ω : Set X) (a : X → ℝ) (l : Filter ι)
    (m : ∀ n, T n → ℝ) (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ))
    (q : ∀ n, T n → ℝ) (u : X → ℝ) :=
  ∀ φ, Test Ω φ → Tendsto (fun n => pair (m n) (q n) (v φ n)) l (𝓝 (∫ x, φ x * a x * u x ∂μ))

def Equation (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X) (a : X → ℝ)
    (A : X → D → D → ℝ) (l : Filter ι) (m : ∀ n, T n → ℝ)
    (K : ∀ n, Module.End ℝ (T n → ℝ)) (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)) :=
  ∀ q u V, LabelBound l m K q → (∃ B, ∀ᶠ n in l, pair (m n) (q n) (q n) ≤ B) →
    Reading μ Ω a l m v q u → Sobolev e μ Ω u V →
    ∀ f, Test Ω f → Tendsto (resPair m K (v f) q) (shortTime l)
      (𝓝 (integralForm μ A (grad e f) V))

variable (R : TrialLabels e μ Ω A l m K v)
    (hl : ∀ᶠ n in l, Links (m n) (K n) (w n) (b n))

include R hl

theorem Reading.mul (hq : ∀ᶠ n in l, pair (m n) (q n) (q n) ≤ B)
    (hr : Reading μ Ω a l m v q u) (hg : Test Ω g) :
    Reading μ Ω a l m v (q * v g) (u*g) := by
  intro φ hφ
  have hd := R.prod _ _ hg hφ
  have ht := Tendsto.const_mul B hd
  rw [mul_zero] at ht
  have hy : Tendsto (fun n => pair (m n) (q n) (v g n * v φ n - v (g*φ) n)) l (𝓝 0) := by
    apply zero_of_sq_le ht
    filter_upwards [hl,hq] with n hi hb
    exact (pair_sq_le (fun x => (hi.mass_pos x).le) _ _).trans
      (mul_le_mul_of_nonneg_right hb (hi.reversible.sq_nonneg _))
  have hx := hy.add (hr _ (hg.mul hφ.1))
  have he : (fun x => (g*φ) x * a x * u x) = (fun x => φ x * a x * (u*g) x) := by
    ext x
    simp only [Pi.mul_apply]
    ring
  rw [zero_add,he] at hx
  apply hx.congr
  intro n
  rw [pair_sub,sub_add_cancel]
  simp only [pair,Pi.mul_apply,mul_assoc]

variable [BorelSpace X] [IsFiniteMeasure μ]

theorem TrialLabels.mixed_label (he : Equation e μ Ω a A l m K v)
    (hb : LabelBound l m K q) (hq : ∀ᶠ n in l, pair (m n) (q n) (q n) ≤ B)
    (hr : Reading μ Ω a l m v q u) (hu : Sobolev e μ Ω u V)
    (hf : Test Ω f) (hg : Test Ω g) :
    Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed K (v f) p)
      (K p.2 (q p.2 * smoothed K (v g) p))) (shortTime l)
        (𝓝 (integralForm μ A (grad e f) (prodField e u V g))) := by
  have hg' := R.bound _ hg
  obtain ⟨M,hM⟩ := hg'.sup
  have hqg : ∀ᶠ n in l, pair (m n) ((q*v g) n) ((q*v g) n) ≤ M^2 * B := by
    filter_upwards [hl,hM,hq] with n hi hm h1
    exact (mul_l2 (fun x => (hi.mass_pos x).le) hm _).trans
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  have h1 := hb.mul hl hg'
  have h2 := he _ _ _ h1 ⟨_,hqg⟩ (hr.mul R hl hq hg) (hu.mul hg) _ hf
  have hl' : ∀ᶠ p in shortTime l, Links (liftLabel m p) (liftLabel K p)
      (liftLabel w p) (liftLabel b p) := shortTime.size.eventually hl
  have hd := (MassClose.refl (liftLabel m) (liftLabel q)).mul hl' (hg'.close hl)
    hb.lift (hg'.smooth hl)
  obtain ⟨_,hm⟩ := R.mass _ hf
  exact hd.replace hl hm (R.both _ _ hf hf) h1.lift (hb.lift.mul hl' (hg'.smooth hl)) h2

theorem TrialLabels.dual [FiniteDimensional ℝ X] [l.NeBot]
    (ho : IsOpen Ω) (ha : Coeff μ A C) (he : Equation e μ Ω a A l m K v)
    (hb : LabelBound l m K q) (hq : ∀ᶠ n in l, pair (m n) (q n) (q n) ≤ B)
    (hr : Reading μ Ω a l m v q u) (hu : Sobolev e μ Ω u V)
    {d : ι → ℝ} {E : ℝ} (hd : ∀ᶠ n in l, pair (m n) (q n) (K n (q n)) ≤ d n)
    (ht : Tendsto d l (𝓝 E)) : DualBound μ Ω A V E := by
  have := Network.shortTime_neBot (l := l)
  apply det_dual e (r := fun f => smoothed K (v f)) (q := liftLabel q)
    (m := liftLabel m) (K := liftLabel K) (w := liftLabel w) (b := liftLabel b)
    ho ha hu.value hu.field (shortTime.size.eventually hl) (shortTime.size.eventually hd)
    (ht.comp shortTime.size)
  · exact fun _ _ hf hg => R.mixed_label hl he hb hq hr hu hf hg
  exact fun _ _ _ _ hf hg hh hk => R.gram hl hf hg hh hk

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Approximate covariance representers without completing the space.
Maximizing twice the functional minus the quadratic cost produces a
uniform error estimate against every test of bounded cost. This
allows us to insert two different representers simultaneously. -/

open Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective

variable {I : Type*} {Q : I → I → ℝ} {f g : I → ℝ}

structure Trial (Q : I → I → ℝ) (f : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ Q i i
  symm : ∀ i j, Q i j = Q j i
  line : ∀ i j (t : ℝ), ∃ k,
    f k = f i + t * f j ∧ Q k k = Q i i + 2*t*Q i j + t^2 * Q j j
  bound : ∃ C, ∀ i, 4*f i ≤ Q i i + C

abbrev along : Ultrafilter ℕ := Ultrafilter.of atTop

def stepError (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem stepError_limit : Tendsto stepError (along : Filter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)

structure Realizes (Q : I → I → ℝ) (f : I → ℝ) (x : ℕ → I) : Prop where
  bounded : ∃ C : ℝ, ∀ n, Q (x n) (x n) ≤ C
  residual : ∀ n j, (Q (x n) j - f j)^2 ≤ stepError n * Q j j

theorem Trial.realizes [Nonempty I] (h : Trial Q f) :
    ∃ x, Realizes Q f x := by
  obtain ⟨C,hC⟩ := h.bound
  let p i := 2*f i - Q i i
  have hn := Set.range_nonempty p
  have hb (i : I) : 2*p i + Q i i ≤ C := by unfold p; linarith only [hC i]
  have hu : BddAbove (Set.range p) := by
    refine ⟨C/2,?_⟩
    rintro _ ⟨i,rfl⟩
    linarith only [hb i,h.pos i]
  have he (n : ℕ) : ∃ i, sSup (Set.range p) - stepError n < p i := by
    have hx : 0 < stepError n := by unfold stepError; positivity
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hx)
    exact ⟨i,hi⟩
  choose x hx using he
  refine ⟨x,⟨C - 2 * sSup (Set.range p) + 2, fun n => ?_⟩,?_⟩
  · have h1 : stepError n ≤ 1 := by
      unfold stepError
      rw [div_le_iff₀ (by positivity)]
      simp
    linarith only [h1,hb (x n),hx n]
  intro n j
  have hl (t : ℝ) : 0 ≤ Q j j * (t*t) + 2*(Q (x n) j - f j)*t + stepError n := by
    obtain ⟨k,h1,h2⟩ := h.line (x n) j t
    have h3 := le_csSup hu (Set.mem_range_self (f := p) k)
    have h4 := hx n
    unfold p at h3 h4
    rw [h1,h2] at h3
    linarith only [h3,h4]
  have hd := discrim_le_zero hl
  unfold discrim at hd
  linarith only [hd]

variable {x y : ℕ → I}

theorem Realizes.against (h : Realizes Q f x) (y : ℕ → I)
    (hy : ∃ C : ℝ, ∀ n, Q (y n) (y n) ≤ C) :
    Tendsto (fun n => Q (x n) (y n) - f (y n)) (along : Filter ℕ) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hy
  have he := stepError_limit.mul_const C
  rw [zero_mul] at he
  apply zero_of_sq_le he
  exact Eventually.of_forall fun n => (h.residual n _).trans
    (mul_le_mul_of_nonneg_left (hC n) (by unfold stepError; positivity))

theorem Realizes.fixed (h : Realizes Q f x) (i : I) :
    Tendsto (fun n => Q (x n) i) (along : Filter ℕ) (𝓝 (f i)) := by
  have ht := (h.against (fun _ => i) ⟨Q i i,fun _ => le_rfl⟩).add_const (f i)
  simpa only [zero_add,sub_add_cancel] using ht

theorem Realizes.mixed (hs : ∀ i j, Q i j = Q j i)
    (hx : Realizes Q f x) (hy : Realizes Q g y) {a b : ℝ}
    (ha : Tendsto (fun n => g (x n)) (along : Filter ℕ) (𝓝 a))
    (hb : Tendsto (fun n => f (y n)) (along : Filter ℕ) (𝓝 b)) : a = b := by
  have hu := (hy.against x hx.bounded).add ha
  have hv := (hx.against y hy.bounded).add hb
  simp only [zero_add,sub_add_cancel] at hu hv
  exact tendsto_nhds_unique hu (hv.congr fun _ => hs _ _)

end AlternatingHeight.Heat.Effective
