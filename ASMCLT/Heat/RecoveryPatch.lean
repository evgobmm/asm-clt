module

public import ASMCLT.Heat.CalibrationTrial

@[expose] public section

noncomputable section
open Finset Filter MeasureTheory Module
open scoped Classical Topology
namespace AlternatingHeight.Heat.Effective

section
/-! On a bounded open subdomain the energy inequality gives a
covariance representer for every compact smooth test. -/

variable {I X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [Fintype D] {μ : Measure X} [IsFiniteMeasure μ] {Ω : Set X}
    {e : Basis D ℝ X} {Q : I → I → ℝ} {F : I → X → ℝ}
    {A : X → D → D → ℝ} {m f : X → ℝ}

structure Covariance (μ : Measure X) (Ω : Set X) (Q : I → I → ℝ) (F : I → X → ℝ) : Prop where
  pos : ∀ i, 0 ≤ Q i i
  symm : ∀ i j, Q i j = Q j i
  line : ∀ i j (t : ℝ), ∃ k, F k = F i + t • F j ∧ Q k k = Q i i + 2*t*Q i j + t^2*Q j j
  mem : ∀ i, MemLp (F i) 2 μ
  tests : ∀ φ, Test Ω φ → ∃ i, F i = φ

structure Response (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X) (Q : I → I → ℝ)
    (F : I → X → ℝ) (m : X → ℝ) (A : X → D → D → ℝ) where
  u : I → X → ℝ
  G : I → X → D → ℝ
  cost : ℝ
  coeff : Coeff μ A cost
  nonneg : ∀ᵐ x ∂μ, ∀ ξ, 0 ≤ quad (A x) ξ
  weight : MemLp m ⊤ μ
  pos : ∀ᵐ x ∂μ, 0 < m x
  sob : ∀ i, Sobolev e μ Ω (u i) (G i)
  read : ∀ i j, Q i j = ∫ x, F j x * m x * u i x ∂μ
  equation : ∀ i φ, Test Ω φ →
    integralForm μ A (grad e φ) (G i) = ∫ x, φ x * m x * F i x ∂μ
  energy : ∀ i, integralForm μ A (G i) (G i) ≤ Q i i
  value_bound : ∀ i, (∫ x, u i x ^ 2 ∂μ) ≤ cost * Q i i
  grad_bound : ∀ i a, (∫ x, G i x a ^ 2 ∂μ) ≤ cost * Q i i

def load (μ : Measure X) (F : I → X → ℝ) (m f : X → ℝ) (i : I) :=
  ∫ x, f x * m x * F i x ∂μ

namespace Response

variable (h : Response e μ Ω Q F m A)

include h

theorem cost_load (hf : Test Ω f) (i : I) :
    4*load μ F m f i ≤ Q i i + integralForm μ A ((2:ℝ) • grad e f) ((2:ℝ) • grad e f) := by
  have h1 : Fields μ ((2:ℝ) • grad e f) := fun a => ((hf.fields e (μ := μ)) a).const_smul (2:ℝ)
  have h2 := h.coeff.quad_sub_eq (h.sob i).field h1
  have h3 : 0 ≤ integralForm μ A (h.G i - (2:ℝ) • grad e f) (h.G i - (2:ℝ) • grad e f) :=
    integral_nonneg_of_ae (h.nonneg.mono fun x hx => hx _)
  have h4 : integralForm μ A ((2:ℝ) • grad e f) (h.G i) = 2*load μ F m f i := by
    unfold load
    rw [← h.equation i f hf]
    unfold integralForm
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith only [h2,h3,h4,h.energy i]

theorem trial (hc : Covariance μ Ω Q F) (hf : Test Ω f) : Trial Q (load μ F m f) := by
  refine ⟨hc.pos,hc.symm,?_,_,h.cost_load hf⟩
  intro i j t
  obtain ⟨k,hk,hk'⟩ := hc.line i j t
  refine ⟨k,?_,hk'⟩
  have hm : MemLp (fun x => f x * m x) 2 μ := hf.mem.mul h.weight
  have hi (a : I) : Integrable (fun x => f x * m x * F a x) μ := hm.integrable_mul (hc.mem a)
  unfold load
  rw [hk,← integral_const_mul,← integral_add (hi i) ((hi j).const_mul t)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Response
end

section
/-! Compare two rules by evaluating each smooth functional on the
approximating sequence for the other. The estimates are uniform for
the two sequences, so neither equation needs a nonsmooth test. -/

variable {I X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Fintype D] {μ : Measure X} [IsFiniteMeasure μ]
    {Ω : Set X} {e : Basis D ℝ X} {Q : I → I → ℝ} {F : I → X → ℝ}
    {A B : X → D → D → ℝ} {m n h k f g : X → ℝ}

structure Ratio (μ : Measure X) (m n h : X → ℝ) : Prop where
  mem : MemLp h ⊤ μ
  eq : ∀ᵐ x ∂μ, m x * h x = n x

namespace Response

variable (R : Response e μ Ω Q F m A) (S : Response e μ Ω Q F n B)
    (hc : Covariance μ Ω Q F) (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)

include hc ho ht

theorem approx (hr : Ratio μ m n h) (hg : Test Ω g) {y : ℕ → I}
    (hy : Realizes Q (load μ F n g) y) :
    ∃ V, Sobolev e μ Ω (h*g) V ∧ WeakField μ (along : Filter ℕ) (R.G ∘ y) V := by
  obtain ⟨C,hC⟩ := hy.bounded
  have hd : Reads μ Ω (along : Filter ℕ) m (R.u ∘ y) (h*g) := by
    refine ⟨R.weight,R.pos,?_⟩
    intro φ hφ
    obtain ⟨j,hj⟩ := hc.tests _ hφ
    have he : load μ F n g j = ∫ x, φ x * m x * (h*g) x ∂μ := by
      unfold load
      rw [hj]
      apply integral_congr_ae
      filter_upwards [hr.eq] with x hx
      simp only [Pi.mul_apply,← hx]
      ring
    rw [← he]
    apply (hy.fixed j).congr
    intro i
    rw [R.read,hj]
    rfl
  have h0 (i : ℕ) := (R.value_bound (y i)).trans
    (mul_le_mul_of_nonneg_left (hC i) R.coeff.pos)
  have h1 (a : D) (i : ℕ) := (R.grad_bound (y i) a).trans
    (mul_le_mul_of_nonneg_left (hC i) R.coeff.pos)
  obtain ⟨V,hV,hW,-⟩ := hd.gradient ho ht (hr.mem.mul hg.mem)
    (fun i => R.sob (y i)) (Eventually.of_forall h0) (fun a => Eventually.of_forall (h1 a))
  exact ⟨V,hV,hW⟩

include R S

theorem cross (hr : Ratio μ m n h) (hs : Ratio μ n m k) (hf : Test Ω f) (hg : Test Ω g) :
    ∃ V W, Sobolev e μ Ω (h*g) V ∧ Sobolev e μ Ω (k*f) W ∧
      integralForm μ A (grad e f) V = integralForm μ B (grad e g) W := by
  obtain ⟨i,-⟩ := hc.tests _ hf
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨x,hx⟩ := (R.trial hc hf).realizes
  obtain ⟨y,hy⟩ := (S.trial hc hg).realizes
  obtain ⟨V,hV,hV'⟩ := R.approx hc ho ht hr hg hy
  obtain ⟨W,hW,hW'⟩ := S.approx hc ho ht hs hf hx
  refine ⟨V,W,hV,hW,Realizes.mixed hc.symm hy hx ?_ ?_⟩
  · apply (hV'.form R.coeff (hf.fields e) (fun i => (R.sob (y i)).field) hV.field).congr
    exact fun i => R.equation _ _ hf
  apply (hW'.form S.coeff (hg.fields e) (fun i => (S.sob (x i)).field) hW.field).congr
  exact fun i => S.equation _ _ hg

theorem compare (hr : Ratio μ m n h) (hs : Ratio μ n m k) (hf : Test Ω f) (hg : Test Ω g)
    {V W : X → D → ℝ} (hV : Sobolev e μ Ω (h*g) V) (hW : Sobolev e μ Ω (k*f) W) :
    integralForm μ A (grad e f) V = integralForm μ B (grad e g) W := by
  obtain ⟨V',W',hv,hw,he⟩ := R.cross S hc ho ht hr hs hf hg
  have h1 : V =ᵐ[μ] V' := by
    filter_upwards [ht,ae_all_iff.mpr fun i => hV.unique hv ho EventuallyEq.rfl i] with x hx hi
    exact funext fun i => hi i hx
  have h2 : W =ᵐ[μ] W' := by
    filter_upwards [ht,ae_all_iff.mpr fun i => hW.unique hw ho EventuallyEq.rfl i] with x hx hi
    exact funext fun i => hi i hx
  have h3 : integralForm μ A (grad e f) V = integralForm μ A (grad e f) V' := by
    apply integral_congr_ae
    filter_upwards [h1] with x hx
    simp only [hx]
  have h4 : integralForm μ B (grad e g) W = integralForm μ B (grad e g) W' := by
    apply integral_congr_ae
    filter_upwards [h2] with x hx
    simp only [hx]
  exact h3.trans (he.trans h4.symm)

end Response
end

section
/-! Comparison on the interior of a cutoff. The test in the second
equation has derivative zero wherever the first test can contribute.
This proves harmonicity of the activity ratio. -/

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [Fintype D] {μ : Measure X} [IsFiniteMeasure μ] {Ω U : Set X}
    {e : Basis D ℝ X} {A B : X → D → D → ℝ} {h k f g χ : X → ℝ}
    {V W : X → D → ℝ}

def Harmonic (e : Basis D ℝ X) (μ : Measure X) (U : Set X) (A : X → D → D → ℝ)
    (V : X → D → ℝ) :=
  ∀ f, Test U f → integralForm μ A (grad e f) V = 0

omit [Fintype D] in
theorem Sobolev.cutoff_mul (hv : Sobolev e μ Ω (h*χ) V)
    (hU : U ⊆ Ω) (hc : ∀ x ∈ U, χ x = 1) (hf : Test U f) :
    Sobolev e μ Ω (h*f) (prodField e (h*χ) V f) := by
  have he : h*f = (h*χ)*f := by
    funext x
    by_cases hx : x ∈ U
    · simp [hc x hx]
    simp [hf.out hx]
  rw [he]
  exact hv.mul (hf.mono hU)

omit [Fintype D] [IsFiniteMeasure μ] in
theorem Sobolev.localize (hv : Sobolev e μ Ω (h*χ) V)
    (hU : U ⊆ Ω) (hc : ∀ x ∈ U, χ x = 1) (hu : IsOpen U) :
    Sobolev e (μ.restrict U) U h V := by
  have he : h*χ =ᵐ[μ.restrict U] h := by
    filter_upwards [ae_restrict_mem hu.measurableSet] with x hx
    simp [hc x hx]
  refine ⟨(hv.value.mono_measure Measure.restrict_le_self).ae_eq he,
    fun a => (hv.field a).mono_measure Measure.restrict_le_self,?_⟩
  intro φ hφ a
  have hz : (∫ x in U, grad e φ x a * h x ∂μ) = ∫ x in U, grad e φ x a * (h*χ) x ∂μ :=
    integral_congr_ae (he.symm.mono fun x hx => congrArg (grad e φ x a * ·) hx)
  rw [hz,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ.out hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [(hφ.grad e a).out hx])]
  exact hv.parts φ (hφ.mono hU) a

omit [IsFiniteMeasure μ] [BorelSpace X] in
theorem harmonic_cut (hh : Harmonic e μ U A V) : Harmonic e (μ.restrict U) U A V := by
  intro φ hφ
  unfold integralForm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hh φ hφ
  intro x hx
  simp [dot,fun a => (hφ.grad e a).out hx]

omit [IsFiniteMeasure μ] [BorelSpace X] in
theorem cutoff_product_zero (hu : IsOpen U) (hc : ∀ x ∈ U, χ x = 1)
    (hf : Test U f) (g : X → ℝ) (W : X → D → ℝ) :
    integralForm μ B (grad e χ) (prodField e g W f) = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · have hd : χ =ᶠ[𝓝 x] fun _ => 1 := mem_of_superset (hu.mem_nhds hx) fun z hz => hc z hz
    simp [dot,grad,hd.fderiv_eq (𝕜 := ℝ)]
  simp [dot,prodField,hf.out hx,fun a => (hf.grad e a).out hx]

variable {I : Type*} [FiniteDimensional ℝ X] {Q : I → I → ℝ} {F : I → X → ℝ}
    {m n : X → ℝ}

theorem Response.harmonic (R : Response e μ Ω Q F m A) (S : Response e μ Ω Q F n B)
    (hq : Covariance μ Ω Q F) (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (hr : Ratio μ m n h) (hs : Ratio μ n m k)
    (hV : Sobolev e μ Ω (h*χ) V) (hW : Sobolev e μ Ω (k*χ) W)
    (hU : U ⊆ Ω) (hu : IsOpen U) (hχ : Test Ω χ) (hc : ∀ x ∈ U, χ x = 1) :
    Harmonic e μ U A V := by
  intro f hf
  have he := R.compare S hq ho ht hr hs (hf.mono hU) hχ hV (hW.cutoff_mul hU hc hf)
  exact he.trans (cutoff_product_zero hu hc hf _ _)
end

section
/-! The ratios transform the matrix by their squares. The term with
a derivative of the ratio drops out by testing harmonicity against
the square of the test. Uniqueness of the principal part then gives
the pointwise transformation. -/

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [Fintype D] {μ : Measure X} [IsFiniteMeasure μ] {Ω U : Set X}
    {e : Basis D ℝ X} {A B : X → D → D → ℝ} {h k f χ : X → ℝ}
    {V W : X → D → ℝ} {C : ℝ}

def scaled (h : X → ℝ) (A : X → D → D → ℝ) (x : X) (i j : D) := h x * A x i j

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [Fintype D] in
theorem Coeff.scaled_integ (ha : Coeff μ A C) (hm : MemLp h ⊤ μ) (i j : D) :
    Integrable (fun x => scaled h A x i j) μ :=
  ((ha.mem i j).integrable (by simp)).mul_of_top_right hm

theorem Harmonic.identity (hh : Harmonic e μ U A V)
    (ha : Coeff μ A C) (hm : MemLp h ⊤ μ) (hv : Fields μ V)
    (hc : ∀ x ∈ U, χ x = 1) (hf : Test U f) :
    integralForm μ A (grad e f) (prodField e (h*χ) V f) = energy e μ (scaled h A) f := by
  have hff := hf.mul hf.1
  have he : integralForm μ A (grad e f) (prodField e (h*χ) V f) =
      energy e μ (scaled h A) f + (1/2)*integralForm μ A (grad e (f*f)) V := by
    unfold integralForm energy
    rw [← integral_const_mul,← integral_add (grad_integrable e (ha.scaled_integ hm) hf)
      ((ha.integ (hff.fields e) hv).const_mul (1/2))]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U
    · simp only [prodField,Pi.mul_apply,hc x hx,mul_one,grad_prod e hf hf,dot_add_right,dot_add]
      simp only [dot,quad,scaled,mul_assoc,← mul_sum]
      ring
    simp [dot,quad,grad_prod e hf hf,fun a => (hf.grad e a).out hx]
  rw [he,hh _ hff,mul_zero,add_zero]

variable {I : Type*} [FiniteDimensional ℝ X] {Q : I → I → ℝ} {F : I → X → ℝ}
    {m n : X → ℝ}

theorem Response.change_coeff (R : Response e μ Ω Q F m A) (S : Response e μ Ω Q F n B)
    (hq : Covariance μ Ω Q F) (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (hr : Ratio μ m n h) (hs : Ratio μ n m k)
    (hV : Sobolev e μ Ω (h*χ) V) (hW : Sobolev e μ Ω (k*χ) W)
    (hU : U ⊆ Ω) (hu : IsOpen U) (hχ : Test Ω χ) (hc : ∀ x ∈ U, χ x = 1) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ i j, B x i j = h x ^ 2 * A x i j := by
  have h₁ := R.harmonic S hq ho ht hr hs hV hW hU hu hχ hc
  have h₂ := S.harmonic R hq ho ht hs hr hW hV hU hu hχ hc
  have he (φ : X → ℝ) (hf : Test U φ) :
      Effective.energy e μ (scaled h A) φ = Effective.energy e μ (scaled k B) φ := by
    rw [← h₁.identity R.coeff hr.mem hV.field hc hf,
        ← h₂.identity S.coeff hs.mem hW.field hc hf]
    exact R.compare S hq ho ht hr hs (hf.mono hU) (hf.mono hU)
      (hV.cutoff_mul hU hc hf) (hW.cutoff_mul hU hc hf)
  have h0 := ae_unique e hu (R.coeff.scaled_integ hr.mem) (S.coeff.scaled_integ hs.mem)
    (Eventually.of_forall fun x _ i j => congrArg (h x * ·) (R.coeff.symm x i j))
    (Eventually.of_forall fun x _ i j => congrArg (k x * ·) (S.coeff.symm x i j)) he
  filter_upwards [h0,hr.eq,hs.eq,S.pos] with x hx h1 h2 hn
  intro hu i j
  have hinv : h x * k x = 1 := by
    apply mul_left_cancel₀ hn.ne'
    rw [mul_one,mul_left_comm, h2,mul_comm,h1]
  have h3 : h x * A x i j = k x * B x i j := congrFun (congrFun (hx hu) i) j
  rw [sq,mul_assoc,h3,← mul_assoc,hinv,one_mul]

theorem Response.calibration (R : Response e μ Ω Q F m A) (S : Response e μ Ω Q F n B)
    (hq : Covariance μ Ω Q F) (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (hr : Ratio μ m n h) (hs : Ratio μ n m k)
    (hu : IsOpen U) (huk : IsCompact (closure U)) (hU : closure U ⊆ Ω) :
    (∃ V, Sobolev e (μ.restrict U) U h V ∧ Harmonic e (μ.restrict U) U A V) ∧
    (∃ W, Sobolev e (μ.restrict U) U k W ∧ Harmonic e (μ.restrict U) U B W) ∧
    ∀ᵐ x ∂μ, x ∈ U → ∀ i j, B x i j = h x ^ 2 * A x i j := by
  obtain ⟨χ,hχ,hc,-⟩ := cutoff ho huk hU
  have hsub : U ⊆ Ω := subset_closure.trans hU
  have h1 : ∀ x ∈ U, χ x = 1 := fun _ hx => hc _ (subset_closure hx)
  obtain ⟨V,W,hV,hW,-⟩ := R.cross S hq ho ht hr hs hχ hχ
  exact ⟨⟨V,hV.localize hsub h1 hu,harmonic_cut (R.harmonic S hq ho ht hr hs hV hW hsub hu hχ h1)⟩,
    ⟨W,hW.localize hsub h1 hu,harmonic_cut (S.harmonic R hq ho ht hs hr hW hV hsub hu hχ h1)⟩,
    R.change_coeff S hq ho ht hr hs hV hW hsub hu hχ h1⟩
end

end AlternatingHeight.Heat.Effective

end

noncomputable section
open Finset Filter MeasureTheory Module
open scoped Topology Classical
namespace AlternatingHeight.Heat.Effective

section
/-! Construction of the continuum reading from the second moments of
spatial tests. The activity only needs a local lower bound. Approximate
representers preserve the constant in the L² estimate. -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} {f g u a : X → ℝ} {ι : Type*} {U : Ultrafilter ι}
    {T : ι → Type*} [∀ n, Fintype (T n)] {m q : ∀ n, T n → ℝ}
    {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)} {B L : ℝ}

structure Activity (μ : Measure X) (Ω : Set X) (a : X → ℝ) (L : ℝ)
    (l : Filter ι) (m : ∀ n, T n → ℝ) (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)) : Prop where
  mem : MemLp a ⊤ μ
  pos : ∀ᵐ x ∂μ, 0 < a x
  lower : ∀ᵐ x ∂μ, 1 ≤ L * a x
  scale : 0 ≤ L
  law : ∀ f g, Test Ω f → Test Ω g → Tendsto (fun n => pair (m n) (v f n) (v g n))
    l (𝓝 (∫ x, g x * a x * f x ∂μ))

def traceLimit (l : Filter ι) (m q : ∀ n, T n → ℝ) (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ))
    (f : X → ℝ) := limUnder l (fun n => pair (m n) (q n) (v f n))

namespace Activity

variable (h : Activity μ Ω a L (U : Filter ι) m v)
    (hm : ∀ᶠ n in (U : Filter ι), ∀ x, 0 ≤ m n x)
    (hq : ∀ᶠ n in (U : Filter ι), pair (m n) (q n) (q n) ≤ B)

include h

theorem mass (hf : Test Ω f) :
    ∃ C, ∀ᶠ n in (U : Filter ι), pair (m n) (v f n) (v f n) ≤ C :=
  ⟨_,((h.law _ _ hf hf).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hx => hx.le⟩

include hm hq

theorem trace (hf : Test Ω f) : Tendsto (fun n => pair (m n) (q n) (v f n))
    (U : Filter ι) (𝓝 (traceLimit (U : Filter ι) m q v f)) := by
  obtain ⟨C,hC⟩ := h.mass hf
  apply bounded_ultralimit (a := -(B+C)) (b := B+C)
  filter_upwards [hm,hq,hC] with n hn hb hc
  have h1 := pair_nonneg hn (q n - v f n)
  have h2 := pair_nonneg hn (q n + v f n)
  rw [pair_sub_left,pair_sub,pair_sub,pair_comm _ (v f n)] at h1
  rw [pair_add_left,pair_add,pair_add,pair_comm _ (v f n)] at h2
  constructor <;> linarith only [h1,h2,hb,hc]

theorem estimate (hf : Test Ω f) (t : ℝ) :
    2*t*traceLimit (U : Filter ι) m q v f ≤ (∫ x, f x * a x * f x ∂μ) + t^2*B := by
  apply le_of_tendsto_of_tendsto ((h.trace hm hq hf).const_mul (2*t))
    ((h.law _ _ hf hf).add_const (t^2*B))
  filter_upwards [hm,hq] with n hn hb
  have h1 := pair_nonneg hn (v f n - t • q n)
  simp only [pair_sub_left,pair_sub,pair_smul_left,pair_smul,pair_comm (m n) (v f n) (q n)] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

abbrev Smooth (Ω : Set X) := {f : X → ℝ // Test Ω f}

def cost (μ : Measure X) (a : X → ℝ) (f g : Smooth Ω) := ∫ x, g.val x * a x * f.val x ∂μ

theorem trial : Trial (cost (Ω := Ω) μ a)
    (fun f => traceLimit (U : Filter ι) m q v f.val) := by
  refine ⟨fun i => ?_,fun i j => ?_,?_,4*B,fun i => ?_⟩
  · exact ge_of_tendsto (h.law _ _ i.property i.property) (hm.mono fun _ hn => pair_nonneg hn _)
  · exact tendsto_nhds_unique (h.law _ _ i.property j.property)
      ((h.law _ _ j.property i.property).congr fun _ => pair_comm _ _ _)
  · intro i j t
    have hj : Test Ω (t • j.val) := by
      rw [show t • j.val = j.val * fun _ => t from funext fun _ => mul_comm _ _]
      exact j.property.mul contDiff_const
    let k : Smooth Ω := ⟨i.val + t • j.val,i.property.add hj⟩
    refine ⟨k,?_,?_⟩
    · apply tendsto_nhds_unique (h.trace hm hq k.property)
      apply ((h.trace hm hq i.property).add ((h.trace hm hq j.property).const_mul t)).congr
      intro n
      simp only [k,map_add,map_smul,Pi.add_apply,Pi.smul_apply,pair_add,pair_smul]
    apply tendsto_nhds_unique (h.law _ _ k.property k.property)
    apply (((h.law _ _ i.property i.property).add
      ((h.law _ _ i.property j.property).const_mul (2*t))).add
      ((h.law _ _ j.property j.property).const_mul (t^2))).congr
    intro n
    simp only [k,map_add,map_smul,Pi.add_apply,Pi.smul_apply,pair_add_left,
      pair_add,pair_smul_left,pair_smul,pair_comm (m n) (v j.val n) (v i.val n)]
    ring
  simpa only [cost,show (2:ℝ)*2=4 by norm_num,show (2:ℝ)^2=4 by norm_num] using
    h.estimate hm hq i.property 2

variable [BorelSpace X] [IsFiniteMeasure μ]

omit hm hq in
theorem square (hf : Test Ω f) :
    (∫ x, f x ^ 2 ∂μ) ≤ L * (∫ x, f x * a x * f x ∂μ) := by
  rw [← integral_const_mul]
  have h2 : MemLp (fun x => f x * a x) 2 μ := hf.mem.mul h.mem
  apply integral_mono_ae hf.mem.integrable_sq ((h2.integrable_mul hf.mem).const_mul L)
  filter_upwards [h.lower] with x hx
  simp only [Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (f x))]

theorem reading : ∃ u, Reading μ Ω a (U : Filter ι) m v q u ∧ MemLp u 2 μ ∧
    (∫ x, u x ^ 2 ∂μ) ≤ L * B := by
  let _ : Nonempty (Smooth Ω) := ⟨0,contDiff_const,by simp [HasCompactSupport],by simp⟩
  obtain ⟨y,hy⟩ := (h.trial hm hq).realizes
  obtain ⟨C,hC⟩ := hy.bounded
  have h0 (i : ℕ) : (∫ x, (y i).val x ^ 2 ∂μ) ≤ L * cost μ a (y i) (y i) :=
    h.square (y i).property
  obtain ⟨u,hu,hw,-⟩ := weak_extract (U := along)
    (v := fun i => (y i).val) (fun i => (y i).property.mem)
    (Eventually.of_forall fun i => (h0 i).trans (mul_le_mul_of_nonneg_left (hC i) h.scale))
  refine ⟨u,?_,hu,?_⟩
  · intro φ hφ
    have he := tendsto_nhds_unique (hy.fixed ⟨φ,hφ⟩) (hw _ (hφ.mem.mul h.mem))
    exact he ▸ h.trace hm hq hφ
  have hl := ((hy.against y hy.bounded).const_mul 2).const_add B
  rw [mul_zero,add_zero] at hl
  apply hw.square_le (fun i => (y i).property.mem) hu (hl.const_mul L)
  filter_upwards with i
  apply (h0 i).trans
  apply mul_le_mul_of_nonneg_left _ h.scale
  unfold cost
  linarith only [h.estimate hm hq (y i).property 1]

end Activity
end

section
/-! Remove the boundedness restriction by clipping and recovering weak
gradients. The energy on a patch is controlled with constant one. -/

theorem clip_pair {T : Type*} [Fintype T] {m q f : T → ℝ} {t M B : ℝ}
    (hm : ∀ x, 0 ≤ m x) (hf : ∀ x, |f x| ≤ M) (hq : pair m q q ≤ B) (ht : 0 < t) :
    |pair m q f - pair m (clip t ∘ q) f| ≤ |M| * B*(1/t) := by
  rw [← pair_sub_left]
  have h1 : |pair m (q - clip t ∘ q) f| ≤ |M| * ∑ x, m x * |q x - clip t (q x)| := by
    rw [pair,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul,abs_of_nonneg (hm x),abs_mul,mul_left_comm |M|,mul_comm |M|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hf x).trans (le_abs_self M)) (abs_nonneg _)) (hm x)
  apply h1.trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ ht,mul_assoc,mul_comm _ t]
  exact mul_le_mul_of_nonneg_left ((clip_l1 hm ht.le q).trans hq) (abs_nonneg _)

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [Fintype D] {μ : Measure X} {Ω : Set X} {u a : X → ℝ}
    {e : Basis D ℝ X} {A : X → D → D → ℝ} {ι : Type*} {U : Ultrafilter ι}
    {T : ι → Type*} [∀ n, Fintype (T n)] {m b q : ∀ n, T n → ℝ}
    {w : ∀ n, T n → T n → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)}
    {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)} {L C B J E : ℝ}

def trunc (q : ∀ n, T n → ℝ) (j : ℕ) (n : ι) := clip ((j:ℝ)+1) ∘ q n

def RegularLabels (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X) (a : X → ℝ)
    (l : Filter ι) (m : ∀ n, T n → ℝ) (K : ∀ n, Module.End ℝ (T n → ℝ))
    (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)) :=
  ∀ q u, LabelBound l m K q → (∃ B, ∀ᶠ n in l, pair (m n) (q n) (q n) ≤ B) →
    Reading μ Ω a l m v q u → MemLp u 2 μ → ∃ V, Sobolev e μ Ω u V

variable (R : TrialLabels e μ Ω A (U : Filter ι) m K v)
    (hl : ∀ᶠ n in (U : Filter ι), Links (m n) (K n) (w n) (b n))
    (ha : Activity μ Ω a L (U : Filter ι) m v)
    (hq : ∀ᶠ n in (U : Filter ι), pair (m n) (q n) (q n) ≤ B)

include R hl ha hq

theorem TrialLabels.clipped {y : ℕ → X → ℝ}
    (hr : Reading μ Ω a (U : Filter ι) m v q u)
    (hy : ∀ j, Reading μ Ω a (U : Filter ι) m v (trunc q j) (y j)) :
    Reads μ Ω (along : Filter ℕ) a y u := by
  refine ⟨ha.mem,ha.pos,?_⟩
  intro φ hφ
  obtain ⟨M,hM⟩ := (R.bound _ hφ).sup
  have ht := stepError_limit.const_mul (|M| * B)
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt _ hj
  apply le_of_tendsto ((hr _ hφ).sub (hy j _ hφ)).abs
  filter_upwards [hl,hM,hq] with n hn h1 h2
  exact clip_pair (fun x => (hn.mass_pos x).le) h1 h2 (show 0 < (j:ℝ)+1 by positivity)

variable [BorelSpace X] [IsFiniteMeasure μ] [FiniteDimensional ℝ X]

/-- The mixed test and Sobolev regularity are only needed on bounded
labels. There are no spatial hypotheses on the input q. -/
theorem TrialLabels.recover (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (hc : Coeff μ A C) (hk : Controls μ A J) (hJ : 0 ≤ J)
    (hg : RegularLabels e μ Ω a (U : Filter ι) m K v)
    (he : Equation e μ Ω a A (U : Filter ι) m K v)
    {d : ι → ℝ} (hd : ∀ᶠ n in (U : Filter ι), pair (m n) (q n) (K n (q n)) ≤ d n)
    (hE : Tendsto d (U : Filter ι) (𝓝 E)) :
    ∃ u V, Reading μ Ω a (U : Filter ι) m v q u ∧ Sobolev e μ Ω u V ∧
      (∫ x, u x ^ 2 ∂μ) ≤ L*B ∧ DualBound μ Ω A V E ∧ integralForm μ A V V ≤ E ∧
      ∀ φ, Test Ω φ → Tendsto (resPair m K (v φ) q) (shortTime (U : Filter ι))
        (𝓝 (integralForm μ A (grad e φ) V)) := by
  have hm := hl.mono fun _ hi x => (hi.mass_pos x).le
  obtain ⟨u,hr,hu,h0⟩ := ha.reading hm hq
  have hq' (j : ℕ) :
      ∀ᶠ n in (U : Filter ι), pair (m n) (trunc q j n) (trunc q j n) ≤ B :=
    (hm.and hq).mono fun n hi => (clip_l2 hi.1 (by positivity) (q n)).trans hi.2
  have hd' (j : ℕ) :
      ∀ᶠ n in (U : Filter ι), pair (m n) (trunc q j n) (K n (trunc q j n)) ≤ d n :=
    (hl.and hd).mono fun n hi => (hi.1.clip_energy (by positivity) (q n)).trans hi.2
  have hb (j : ℕ) : LabelBound (U : Filter ι) m K (trunc q j) := by
    refine ⟨⟨(j:ℝ)+1,Eventually.of_forall fun _ _ => clip_bound (by positivity) _⟩,E+1,?_⟩
    exact ((hd' j).and (hE.eventually (gt_mem_nhds (lt_add_one E)))).mono
      fun _ hi => hi.1.trans hi.2.le
  choose y hy hy' h0' using fun j => ha.reading hm (hq' j)
  choose W hw using fun j => hg _ _ (hb j) ⟨B,hq' j⟩ (hy j) (hy' j)
  have h1 (j : ℕ) := R.dual hl ho hc he (hb j) (hq' j) (hy j) (hw j) (hd' j) hE
  have h2 (i : D) (j : ℕ) := (hk.gradient hc (hw j).field i).trans
    (mul_le_mul_of_nonneg_left ((h1 j).sharp ho ht hc (hw j).field) hJ)
  have hx := R.clipped hl ha hq hr hy
  obtain ⟨V,hV,-⟩ := hx.gradient ho ht hu hw (Eventually.of_forall h0')
    (fun i => Eventually.of_forall (h2 i))
  have h3 := hx.clip_bound ho ht hV hw (Eventually.of_forall h0') hc hk hJ
    (Eventually.of_forall h1)
  refine ⟨u,V,hr,hV,h0,h3,h3.sharp ho ht hc hV.field,?_⟩
  intro φ hφ
  obtain ⟨M,hM⟩ := (R.bound _ hφ).sup
  have hM' := hM.mono fun _ hi x => (hi x).trans (le_abs_self M)
  have hδ := stepError_limit.const_mul B
  rw [mul_zero] at hδ
  apply reconstruction (Y := trunc q) (B := 4*(E+1)) hl hM' (abs_nonneg M)
    (R.both _ _ hφ hφ) _ _ hδ
    (fun j => he _ _ _ (hb j) ⟨B,hq' j⟩ (hy j) (hw j) φ hφ)
    (hx.pairing ho ht hV hw (Eventually.of_forall h0')
      (fun i => Eventually.of_forall (h2 i)) hc hφ)
  · filter_upwards with j
    filter_upwards [hl,hd,hd' j,hE.eventually (gt_mem_nhds (lt_add_one E))] with n hi h4 h5 h6
    apply (hi.reversible.sub_energy_le _ _).trans
    linarith only [h4,h5,show d n < E + 1 from h6]
  filter_upwards with j
  filter_upwards [hm,hq] with n hi h4
  rw [stepError,← mul_div_assoc,mul_one,le_div_iff₀' (by positivity)]
  exact (clip_l1 hi (by positivity) _).trans h4
end

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Patching the readings and weak gradients over an increasing
exhaustion. First the weighted readings identify the functions,
then distributional differentiation identifies their gradients. -/

open Filter MeasureTheory Module Set
open scoped Topology Classical

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X] [Fintype D]
    {μ : Measure X} [IsFiniteMeasure μ] {Ω Λ : Set X} {u z a : X → ℝ}
    {e : Basis D ℝ X} {A : X → D → D → ℝ} {V W : X → D → ℝ}
    {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ n, Fintype (T n)] {m q : ∀ n, T n → ℝ}
    {K : ∀ n, Module.End ℝ (T n → ℝ)} {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)} {E : ℝ}

structure Recovered (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X) (a : X → ℝ)
    (A : X → D → D → ℝ) (l : Filter ι) (m : ∀ n, T n → ℝ)
    (K : ∀ n, Module.End ℝ (T n → ℝ)) (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)) (q : ∀ n, T n → ℝ) (E : ℝ)
    (u : X → ℝ) (V : X → D → ℝ) : Prop where
  weight : MemLp a ⊤ (μ.restrict Ω)
  pos : ∀ᵐ x ∂μ.restrict Ω, 0 < a x
  read : Reading (μ.restrict Ω) Ω a l m v q u
  sob : Sobolev e (μ.restrict Ω) Ω u V
  dual : DualBound (μ.restrict Ω) Ω A V E
  equation : ∀ φ, Test Ω φ → Tendsto (resPair m K (v φ) q) (shortTime l)
    (𝓝 (integralForm (μ.restrict Ω) A (grad e φ) V))

omit [BorelSpace X] [FiniteDimensional ℝ X] [Fintype D] [IsFiniteMeasure μ] in
theorem Sobolev.restrict (h : Sobolev e (μ.restrict Λ) Λ z W) (hs : Ω ⊆ Λ) :
    Sobolev e (μ.restrict Ω) Ω z W := by
  have hm := Measure.restrict_mono hs (le_refl μ)
  refine ⟨h.value.mono_measure hm, fun i => (h.field i).mono_measure hm,?_⟩
  intro f hf i
  have h1 := h.parts _ (hf.mono hs) i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [(hf.mono hs).out hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [((hf.mono hs).grad e i).out hx])] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hf.out hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [(hf.grad e i).out hx])]
  exact h1

namespace Recovered

variable (h : Recovered e μ Ω a A l m K v q E u V)

include h

theorem agree [l.NeBot] (k : Recovered e μ Λ a A l m K v q E z W)
    (ho : IsOpen Ω) (hs : Ω ⊆ Λ) :
    ∀ᵐ x ∂μ, x ∈ Ω → (u x,V x) = (z x,W x) := by
  have hw := k.sob.restrict hs
  have hz : Reads (μ.restrict Ω) Ω (along : Filter ℕ) a (fun _ => z) u := by
    refine ⟨h.weight,h.pos,?_⟩
    intro f hf
    have he := tendsto_nhds_unique (h.read _ hf) (k.read _ (hf.mono hs))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hf.out hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [(hf.mono hs).out hx])] at he
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hf.out hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hf.out hx]),he]
    exact tendsto_const_nhds
  have ht := ae_restrict_mem (μ := μ) ho.measurableSet
  have he := hz.identify ho ht h.sob.value hw.value (fun _ _ => tendsto_const_nhds)
  apply (ae_restrict_iff' ho.measurableSet).mp
  filter_upwards [ht,he,ae_all_iff.mpr fun i => hw.unique h.sob ho he i] with x hx h1 h2
  rw [h1,show W x = V x from funext fun i => h2 i hx]

omit [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasure μ] in
theorem congr (hu : u =ᵐ[μ.restrict Ω] z) (hv : V =ᵐ[μ.restrict Ω] W) :
    Recovered e μ Ω a A l m K v q E z W := by
  refine ⟨h.weight,h.pos,?_,⟨h.sob.value.ae_eq hu,
    fun i => (h.sob.field i).ae_eq (hv.mono fun _ hx => congrFun hx i),?_⟩,?_,?_⟩
  · intro φ hφ
    rw [integral_congr_ae (hu.symm.mono fun x hx => congrArg (φ x * a x * ·) hx)]
    exact h.read φ hφ
  · intro φ hφ i
    rw [integral_congr_ae (hv.symm.mono fun x hx => congrArg (φ x * ·) (congrFun hx i)),
      integral_congr_ae (hu.symm.mono fun x hx => congrArg (grad e φ x i * ·) hx)]
    exact h.sob.parts φ hφ i
  · intro Y hY
    have h1 : integralForm (μ.restrict Ω) A Y W = integralForm (μ.restrict Ω) A Y V :=
      integral_congr_ae (hv.symm.mono fun x hx => congrArg (dot (A x) (Y x)) hx)
    rw [h1]
    exact h.dual Y hY
  intro f hf
  have he : integralForm (μ.restrict Ω) A (grad e f) W =
      integralForm (μ.restrict Ω) A (grad e f) V :=
    integral_congr_ae (hv.symm.mono fun x hx => congrArg (dot (A x) (grad e f x)) hx)
  rw [he]
  exact h.equation _ hf

omit h in
theorem glue [l.NeBot] {s : ℕ → Set X} (ho : ∀ n, IsOpen (s n)) (hm : Monotone s)
    (hr : ∀ n, ∃ u V, Recovered e μ (s n) a A l m K v q E u V) :
    ∃ u V, ∀ n, Recovered e μ (s n) a A l m K v q E u V := by
  choose y Z hZ using hr
  let Y := fun x => if h : ∃ n, x ∈ s n then (y h.choose x,Z h.choose x) else 0
  have he : ∀ᵐ x ∂μ, ∀ i j, x ∈ s i → x ∈ s j → (y i x,Z i x) = (y j x,Z j x) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    rcases le_total i j with h | h
    · exact ((hZ i).agree (hZ j) (ho i) (hm h)).mono fun _ hx hi _ => hx hi
    exact ((hZ j).agree (hZ i) (ho j) (hm h)).mono fun _ hx _ hj => (hx hj).symm
  refine ⟨fun x => (Y x).1, fun x => (Y x).2, fun n => ?_⟩
  have h1 : ∀ᵐ x ∂μ.restrict (s n), (y n x,Z n x) = Y x := by
    apply (ae_restrict_iff' (ho n).measurableSet).mpr
    filter_upwards [he] with x hx hnx
    have h : ∃ i, x ∈ s i := ⟨n,hnx⟩
    dsimp only [Y]
    rw [dite_eq_left h]
    exact hx n _ hnx h.choose_spec
  exact (hZ n).congr (h1.mono fun _ hx => congrArg Prod.fst hx)
    (h1.mono fun _ hx => congrArg Prod.snd hx)

end Recovered
end AlternatingHeight.Heat.Effective
