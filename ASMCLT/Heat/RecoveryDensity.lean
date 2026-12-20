module

public import ASMCLT.Heat.RecoveryWedge
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section
/-! Local integrability and bilinearity for the matrix field. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective

variable {X D I : Type*} [Fintype D] [Fintype I]

def dot (A : D → D → ℝ) (f g : D → ℝ) := ∑ a, ∑ b, A a b * (f a * g b)

theorem dot_symm {A : D → D → ℝ} (hs : ∀ i j, A i j = A j i) (u v : D → ℝ) :
    dot A u v = dot A v u := by
  unfold dot
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i,mul_comm (u j)]

theorem quad_sub {A : D → D → ℝ} (hs : ∀ i j, A i j = A j i) (u v : D → ℝ) :
    quad A (u-v) = quad A u - (2 * dot A v u - quad A v) := by
  have h : quad A (u-v) = quad A u - dot A v u - dot A u v + quad A v := by
    simp only [quad,dot,Pi.sub_apply,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h,dot_symm hs u v]
  ring

theorem dot_sum (A : D → D → ℝ) (f : I → D → ℝ) (u : D → ℝ) :
    dot A (∑ i, f i) u = ∑ i, dot A (f i) u := by
  simp only [dot,Finset.sum_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem quad_sum {A : D → D → ℝ} (hs : ∀ i j, A i j = A j i) (f : I → D → ℝ) :
    quad A (∑ i, f i) = ∑ i, ∑ j, dot A (f i) (f j) := by
  change dot A _ _ = _
  rw [dot_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dot_symm hs,dot_sum]
  exact sum_congr rfl fun j _ => dot_symm hs _ _

variable [MeasurableSpace X] {μ : Measure X} {A : X → D → D → ℝ}
    {F G : X → D → ℝ} {C : ℝ}

def Fields (μ : Measure X) (F : X → D → ℝ) := ∀ i, MemLp (fun x => F x i) 2 μ

structure Coeff (μ : Measure X) (A : X → D → D → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  meas : ∀ i j, AEMeasurable (fun x => A x i j) μ
  bound : ∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ C
  symm : ∀ x i j, A x i j = A x j i

omit [Fintype D] in
theorem Fields.sub (h : Fields μ F) (k : Fields μ G) : Fields μ (F-G) :=
  fun i => (h i).sub (k i)

omit [Fintype D] in
theorem Coeff.mem (h : Coeff μ A C) (i j : D) :
    MemLp (fun x => A x i j) ⊤ μ :=
  memLp_top_of_bound (h.meas i j).aestronglyMeasurable C (h.bound.mono fun x hx =>
    by rw [Real.norm_eq_abs]; exact hx i j)

theorem Coeff.integ (h : Coeff μ A C) (hf : Fields μ F) (hg : Fields μ G) :
    Integrable (fun x => dot (A x) (F x) (G x)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hf i).integrable_mul (hg j)).mul_of_top_right (h.mem i j)

def integralForm (μ : Measure X) (A : X → D → D → ℝ) (F G : X → D → ℝ) :=
  ∫ x, dot (A x) (F x) (G x) ∂μ

theorem Coeff.quad_sub_eq (h : Coeff μ A C) (hf : Fields μ F) (hg : Fields μ G) :
    integralForm μ A (F-G) (F-G) = integralForm μ A F F -
      (2 * integralForm μ A G F - integralForm μ A G G) := by
  unfold integralForm
  rw [← integral_const_mul,← integral_sub ((h.integ hg hf).const_mul 2) (h.integ hg hg),
    ← integral_sub (h.integ hf hf)
      (((h.integ hg hf).const_mul 2).sub' (h.integ hg hg))]
  exact integral_congr_ae (Eventually.of_forall fun x => quad_sub (h.symm x) (F x) (G x))

theorem Coeff.sum_left (h : Coeff μ A C) (V : I → X → D → ℝ)
    (hv : ∀ i, Fields μ (V i)) (hg : Fields μ G) :
    integralForm μ A (∑ i, V i) G = ∑ i, integralForm μ A (V i) G := by
  unfold integralForm
  rw [← integral_finsetSum _ (fun i _ => h.integ (hv i) hg)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Finset.sum_apply,dot_sum]

theorem Coeff.sum_quad (h : Coeff μ A C) (V : I → X → D → ℝ)
    (hv : ∀ i, Fields μ (V i)) :
    integralForm μ A (∑ i, V i) (∑ i, V i) =
      ∑ i, ∑ j, integralForm μ A (V i) (V j) := by
  have he (i : I) : ∑ j, integralForm μ A (V i) (V j) =
      ∫ x, ∑ j, dot (A x) (V i x) (V j x) ∂μ :=
    (integral_finsetSum _ fun j _ => h.integ (hv i) (hv j)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    h.integ (hv i) (hv j))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Finset.sum_apply]
  exact quad_sum (h.symm x) _

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [IsFiniteMeasure μ]
    {Ω : Set X} {φ : X → ℝ} (e : Basis D ℝ X)

omit [Fintype D] in
theorem VectorTest.mem (h : VectorTest Ω F) : Fields μ F :=
  fun a => (h a).1.continuous.memLp_of_hasCompactSupport (h a).2.1

omit [Fintype D] in
theorem Test.fields (h : Test Ω φ) : Fields μ (Effective.grad e φ) :=
  VectorTest.mem (Ω := Ω) (fun a => h.grad e a)

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Compactly supported tests are dense on every open region
carrying the finite measure. Orthogonality would imply that both
signs of the annihilator are positive on squares of smooth bumps. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology InnerProductSpace

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Ω : Set X} {f : X → ℝ}

theorem Test.mem (h : Test Ω f) : MemLp f 2 μ :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

def tests (μ : Measure X) (Ω : Set X) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {u | ∃ φ, Test Ω φ ∧ u =ᵐ[μ] φ}
  zero_mem' := ⟨0,⟨contDiff_const,by simp [HasCompactSupport],by simp⟩,Lp.coeFn_zero ℝ 2 μ⟩
  add_mem' := by
    rintro u v ⟨φ,hφ,h⟩ ⟨ψ,hψ,k⟩
    refine ⟨φ+ψ,hφ.add hψ,?_⟩
    filter_upwards [Lp.coeFn_add u v,h,k] with x hx h1 h2
    rw [hx,Pi.add_apply,Pi.add_apply,h1,h2]
  smul_mem' := by
    rintro r u ⟨φ,hφ,h⟩
    refine ⟨φ * fun _ => r,hφ.mul contDiff_const,?_⟩
    filter_upwards [Lp.coeFn_smul r u,h] with x hx h1
    rw [hx,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,h1,mul_comm]

variable [FiniteDimensional ℝ X]

theorem ae_zero_of_tests (ho : IsOpen Ω) (hf : Integrable f μ)
    (h : ∀ φ, Test Ω φ → (∫ x, φ x * f x ∂μ) = 0) :
    ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 := by
  have hs (φ : X → ℝ) (hφ : Test Ω φ) : (∫ x, φ x ^ 2 * f x ∂μ) = 0 := by
    simpa only [sq,Pi.mul_apply] using h _ (hφ.mul hφ.1)
  have hp := bump_nonneg ho hf fun φ hφ => (hs φ hφ).ge
  have hn := bump_nonneg ho hf.neg fun φ hφ => by
    simp only [Pi.neg_apply,mul_neg,integral_neg,hs φ hφ,neg_zero,le_refl]
  filter_upwards [hp,hn] with x hx hy
  exact fun h => le_antisymm (neg_nonneg.mp (hy h)) (hx h)

theorem tests_dense (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω) :
    (tests μ Ω).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine le_bot_iff.mp fun v hv => ?_
  change v = 0
  have hi := (Lp.memLp v).integrable (by norm_num)
  have h (φ : X → ℝ) (hφ : Test Ω φ) : (∫ x, φ x * v x ∂μ) = 0 := by
    have hm : (hφ.mem (μ := μ)).toLp φ ∈ tests μ Ω := ⟨φ,hφ,MemLp.coeFn_toLp _⟩
    have he := (Submodule.mem_orthogonal' _ _).mp hv _ hm
    rw [L2.inner_def] at he
    apply Eq.trans _ he
    exact integral_congr_ae ((hφ.mem (μ := μ)).coeFn_toLp.mono fun x hx =>
      by simp only [Real.inner_apply,hx,mul_comm])
  apply Lp.ext
  filter_upwards [ht,ae_zero_of_tests ho hi h,Lp.coeFn_zero (μ := μ) (p := 2) (E := ℝ)]
    with x hx hy hz
  exact (hy hx).trans hz.symm

theorem smooth_l2 (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hf : MemLp f 2 μ)
    {ε : ℝ} (he : 0 < ε) : ∃ φ, Test Ω φ ∧ (∫ x, (f x - φ x)^2 ∂μ) ≤ ε^2 := by
  let u := hf.toLp f
  have hm : u ∈ closure (tests μ Ω : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,tests_dense ho ht]
    exact Submodule.mem_top
  obtain ⟨v,⟨φ,hφ,hv⟩,hd⟩ := Metric.mem_closure_iff.mp hm ε he
  rw [dist_eq_norm] at hd
  refine ⟨φ,hφ,le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hd.le 2)⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v,hf.coeFn_toLp,hv] with x hx h1 h2
  simp only [Real.inner_apply,hx,Pi.sub_apply,u,h1,h2,sq]

theorem vector_l2 {V : X → D → ℝ} (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (h : Fields μ V) {ε : ℝ} (he : 0 < ε) :
    ∃ F, VectorTest Ω F ∧ ∀ i, (∫ x, (V x i - F x i)^2 ∂μ) ≤ ε^2 := by
  choose φ hφ hv using fun i => smooth_l2 ho ht (h i) he
  exact ⟨fun x i => φ i x,hφ,hv⟩

end AlternatingHeight.Heat.Effective
