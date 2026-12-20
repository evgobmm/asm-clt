module

public import ASMCLT.Heat.EffectiveMatrix
public import ASMCLT.Heat.EffectiveWave
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
/-! Deterministic mesh representation. On each cell take the second
moments of the neighboring coefficients. The cubic identity can
already be deduced before extracting the limiting matrix. -/

open Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective

variable {I D : Type*} [Fintype I] [Fintype D] {A : I → I → ℝ} {f g : I → ℝ}
  {S : Finset (I × I)} {K w C ε : ℝ}

theorem Mesh.remainder (h : Mesh A S f g w K) (v : I × I → ℝ) (hc : 0 ≤ C)
    (ha : ∀ p ∈ S, |A p.1 p.2| ≤ C) (he : 0 ≤ ε)
    (hv : ∀ p ∈ S, |bracket f g p - v p| ≤ ε*w) :
    |eval A f g - (-1/2) * ∑ p : ↥S, A p.val.1 p.val.2 * v p.val| ≤ K*(C*ε)/2 := by
  have ht : eval A f g - (-1/2) * ∑ p : ↥S, A p.val.1 p.val.2 * v p.val =
      (-1/2) * ∑ p : ↥S, A p.val.1 p.val.2 * (bracket f g p.val - v p.val) := by
    simp only [mul_sub, sum_sub_distrib,h.diff]
    ring
  rw [ht,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hx := sum_le_sum (s := univ) fun p (_ : p ∈ (univ : Finset ↥S)) =>
    (show |A p.val.1 p.val.2 * (bracket f g p.val - v p.val)| ≤ C * (ε*w) by
      rw [abs_mul]
      exact mul_le_mul (ha _ p.property) (hv _ p.property) (abs_nonneg _) hc)
  have hy := (abs_sum_le_sum_abs _ _).trans hx
  rw [sum_const, card_univ,Fintype.card_coe,nsmul_eq_mul] at hy
  linarith only [hy,mul_le_mul_of_nonneg_right h.size (mul_nonneg hc he)]

def tensor (A : I → I → ℝ) (z : I → D → ℝ) (i : I) (a b : D) :=
  ∑ j, (-1/2) * A i j * ((z i a - z j a) * (z i b - z j b))

omit [Fintype D] in
theorem tensor_symm (A : I → I → ℝ) (z : I → D → ℝ) (i : I) (a b : D) :
    tensor A z i a b = tensor A z i b a :=
  sum_congr rfl fun _ _ => by ring

omit [Fintype D] in
theorem tensor_bound {z : I → D → ℝ} {i : I} {L : ℝ}
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (ha : ∀ j, |A i j| ≤ C) (hz : ∀ j, A i j ≠ 0 → ∀ a, |z i a - z j a| ≤ L)
    (a b : D) :
    |tensor A z i a b| ≤ (#{j | A i j ≠ 0} : ℝ) * ((1/2)*C*(L*L)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : (∑ j, if A i j ≠ 0 then (1:ℝ)/2*C*(L*L) else 0) =
      (#{j | A i j ≠ 0} : ℝ) * ((1/2)*C*(L*L)) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [← hs]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : A i j = 0
  · simp [hj]
  rw [ite_eq_left hj,abs_mul,abs_mul,abs_mul,abs_div,abs_neg,abs_one,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j) (by norm_num))
    (mul_le_mul (hz j hj a) (hz j hj b) (abs_nonneg _) hl)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)

def approxDiff (z F : I → D → ℝ) (p : I × I) :=
  ∑ a, F p.1 a * (z p.1 a - z p.2 a)

def contract (A : I → I → ℝ) (z F G : I → D → ℝ) :=
  ∑ i, ∑ a, ∑ b, tensor A z i a b * (F i a * G i b)

private theorem contract_sum (A : I → I → ℝ) (z F G : I → D → ℝ) :
    contract A z F G =
      ∑ i, ∑ j, (-1/2) * A i j * (approxDiff z F (i,j) * approxDiff z G (i,j)) := by
  refine sum_congr rfl fun i _ => ?_
  dsimp only [tensor,approxDiff]
  simp only [sum_mul]
  have he (a : D) :
      (∑ b, ∑ j, (-1/2) * A i j * ((z i a - z j a) * (z i b - z j b)) * (F i a * G i b)) =
      ∑ j, ∑ b, (-1/2) * A i j * ((z i a - z j a) * (z i b - z j b)) * (F i a * G i b) :=
    sum_comm
  simp_rw [he]
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Mesh.tensor_eq (h : Mesh A S f g w K) (z F G : I → D → ℝ) :
    (-1/2) * (∑ p : ↥S, A p.val.1 p.val.2 * (w * (approxDiff z F p.val * approxDiff z G p.val))) =
      w * contract A z F G := by
  let v := fun p : I × I => w * (approxDiff z F p * approxDiff z G p)
  rw [sum_coe_sort S (fun p => A p.1 p.2 * v p)]
  rw [sum_subset (subset_univ S) (fun p _ hp => show A p.1 p.2 * v p = 0 by
    rw [show A p.1 p.2 = 0 from by_contra fun h' => hp (h.locality _ _ h'), zero_mul])]
  rw [Fintype.sum_prod_type,contract_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by dsimp only [v]; ring

theorem Mesh.tensor_estimate (h : Mesh A S f g w K) (z F G : I → D → ℝ) (hc : 0 ≤ C)
    (ha : ∀ p ∈ S, |A p.1 p.2| ≤ C) (he : 0 ≤ ε)
    (hv : ∀ p ∈ S, |bracket f g p - w * (approxDiff z F p * approxDiff z G p)| ≤ ε*w) :
    |eval A f g - w * contract A z F G| ≤ K*(C*ε)/2 := by
  rw [← h.tensor_eq]
  exact h.remainder (fun p => w * (approxDiff z F p * approxDiff z G p)) hc ha he hv

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Realize a family of sparse meshes on disjoint measurable cells of
equal area. A single bounded symmetric matrix field represents the
limits for every pair of tests admitting consistent gradient samples. -/

open Finset Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace AlternatingHeight.Heat.Effective

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {D : Type*} [Fintype D] {C w : ℝ}

structure Cells (μ : Measure X) (I : Type*) (w : ℝ) where
  cell : I → Set X
  meas : ∀ i, MeasurableSet (cell i)
  sep : Pairwise (fun i j => Disjoint (cell i) (cell j))
  area : ∀ i, μ.real (cell i) = w

namespace Cells

variable {I : Type*} [Fintype I] (P : Cells μ I w)

def step (v : I → ℝ) : Lp ℝ 2 μ :=
  ∑ i, indicatorConstLp 2 (P.meas i) (measure_ne_top μ _) (v i)

theorem val (v : I → ℝ) :
    ∀ᵐ x ∂μ, (∀ i, x ∈ P.cell i → P.step v x = v i) ∧
      ((∀ i, x ∉ P.cell i) → P.step v x = 0) := by
  let f := fun i => indicatorConstLp 2 (P.meas i) (measure_ne_top μ _) (v i)
  have ha : ∀ᵐ x ∂μ, ∀ i, f i x = (P.cell i).indicator (fun _ => v i) x :=
    ae_all_iff.mpr fun _ => indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_fun_finsetSum univ f,ha] with x hx he
  change P.step v x = ∑ i, f i x at hx
  rw [hx]
  refine ⟨?_,fun hn => sum_eq_zero fun i _ => (he i).trans (Set.indicator_of_notMem (hn i) _)⟩
  intro i hi
  rw [sum_eq_single i]
  · exact (he i).trans (Set.indicator_of_mem hi _)
  · intro j _ hj
    exact (he j).trans (Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (P.sep hj) h hi) _)
  · simp

theorem bound (v : I → ℝ) (hc : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    ∀ᵐ x ∂μ, |P.step v x| ≤ C := by
  filter_upwards [P.val v] with x hx
  by_cases h : ∃ i, x ∈ P.cell i
  · obtain ⟨i,hi⟩ := h
    rw [hx.1 i hi]
    exact hv i
  rw [hx.2 (not_exists.mp h),abs_zero]
  exact hc

theorem inner_step (v z : I → ℝ) : ⟪P.step v,P.step z⟫_ℝ = ∑ i, w * (v i * z i) := by
  simp only [step,sum_inner,inner_sum,L2.inner_indicatorConstLp_indicatorConstLp,
    smul_eq_mul,Real.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [Set.inter_self,P.area]
  · intro j _ hj
    rw [Set.disjoint_iff_inter_eq_empty.mp (P.sep hj)]
    simp
  · simp

def field (A : I → I → ℝ) (z : I → D → ℝ) (a b : D) :=
  P.step fun i => tensor A z i a b

def samples (F G : I → D → ℝ) (a b : D) :=
  P.step fun i => F i a * G i b

theorem pairing_eq (A : I → I → ℝ) (z F G : I → D → ℝ) :
    pairing (P.field A z) (P.samples F G) = w * contract A z F G := by
  simp only [field,samples,pairing,P.inner_step,contract,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem norm_sub_step {v : I → ℝ} {f : Lp ℝ 2 μ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ᵐ x ∂μ, (∀ i, x ∈ P.cell i → |v i - f x| ≤ ε) ∧
      ((∀ i, x ∉ P.cell i) → |f x| ≤ ε)) :
    ‖P.step v - f‖ ≤ (measureUnivNNReal μ : ℝ) ^ (2:ℝ)⁻¹ * ε := by
  have hn : ∀ᵐ x ∂μ, ‖(P.step v - f) x‖ ≤ ε := by
    filter_upwards [P.val v,h,Lp.coeFn_sub (P.step v) f] with x hv hx hd
    rw [hd,Pi.sub_apply,Real.norm_eq_abs]
    by_cases h : ∃ i, x ∈ P.cell i
    · obtain ⟨i,hi⟩ := h
      rw [hv.1 i hi]
      exact hx.1 i hi
    rw [hv.2 (not_exists.mp h),zero_sub,abs_neg]
    exact hx.2 (not_exists.mp h)
  simpa using Lp.norm_le_of_ae_bound he hn

end Cells

variable {ι : Type*} {I : ι → Type*} [∀ i, Fintype (I i)]
  {U : Ultrafilter ι} {w ε : ι → ℝ}

theorem step_tendsto {l : Filter ι} {P : ∀ i, Cells μ (I i) (w i)}
    {v : ∀ i, I i → ℝ} {f : Lp ℝ 2 μ} (he : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ ε i ∧ ∀ᵐ x ∂μ, (∀ j, x ∈ (P i).cell j → |v i j - f x| ≤ ε i) ∧
      ((∀ j, x ∉ (P i).cell j) → |f x| ≤ ε i)) :
    Tendsto (fun i => (P i).step (v i)) l (𝓝 f) := by
  have hy := he.const_mul ((measureUnivNNReal μ : ℝ) ^ (2:ℝ)⁻¹)
  rw [mul_zero] at hy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (h.mono fun i hi => (P i).norm_sub_step hi.1 hi.2) hy

theorem representation (P : ∀ i, Cells μ (I i) (w i))
    {A : ∀ i, I i → I i → ℝ} {z : ∀ i, I i → D → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ᶠ i in (U : Filter ι), ∀ j a b, |tensor (A i) (z i) j a b| ≤ L) :
    ∃ y : D → D → Lp ℝ 2 μ,
      (∀ a b, y a b = y b a) ∧ (∀ a b, ∀ᵐ x ∂μ, |y a b x| ≤ L) ∧
      ∀ (f g : ∀ i, I i → ℝ) (S : ∀ i, Finset (I i × I i)) (F G : ∀ i, I i → D → ℝ)
        (W : D → D → Lp ℝ 2 μ) (ε : ι → ℝ) (K C : ℝ),
        0 ≤ C → Tendsto ε (U : Filter ι) (𝓝 0) →
        (∀ᶠ i in (U : Filter ι), Mesh (A i) (S i) (f i) (g i) (w i) K ∧
          (∀ p ∈ S i, |A i p.1 p.2| ≤ C) ∧ 0 ≤ ε i ∧
          ∀ p ∈ S i, |bracket (f i) (g i) p - w i *
            (approxDiff (z i) (F i) p * approxDiff (z i) (G i) p)| ≤ ε i * w i) →
        (∀ a b, Tendsto (fun i => (P i).samples (F i) (G i) a b)
          (U : Filter ι) (𝓝 (W a b))) →
        Tendsto (fun i => eval (A i) (f i) (g i)) (U : Filter ι) (𝓝 (pairing y W)) := by
  let B := fun i => (P i).field (A i) (z i)
  have hs (a b : D) : ∀ᶠ i in (U : Filter ι), B i a b = B i b a :=
    Eventually.of_forall fun i => congrArg (P i).step
      (funext fun j => tensor_symm (A i) (z i) j a b)
  have hb (a b : D) : ∀ᶠ i in (U : Filter ι), ∀ᵐ x ∂μ, |B i a b x| ≤ L :=
    h.mono fun i hi => (P i).bound _ hL fun j => hi j a b
  obtain ⟨y,h1,h2,h3⟩ := weak_matrix hL hs hb
  refine ⟨y,h1,h2,?_⟩
  intro f g S F G W e K C hc he hm hv
  have ht := h3 W (fun i => (P i).samples (F i) (G i)) hv
  have hε := ((he.const_mul C).const_mul K).div_const 2
  simp only [mul_zero,zero_div] at hε
  have h0 : Tendsto (fun i => eval (A i) (f i) (g i) -
      pairing (B i) ((P i).samples (F i) (G i))) (U : Filter ι) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hε
    filter_upwards [hm] with i hi
    dsimp only [B]
    rw [Real.norm_eq_abs,Cells.pairing_eq]
    exact hi.1.tensor_estimate _ _ _ hc hi.2.1 hi.2.2.1 hi.2.2.2
  simpa only [sub_add_cancel,zero_add] using h0.add ht

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! From a weak matrix extracted on a finite-measure region to an
almost everywhere positive semidefinite coefficient on its interior. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology InnerProductSpace

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Ω : Set X} {φ ψ : X → ℝ} [Fintype D] {A : X → D → D → ℝ} (e : Basis D ℝ X)

def mixed (μ : Measure X) (A : X → D → D → ℝ) (φ ψ : X → ℝ) :=
  ∫ x, ∑ a, ∑ b, A x a b * (grad e φ x a * grad e ψ x b) ∂μ

omit [FiniteDimensional ℝ X] [Fintype D] in
theorem prod_mem (h : Test Ω φ) (h' : Test Ω ψ) (a b : D) :
    MemLp (fun x => grad e φ x a * grad e ψ x b) 2 μ := by
  have ha : Continuous (fun x => grad e φ x a) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb : Continuous (fun x => grad e ψ x b) :=
    (h'.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (ha.mul hb).memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ (e a)).mul_right

def prodLp (μ : Measure X) [IsFiniteMeasure μ] (h : Test Ω φ) (h' : Test Ω ψ)
    (a b : D) : Lp ℝ 2 μ := (prod_mem e h h' a b).toLp _

omit [FiniteDimensional ℝ X] in
theorem pairing_prodLp (y : D → D → Lp ℝ 2 μ) (h : Test Ω φ) (h' : Test Ω ψ) :
    pairing y (prodLp e μ h h') = mixed e μ (fun x a b => y a b x) φ ψ := by
  let W := prodLp e μ h h'
  have hi (a b : D) := L2.integrable_inner (𝕜 := ℝ) (y a b) (W a b)
  have hx : pairing y W = ∫ x, ∑ a, ∑ b, ⟪y a b x,W a b x⟫_ℝ ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    rfl
  rw [hx]
  have hz : ∀ᵐ x ∂μ, ∀ a b, W a b x = grad e φ x a * grad e ψ x b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => (prod_mem e h h' a b).coeFn_toLp
  refine integral_congr_ae (hz.mono fun x he => ?_)
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [Real.inner_apply,he,mul_comm]

structure OnRegion (μ : Measure X) (Ω : Set X) (A : X → D → D → ℝ)
    (q : (X → ℝ) → (X → ℝ) → ℝ) (L : ℝ) : Prop where
  integ : ∀ i j, Integrable (fun x => A x i j) μ
  bound : ∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ L
  symm : ∀ x i j, A x i j = A x j i
  pos : ∀ᵐ x ∂μ, x ∈ Ω → ∀ ξ, 0 ≤ quad (A x) ξ
  eval : ∀ φ ψ, Test Ω φ → Test Ω ψ → mixed e μ A φ ψ = q φ ψ

variable {ι : Type*} {U : Ultrafilter ι} {I : ι → Type*} [∀ i, Fintype (I i)]
    {w : ι → ℝ} {P : ∀ i, Cells μ (I i) (w i)} {B : ∀ i, I i → I i → ℝ}
    {z : ∀ i, I i → D → ℝ} {q : (X → ℝ) → (X → ℝ) → ℝ} {L : ℝ}

def Consistent (U : Ultrafilter ι) (P : ∀ i, Cells μ (I i) (w i))
    (B : ∀ i, I i → I i → ℝ) (z : ∀ i, I i → D → ℝ)
    (h : Test Ω φ) (h' : Test Ω ψ) (v : ℝ) :=
  ∃ (f g : ∀ i, I i → ℝ) (S : ∀ i, Finset (I i × I i)) (F G : ∀ i, I i → D → ℝ)
      (ε : ι → ℝ) (K C : ℝ),
    0 ≤ C ∧ Tendsto ε (U : Filter ι) (𝓝 0) ∧
    (∀ᶠ i in (U : Filter ι), Mesh (B i) (S i) (f i) (g i) (w i) K ∧
      (∀ p ∈ S i, |B i p.1 p.2| ≤ C) ∧ 0 ≤ ε i ∧
      ∀ p ∈ S i, |bracket (f i) (g i) p - w i *
        (approxDiff (z i) (F i) p * approxDiff (z i) (G i) p)| ≤ ε i * w i) ∧
    (∀ a b, Tendsto (fun i => (P i).samples (F i) (G i) a b)
      (U : Filter ι) (𝓝 (prodLp e μ h h' a b))) ∧
    Tendsto (fun i => eval (B i) (f i) (g i)) (U : Filter ι) (𝓝 v)

theorem local_field (ho : IsOpen Ω) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in (U : Filter ι), ∀ j a b, |tensor (B i) (z i) j a b| ≤ L)
    (hp : ∀ φ, Test Ω φ → 0 ≤ q φ φ)
    (hc : ∀ φ ψ, ∀ (h : Test Ω φ) (h' : Test Ω ψ), Consistent e U P B z h h' (q φ ψ)) :
    ∃ A, OnRegion e μ Ω A q L := by
  obtain ⟨y,hs,hy,ht⟩ := representation P hL hb
  let A := fun x a b => y a b x
  have hi (a b : D) : Integrable (fun x => A x a b) μ :=
    (Lp.memLp (y a b)).integrable (by norm_num)
  have he (φ ψ : X → ℝ) (h : Test Ω φ) (h' : Test Ω ψ) :
      mixed e μ A φ ψ = q φ ψ := by
    obtain ⟨f,g,S,F,G,ε,K,C,hC,hε,hm,hv,hq⟩ := hc φ ψ h h'
    rw [← pairing_prodLp e y h h']
    exact tendsto_nhds_unique (ht f g S F G _ ε K C hC hε hm hv) hq
  refine ⟨A,hi,ae_all_iff.mpr fun a => ae_all_iff.mpr (hy a),?_,?_,he⟩
  · intro x a b
    dsimp only [A]
    rw [hs a b]
  exact ae_positive e ho hi fun φ h => (hp φ h).trans_eq (he φ φ h h).symm

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Glue the matrix densities obtained on a compact exhaustion.
The representing density is set to zero outside the open set. -/

open Filter MeasureTheory Module Set
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Ω Λ : Set X} {φ ψ : X → ℝ} [Fintype D] {A B : X → D → D → ℝ} {C C' : ℝ}
    {q : (X → ℝ) → (X → ℝ) → ℝ} {e : Basis D ℝ X}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Test.mono (h : Test Ω φ) (hs : Ω ⊆ Λ) : Test Λ φ := ⟨h.1,h.2.1,h.2.2.trans hs⟩

theorem OnRegion.agree (h : OnRegion e μ Ω A q C) (h' : OnRegion e μ Λ B q C')
    (ho : IsOpen Ω) (ho' : IsOpen Λ) : ∀ᵐ x ∂μ, x ∈ Ω ∩ Λ → A x = B x := by
  refine ae_unique e (ho.inter ho') h.integ h'.integ
    (Eventually.of_forall fun x _ => h.symm x) (Eventually.of_forall fun x _ => h'.symm x) ?_
  intro φ hφ
  have hu := hφ.mono inter_subset_left
  have hv := hφ.mono inter_subset_right
  exact (h.eval φ φ hu hu).trans (h'.eval φ φ hv hv).symm

omit [FiniteDimensional ℝ X] [IsFiniteMeasure μ] [BorelSpace X] in
theorem mixed_congr (h : ∀ᵐ x ∂μ, x ∈ Ω → A x = B x)
    (hφ : Test Ω φ) (ψ : X → ℝ) : mixed e μ A φ ψ = mixed e μ B φ ψ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases hn : x ∈ Ω
  · simp only [hx hn]
  have hz (a : D) : grad e φ x a = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => grad e φ y a) fun hs =>
      hn (hφ.2.2 (tsupport_fderiv_apply_subset ℝ (e a) hs))
  simp [hz]

structure Represents (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X)
    (A : X → D → D → ℝ) (q : (X → ℝ) → (X → ℝ) → ℝ) : Prop where
  measurable : ∀ i j, AEMeasurable (fun x => A x i j) μ
  bound : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂μ, x ∈ K → ∀ i j, |A x i j| ≤ C
  symm : ∀ x i j, A x i j = A x j i
  pos : ∀ᵐ x ∂μ, ∀ ξ, 0 ≤ quad (A x) ξ
  outside : ∀ x ∉ Ω, A x = 0
  eval : ∀ φ ψ, Test Ω φ → Test Ω ψ → mixed e μ A φ ψ = q φ ψ

theorem glue {U : ℕ → Set X} (ho : ∀ n, IsOpen (U n))
    (hm : Monotone U) (hu : Ω = ⋃ n, U n)
    (h : ∀ n, ∃ A C, OnRegion e μ (U n) A q C) :
    ∃ A, Represents e μ Ω A q := by
  choose M L hM using h
  let A : X → D → D → ℝ := fun x =>
    if h : ∃ n, x ∈ U n then M h.choose x else 0
  have hn (x : X) (hx : x ∉ Ω) : A x = 0 := by
    exact dite_eq_right fun h => hx (hu.symm ▸ mem_iUnion.mpr h)
  have he : ∀ᵐ x ∂μ, ∀ n, x ∈ U n → A x = M n x := by
    have ha : ∀ᵐ x ∂μ, ∀ i j, x ∈ U i ∩ U j → M i x = M j x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        (hM i).agree (hM j) (ho i) (ho j)
    filter_upwards [ha] with x hx
    intro n hnx
    have h' : ∃ i, x ∈ U i := ⟨n,hnx⟩
    exact (dite_eq_left h').trans (hx _ _ ⟨h'.choose_spec,hnx⟩)
  have hc (K : Set X) (hs : K ⊆ Ω) (hk : IsCompact K) : ∃ n, K ⊆ U n :=
    hk.elim_directed_cover U ho (hu ▸ hs) hm.directed_le
  refine ⟨A,?_,?_,?_,?_,hn,?_⟩
  · intro a b
    apply aemeasurable_of_tendsto_metrizable_ae' (fun n =>
      ((hM n).integ a b).aemeasurable.indicator (ho n).measurableSet)
    filter_upwards [he] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hΩ : x ∈ Ω
    · obtain ⟨n,hnx⟩ := mem_iUnion.mp (show x ∈ ⋃ n, U n from hu ▸ hΩ)
      filter_upwards [eventually_ge_atTop n] with i hi
      have hi' := hm hi hnx
      rw [indicator_of_mem hi',hx i hi']
    filter_upwards with n
    have hx' : x ∉ U n := fun h => hΩ (hu.symm ▸ mem_iUnion.mpr ⟨n,h⟩)
    rw [indicator_of_notMem hx',hn x hΩ]
    rfl
  · intro K hs hk
    obtain ⟨n,hnK⟩ := hc K hs hk
    refine ⟨L n,?_⟩
    filter_upwards [he,(hM n).bound] with x hx hb
    intro hxK
    rw [hx n (hnK hxK)]
    exact hb
  · intro x a b
    by_cases ht : ∃ n, x ∈ U n
    · dsimp only [A]
      rw [dite_eq_left ht]
      exact (hM _).symm x a b
    dsimp only [A]
    rw [dite_eq_right ht]
    rfl
  · filter_upwards [he,ae_all_iff.mpr fun n => (hM n).pos] with x hx hp
    by_cases ht : x ∈ Ω
    · obtain ⟨n,hnx⟩ := mem_iUnion.mp (show x ∈ ⋃ n, U n from hu ▸ ht)
      rw [hx n hnx]
      exact hp n hnx
    simp [hn x ht,quad]
  · intro φ ψ hφ hψ
    obtain ⟨n,hK⟩ := hc _ (union_subset hφ.2.2 hψ.2.2)
      (IsCompact.union hφ.2.1 hψ.2.1)
    have hf : Test (U n) φ := ⟨hφ.1,hφ.2.1,subset_union_left.trans hK⟩
    have hg : Test (U n) ψ := ⟨hψ.1,hψ.2.1,subset_union_right.trans hK⟩
    exact (mixed_congr (he.mono fun _ hx => hx n) hf ψ).trans ((hM n).eval φ ψ hf hg)

end AlternatingHeight.Heat.Effective

end

noncomputable section
open Finset Filter MeasureTheory Module
open scoped Classical Topology ContDiff
namespace AlternatingHeight.Heat.Effective

section
/-! First-order Taylor control for a smooth test with compact support.
On mesh squares the errors in the two-point products are cubic in
the mesh size, and the sampled products of gradients converge in L². -/

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set X}
  {φ ψ : X → ℝ} {C L r : ℝ}

structure Regular (φ : X → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  bound : ∀ x, ‖fderiv ℝ φ x‖ ≤ C
  lip : ∀ x y, |φ x - φ y| ≤ C * ‖x-y‖
  diff : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ C * ‖x-y‖
  taylor : ∀ x y, |φ x - φ y - fderiv ℝ φ x (x-y)| ≤ C * ‖x-y‖^2

theorem Test.regular (h : Test Ω φ) : ∃ C : ℝ, Regular φ C := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (by simp)
  obtain ⟨B,hb⟩ := hd.continuous.bounded_above_of_compact_support (h.2.1.fderiv ℝ)
  obtain ⟨A,ha⟩ := (hd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((h.2.1.fderiv ℝ).fderiv ℝ)
  let C := max A B
  have hc : 0 ≤ C := ((norm_nonneg _).trans (hb 0)).trans (le_max_right _ _)
  have h0 (x : X) := (hb x).trans (le_max_right A B)
  have h1 (x y : X) : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ C * ‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z) (fun z _ => (ha z).trans (le_max_left A B))
      (Set.mem_univ y) (Set.mem_univ x)
  have hf := h.1.differentiable (by simp)
  refine ⟨C,hc,h0,?_,h1,?_⟩
  · intro x y
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf z) (fun z _ => h0 z) (Set.mem_univ y) (Set.mem_univ x)
  intro x y
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  refine (convex_closedBall x ‖x-y‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) (fun z hz => (h1 z x).trans (mul_le_mul_of_nonneg_left ?_ hc))
    ?_ (Metric.mem_closedBall_self (norm_nonneg _))
  · simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  · rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]

theorem Test.grad (e : Basis D ℝ X) (h : Test Ω φ) (a : D) :
    Test Ω (fun x => Effective.grad e φ x a) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (by simp)
  exact ⟨hd.clm_apply contDiff_const,h.2.1.fderiv_apply ℝ (e a),
    (tsupport_fderiv_apply_subset ℝ (e a)).trans h.2.2⟩

theorem Regular.first (h : Regular φ C) (x y : X) :
    |fderiv ℝ φ x (x-y)| ≤ C * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ φ x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _))

theorem Regular.prod {B : ℝ} (hf : Regular φ C) (hg : Regular ψ B) (x y : X) :
    |(φ x - φ y) * (ψ x - ψ y) - fderiv ℝ φ x (x-y) * fderiv ℝ ψ x (x-y)| ≤
      2*C*B*‖x-y‖^3 := by
  have hc := hf.pos
  have hb := hg.pos
  rw [show (φ x - φ y) * (ψ x - ψ y) - fderiv ℝ φ x (x-y) * fderiv ℝ ψ x (x-y) =
      (φ x - φ y - fderiv ℝ φ x (x-y)) * (ψ x - ψ y) +
      fderiv ℝ φ x (x-y) * (ψ x - ψ y - fderiv ℝ ψ x (x-y)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul (hf.taylor x y) (hg.lip x y) (abs_nonneg _) (by positivity))
    (mul_le_mul (hf.first x y) (hg.taylor x y) (abs_nonneg _) (by positivity))).trans_eq
    (by ring)

section Samples

variable {I : Type*} [Fintype D] {e : Basis D ℝ X}
    {p : I → X} {z : I → D → ℝ} {S : Finset (I × I)}

def nodes (p : I → X) (φ : X → ℝ) := fun i => φ (p i)
def firstSamples (e : Basis D ℝ X) (p : I → X) (φ : X → ℝ) := fun i => grad e φ (p i)

structure Sites (e : Basis D ℝ X) (p : I → X) (z : I → D → ℝ) (S : Finset (I × I))
    (r L : ℝ) : Prop where
  pos : 0 < r
  close : ∀ t ∈ S, ‖p t.1 - p t.2‖ ≤ L*r
  coords : ∀ t ∈ S, p t.1 - p t.2 = r • ∑ a, (z t.1 a - z t.2 a) • e a

theorem Sites.diff (h : Sites e p z S r L) (φ : X → ℝ) {t : I × I} (ht : t ∈ S) :
    fderiv ℝ φ (p t.1) (p t.1 - p t.2) = r * approxDiff z (firstSamples e p φ) t := by
  rw [h.coords t ht]
  simp only [map_smul,map_sum,smul_eq_mul,approxDiff,firstSamples,grad]
  exact congrArg (r * ·) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem Sites.remainder {B : ℝ} (h : Sites e p z S r L) (hf : Regular φ C) (hg : Regular ψ B)
    {t : I × I} (ht : t ∈ S) :
    |bracket (nodes p φ) (nodes p ψ) t - r^2 *
      (approxDiff z (firstSamples e p φ) t * approxDiff z (firstSamples e p ψ) t)| ≤
      (2*C*B*L^3*r) * r^2 := by
  have hc := hf.pos
  have hb := hg.pos
  have hh := (hf.prod hg (p t.1) (p t.2)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.close t ht) 3)
      (by positivity))
  rw [h.diff φ ht,h.diff ψ ht,mul_mul_mul_comm r _ r,← sq] at hh
  exact hh.trans_eq (by ring)

end Samples

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ι : Type*} {U : Ultrafilter ι} {I : ι → Type*} [∀ i, Fintype (I i)]
    {r : ι → ℝ} {P : ∀ i, Cells μ (I i) (r i ^ 2)} {p : ∀ i, I i → X}
    {B : ∀ i, I i → I i → ℝ} {z : ∀ i, I i → D → ℝ} {e : Basis D ℝ X} {K v : ℝ}

def Filled (Ω : Set X) {I : Type*} [Fintype I] {w : ℝ} (P : Cells μ I w) (p : I → X)
    (R : ℝ) : Prop :=
  ∀ᵐ x ∂μ, (∀ j, x ∈ P.cell j → ‖p j - x‖ ≤ R) ∧ (x ∈ Ω → ∃ j, x ∈ P.cell j)

theorem samples_limit (h : Test Ω φ) (h' : Test Ω ψ) (a b : D)
    (he : Tendsto r (U : Filter ι) (𝓝 0))
    (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ L*r i ∧ Filled Ω (P i) (p i) (L*r i)) :
    Tendsto (fun i => (P i).samples (firstSamples e (p i) φ) (firstSamples e (p i) ψ) a b)
      (U : Filter ι) (𝓝 (prodLp e μ h h' a b)) := by
  let d := fun x => grad e φ x a * grad e ψ x b
  have hd : Test Ω d := (h.grad e a).mul (h'.grad e b).1
  obtain ⟨Z,hZ⟩ := hd.regular
  have hz := (he.const_mul L).const_mul Z
  simp only [mul_zero] at hz
  apply step_tendsto hz
  filter_upwards [hp] with i hi
  refine ⟨mul_nonneg hZ.pos hi.1,?_⟩
  have ha : ∀ᵐ x ∂μ, prodLp e μ h h' a b x = d x := (prod_mem e h h' a b).coeFn_toLp
  filter_upwards [hi.2,ha] with x hx he'
  rw [he']
  constructor
  · intro j hj
    exact (hZ.lip (p i j) x).trans (mul_le_mul_of_nonneg_left (hx.1 j hj) hZ.pos)
  intro hn
  have h0 : d x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
    (not_exists.mpr hn) (hx.2 (hd.2.2 hm))
  rw [h0,abs_zero]
  exact mul_nonneg hZ.pos hi.1

variable [Fintype D]

theorem smooth_consistent (h : Test Ω φ) (h' : Test Ω ψ) {S : ∀ i, Finset (I i × I i)}
    (he : Tendsto r (U : Filter ι) (𝓝 0)) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in (U : Filter ι), Filled Ω (P i) (p i) (L*r i))
    (hz : ∀ᶠ i in (U : Filter ι), Sites e (p i) (z i) (S i) (r i) L)
    (hm : ∀ᶠ i in (U : Filter ι), Mesh (B i) (S i) (nodes (p i) φ) (nodes (p i) ψ) (r i ^ 2) K)
    (hb : ∀ᶠ i in (U : Filter ι), ∀ t ∈ S i, |B i t.1 t.2| ≤ C)
    (hv : Tendsto (fun i => eval (B i) (nodes (p i) φ) (nodes (p i) ψ)) (U : Filter ι) (𝓝 v)) :
    Consistent e U P B z h h' v := by
  obtain ⟨M,hM⟩ := h.regular
  obtain ⟨N,hN⟩ := h'.regular
  refine ⟨fun i => nodes (p i) φ,fun i => nodes (p i) ψ,S,fun i => firstSamples e (p i) φ,
    fun i => firstSamples e (p i) ψ,fun i => 2*M*N*L^3*r i,K,C,hC,?_,?_,?_,hv⟩
  · simpa only [mul_zero] using he.const_mul (2*M*N*L^3)
  · filter_upwards [hz,hm,hb] with i hs hm' hb'
    have := hM.pos
    have := hN.pos
    have := hs.pos
    exact ⟨hm',hb',by positivity,fun _ ht => hs.remainder hM hN ht⟩
  intro a b
  exact samples_limit h h' a b he ((hp.and hz).mono fun _ hx =>
    ⟨mul_nonneg hL hx.2.pos.le,hx.1⟩)
end

section
/-! Determinants realize all test vectors. For one component g choose
a cutoff χ that is one on supp g and let a be half of the coordinate.
The brackets [χa,g] and [ga,χ] add to twice χg∇a, with no need to
control the derivative of χ on the edge of the support. -/

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {f g : X → ℝ} (e : Basis D ℝ X)

def wedge (f g : X → ℝ) (x : X) (a : D) :=
  g x * grad e f x a - f x * grad e g x a

def VectorTest (Ω : Set X) (V : X → D → ℝ) := ∀ a, Test Ω fun x => V x a

theorem Test.add (h : Test Ω f) (k : Test Ω g) : Test Ω (f+g) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,(closure_mono (Function.support_add f g)).trans (by rw [closure_union]; exact Set.union_subset h.2.2 k.2.2)⟩

theorem Test.sub (h : Test Ω f) (k : Test Ω g) : Test Ω (f-g) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,(closure_mono (Function.support_sub f g)).trans (by rw [closure_union]; exact Set.union_subset h.2.2 k.2.2)⟩

theorem wedge_test (h : Test Ω f) (k : Test Ω g) : VectorTest Ω (wedge e f g) :=
  fun a => (k.mul (h.grad e a).1).sub (h.mul (k.grad e a).1)

theorem grad_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) (a : D) :
    grad e (f*g) x a = f x * grad e g x a + g x * grad e f x a := by
  simp only [grad, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, smul_apply, smul_eq_mul]

theorem wedge_add (hf : Test Ω f) (hg : Test Ω g) (a : X →L[ℝ] ℝ) (x : X) (i : D) :
    wedge e (f * a) g x i + wedge e (g * a) f x i = 2 * f x * g x * a (e i) := by
  simp only [wedge,grad_mul e hf.1 a.contDiff,grad_mul e hg.1 a.contDiff,Pi.mul_apply]
  rw [show grad e a x i = a (e i) by rw [grad,a.fderiv]]
  ring

variable [FiniteDimensional ℝ X]

theorem cutoff {K : Set X} (ho : IsOpen Ω) (hk : IsCompact K) (hK : K ⊆ Ω) :
    ∃ f : X → ℝ, Test Ω f ∧ (∀ x ∈ K, f x = 1) ∧ ∀ x, f x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨U,hu,hku,hU,hc⟩ := exists_open_between_and_isCompact_closure hk ho hK
  obtain ⟨f,hd,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hu hk.isClosed hku
  refine ⟨f,⟨hd,?_,?_⟩,fun _ hx => (h1 _).mp hx,fun x => hr (Set.mem_range_self x)⟩
  · rwa [hasCompactSupport_def,hs]
  · rw [tsupport,hs]
    exact hU

theorem Test.cut (ho : IsOpen Ω) (h : Test Ω g) :
    ∃ f : X → ℝ, Test Ω f ∧ ∀ x, f x * g x = g x := by
  obtain ⟨f,hf,h1,-⟩ := cutoff ho h.2.1 h.2.2
  refine ⟨f,hf,fun x => ?_⟩
  by_cases hx : g x = 0
  · simp [hx]
  rw [h1 _ (subset_tsupport _ hx),one_mul]

variable [Fintype D]

theorem wedges_span {V : X → D → ℝ} (ho : IsOpen Ω) (hv : VectorTest Ω V) :
    ∃ F G : D ⊕ D → X → ℝ, (∀ a, Test Ω (F a)) ∧ (∀ a, Test Ω (G a)) ∧
      ∀ x, ∑ i, wedge e (F i) (G i) x = V x := by
  choose χ hc h1 using fun a => (hv a).cut ho
  let a (i : D) := (e.constr ℝ (fun j => if j = i then (1:ℝ)/2 else 0)).toContinuousLinearMap
  have ha (i j : D) : a i (e j) = if j = i then (1:ℝ)/2 else 0 :=
    e.constr_basis ℝ _ _
  let g (i : D) := fun x => V x i
  let F := Sum.elim (fun i => χ i * (a i : X → ℝ)) (fun i => g i * (a i : X → ℝ))
  refine ⟨F, Sum.elim g χ,?_,?_,?_⟩
  · rintro (i|i)
    · exact (hc i).mul (a i).contDiff
    · exact (hv i).mul (a i).contDiff
  · rintro (i|i)
    · exact hv i
    · exact hc i
  intro x
  funext j
  rw [Fintype.sum_sum_type,← sum_add_distrib,Finset.sum_apply]
  refine (sum_congr rfl fun i _ => wedge_add e (hc i) (hv i) (a i) x j).trans ?_
  simp only [ha,mul_ite,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true]
  linarith only [h1 j x]
end

end AlternatingHeight.Heat.Effective
