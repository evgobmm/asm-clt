module

public import ASMCLT.Heat.SpatialCoarseDeriv

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard

section
/-! Product estimates for the cutoff convolution in terms of the fine field. -/

open Moves Descend Edge SpatialKernel

variable {n N M : ℕ} {W : ASM n} {K : Set Plane} {B E C L α ε δ : ℝ}
  {u : Edge (Board (sites n) W) → ℝ} {χ : Plane → ℝ} {z : Plane}
local notation "V" => Board (sites n) W

def coarseMismatch (K : Set Plane) (N : ℕ) (α : ℝ) (u : Edge V → ℝ) (f : Plane → ℝ) (x : V) :=
  (fine u x f - coarse K N α u x f)^2

theorem smooth_error (hf : |χ z| ≤ 1) (x : V) (p : Lattice) :
    (χ z * label u x p - smooth K M N α χ u x z)^2 ≤
      2 * (convolve M u x z - label u x p)^2 + 2 * coarseMismatch K N α u (kernel M z) x := by
  change (χ z * label u x p - χ z * filtered K M N α u x z)^2 ≤
    2 * (convolve M u x z - label u x p)^2 +
      2 * (convolve M u x z - filtered K M N α u x z)^2
  rw [← mul_sub,mul_pow]
  have ha : (χ z)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hf 2
  apply (mul_le_of_le_one_left (sq_nonneg _) ha).trans
  linarith only [sq_nonneg (label u x p + filtered K M N α u x z - 2*convolve M u x z)]

private theorem square_add {a b t : ℝ} (ht : 0 ≤ t) (h : t ≤ a+b) :
    t^2 ≤ 2*a^2+2*b^2 :=
  (pow_le_pow_left₀ ht h 2).trans (by linarith only [sq_nonneg (a-b)])

private theorem filtered_grad (x : V) (z : Plane) :
    ‖fderiv ℝ (filtered K M N α u x) z‖^2 ≤
      2*‖fderiv ℝ (convolve M u x) z‖^2 +
      4*(coarseMismatch K N α u (stepKernel M z ex) x +
        coarseMismatch K N α u (stepKernel M z ey) x) := by
  let F := fderiv ℝ (convolve M u x) z
  let G := fderiv ℝ (filtered K M N α u x) z
  have h : ‖G‖ ≤ ‖F‖ + ‖F-G‖ := by simpa using norm_sub_le F (F-G)
  have hg := gradient_sq (F-G)
  simp only [sub_apply,F,G,convolve_fine_step,filtered_step] at hg
  unfold coarseMismatch
  have he := square_add (norm_nonneg _) h
  unfold F G at he
  linarith only [hg,he]

theorem smooth_grad (hf : DifferentiableAt ℝ χ z) (hv : |χ z| ≤ 1)
    (hL : ‖fderiv ℝ χ z‖ ≤ L) (x : V) (hb : |filtered K M N α u x z| ≤ 2*B) :
    ‖fderiv ℝ (smooth K M N α χ u x) z‖^2 ≤
      4*‖fderiv ℝ (convolve M u x) z‖^2 +
      8*(coarseMismatch K N α u (stepKernel M z ex) x +
        coarseMismatch K N α u (stepKernel M z ey) x) + 2*(2*B*L)^2 := by
  let U := filtered K M N α u x
  have hm : ‖fderiv ℝ (smooth K M N α χ u x) z‖ ≤
      ‖fderiv ℝ U z‖ + 2*B*L := by
    change ‖fderiv ℝ (fun y => χ y * U y) z‖ ≤ _
    rw [fderiv_fun_mul hf (filtered_diff x z)]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hv)
      (mul_le_mul hb hL (norm_nonneg _) ((abs_nonneg _).trans hb))
  apply (square_add (norm_nonneg _) hm).trans
  unfold U
  linarith only [filtered_grad (K := K) (M := M) (N := N) (u := u) (α := α) x z]

theorem smooth_outside (hz : z ∉ tsupport χ) (x : V) :
    fderiv ℝ (smooth K M N α χ u x) z = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hz
  apply closure_minimal _ (isClosed_tsupport χ) (tsupport_fderiv_subset ℝ h)
  intro y hy
  exact subset_tsupport χ (left_ne_zero_of_mul hy)
end

section
/-! Mesh sums are needed only where the cutoff can be nonzero. -/

open Moves Descend Edge SpatialKernel

variable {n N M : ℕ} {W : ASM n} {K : Set Plane} {B E C L α ε δ : ℝ}
  {u : Edge (Board (sites n) W) → ℝ} {χ : Plane → ℝ} {z : Plane}
local notation "V" => Board (sites n) W

private theorem mesh_pass {T : Finset Lattice} (hn : 0 < n) (hT : T ⊆ sites n)
    {F G : Lattice → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : ∀ p ∈ sites n, p ∉ T → F p = 0)
    (h : ∀ p ∈ T, F p ≤ a * G p + b)
    (hh : (∑ p ∈ T, G p) / (n:ℝ)^2 ≤ C) :
    (∑ p ∈ sites n, F p)/(n:ℝ)^2 ≤ a*C + b := by
  rw [← sum_subset hT h0,div_le_iff₀ (by positivity)]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,add_mul,mul_assoc,mul_comm _ b]
  exact add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hh) ha)
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hT)).trans
      (Outer.card_sites_le n)) hb)

theorem approx_pass (hn : 0 < n) (he : 0 < ε) (hf : ∀ z, |χ z| ≤ 1)
    (h : ∀ z ∈ tsupport χ, (𝔼 x, coarseMismatch K N α u (kernel M z) x) ≤ ε/4)
    (hh : (∑ p ∈ meshRegion n (tsupport χ),
      𝔼 x, (convolve M u x (meshPoint n p) - label u x p)^2)/(n:ℝ)^2 ≤ ε/4) :
    (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p)*label u x p -
      smooth K M N α χ u x (meshPoint n p))^2)/(n:ℝ)^2 ≤ ε := by
  refine le_trans (mesh_pass hn (filter_subset _ _) (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 ≤ 2*(ε/4) by positivity) ?_ ?_ hh) (by linarith)
  · intro p hp hu
    have hz : meshPoint n p ∉ tsupport χ := fun h => hu (mem_filter.mpr ⟨hp,h⟩)
    simp [smooth,image_eq_zero_of_notMem_tsupport hz]
  intro p hp
  have he := expect_le_expect (s := univ) fun x _ =>
    smooth_error (K := K) (N := N) (α := α) (u := u) (M := M) (hf (meshPoint n p)) x p
  rw [expect_add_distrib,← mul_expect,← mul_expect] at he
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h _ (mem_filter.mp hp).2) (by norm_num)))

theorem gradient_pass (hn : 0 < n) (hd : Differentiable ℝ χ) (hf : ∀ z, |χ z| ≤ 1)
    (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L) (hb : ∀ x z, |filtered K M N α u x z| ≤ 2*B)
    (h : ∀ z ∈ tsupport χ, ∀ d, UnitDir d →
      (𝔼 x, coarseMismatch K N α u (stepKernel M z d) x) ≤ 1)
    (hh : (∑ p ∈ meshRegion n (tsupport χ),
      𝔼 x, ‖fderiv ℝ (convolve M u x) (meshPoint n p)‖^2)/(n:ℝ)^2 ≤ C) :
    (∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (smooth K M N α χ u x) (meshPoint n p)‖^2) /
      (n:ℝ)^2 ≤ 4*C + (16 + 2*(2*B*L)^2) := by
  refine mesh_pass hn (filter_subset _ _) (by norm_num) (by positivity) ?_ ?_ hh
  · intro p hp hu
    have hz : meshPoint n p ∉ tsupport χ := fun h => hu (mem_filter.mpr ⟨hp,h⟩)
    simp [smooth_outside hz]
  intro p hp
  have hz := (mem_filter.mp hp).2
  have h' := expect_le_expect (s := univ) fun x _ =>
    smooth_grad (hd (meshPoint n p)) (hf _) (hL _) x (hb x _)
  simp only [expect_add_distrib,← mul_expect,Fintype.expect_const] at h'
  linarith only [h',h _ hz ex (.inl rfl),h _ hz ey (.inr (.inl rfl))]
end

section
/-! The coarse smoothing inherits the spatial gradient and approximation
estimates for fine labels. The comparison is uniform in the center
and also applies to both spatial derivatives of the bump. -/

open Moves Descend Edge SpatialKernel

variable {n N M : ℕ} {W : ASM n} {K : Set Plane} {B E C L α ε δ : ℝ}
  {u : Edge (Board (sites n) W) → ℝ} {χ : Plane → ℝ} {z : Plane}
local notation "V" => Board (sites n) W

theorem GoodThreshold.kernel_mismatch (ha : GoodThreshold K α)
    (hk : IsCompact K) (hd : K ⊆ liquid) (hB : 0 ≤ B) (he : 0 ≤ E)
    (W : ∀ n, ASM n) (hε : 0 < ε) (hM : 0 < M)
    (hδ : cthickening δ (tsupport χ) ⊆ K) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ n in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ,
      (∀ e, |u e| ≤ B) → markedEnergy u ≤ E → 1/(N:ℝ) + 1/(M:ℝ) ≤ δ →
      ∀ z ∈ tsupport χ,
        (𝔼 x, coarseMismatch K N α u (kernel M z) x) ≤ ε/4 ∧
        ∀ d, UnitDir d → (𝔼 x, coarseMismatch K N α u (stepKernel M z d) x) ≤ 1 := by
  obtain ⟨L,hL⟩ := rho_regular M
  obtain ⟨C,hC⟩ := (rho_smooth M).continuous.bounded_above_of_compact_support (rho_compact M)
  have ht := le_trans hL.pos (le_max_left L C)
  filter_upwards [ha.coarse_fine hk hd hB he ht W (show 0 < ε/4 by positivity),
    ha.coarse_fine hk hd hB he hL.pos W one_pos] with N h₁ h₂
  filter_upwards [h₁,h₂] with n hn hn'
  intro u hu hv hr z hz
  constructor
  · apply hn u hu hv (kernel M z)
    · intro x
      rw [kernel,← Real.norm_eq_abs]
      exact (hC _).trans (le_max_right _ _)
    · intro x y
      rw [dist_eq_norm]
      exact ((kernel_regular hL z).lip x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact fun _ hx => kernel_room hM hr hδ hz (subset_tsupport _ hx)
  intro d h
  exact hn' u hu hv (stepKernel M z d) (stepKernel_bound h hL z)
    (stepKernel_lip h hL z) (fun _ hx => kernel_room hM hr hδ hz (stepKernel_mem d hx))

theorem GoodThreshold.smooth_mesh (ha : GoodThreshold K α) (hk : IsCompact K)
    (hd : K ⊆ liquid) (hf : Effective.Test (_root_.interior K) χ)
    (hf' : ∀ z, |χ z| ≤ 1) (hB : 0 ≤ B) (he : 0 ≤ E) (W : ∀ n, ASM n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ᶠ n in atTop,
      ∀ u : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |u e| ≤ B) → markedEnergy u ≤ E →
      let J := smooth K M N α χ u
      ((∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 ≤ D) ∧
      (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label u x p - J x (meshPoint n p))^2) /
        (n:ℝ)^2 ≤ ε := by
  have hc : IsCompact (tsupport χ) := hf.2.1
  have hu := (hf.2.2.trans interior_subset).trans hd
  obtain ⟨δ,hδ,hK⟩ := hc.exists_cthickening_subset_open isOpen_interior hf.2.2
  obtain ⟨C,hC,hg⟩ := mesh_gradient hc hu hB he
  obtain ⟨L,hL⟩ := hf.regular
  refine ⟨4*C + (16 + 2*(2*B*L)^2),by positivity,fun ε hε => ?_⟩
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const (half_pos hδ)
  filter_upwards [eventually_gt_atTop 0,hg,ht,approximate hc hu hB he
    (show 0 < ε/4 by positivity)] with M hM hgM hδM hfM
  filter_upwards [eventually_gt_atTop 0,ht,kernel_sum hM,
    ha.kernel_mismatch hk hd hB he W hε hM (hK.trans interior_subset)] with N hN hδN hm hN'
  filter_upwards [eventually_gt_atTop 0,hgM,hfM,hN'] with n hn hg' ha' hl
  intro u hb hE
  have hv := hl u hb hE (by linarith only [hδM,hδN])
  exact ⟨gradient_pass hn (hf.1.differentiable (by simp)) hf' hL.bound
      (filtered_bound hn hN ha.1 hB hb hm) (fun z hz => (hv z hz).2) (hg' _ u hb hE),
    approx_pass hn hε hf' (fun z hz => (hv z hz).1) (ha' _ u hb hE)⟩
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Approximation by smooth spatial tests with regularized board coefficients. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge

variable {Ω K : Set Plane} {α B : ℝ} {χ : Plane → ℝ}

theorem GoodThreshold.approximate (ha : GoodThreshold K α) (hk : IsCompact K) (hd : K ⊆ liquid)
    (hf : Effective.Test (_root_.interior K) χ) (hf' : ∀ z, |χ z| ≤ 1) (hΩ : tsupport χ ⊆ Ω)
    (hB : 0 ≤ B) (W : ∀ n, ASM n) (q : ∀ n, Edge (Board (sites n) (W n)) → ℝ)
    (hq : ∀ n e, |q n e| ≤ B) (he : ∀ n, markedEnergy (q n) ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (I : Type) (_ : Fintype I) (g : I → Plane → ℝ)
        (H : I → ∀ n, Board (sites n) (W n) → ℝ) (L : ℝ),
      (∀ i, Effective.Test K (g i)) ∧ (∀ i, Effective.Test Ω (g i)) ∧
      ∀ᶠ n : ℕ in atTop, (∀ i x, |H i n x| ≤ L) ∧
        (∀ i x, |(Board.rank (sites n) (W n)).graph.A (diffusive n) (H i n) x| ≤ L) ∧
        let J := fun x => ∑ i, H i n x • g i
        (∀ x z, |J x z| ≤ 2*B) ∧
        (𝔼 x, ∑ p ∈ sites n, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 +
          normalizer (sites n) (W n) * ∑ p ∈ sites n,
            (Board.rank (sites n) (W n)).graph.energy (fun x => J x (meshPoint n p)) ≤ D ∧
        (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label (q n) x p - J x (meshPoint n p))^2)/
          (n:ℝ)^2 ≤ δ := by
  exact ha.approximate_of hk hd hf hf' hΩ hB W q hq he
    (ha.smooth_mesh hk hd hf hf' hB hB W)

end AlternatingHeight.Heat.SpatialBoard
