module

public import ASMCLT.Heat.LiftNet

@[expose] public section

noncomputable section
/-! At a fixed scale, the directional cost integrated over a compact is
bounded by the marked energy on the enlarged compact. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves

variable {n M D : ℕ} {K U : Set Plane} {W : ASM n} {δ : ℝ}

def charge (M D : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) : ℝ :=
  𝔼 x, localExpense (kernel M z) d D u x

theorem charge_nonneg (M D : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ)
    (z : Plane) : 0 ≤ charge M D d u z :=
  expect_nonneg fun _ _ => localExpense_nonneg (kernel_nonneg M z) _

theorem charge_eq (M D : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :
    charge M D d u z =
      ∑ p ∈ sites n, kernel M z (meshPoint n p) * (𝔼 x, Descend.expense u p (p+d) D x) := by
  simp only [charge,localExpense,expect_sum_comm,← mul_expect]

theorem kernel_continuous_left (M : ℕ) (p : Plane) : Continuous fun z => kernel M z p :=
  (rho_smooth M).continuous.comp (continuous_id.sub continuous_const)

theorem charge_continuous (M D : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) :
    Continuous (charge M D d u) := by
  rw [show charge M D d u = _ from funext (charge_eq M D d u)]
  exact continuous_finsetSum _ fun _ _ => (kernel_continuous_left ..).mul continuous_const

theorem kernel_integral_le (hM : 0 < M) (p : Plane) (K : Set Plane) :
    (∫ z in K, kernel M z p) ≤ 1 := by
  simp_rw [kernel_symm M _ p]
  exact (setIntegral_le_integral
    ((kernel_smooth M p).continuous.integrable_of_hasCompactSupport (kernel_compact hM p))
    (Eventually.of_forall (kernel_nonneg M p))).trans_eq (kernel_mass M p)

theorem integral_charge (hk : IsCompact K) (hM : 0 < M)
    (hs : ∀ z ∈ K, tsupport (kernel M z) ⊆ U)
    (D : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) :
    (∫ z in K, charge M D d u z) ≤
      ∑ p ∈ Edge.meshRegion n U, 𝔼 x, Descend.expense u p (p+d) D x := by
  simp_rw [charge_eq]
  rw [integral_finsetSum _ fun _ _ => ((kernel_continuous_left M _).continuousOn.integrableOn_compact hk).mul_const _,
    Edge.meshRegion,sum_filter]
  refine sum_le_sum fun p _ => ?_
  split
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (expect_nonneg fun _ _ => Descend.expense_nonneg ..)
      (kernel_integral_le hM _ _)
  next hp =>
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    rw [image_eq_zero_of_notMem_tsupport (show meshPoint n p ∉ tsupport (kernel M z)
      from fun h => hp (hs z hz h)),zero_mul]
    rfl

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! Smooth board fields given by the convolution of singleton labels. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ContDiff

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves

variable {n M : ℕ} {W : ASM n}

def convolve (M : ℕ) (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W)
    (z : Plane) : ℝ :=
  (∑ p ∈ sites n, rho M (z-meshPoint n p) * label u x p) / (n:ℝ)^2

theorem convolve_smooth (M : ℕ) (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W) :
    ContDiff ℝ ∞ (convolve M u x) := by
  unfold convolve
  refine ContDiff.div_const (ContDiff.sum fun p _ => ?_) _
  exact ((rho_smooth M).comp (contDiff_id.sub contDiff_const)).mul contDiff_const

theorem convolve_deriv (M : ℕ) (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W)
    (z v : Plane) :
    fderiv ℝ (convolve M u x) z v =
      (∑ p ∈ sites n, fderiv ℝ (rho M) (z-meshPoint n p) v * label u x p) / (n:ℝ)^2 := by
  have h (p) : DifferentiableAt ℝ (fun y => rho M (y-meshPoint n p)) z :=
    (differentiableAt_comp_sub _).mpr ((rho_smooth M).differentiable (by simp) _)
  have ht (p) (_ : p ∈ sites n) := (h p).mul_const (label u x p)
  unfold convolve
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (DifferentiableAt.fun_sum ht),fderiv_fun_sum ht,
    smul_apply,_root_.sum_apply,smul_eq_mul,mul_comm]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [fderiv_mul_const (h p),fderiv_comp_sub,smul_apply,smul_eq_mul,mul_comm]

theorem convolve_step (M : ℕ) (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W)
    (z : Plane) (d : Lattice) :
    fderiv ℝ (convolve M u x) z (stepVector d) = -derivAverage (kernel M z) d u x := by
  simp only [convolve_deriv,derivAverage,kernel_deriv,neg_mul,sum_neg_distrib,neg_div,neg_neg]

theorem gradient_sq (L : Plane →L[ℝ] ℝ) :
    ‖L‖^2 ≤ 2 * ((L (stepVector ex))^2 + (L (stepVector ey))^2) := by
  have h : ‖L‖ ≤ |L (stepVector ex)| + |L (stepVector ey)| := by
    apply L.opNorm_le_bound (by positivity)
    intro z
    have he : z = z.1 • stepVector ex + z.2 • stepVector ey := by
      ext <;> simp [stepVector,ex,ey]
    rw [congrArg L he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs,
      add_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,mul_comm |z.1|,mul_comm |z.2|]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  have ha := sq_nonneg (|L (stepVector ex)| - |L (stepVector ey)|)
  rw [sub_sq,sq_abs,sq_abs] at ha
  rw [add_sq,sq_abs,sq_abs]
  linarith only [ha]

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! Dominated convergence removes the kernel-dependent error. The
dominating function may depend on the smoothing scale and label bound. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves

variable {n M D : ℕ} {K : Set Plane} {W : ASM n} {δ A B : ℝ} {d : Lattice}

def directional (M : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :=
  𝔼 x, derivAverage (kernel M z) d u x ^ 2

theorem directional_eq (M : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :
    directional M d u z = 𝔼 x, (fderiv ℝ (convolve M u x) z (stepVector d)) ^ 2 := by
  simp only [directional,convolve_step,neg_sq]

theorem directional_continuous (M : ℕ) (d : Lattice) (u : Edge (Board (sites n) W) → ℝ) :
    Continuous (directional M d u) := by
  rw [show directional M d u = _ from funext (directional_eq M d u)]
  simp only [expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun x _ =>
    (((convolve_smooth M u x).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).div_const _

def surplus (M D : ℕ) (d : Lattice) (A : ℝ) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :=
  max (directional M d u z - A * charge M D d u z) 0

theorem surplus_continuous (M D : ℕ) (d : Lattice) (A : ℝ)
    (u : Edge (Board (sites n) W) → ℝ) :
    Continuous (surplus M D d A u) :=
  ((directional_continuous ..).sub (continuous_const.mul
    (charge_continuous ..))).max continuous_const

private theorem domination {L : ℝ} (hL : Effective.Regular (rho M) L)
    (u : Edge (Board (sites n) W) → ℝ) (hu : ∀ e, |u e| ≤ B)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hd : UnitDir d) (D : ℕ) (z : Plane) :
    ‖surplus M D d A u z‖ ≤ (L*B)^2 := by
  rw [surplus,Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
  refine max_le ((sub_le_self _ (mul_nonneg hA (charge_nonneg ..))).trans ?_) (sq_nonneg _)
  unfold directional
  apply le_trans _ (Fintype.expect_const (ι := Board (sites n) W) ((L*B)^2)).le
  apply expect_le_expect
  intro x _
  by_cases hn : 0 < n
  · have h := derivAverage_bound hn (kernel_regular hL z) hd hB hu x
    exact (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) h _)
  obtain rfl : n = 0 := by omega
  simp [derivAverage,sq_nonneg]

theorem integral_surplus (hk : IsCompact K) (hB : 0 ≤ B) (hA : 0 ≤ A) (hd : UnitDir d)
    (he : ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      directional M d u z ≤ A * charge M (n/D) d u z + ε)
    (P : ∀ n, ASM n) (q : ∀ n, Edge (Board (sites n) (P n)) → ℝ)
    (hq : ∀ n e, |q n e| ≤ B) :
    Tendsto (fun n => ∫ z in K, surplus M (n/D) d A (q n) z) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := rho_regular M
  have hz : (∫ _z in K, (0:ℝ)) = 0 := by simp
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun _ => (L*B)^2)
  · exact fun n => (surplus_continuous ..).aestronglyMeasurable
  · exact integrableOn_const hk.measure_lt_top.ne
  · exact fun n => Eventually.of_forall (domination hL (q n) (hq n) hB hA hd _)
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he z hz _ (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero,surplus,abs_of_nonneg (le_max_right ..)]
  exact max_lt (by linarith only [hn (P n) (q n) (hq n),hε]) hε

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! A spatial gradient estimate which is uniform as the kernel shrinks. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves SpatialBoard

variable {K U : Set Plane} {n M D : ℕ} {W : ASM n} {A B H : ℝ} {d : Lattice}

theorem energy_nonneg (u : Edge (Board (sites n) W) → ℝ) : 0 ≤ markedEnergy u := by
  let R := Board.rank (sites n) W
  have hn : 0 ≤ Edge.normalizer (sites n) W := by unfold Edge.normalizer; positivity
  exact mul_nonneg hn (R.graph.form_nonneg _ _ (fun i => (R.coeff_pos i).le) u)

private theorem uniform_surplus (hk : IsCompact K) (hB : 0 ≤ B) (hA : 0 ≤ A) (hd : UnitDir d)
    (he : ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      directional M d u z ≤ A * charge M (n/D) d u z + ε) :
    ∀ᶠ n in atTop, ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      (∫ z in K, surplus M (n/D) d A u z) ≤ 1 := by
  let R {n} {W : ASM n} (u : Edge (Board (sites n) W) → ℝ) :=
    (∫ z in K, surplus M (n/D) d A u z) ≤ 1
  have hs (n : ℕ) : ∃ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ),
      (∀ e, |u e| ≤ B) ∧ (R u → ∀ (V : ASM n) (q : Edge (Board (sites n) V) → ℝ),
        (∀ e, |q e| ≤ B) → R q) := by
    by_cases h : ∀ (V : ASM n) (q : Edge (Board (sites n) V) → ℝ), (∀ e, |q e| ≤ B) → R q
    · exact ⟨Classical.choice inferInstance,fun _ => 0,fun _ => abs_zero.le.trans hB,fun _ => h⟩
    push Not at h
    obtain ⟨V,q,hq,hh⟩ := h
    exact ⟨V,q,hq,fun h' => (hh h').elim⟩
  choose P q hq hr using hs
  exact ((integral_surplus hk hB hA hd he P q hq).eventually_lt_const one_pos).mono
    fun n hn => hr n hn.le

private theorem directional_le (hk : IsCompact K) (hA : 0 ≤ A) (hM : 0 < M)
    (hs : ∀ z ∈ K, tsupport (kernel M z) ⊆ U)
    (u : Edge (Board (sites n) W) → ℝ)
    (hc : (∑ p ∈ Edge.meshRegion n U, 𝔼 x, Descend.expense u p (p+d) D x) ≤
      2^27 * markedEnergy u + 1)
    (he : (∫ z in K, surplus M D d A u z) ≤ 1) :
    (∫ z in K, directional M d u z) ≤ A * (2^27 * markedEnergy u + 1) + 1 := by
  have hi := (charge_continuous M D d u).continuousOn.integrableOn_compact (μ := volume) hk
  have hj := (surplus_continuous M D d A u).continuousOn.integrableOn_compact (μ := volume) hk
  refine (integral_mono ((directional_continuous M d u).continuousOn.integrableOn_compact hk)
    ((hi.const_mul A).add hj) ?_).trans ?_
  · intro z
    exact sub_le_iff_le_add'.mp (le_max_left _ 0)
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul A) hj,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((integral_charge hk hM hs D d u).trans hc) hA) he

theorem total_gradient (hk : IsCompact K) (M : ℕ) (u : Edge (Board (sites n) W) → ℝ)
    (hx : (∫ z in K, directional M ex u z) ≤ H)
    (hy : (∫ z in K, directional M ey u z) ≤ H) :
    (∫ z in K, 𝔼 x, ‖fderiv ℝ (convolve M u x) z‖^2) ≤ 4 * H := by
  have hi := (directional_continuous M ex u).continuousOn.integrableOn_compact (μ := volume) hk
  have hj := (directional_continuous M ey u).continuousOn.integrableOn_compact (μ := volume) hk
  have hs : Continuous (fun z => 𝔼 x, ‖fderiv ℝ (convolve M u x) z‖^2) := by
    simp only [expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun x _ =>
      ((convolve_smooth M u x).continuous_fderiv (by simp)).norm.pow 2).div_const _
  refine (integral_mono (hs.continuousOn.integrableOn_compact hk)
    ((hi.add hj).const_mul 2) ?_).trans ?_
  · intro z
    change _ ≤ 2 * (directional M ex u z + directional M ey u z)
    rw [directional_eq,directional_eq,← expect_add_distrib,mul_expect]
    exact expect_le_expect fun _ _ => gradient_sq _
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj]
  linarith only [hx,hy]

theorem gradient_bound (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ M : ℕ in atTop, ∀ B : ℝ, 0 ≤ B → ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      (∫ z in K, 𝔼 x, ‖fderiv ℝ (convolve M u x) z‖^2) ≤ H * (markedEnergy u + 1) := by
  obtain ⟨δ,hδ,hU⟩ := hk.exists_cthickening_subset_open open_liquid hu
  let U := cthickening δ K
  have hk' : IsCompact U := hk.cthickening
  obtain ⟨a,_,ha⟩ := Descend.gradient hk' (fun _ hz => SmoothGrid.liquid_regular (hU hz))
  obtain ⟨b,C,_,hC,hb⟩ := weight_law hk' hU
  let D := max a b
  let A := 2*(2*C+1)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨4*(A*2^27+1),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hδ] with M hM hδ'
  intro B hB
  have hs (z : Plane) (hz : z ∈ K) := kernel_test hM hδ'.le hz
  have ht (d : Lattice) (hd : UnitDir d) : ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      (∫ z in K, surplus M (n/D) d A u z) ≤ 1 := by
    apply uniform_surplus hk hB hA hd
    intro z hz ε hε
    obtain ⟨m,_,hm,hl⟩ := (hb D (le_max_right ..)).2 _ (hs z hz).1.continuous
      (kernel_nonneg M z) (hs z hz).2.2
    rw [kernel_mass,mul_one] at hm
    filter_upwards [kernel_cost hU (hs z hz) (kernel_nonneg M z) hm hC.le hl hB hε]
      with n hn
    exact fun W u h => hn W u h d hd
  filter_upwards [ha D (le_max_left ..) B hB, ht ex (.inl rfl), ht ey (.inr (.inl rfl))]
    with n hc hx hy
  intro W u h
  have hp := fun z hz => (hs z hz).2.2
  apply (total_gradient hk M u
    (directional_le hk hA hM hp u (hc W u h _ (.inl rfl)) (hx W u h))
    (directional_le hk hA hM hp u (hc W u h _ (.inr (.inl rfl))) (hy W u h))).trans
  linarith only [energy_nonneg u,hA]

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! The mass of the discretized kernel tends to one uniformly in the center. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves

variable {n M : ℕ} {W : ASM n} {K : Set Plane} {L B ε : ℝ}

theorem mesh_lip (hn : 0 < n) (hL : Effective.Regular (rho M) L) (z y : Plane) :
    |meshMass (kernel M z) n - meshMass (kernel M y) n| ≤ L * dist z y := by
  rw [meshMass,meshMass,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Outer.card_sites_le n)
    (mul_nonneg hL.pos dist_nonneg))
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  simpa only [kernel,← dist_eq_norm,dist_sub_right] using
    hL.lip (z-meshPoint n p) (y-meshPoint n p)

theorem mesh_one (hk : IsCompact K) (hM : 0 < M)
    (hs : ∀ z ∈ K, tsupport (kernel M z) ⊆ liquid) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, |meshMass (kernel M z) n - 1| ≤ ε := by
  obtain ⟨L,hL⟩ := rho_regular M
  have h (z) (hz : z ∈ K) : ∀ᶠ p : ℕ × Plane in atTop ×ˢ 𝓝 z,
      |meshMass (kernel M p.2) p.1 - 1| ≤ ε := by
    have ht := meshMass_limit (kernel_smooth M z).continuous (kernel_compact hM z) (hs z hz)
    rw [kernel_mass] at ht
    have hd : Tendsto (fun y : Plane => L * dist y z) (𝓝 z) (𝓝 0) := by
      simpa using (show Continuous (fun y : Plane => L * dist y z) by fun_prop).tendsto z
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0),tendsto_fst.eventually
      (Metric.tendsto_nhds.mp ht _ (half_pos hε)),
      tendsto_snd.eventually (hd.eventually_lt_const (half_pos hε))] with p hp h₁ h₂
    rw [Real.dist_eq] at h₁
    exact (abs_sub_le _ (meshMass (kernel M z) p.1) _).trans
      ((add_le_add ((mesh_lip hp hL p.2 z).trans h₂.le) h₁.le).trans_eq (add_halves _))
  simp only [← eventually_iSup,← hk.prod_nhdsSet_eq_biSup] at h
  exact h.curry.mono fun _ hf => hf.self_of_nhdsSet

theorem convolve_bound (M : ℕ) {u : Edge (Board (sites n) W) → ℝ}
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) (z : Plane) :
    |convolve M u x z| ≤ meshMass (kernel M z) n * B := by
  rw [convolve,meshMass,div_mul_eq_mul_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),sum_mul]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (sq_nonneg _)
  refine sum_le_sum fun p _ => ?_
  rw [abs_mul,abs_of_nonneg (rho_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (abs_label hB hu x p) (rho_nonneg ..)

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! At lattice centers away from the perimeter, all discrete averages
have the same coefficients indexed by displacement. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves SpatialBoard

variable {n M : ℕ} {W : ASM n} {p : Lattice} {B ε : ℝ}

def coef (M n : ℕ) (a : Lattice) := rho M (-meshPoint n a) / (n:ℝ)^2

theorem coef_nonneg (M n : ℕ) (a : Lattice) : 0 ≤ coef M n a :=
  div_nonneg (rho_nonneg ..) (sq_nonneg _)

theorem translate (hM : 0 < M) (hn : 0 < n)
    (hs : Sweep.square p (meshRadius M n) ⊆ sites n) (Y : Lattice → ℝ) :
    (∑ q ∈ sites n, rho M (meshPoint n p-meshPoint n q) * Y q)/(n:ℝ)^2 =
      ∑ a ∈ Sweep.square 0 (meshRadius M n), coef M n a * Y (p+a) := by
  have hi (q : Lattice) (_ : q ∈ sites n) (hq : q ∉ Sweep.square p (meshRadius M n)) :
      rho M (meshPoint n p-meshPoint n q) * Y q = 0 := by
    refine mul_eq_zero.mpr (.inl (by_contra fun hr => hq ?_))
    apply SmoothGrid.square_of_near hn
    rw [dist_comm]
    exact (rho_near hM hr).trans (by gcongr; norm_num)
  have he : Sweep.square p (meshRadius M n) =
      (Sweep.square 0 (meshRadius M n)).image (p+·) := by
    ext q
    rw [mem_image]
    constructor
    · exact fun hq => ⟨q-p,by simpa [Sweep.mem_square] using hq,add_sub_cancel ..⟩
    · rintro ⟨a,ha,rfl⟩
      simpa [Sweep.mem_square] using ha
  rw [← sum_subset hs hi,he,sum_image (fun _ _ _ _ h => add_left_cancel h),sum_div]
  refine sum_congr rfl fun a _ => ?_
  have eq : meshPoint n p - meshPoint n (p+a) = -meshPoint n a := by
    ext <;> simp [meshPoint,add_div]
  rw [eq,coef,div_mul_eq_mul_div]

theorem coef_sum (hM : 0 < M) (hn : 0 < n)
    (hs : Sweep.square p (meshRadius M n) ⊆ sites n) :
    ∑ a ∈ Sweep.square 0 (meshRadius M n), coef M n a =
      meshMass (kernel M (meshPoint n p)) n := by
  simpa only [kernel,meshMass,mul_one] using (translate hM hn hs (fun _ => 1)).symm

theorem step_error (hM : 0 < M) (hn : 0 < n)
    (hs : Sweep.square p (meshRadius M n) ⊆ sites n)
    (hm : |meshMass (kernel M (meshPoint n p)) n - 1| ≤ ε)
    (he : ε ≤ 1) {u : Edge (Board (sites n) W) → ℝ}
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) :
    (convolve M u x (meshPoint n p) - label u x p)^2 ≤
      3*B * ((∑ a ∈ Sweep.square 0 (meshRadius M n),
        coef M n a * |label u x p-label u x (p+a)|) + ε*B) := by
  have ha := abs_label hB hu x p
  have hb : |convolve M u x (meshPoint n p)| ≤ 2*B :=
    (convolve_bound M hB hu x _).trans
      (mul_le_mul_of_nonneg_right (by linarith only [he,(abs_le.mp hm).2]) hB)
  rw [← sq_abs,sq]
  refine mul_le_mul ((abs_sub _ _).trans ((add_le_add hb ha).trans_eq (by ring))) ?_
    (abs_nonneg _) (by positivity)
  have eq : convolve M u x (meshPoint n p) - label u x p =
      (∑ a ∈ Sweep.square 0 (meshRadius M n),
        coef M n a * (label u x (p+a) - label u x p)) +
        (meshMass (kernel M (meshPoint n p)) n - 1) * label u x p := by
    rw [convolve,translate hM hn hs]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,coef_sum hM hn hs,sub_mul,one_mul]
    ring
  rw [eq]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun a _ => ?_
    rw [abs_mul,abs_of_nonneg (coef_nonneg ..),abs_sub_comm]
  rw [abs_mul]
  exact mul_le_mul hm ha (abs_nonneg _) ((abs_nonneg _).trans hm)

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! The discrete convolution changes bounded labels by a small amount
in averaged square. Each displacement is charged at its translation cost. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves SpatialBoard Sweep

variable {n M : ℕ} {W : ASM n} {K : Set Plane} {U : Finset Lattice}
    {B C : ℝ} {u : Edge (Board (sites n) W) → ℝ}

theorem mean_error (hM : 0 < M) (hn : 0 < n)
    (hs : ∀ p ∈ Edge.meshRegion n K, Sweep.square p (meshRadius M n) ⊆ U)
    (hi : U ⊆ sites n)
    (hm : ∀ z ∈ K, |meshMass (kernel M z) n - 1| ≤ 1/(M:ℝ))
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (hC : 0 ≤ C)
    (hv : ∀ d, UnitDir d → ∑ p ∈ U, variation u p (p+d) ≤ C*n) :
    (∑ p ∈ Edge.meshRegion n K, 𝔼 x, (convolve M u x (meshPoint n p) - label u x p)^2) /
      (n:ℝ)^2 ≤ 3*B*(8*C+B) / M := by
  let T := Edge.meshRegion n K
  let r := meshRadius M n
  have he : 1/(M:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using (show (1:ℝ) ≤ M by exact_mod_cast hM))
  rcases T.eq_empty_or_nonempty with ht|⟨p,hp⟩
  · change (∑ p ∈ T, _) / _ ≤ _
    rw [ht,sum_empty,zero_div]
    positivity
  have ha : ∑ a ∈ Sweep.square 0 r, coef M n a ≤ 2 := by
    rw [coef_sum hM hn ((hs p hp).trans hi)]
    have h := hm _ (mem_filter.mp hp).2
    linarith only [he,h,le_abs_self (meshMass (kernel M (meshPoint n p)) n - 1)]
  have h (p) (hp : p ∈ T) :
      (𝔼 x, (convolve M u x (meshPoint n p) - label u x p)^2) ≤
      3*B * ((∑ a ∈ Sweep.square 0 r, coef M n a * variation u p (p+a)) + 1/M*B) := by
    simpa only [variation,← mul_expect,expect_add_distrib,expect_sum_comm,Fintype.expect_const]
      using expect_le_expect (s := univ) (fun x _ => step_error hM hn ((hs p hp).trans hi)
        (hm _ (mem_filter.mp hp).2) he hB hu x)
  have hw : ∑ p ∈ T, ∑ a ∈ Sweep.square 0 r, coef M n a * variation u p (p+a) ≤
      2 * (2*(2/M*n)*(C*n)) := by
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun a ha' => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((var_translate u hv hs ha').trans ?_) (coef_nonneg ..)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (show (tax a 0:ℝ) ≤ 2*r by exact_mod_cast tax_center ha').trans
      (mul_le_mul_of_nonneg_left (mesh_radius_le hM) (by norm_num))
  have hc : (#T:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (Outer.card_sites_le n)
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum h).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add hw
    (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)).trans_eq (by ring)

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! Spatial smoothing. The estimate on the mean squared error is O(1/M)
at each sufficiently fine mesh, uniformly for bounded labels of bounded energy. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves SpatialBoard

variable {K : Set Plane} {B E ε : ℝ}

theorem approximation_rate (hk : IsCompact K) (hu : K ⊆ liquid) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      markedEnergy u ≤ E →
      (∑ p ∈ Edge.meshRegion n K, 𝔼 x, (convolve M u x (meshPoint n p) - label u x p)^2) /
        (n:ℝ)^2 ≤ C / M := by
  obtain ⟨δ,hδ,hU⟩ := hk.exists_cthickening_subset_open open_liquid hu
  obtain ⟨C,hC,hv⟩ := spatial_var hk.cthickening hU hB hE
  refine ⟨3*B*(8*C+B),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_lt_const hδ] with M hM hδ'
  have hs (z) (hz : z ∈ K) : tsupport (kernel M z) ⊆ liquid :=
    (kernel_test hM ((show 1/(M:ℝ) ≤ 2/M by gcongr; norm_num).trans hδ'.le) hz).2.2.trans hU
  filter_upwards [hv,mesh_one hk hM hs (by positivity : 0 < 1/(M:ℝ)),
    eventually_gt_atTop 0] with n hvn hm hn
  intro W u hb he
  exact mean_error hM hn (fun _ hp => mesh_inside hn hM hδ'.le hU hp)
    (filter_subset _ _) hm hB hb hC.le (hvn W u hb he)

theorem approximate (hk : IsCompact K) (hu : K ⊆ liquid)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      markedEnergy u ≤ E →
      (∑ p ∈ Edge.meshRegion n K, 𝔼 x, (convolve M u x (meshPoint n p) - label u x p)^2) /
        (n:ℝ)^2 ≤ ε := by
  obtain ⟨C,_,h⟩ := approximation_rate hk hu hB hE
  filter_upwards [h,(tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hε] with M hM hM'
  filter_upwards [hM] with n hn
  exact fun W u hb he => (hn W u hb he).trans hM'.le

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! The spatial gradient estimate on the mesh. The square cells of centers
in K lie in a fixed larger compact. Inside each cell the linear maps vary
by at most one once the mesh is sufficiently fine. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialKernel
open Descend Moves SpatialBoard Embed

variable {K : Set Plane} {n M : ℕ} {W : ASM n} {u : Edge (Board (sites n) W) → ℝ}
  {B E δ L : ℝ}

theorem convolve_deriv_lip (hn : 0 < n) (hL : Effective.Regular (rho M) L)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) (z y : Plane) :
    ‖fderiv ℝ (convolve M u x) z - fderiv ℝ (convolve M u x) y‖ ≤ L*B*dist z y := by
  have hl := hL.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,convolve_deriv,convolve_deriv,← sub_div,Real.norm_eq_abs,
    abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) (by positivity)))
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [← sub_mul,abs_mul,← Real.norm_eq_abs,← sub_apply]
  have h := hL.diff (z-meshPoint n p) (y-meshPoint n p)
  rw [← dist_eq_norm (z-meshPoint n p),dist_sub_right] at h
  apply (mul_le_mul (((fderiv ℝ (rho M) (z-meshPoint n p) -
      fderiv ℝ (rho M) (y-meshPoint n p)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (abs_label hB hu x p)
          (abs_nonneg _) (by positivity)).trans_eq
  ring

private theorem mesh_compare (hn : 0 < n) (hk : IsCompact K) (hd : 1/(n:ℝ) ≤ δ)
    (f : Plane → ℝ) (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    (hs : ∀ z y, dist z y ≤ 1/(n:ℝ) → f z ≤ 2*f y + 2) :
    (∑ p ∈ Edge.meshRegion n K, f (meshPoint n p))/(n:ℝ)^2 ≤
      2*(∫ z in cthickening δ K, f z) + volume.real (cthickening δ K)*2 := by
  let F (p : Lattice) := if p ∈ sites n ∧ meshPoint n p ∈ K then f (meshPoint n p) else 0
  obtain ⟨hi,he⟩ := locator_sum hn F (fun p hp => ite_eq_right fun h => hp h.1)
  have hF : (∑ p ∈ Edge.meshRegion n K, f (meshPoint n p)) = ∑ p ∈ sites n, F p := by
    rw [Edge.meshRegion,sum_filter]
    exact sum_congr rfl fun p hp => by simp [F,hp]
  have h (z : Plane) : dist (meshPoint n (locator n z)) z ≤ 1/(n:ℝ) := by
    have hi : (0:Lattice) ∈ Moves.box 1 := by simp [Moves.in_box]
    simpa using dist_locator hn one_pos hi z
  have h' (z) (hz : z ∉ cthickening δ K) : F (locator n z) = 0 :=
    ite_eq_right fun ht => hz (mem_cthickening_of_dist_le _ _ _ _ ht.2
      ((dist_comm _ _).trans_le ((h z).trans hd)))
  rw [hF,← he,← setIntegral_eq_integral_of_forall_compl_eq_zero h']
  have hk' : IsCompact (cthickening δ K) := hk.cthickening
  have hj := (hf.continuousOn.integrableOn_compact (μ := volume) hk').const_mul 2
  have hl := integrableOn_const (μ := volume) (C := (2:ℝ)) hk'.measure_lt_top.ne
  refine (integral_mono hi.integrableOn (hj.add hl) ?_).trans_eq ?_
  · intro z
    change F (locator n z) ≤ 2 * f z + 2
    unfold F
    split
    · exact hs _ _ (h z)
    exact add_nonneg (mul_nonneg (by norm_num) (hp z)) (by norm_num)
  simp only [Pi.add_apply]
  rw [integral_add hj hl,integral_const_mul,setIntegral_const,smul_eq_mul]

def meshGradient (M : ℕ) (K : Set Plane) (u : Edge (Board (sites n) W) → ℝ) :=
  (∑ p ∈ Edge.meshRegion n K, 𝔼 x, ‖fderiv ℝ (convolve M u x) (meshPoint n p)‖^2)/(n:ℝ)^2

theorem mesh_to_integral (hk : IsCompact K) (hd : 0 < δ) (M : ℕ) (hB : 0 ≤ B) :
    ∀ᶠ n in atTop, ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      meshGradient M K u ≤ 2*(∫ z in cthickening δ K, 𝔼 x, ‖fderiv ℝ (convolve M u x) z‖^2)
        + volume.real (cthickening δ K)*2 := by
  obtain ⟨L,hL⟩ := rho_regular M
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hd,
    (tendsto_const_div_atTop_nhds_zero_nat (L*B)).eventually_lt_const one_pos] with n hn he hm
  intro W u hu
  let f (z : Plane) := 𝔼 x, ‖fderiv ℝ (convolve M u x) z‖^2
  refine mesh_compare hn hk he.le f ?_ (fun _ => expect_nonneg fun _ _ => sq_nonneg _) ?_
  · unfold f
    simp only [expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun x _ =>
      ((convolve_smooth M u x).continuous_fderiv (by simp)).norm.pow 2).div_const _
  intro z y hzy
  have hx (x : Board (sites n) W) : ‖fderiv ℝ (convolve M u x) z‖^2 ≤
      2*‖fderiv ℝ (convolve M u x) y‖^2 + 2 := by
    have hs := (convolve_deriv_lip hn hL hB hu x z y).trans
      (mul_le_mul_of_nonneg_left hzy (mul_nonneg hL.pos hB))
    rw [← mul_div_assoc,mul_one] at hs
    have ha := (norm_sub_norm_le _ _).trans (hs.trans hm.le)
    have hb := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add.mp ha) 2
    linarith only [hb,sq_nonneg (‖fderiv ℝ (convolve M u x) y‖-1)]
  simpa only [f,expect_add_distrib,← mul_expect,Fintype.expect_const] using
    (expect_le_expect (s := univ) fun x _ => hx x)

theorem mesh_gradient_bound (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ M : ℕ in atTop, ∀ B : ℝ, 0 ≤ B → ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      (∑ p ∈ Edge.meshRegion n K, 𝔼 x,
        ‖fderiv ℝ (convolve M u x) (meshPoint n p)‖^2)/(n:ℝ)^2 ≤ H * (markedEnergy u + 1) := by
  obtain ⟨δ,hδ,hU⟩ := hk.exists_cthickening_subset_open open_liquid hu
  obtain ⟨C,hC,h⟩ := gradient_bound hk.cthickening hU
  let V := volume.real (cthickening δ K)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨2*C+V*2,by positivity,?_⟩
  filter_upwards [h] with M hM
  intro B hB
  filter_upwards [hM B hB,mesh_to_integral hk hδ M hB] with n he hi
  intro W u hu
  apply (hi W u hu).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (he W u hu) (by norm_num)) le_rfl).trans
    (by change 2*(C*(_+1))+V*2 ≤ _; linarith only [mul_nonneg hv (energy_nonneg u)])

theorem mesh_gradient (hk : IsCompact K) (hu : K ⊆ liquid) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ᶠ n in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
      markedEnergy u ≤ E →
      (∑ p ∈ Edge.meshRegion n K, 𝔼 x,
        ‖fderiv ℝ (convolve M u x) (meshPoint n p)‖^2)/(n:ℝ)^2 ≤ C := by
  obtain ⟨H,hH,h⟩ := mesh_gradient_bound hk hu
  refine ⟨H*(E+1),by positivity,?_⟩
  filter_upwards [h] with M hM
  filter_upwards [hM B hB] with n hn
  exact fun W u hb he => (hn W u hb).trans
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hH.le)

end AlternatingHeight.Heat.SpatialKernel

end

noncomputable section
/-! A coarse convolution and its spatial derivatives. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard

open Moves Descend Edge SpatialKernel

variable {n N M : ℕ} {W : ASM n} {K : Set Plane} {B E C L α ε δ : ℝ}
  {u : Edge (Board (sites n) W) → ℝ} {χ : Plane → ℝ} {z : Plane}
local notation "V" => Board (sites n) W

def filtered (K : Set Plane) (M N : ℕ) (α : ℝ) (u : Edge V → ℝ)
    (x : V) (z : Plane) := coarse K N α u x (kernel M z)

theorem filtered_bound (hn : 0 < n) (hN : 0 < N) (ha : 0 < α) (hB : 0 ≤ B)
    (hu : ∀ e, |u e| ≤ B) (h : ∀ z, ∑ i ∈ sites N, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2)
    (x : V) (z : Plane) : |filtered K M N α u x z| ≤ 2*B := by
  have hh : ∀ z : Plane, |(fun _ => (1:ℝ)) z| ≤ 1 := by simp
  simpa only [filtered,coarse,kernel,smooth,one_mul,mul_one] using smooth_bound (K := K) hn hN ha hB hh hu h x z

private theorem diff_kernel (M N : ℕ) (z : Plane) (i : Lattice) :
    DifferentiableAt ℝ (fun y => 1/(N:ℝ)^2 * rho M (y-meshPoint N i)) z :=
  ((differentiableAt_comp_sub _).mpr
    ((rho_smooth M).differentiable (by simp) _)).const_mul _

theorem filtered_diff (x : V) (z : Plane) : DifferentiableAt ℝ (filtered K M N α u x) z :=
  DifferentiableAt.fun_sum (u := meshRegion N K) (fun i _ =>
    (diff_kernel M N z i).mul_const (rep N α u x i))

def stepKernel (M : ℕ) (z : Plane) (d : Lattice) (y : Plane) :=
  fderiv ℝ (rho M) (z-y) (stepVector d)

theorem filtered_step (x : V) (z : Plane) (d : Lattice) :
    fderiv ℝ (filtered K M N α u x) z (stepVector d) =
      coarse K N α u x (stepKernel M z d) := by
  have ht (i) (_ : i ∈ meshRegion N K) := (diff_kernel M N z i).mul_const (rep N α u x i)
  unfold filtered coarse kernel
  rw [fderiv_fun_sum ht,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have hh : DifferentiableAt ℝ (fun y => rho M (y-meshPoint N i)) z :=
    (differentiableAt_comp_sub _).mpr ((rho_smooth M).differentiable (by simp) _)
  rw [fderiv_mul_const (diff_kernel M N z i),fderiv_const_mul hh,fderiv_comp_sub,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem convolve_fine_step (x : V) (z : Plane) (d : Lattice) :
    fderiv ℝ (convolve M u x) z (stepVector d) = fine u x (stepKernel M z d) :=
  convolve_deriv ..

theorem stepKernel_mem (d : Lattice) {x : Plane} (h : stepKernel M z d x ≠ 0) :
    x ∈ tsupport (kernel M z) := by
  apply tsupport_fderiv_apply_subset ℝ (stepVector d)
  apply subset_tsupport
  change fderiv ℝ (kernel M z) x (stepVector d) ≠ 0
  rw [kernel_deriv]
  exact neg_ne_zero.mpr h

theorem stepKernel_bound {d : Lattice} (hd : UnitDir d) (h : Effective.Regular (rho M) C)
    (z x : Plane) : |stepKernel M z d x| ≤ C := by
  rw [stepKernel,← Real.norm_eq_abs]
  refine ((fderiv ℝ (rho M) (z-x)).le_opNorm _).trans ?_
  rw [stepVector_norm hd,mul_one]
  exact h.bound _

theorem stepKernel_lip {d : Lattice} (hd : UnitDir d) (h : Effective.Regular (rho M) C)
    (z x y : Plane) : |stepKernel M z d x - stepKernel M z d y| ≤ C * dist x y := by
  unfold stepKernel
  rw [← sub_apply,← Real.norm_eq_abs]
  refine ((fderiv ℝ (rho M) (z-x) - fderiv ℝ (rho M) (z-y)).le_opNorm _).trans ?_
  rw [stepVector_norm hd,mul_one]
  apply (h.diff (z-x) (z-y)).trans
  rw [sub_sub_sub_cancel_left,norm_sub_rev,dist_eq_norm]

theorem kernel_room (hM : 0 < M) (hr : 1/(N:ℝ) + 1/(M:ℝ) ≤ δ)
    (hd : cthickening δ (tsupport χ) ⊆ K) (hz : z ∈ tsupport χ)
    {x : Plane} (hx : x ∈ tsupport (kernel M z)) :
    cthickening (1/(N:ℝ)) {x} ⊆ K := by
  rw [cthickening_singleton _ (by positivity)]
  intro y hy
  exact hd (mem_cthickening_of_dist_le _ _ _ _ hz ((dist_triangle y x z).trans
    ((add_le_add (mem_closedBall.mp hy)
      (mem_closedBall.mp (kernel_support hM z hx))).trans hr)))

end AlternatingHeight.Heat.SpatialBoard
