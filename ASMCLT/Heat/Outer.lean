module

public import ASMCLT.Heat.ResolventLocalBudget

@[expose] public section

/-! Approximation by differences of nonnegative continuous tests supported
strictly inside the liquid region and away from its centre. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat

def InteriorPositive (f : Test) : Prop :=
  0 ≤ f ∧ HasCompactSupport (extend f) ∧
    tsupport (extend f) ⊆ liquid \ {((1/2,1/2) : Plane)}

namespace Outer

variable {r : ℝ}

def gauge (z : Plane) := min (-arctic (fold z)) (dist z ((1/2,1/2) : Plane))

theorem gauge_continuous : Continuous gauge := by
  unfold gauge arctic fold
  fun_prop

theorem gauge_pos {z : Plane} (hz : z ∈ square) (hg : 0 < gauge z) :
    z ∈ liquid \ {((1/2,1/2) : Plane)} := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hg
  have h : arctic (fold z) < 0 := neg_pos.mp ha
  refine ⟨⟨?_,h⟩,dist_pos.mp hb⟩
  obtain ⟨⟨a,b⟩,c,d⟩ := hz
  by_contra hn
  have he : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 := by
    by_contra! he
    exact hn ⟨⟨a.lt_of_ne he.1.symm,b.lt_of_ne he.2.1⟩,
      c.lt_of_ne he.2.2.1.symm,d.lt_of_ne he.2.2.2⟩
  have h₀ (x : ℝ) : ¬(x^2 - x + 1/4 < 0) := by nlinarith [sq_nonneg (x-1/2)]
  rcases he with he|he|he|he <;> simp [arctic,fold,he,-one_div] at h <;> exact h₀ _ h

def mask (r : ℝ) (z : Plane) := min 1 (max 0 ((4 * gauge z - r^2) / r^2))

theorem mask_mem (r : ℝ) (z : Plane) : mask r z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

def cut (r : ℝ) (f : Test) : Test :=
  ⟨fun z => mask r z * max (f z) 0, by
    have := gauge_continuous
    unfold mask
    fun_prop⟩

theorem cut_interior (hr : 0 < r) (f : Test) : InteriorPositive (cut r f) := by
  let K := square ∩ {z : Plane | r^2 / 4 ≤ gauge z}
  have hk : IsCompact K := compact_square.inter_right (isClosed_le continuous_const gauge_continuous)
  have hs : tsupport (extend (cut r f)) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    have hm : z ∈ square := by_contra fun hn => hz (by simp [extend,hn])
    refine ⟨hm, ?_⟩
    by_contra! he
    change ¬r^2 / 4 ≤ gauge z at he
    have hp : (4 * gauge z - r^2) / r^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact hz (by simp [extend, hm, cut, mask, max_eq_left hp])
  refine ⟨fun z => mul_nonneg (mask_mem r z).1 (le_max_right ..),
    hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  exact fun _ h => gauge_pos h.1 (lt_of_lt_of_le (by positivity) h.2)

theorem cut_diff (r : ℝ) (f : Test) (z : ↥square) :
    (f - (cut r f - cut r (-f))) z = (1 - mask r z) * f z := by
  simp only [ContinuousMap.sub_apply, cut, ContinuousMap.coe_mk, ContinuousMap.neg_apply]
  rw [← mul_sub, show max (f z) 0 - max (-f z) 0 = f z by
    simp only [max_def]; split_ifs <;> linarith]
  ring

theorem cut_norm (r : ℝ) (f : Test) : ‖f - (cut r f - cut r (-f))‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  rw [cut_diff, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (mask_mem r z).2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (mask_mem r z).1)).trans
    (f.norm_coe_le_norm z)

theorem cut_residual (hr : 0 < r) (hr' : r ≤ 1) (f : Test) :
    ∀ᶠ n in atTop, Residual n r (f - (cut r f - cut r (-f))) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact_square.uniformContinuousOn_of_continuous gauge_continuous.continuousOn)
    (r^2/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hδ] with n hn hd
  intro p hp ha hc
  unfold node
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro z hz
  by_cases hm : Moves.basis n p z = 0
  · simp [hm]
  have hs := h z hz _ (node_location hp) ((basis_near hn hm).trans hd.le)
  have hg : r^2 ≤ gauge (ASM.Paper.Surface.meshPoint n p) :=
    le_min (by linarith) ((by nlinarith : r^2 ≤ r).trans hc.le)
  have ho : mask r z = 1 := by
    rw [mask, min_eq_left]
    apply le_max_of_le_right
    rw [le_div_iff₀ (by positivity)]
    rw [Real.dist_eq, abs_le] at hs
    linarith only [hs.1,hg]
  rw [extend, dite_eq_left hz, cut_diff]
  simp [ho]

end Outer

theorem outer_approximation (f : Test) {ε : ℝ} (he : 0 < ε) :
    ∃ g k, InteriorPositive g ∧ InteriorPositive k ∧
      ∀ᶠ n in atTop, variance n (f - (g - k)) ≤ ε := by
  let r := min 1 (ε / (921602 * ‖f‖^2 + 1))
  have hr : 0 < r := by unfold r; positivity
  have hε : 921602 * ‖f‖^2 * r ≤ ε := by
    have h : r ≤ ε / (921602 * ‖f‖^2 + 1) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨_,_,Outer.cut_interior hr f, Outer.cut_interior hr (-f), ?_⟩
  filter_upwards [Outer.cut_residual hr (min_le_left ..) f, Outer.residual_bound hr]
    with n hn hb
  apply (hb _ hn).trans
  apply le_trans _ hε
  have := Outer.cut_norm r f
  gcongr

theorem global_of_interior
    (hu : ∀ f, InteriorPositive f → ∀ ε > 0, ∀ᶠ n in atTop, variance n f ≤ dirichlet f + ε)
    (h : ∀ f, OneSquare f) : GlobalFluctuations := by
  refine global_of_cutoff ?_ h
  intro f ε he
  obtain ⟨g,k,hg,hk,hv⟩ := outer_approximation f he
  exact ⟨g,k,(hu g hg ε he).and ((hu k hk ε he).and hv)⟩

end AlternatingHeight.Heat
