module

public import ASMCLT.Heat.TiltCut
public import ASMCLT.Heat.LiftRegular

@[expose] public section

noncomputable section
/-! Exact integration over mesh cells and quadrature for translated tile statistics. -/

open ASM.Paper ASM.Paper.Surface Filter Finset MeasureTheory
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed

variable {n q : ℕ} {g : Plane → ℝ}

private def meshCell (n : ℕ) (p : Lattice) := {z : Plane | locator n z = p}

private theorem meshCell_measurable (n : ℕ) (p : Lattice) : MeasurableSet (meshCell n p) :=
  (measurable_locator n) (measurableSet_singleton p)

private theorem meshCell_volume (hn : 0 < n) (p : Lattice) :
    volume (meshCell n p) = ENNReal.ofReal (1 / (n:ℝ)) * ENNReal.ofReal (1 / (n:ℝ)) := by
  let I (j : ℤ) := Set.Ico ((j:ℝ)/n) (((j:ℝ)+1)/n)
  have h (j : ℤ) (x : ℝ) : ⌊n*x⌋ = j ↔ x ∈ I j := by
    rw [Int.floor_eq_iff]
    simp only [I,Set.mem_Ico,div_le_iff₀ (by positivity : 0 < (n:ℝ)),
      lt_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm x]
  have he : meshCell n p = I p.1 ×ˢ I p.2 := by
    ext z
    exact Prod.ext_iff.trans (and_congr (h _ _) (h _ _))
  have hm (j : ℤ) : volume (I j) = ENNReal.ofReal (1/(n:ℝ)) := by
    unfold I
    rw [Real.volume_Ico]
    congr 1
    ring
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,hm,hm]

theorem locator_sum (hn : 0 < n) (f : Lattice → ℝ)
    (hf : ∀ p ∉ Moves.sites n, f p = 0) :
    Integrable (fun z => f (locator n z)) ∧
    (∫ z, f (locator n z)) = (∑ p ∈ Moves.sites n, f p) / (n:ℝ)^2 := by
  let u (p : Lattice) := (meshCell n p).indicator (fun _ => f p)
  have he : (fun z => f (locator n z)) = fun z => ∑ p ∈ Moves.sites n, u p z := by
    ext z
    rw [sum_eq_single (locator n z)]
    · exact (Set.indicator_of_mem (show z ∈ meshCell n (locator n z) from rfl) (fun _ => f (locator n z))).symm
    · exact fun p _ hp => Set.indicator_of_notMem (show z ∉ meshCell n p from Ne.symm hp) _
    · intro h
      unfold u
      rw [Set.indicator_of_mem (show z ∈ meshCell n (locator n z) from rfl),hf _ h]
  have hi (p : Lattice) (_ : p ∈ Moves.sites n) : Integrable (u p) := by
    apply (integrableOn_const (μ := volume) (s := meshCell n p)
      (C := f p) ?_).integrable_indicator (meshCell_measurable n p)
    rw [meshCell_volume hn]
    finiteness
  rw [he,integral_finsetSum _ hi,Finset.sum_div]
  refine ⟨integrable_finsetSum _ hi, Finset.sum_congr rfl fun p _ => ?_⟩
  unfold u
  rw [integral_indicator (meshCell_measurable n p),setIntegral_const,
    Measure.real,meshCell_volume hn,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  ring

theorem quadrature (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ openSquare) (f : ℕ → Lattice → ℝ)
    {B : ℝ} (hB : 0 < B) (hf : ∀ n p, |f n p| ≤ B) :
    Tendsto (fun n : ℕ => (∑ p ∈ Moves.sites n, g (meshPoint n p) * f n p) / (n:ℝ)^2 -
      ∫ z, g z * f n (locator n z)) atTop (𝓝 0) := by
  let D := Metric.cthickening 1 (tsupport g)
  have hD : IsCompact D := IsCompact.cthickening hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (B * (volume.real D + 1))
  have hη : 0 < η := by unfold η; positivity
  have hD' : IsCompact (Metric.cthickening 1 D) := hD.cthickening
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hD'.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const (lt_min hδ one_pos)]
    with n hn he
  let x (z : Plane) := meshPoint n (locator n z)
  have hx (z : Plane) : dist (x z) z < min δ 1 := by
    have hi : (0:Lattice) ∈ Moves.box 1 := by simp [Moves.in_box]
    exact lt_of_le_of_lt (by simpa using dist_locator hn one_pos hi z :
      dist (x z) z ≤ (1:ℝ)/n) he
  have hu := locator_sum hn (fun p => g (meshPoint n p) * f n p) (fun p hp => by
    have hq : meshPoint n p ∉ tsupport g := fun hq => hp (mesh_open_site hn (hd hq))
    rw [image_eq_zero_of_notMem_tsupport hq,zero_mul])
  have hv : Integrable (fun z => g z * f n (locator n z)) := by
    apply ((hg.integrable_of_hasCompactSupport hc).norm.mul_const B).mono'
    · exact hg.aestronglyMeasurable.mul
        ((measurable_of_countable (f n)).comp (measurable_locator n)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [norm_mul,Real.norm_eq_abs (f ..)]
      exact mul_le_mul_of_nonneg_left (hf ..) (norm_nonneg _)
  let u (z : Plane) := g (x z) * f n (locator n z) - g z * f n (locator n z)
  rw [Real.dist_eq,sub_zero,← hu.2,← integral_sub hu.1 hv,← Real.norm_eq_abs]
  change ‖∫ z, u z‖ < ε
  have hz (z : Plane) (hz : z ∉ D) : u z = 0 := by
    have h₁ : z ∉ tsupport g := fun ha => hz (Metric.mem_cthickening_of_dist_le z z 1 _ ha
      (by simp))
    have h₂ : x z ∉ tsupport g := fun ha => hz (Metric.mem_cthickening_of_dist_le z _ 1 _ ha
      ((dist_comm _ _).trans_le (lt_min_iff.mp (hx z)).2.le))
    simp [u,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) hz]
  apply lt_of_le_of_lt (b := η*B*volume.real D)
  · apply norm_setIntegral_le_of_norm_le_const hD.measure_lt_top
    intro z hz'
    have h₁ := Metric.mem_cthickening_of_dist_le z z 1 D hz' (by simp)
    have h₂ := Metric.mem_cthickening_of_dist_le (x z) z 1 D hz' (lt_min_iff.mp (hx z)).2.le
    have ht := h (x z) h₂ z h₁ (lt_min_iff.mp (hx z)).1.le
    rw [Real.dist_eq] at ht
    unfold u
    rw [← sub_mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul ht (hf ..) (abs_nonneg _) hη.le
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left (show B*volume.real D < B*(volume.real D+1) by linarith)
    hη).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem pointMean_sum (F : Tile q → ℝ) (i : Lattice) (hg : Continuous g)
    (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n : ℕ => (∑ p ∈ Moves.sites n, g (meshPoint n p) *
      𝔼 M : ASM n, F (restrict q (p-i) M)) / (n:ℝ)^2) atTop
      (𝓝 (∫ z, g z * spatialLimit F z)) := by
  let f (n : ℕ) (p : Lattice) := 𝔼 M : ASM n, F (restrict q (p-i) M)
  have ht : Tendsto (fun n : ℕ => (∫ z, g z * f n (locator n z)) -
      ∫ z, g z * pointMean F n z) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hδ,h⟩ := test_shift F hg hc (half_pos he)
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat |(i.1:ℝ)|).eventually_lt_const hδ,
      (tendsto_const_div_atTop_nhds_zero_nat |(i.2:ℝ)|).eventually_lt_const hδ]
      with n hn h₁ h₂
    have hl : ‖meshPoint n (-i)‖ ≤ δ := by
      simp only [meshPoint,Prod.norm_def,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,
        Real.norm_eq_abs,abs_div,abs_neg,Nat.abs_cast]
      exact max_le h₁.le h₂.le
    have ha := h _ hl n
    rw [Real.dist_eq,sub_zero]
    simp only [pointMean,locator_translate hn,← sub_eq_add_neg] at ha
    exact ha.trans_lt (half_lt_self he)
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  have hu := quadrature hg hc (fun _ hz => (hd hz).1) f hB
    (fun _ _ => (abs_expect_le ..).trans (expect_le univ_nonempty fun _ _ => hF _))
  simpa only [sub_add_cancel,zero_add] using hu.add (ht.add (pointMean_integral F hg hc hd))

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Conditioning on a mesoscopic square replaces its average by the
local limit. The conditioning also works in a product with a uniformly
bounded statistic of small oscillation under resampling. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed

variable {q n l : ℕ} {p : Lattice} {A B D : ℝ} {z : Plane}

theorem conditional_limit (F : Tile q → ℝ) (hz : z ∈ openSquare)
    (hd : DifferentiableAt ℝ candidate z) (hg : grad candidate z ∈ openSquare) :
    Tendsto (fun n => 𝔼 M : ASM n,
      |localMean F (restrict (blockSide n) (locator n z) M) - spatialLimit F z|)
      atTop (𝓝 0) := by
  obtain ⟨σ,hs,ha,hb⟩ := interior_margin hg.1 hg.2
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  have hu : |spatialLimit F z| ≤ B := localLimit_bound F hF hg.1 hg.2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨τ,ht,h⟩ := localMean_limit F hs (show 0 < ε/3 by positivity)
  filter_upwards [blockSide_large.eventually h,fits_locator hz,tangent_block hd (half_pos ht),
    blockSide_law (lt_min (half_pos ht) (show 0 < ε/(6*B) by positivity)),
    eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ hn
  obtain ⟨δ,hm,hs'⟩ := h₄
  have hl := hs'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg (fun _ _ => abs_nonneg _))]
  have hx (M : ASM n) :
      |localMean F (restrict (blockSide n) (locator n z) M) - spatialLimit F z| ≤
        ε/3 + 2*B*shapeBad δ M := by
    unfold shapeBad
    split
    · rw [mul_one,two_mul]
      exact ((abs_sub _ _).trans (add_le_add (localMean_bound F hF _) hu)).trans
        (le_add_of_nonneg_left (by positivity))
    next hgood =>
      rw [mul_zero,add_zero]
      exact h₁ ha hb (h₂.near_of_planar hn hgood h₃) (by linarith only [hl])
  refine (expect_le_expect (fun M _ => hx M)).trans_lt ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm.trans (min_le_right ..))
    (by positivity : 0 ≤ 2*B))).trans_lt ?_
  field_simp
  linarith

def blockPair (F : Tile q → ℝ) (H : ASM n → ℝ) (l : ℕ) (p : Lattice) :=
  𝔼 M, H M * blockMean F l p M

theorem blockPair_bound {H : ASM n → ℝ} (F : Tile q → ℝ)
    (hH : ∀ M, |H M| ≤ A) (hF : ∀ t, |F t| ≤ B) (ha : 0 ≤ A) (l : ℕ) (p : Lattice) :
    |blockPair F H l p| ≤ A*B := by
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun M _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hH _) (blockMean_bound F hF l p M) (abs_nonneg _) ha

theorem blockPair_local {H : ASM n → ℝ} (F : Tile q → ℝ) (hF : ∀ t, |F t| ≤ B)
    (hd : 0 ≤ D) (hH : ∀ M, |H M| ≤ A) (h₀ : (𝔼 M, H M) = 0)
    (hD : ∀ M, ∀ x : Board (region l p) M, |H x.val - H M| ≤ D)
    (hf : Fits n l p) (hl : q ≤ l/3) (v : ℝ) :
    |blockPair F H l p| ≤ D * B + A * 𝔼 M : ASM n, |localMean F (restrict l p M) - v| := by
  let Y (M : ASM n) := H M * localMean F (restrict l p M)
  have h₁ : |blockPair F H l p - 𝔼 M, Y M| ≤ D * B := by
    rw [blockPair,← board_uniform (region l p) (fun M => H M * blockMean F l p M),
      ← expect_sub_distrib]
    refine (abs_expect_le ..).trans (expect_le univ_nonempty fun M _ => ?_)
    rw [show Y M = H M * localMean F (restrict l p M) by rfl,
      ← hf.block_mean F hl M,mul_expect,← expect_sub_distrib]
    refine (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ => ?_)
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (hD M x) (blockMean_bound F hF l p x.val) (abs_nonneg _) hd
  have h₂ : |𝔼 M, Y M| ≤ A * 𝔼 M : ASM n, |localMean F (restrict l p M) - v| := by
    have hz : (𝔼 M, H M * v) = 0 := by rw [← expect_mul,h₀,zero_mul]
    rw [← sub_zero (𝔼 M, Y M),← hz,← expect_sub_distrib,mul_expect]
    refine (abs_expect_le ..).trans (expect_le_expect fun M _ => ?_)
    unfold Y
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hH M) (abs_nonneg _)
  have h := abs_sub_le (blockPair F H l p) (𝔼 M, Y M) 0
  rw [sub_zero,sub_zero] at h
  exact h.trans (add_le_add h₁ h₂)

structure Stable (H : ∀ n, ASM n → ℝ) (A : ℝ) : Prop where
  pos : 0 < A
  bound : ∀ n M, |H n M| ≤ A
  zero : ∀ n, (𝔼 M, H n M) = 0
  resample : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ p M,
    ∀ x : Board (region (blockSide n) p) M, |H n x.val - H n M| ≤ δ

theorem Stable.block_zero {H : ∀ n, ASM n → ℝ} (h : Stable H A) (F : Tile q → ℝ)
    (hz : z ∈ openSquare) (hd : DifferentiableAt ℝ candidate z) (hg : grad candidate z ∈ openSquare) :
    Tendsto (fun n => blockPair F (H n) (blockSide n) (locator n z)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (conditional_limit F hz hd hg).const_mul A
  rw [mul_zero] at ht
  have hδ : 0 < ε/2/B := by positivity
  filter_upwards [fits_locator hz,blockSide_large.eventually (eventually_ge_atTop (3*q)),
    h.resample _ hδ,ht.eventually_lt_const (half_pos he)] with n hf hl hu hv
  rw [Real.dist_eq,sub_zero]
  refine (blockPair_local F hF hδ.le (h.bound n) (h.zero n)
    (hu _) hf (by omega) (spatialLimit F z)).trans_lt ?_
  rw [div_mul_cancel₀ _ hB.ne']
  exact (add_lt_add_right hv _).trans_eq (add_halves ε)

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Uniform shifts of a bounded statistic by at most a block side are
negligible against a fixed continuous compactly supported weight. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves Sweep

variable {n r : ℕ} {p q d : Lattice} {A B ε : ℝ} {g : Plane → ℝ}

theorem supported_margin (hc : HasCompactSupport g) (hd : tsupport g ⊆ openSquare) :
    ∀ᶠ n : ℕ in atTop, ∀ p, g (meshPoint n p) ≠ 0 → Sweep.square p (blockSide n) ⊆ sites n := by
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨δ,hδ,hs⟩ := IsCompact.exists_cthickening_subset_open hc ho hd
  filter_upwards [eventually_gt_atTop 0,blockSide_small.eventually_lt_const hδ] with n hn he
  intro p hp q hq
  have hx : meshPoint n p ∈ tsupport g := by
    by_contra h
    exact hp (image_eq_zero_of_notMem_tsupport h)
  refine mesh_open_site hn (hs (mem_cthickening_of_dist_le _ _ _ _ hx ?_))
  rw [dist_comm]
  exact ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (Edge.mesh_range hn hq)).trans he.le

def spatialSum (n : ℕ) (g : Plane → ℝ) (Y : Lattice → ℝ) (d : Lattice) :=
  (∑ p ∈ sites n, g (meshPoint n p) * Y (p+d)) / (n:ℝ)^2

theorem spatialSum_shift (hn : 0 < n) (hd : tsupport g ⊆ openSquare)
    (hs : ∀ p, g (meshPoint n p) ≠ 0 → p+d ∈ sites n) (Y : Lattice → ℝ) :
    spatialSum n g Y d =
      (∑ p ∈ sites n, g (meshPoint n (p-d)) * Y p) / (n:ℝ)^2 := by
  let u (p : Lattice) := g (meshPoint n (p-d)) * Y p
  have he : (∑ p ∈ sites n, g (meshPoint n p) * Y (p+d)) =
      ∑ p ∈ (sites n).image (·+d), u p := by
    rw [sum_image (add_left_injective d).injOn]
    simp only [u,add_sub_cancel_right]
  rw [spatialSum,he]
  congr 1
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro p _ hp
    have ha : g (meshPoint n (p-d)) = 0 := by
      by_contra h
      exact hp (by simpa using hs _ h)
    simp [u,ha]
  intro p _ hp
  have ha : meshPoint n (p-d) ∉ tsupport g := fun h =>
    hp (mem_image.mpr ⟨p-d,mesh_open_site hn (hd h),sub_add_cancel _ _⟩)
  rw [image_eq_zero_of_notMem_tsupport ha,zero_mul]

theorem spatialSum_close (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ openSquare) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Sweep.square 0 (blockSide n),
      ∀ Y : Lattice → ℝ, (∀ p, |Y p| ≤ B) →
        |spatialSum n g Y d - spatialSum n g Y 0| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg)
    (ε/B) (div_pos he hB)
  filter_upwards [eventually_gt_atTop 0,blockSide_small.eventually_lt_const hδ,
    supported_margin hc hd] with n hn he' hm
  intro d hD Y hY
  simp only [mem_square,Prod.fst_zero,Prod.snd_zero,sub_zero] at hD
  have hs (p) (hp : g (meshPoint n p) ≠ 0) : p+d ∈ sites n := by
    apply hm p hp
    simpa [mem_square] using hD
  rw [spatialSum_shift hn hd hs,spatialSum,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) he.le)
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [add_zero,← sub_mul,abs_mul]
  have hq : p-d ∈ Sweep.square p (blockSide n) := by
    simp only [mem_square,Prod.fst_sub,Prod.snd_sub,abs_le] at *
    omega
  have hh := h (((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (Edge.mesh_range hn hq)).trans_lt he')
  rw [Real.dist_eq,abs_sub_comm] at hh
  exact (mul_le_mul hh.le (hY p) (abs_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hB.ne')

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! A bounded centred statistic stable on every mesoscopic square has
vanishing correlation with spatially averaged tile measurements. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves

variable {q n l : ℕ} {A B : ℝ} {g : Plane → ℝ} {H : ∀ n, ASM n → ℝ}

def weightedLocal (F : Tile q → ℝ) (i : Lattice) (g : Plane → ℝ) (M : ASM n) :=
  (∑ p ∈ sites n, g (meshPoint n p) * F (restrict q (p-i) M)) / (n:ℝ)^2

theorem Stable.weighted_block (h : Stable H A) (F : Tile q → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => spatialSum n g (blockPair F (H n) (blockSide n)) 0) atTop (𝓝 0) := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  let Y := fun n => blockPair F (H n) (blockSide n)
  have hb (n p) : |Y n p| ≤ A*B := blockPair_bound F (h.bound n) hF h.pos.le _ _
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have hu : Tendsto (fun n => ∫ z in tsupport g, g z * Y n (locator n z)) atTop
      (𝓝 (∫ _z in tsupport g, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * (A*B))
    · intro n
      exact hi.integrableOn.aestronglyMeasurable.mul
        ((measurable_of_countable (Y n)).comp (measurable_locator n)).aestronglyMeasurable
    · exact hi.integrableOn.norm.mul_const _
    · intro n
      apply Eventually.of_forall
      intro z
      rw [norm_mul,Real.norm_eq_abs (Y ..)]
      exact mul_le_mul_of_nonneg_left (hb n _) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (show IsCompact (tsupport g) from hc).measurableSet,
        ae_restrict_of_ae_restrict_of_subset hd regular_liquid] with z hz hr
      simpa only [mul_zero] using (h.block_zero F (hd hz).1 hr.1 hr.2.1).const_mul (g z)
  have eq (n : ℕ) : (∫ z in tsupport g, g z * Y n (locator n z)) =
      ∫ z, g z * Y n (locator n z) := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  simp only [eq,integral_zero] at hu
  have hv := quadrature hg hc (fun _ hz => (hd hz).1) Y (mul_pos h.pos hB) hb
  simpa only [spatialSum,add_zero,sub_add_cancel,Y] using hv.add hu

def sitePair (F : Tile q → ℝ) (K : ASM n → ℝ) (p : Lattice) :=
  𝔼 M, K M * F (restrict q p M)

theorem blockPair_sum (F : Tile q → ℝ) (K : ASM n → ℝ) (g : Plane → ℝ) (l : ℕ) :
    spatialSum n g (blockPair F K l) 0 =
      𝔼 c ∈ centers l, spatialSum n g (sitePair F K) (c-Embed.corner l) := by
  have he (p : Lattice) : blockPair F K l p =
      𝔼 c ∈ centers l, sitePair F K (p+(c-Embed.corner l)) := by
    simp only [blockPair,blockMean,sitePair,mul_expect]
    exact expect_comm ..
  simp only [spatialSum,add_zero,he,mul_expect,← expect_div,expect_sum_comm]

theorem weighted_pair (F : Tile q → ℝ) (K : ASM n → ℝ) (i : Lattice) (g : Plane → ℝ) :
    (𝔼 M, K M * weightedLocal F i g M) = spatialSum n g (sitePair F K) (-i) := by
  simp only [weightedLocal,spatialSum,sitePair,← sub_eq_add_neg,← mul_div_assoc,mul_sum,
    ← expect_div,expect_sum_comm,mul_expect]
  simp only [mul_left_comm]

theorem Stable.weighted_zero (h : Stable H A) (F : Tile q → ℝ) (i : Lattice)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => 𝔼 M, H n M * weightedLocal F i g M) atTop (𝓝 0) := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  have hb (n p) : |sitePair F (H n) p| ≤ A*B := by
    refine (abs_expect_le ..).trans (expect_le univ_nonempty fun M _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (h.bound n _) (hF _) (abs_nonneg _) h.pos.le
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/3 := by positivity
  have hu := spatialSum_close hg hc (fun _ hz => (hd hz).1) (mul_pos h.pos hB) he'
  filter_upwards [hu,Metric.tendsto_nhds.mp (h.weighted_block F hg hc hd) _ he',
    blockSide_large.eventually (eventually_ge_atTop (i.1.natAbs+i.2.natAbs))]
    with n hs ht hn
  let Y := sitePair F (H n)
  have hi : -i ∈ Sweep.square 0 (blockSide n) := by
    simp only [Sweep.mem_square,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,abs_le]
    omega
  have hv := hs _ hi Y (hb n)
  have hw :
      |spatialSum n g (blockPair F (H n) (blockSide n)) 0 - spatialSum n g Y 0| ≤ ε/3 := by
    have hne := card_pos.mp (by exact_mod_cast centers_pos (blockSide n) :
      0 < #(centers (blockSide n)))
    rw [blockPair_sum,← expect_const hne (spatialSum n g Y 0),← expect_sub_distrib]
    apply (abs_expect_le ..).trans
    refine expect_le hne fun c hc => hs _ ?_ _ (hb n)
    have hm := centers_deep (Nat.zero_le _) c hc
    simp only [Sweep.mem_square,Trace.Deep,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_zero,Prod.snd_zero,abs_le,Nat.cast_zero] at hm ⊢
    omega
  rw [weighted_pair]
  apply lt_of_le_of_lt (dist_triangle _ (spatialSum n g Y 0) _)
  apply lt_of_le_of_lt (add_le_add le_rfl
    (dist_triangle _ (spatialSum n g (blockPair F (H n) (blockSide n)) 0) _))
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (spatialSum n g Y 0)]
  rw [Real.dist_eq] at ht
  rw [Real.dist_eq]
  linarith only [hv,hw,ht]

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Resampling a square changes a bounded spatial average by at most
a constant times the fraction of sites in that square. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves Contour Sweep

variable {q n l : ℕ} {A B : ℝ} {g : Plane → ℝ} {F : Tile q → ℝ} {i p a : Lattice} {M : ASM n}

theorem weightedLocal_bound (hF : ∀ t, |F t| ≤ B) (hg : ∀ z, |g z| ≤ A)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (i : Lattice) (M : ASM n) :
    |weightedLocal F i g M| ≤ A*B := by
  by_cases hn : 0 < n
  · rw [weightedLocal,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) (by positivity))
    conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hg _) (hF _) (abs_nonneg _) ha
  simp [weightedLocal,Nat.eq_zero_of_not_pos hn,mul_nonneg ha hb]

theorem offset_inside (i : Lattice) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p, ∀ t ∈ Moves.box q, p-i+t ∈ Sweep.square p (blockSide n) := by
  filter_upwards [blockSide_large.eventually
    (eventually_ge_atTop (q+i.1.natAbs+i.2.natAbs))] with n hn p t ht
  have := in_box.mp ht
  simp only [mem_square,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_le]
  omega

private theorem unchanged_tile (hl : q ≤ l) (x : Board (region l a) M)
    (hp : p ∉ Sweep.square (a+i) l) (hf : Fits n q (p-i)) :
    restrict q (p-i) x.val = restrict q (p-i) M := by
  have hu (t) (ht : t ∈ Moves.box q) : table M (p-i+t) = table x.val (p-i+t) := by
    apply x.fixed _ (hf t ht)
    intro hx
    apply hp
    have h₁ := Moves.interior.mp (mem_region.mp hx)
    have h₂ := in_box.mp ht
    simp only [mem_square,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,abs_le] at h₁ ⊢
    omega
  have h₀ := hu 0 (box_iff.mpr (box_origin ..))
  rw [add_zero] at h₀
  apply ASM.Paper.Surface.Patch.ext_val
  intro t ht
  have h := box_iff.mpr ht
  rw [restrict_read _ _ h,restrict_read _ _ h,hu _ h,h₀]

theorem weightedLocal_change (hn : 0 < n) (hl : q ≤ l) (h₀ : 0 < l)
    (hF : ∀ t, |F t| ≤ B) (hg : ∀ z, |g z| ≤ A) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ p, g (meshPoint n p) ≠ 0 → Fits n q (p-i)) (x : Board (region l a) M) :
    |weightedLocal F i g x.val - weightedLocal F i g M| ≤
      9 * (A * (B+B)) * ((l:ℝ)/n)^2 := by
  let D := Sweep.square (a+i) l
  rw [weightedLocal,weightedLocal,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    ← sum_sub_distrib]
  have h (p) (_ : p ∈ sites n) :
      |g (meshPoint n p) * F (restrict q (p-i) x.val) -
        g (meshPoint n p) * F (restrict q (p-i) M)| ≤
      if p ∈ D then A*(B+B) else 0 := by
    rw [← mul_sub,abs_mul]
    split
    · exact mul_le_mul (hg _) ((abs_sub _ _).trans (add_le_add (hF _) (hF _))) (abs_nonneg _) ha
    next hp =>
      by_cases hz : g (meshPoint n p) = 0
      · simp [hz]
      simp [unchanged_tile hl x hp (hf p hz)]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum h))
    (sq_nonneg _)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter]
  have hcard : (#(sites n ∩ D):ℝ) ≤ (3*(l:ℝ))^2 := by
    apply (Nat.cast_le.mpr (card_le_card (inter_subset_right ..))).trans
    unfold D
    rw [Triangle.card_square]
    exact_mod_cast Nat.pow_le_pow_left (show 2*l+1 ≤ 3*l by omega) 2
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
    (sq_nonneg _)).trans_eq ?_
  ring

def centeredLocal (F : Tile q → ℝ) (i : Lattice) (g : Plane → ℝ) (n : ℕ) (M : ASM n) :=
  weightedLocal F i g M - 𝔼 W : ASM n, weightedLocal F i g W

theorem centeredLocal_stable (F : Tile q → ℝ) (i : Lattice) (hg : Continuous g)
    (hc : HasCompactSupport g) (hd : tsupport g ⊆ openSquare) :
    ∃ A : ℝ, Stable (centeredLocal F i g) A := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  obtain ⟨A,hA⟩ := hg.bounded_above_of_compact_support hc
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hv (n) (M : ASM n) : |weightedLocal F i g M| ≤ A*B :=
    weightedLocal_bound hF (by simpa only [Real.norm_eq_abs] using hA) ha hB.le i M
  refine ⟨A*B+A*B+1,by positivity,?_,?_,?_⟩
  · intro n M
    refine (abs_sub _ _).trans (le_trans (add_le_add (hv n M) ?_) (le_add_of_nonneg_right one_pos.le))
    exact (abs_expect_le ..).trans (expect_le univ_nonempty fun _ _ => hv n _)
  · intro n
    rw [show centeredLocal F i g n = fun M =>
        weightedLocal F i g M - 𝔼 W : ASM n, weightedLocal F i g W by rfl,
      expect_sub_distrib,Fintype.expect_const,sub_self]
  intro ε he
  have ht := (blockSide_small.pow 2).const_mul (9 * (A*(B+B)))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  filter_upwards [ht.eventually_lt_const he,supported_margin hc hd,offset_inside i q,
    blockSide_large.eventually (eventually_ge_atTop (q+1)),eventually_gt_atTop 0]
    with n h h₁ h₂ hl hn
  intro a M x
  rw [centeredLocal,centeredLocal,sub_sub_sub_cancel_right]
  exact (weightedLocal_change hn (by omega) (by omega) hF
    (by simpa only [Real.norm_eq_abs] using hA) ha hB.le
    (fun p hp t ht => Moves.subset (h₁ p hp (h₂ _ _ ht))) x).trans h.le

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Convergence in mean of a spatial average. Test against its own
centred value to bound the variance, then use the ordinary mean law. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves

variable {q : ℕ} {g : Plane → ℝ} {U : ∀ n, ASM n → ℝ}

theorem weightedLocal_variance (F : Tile q → ℝ) (i : Lattice)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => 𝔼 M : ASM n, (centeredLocal F i g n M)^2) atTop (𝓝 0) := by
  obtain ⟨A,h⟩ := centeredLocal_stable F i hg hc (fun _ hz => (hd hz).1)
  apply (h.weighted_zero F i hg hc hd).congr
  intro n
  conv_rhs =>
    arg 2
    ext M
    rw [sq]
    rhs
    rw [centeredLocal]
  simp only [mul_sub,expect_sub_distrib,← expect_mul,h.zero,zero_mul,sub_zero]

theorem weightedLocal_mean (F : Tile q → ℝ) (i : Lattice)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => 𝔼 M : ASM n, weightedLocal F i g M) atTop
      (𝓝 (∫ z, g z * spatialLimit F z)) := by
  simpa only [weightedLocal,← expect_div,expect_sum_comm,← mul_expect] using
    pointMean_sum F i hg hc hd

theorem weightedLocal_L1 (F : Tile q → ℝ) (i : Lattice)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => 𝔼 M : ASM n, |weightedLocal F i g M - ∫ z, g z * spatialLimit F z|)
      atTop (𝓝 0) := by
  let a := ∫ z, g z * spatialLimit F z
  let m (n : ℕ) := 𝔼 M : ASM n, weightedLocal F i g M
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(weightedLocal_variance F i hg hc hd).eventually_lt_const
    (show 0 < (ε/2)^2 by positivity),
    Metric.tendsto_nhds.mp (weightedLocal_mean F i hg hc hd) _ (half_pos he)] with n hv hm
  have he' : 0 < ε/2 := half_pos he
  have h (M : ASM n) : 2*(ε/2)*|centeredLocal F i g n M| ≤
      (centeredLocal F i g n M)^2 + (ε/2)^2 := by
    nlinarith only [sq_nonneg (|centeredLocal F i g n M| - ε/2),
      sq_abs (centeredLocal F i g n M)]
  have hh := expect_le_expect (s := univ) (fun M _ => h M)
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at hh
  have hl : (𝔼 M : ASM n, |centeredLocal F i g n M|) < ε/2 :=
    lt_of_mul_lt_mul_left (by linarith only [hv,hh]) (by positivity : 0 ≤ 2*(ε/2))
  rw [Real.dist_eq] at hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg (fun _ _ => abs_nonneg _))]
  refine (expect_le_expect (fun M _ => abs_sub_le (weightedLocal F i g M) (m n) a)).trans_lt ?_
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_lt_add hl hm).trans_eq (add_halves ε)

theorem weightedLocal_board (F : Tile q → ℝ) (i : Lattice)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      |weightedLocal F i g x.val - ∫ z, g z * spatialLimit F z|) atTop (𝓝 0) := by
  apply (weightedLocal_L1 F i hg hc hd).congr
  intro n
  exact (Fintype.expect_equiv (Board.full (W n)) _ _ (fun _ => rfl)).symm

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Integrated activity, passage to the full intensity and finite-cutoff
quadrature of spatial observations. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MassLaw
open Moves SmoothGrid Embed

variable {k : ℕ} {K : Set Plane} {g : Plane → ℝ} (L : Rule)

theorem Rule.level_ae (hm : MeasurableSet K) (hu : K ⊆ liquid) (k : ℕ) :
    AEStronglyMeasurable (L.level k) (volume.restrict K) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (measurable_spatialAt (L.tile k) n).aestronglyMeasurable)
    (spatial_ae (L.tile k) hm hu)

theorem Rule.activity_ae (hm : MeasurableSet K) (hu : K ⊆ liquid) :
    AEStronglyMeasurable L.activity (volume.restrict K) :=
  aestronglyMeasurable_of_tendsto_ae atTop (L.level_ae hm hu)
    ((ae_restrict_mem hm).mono fun _ hz => L.level_tendsto (liquid_regular (hu hz)))

theorem Rule.mem (hk : IsCompact K) (hu : K ⊆ liquid) :
    MemLp L.activity ⊤ (volume.restrict K) := by
  obtain ⟨b,D,hb,h⟩ := L.bounds hk hu
  refine memLp_top_of_bound (L.activity_ae hk.measurableSet hu) D ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  rw [Real.norm_eq_abs,abs_of_pos (hb.trans_le (h z hz).1)]
  exact (h z hz).2

theorem Rule.integral_limit (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) :
    Tendsto (fun k : ℕ => ∫ z, g z * L.level (k+1) z) atTop
      (𝓝 (∫ z, g z * L.activity z)) := by
  have hk : IsCompact (tsupport g) := hc
  obtain ⟨b,D,hb,h⟩ := L.uniform hk hd
  have he (u : Plane → ℝ) :
      (∫ z, g z * u z) = ∫ z in tsupport g, g z * u z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  simp only [he]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * D)
  · exact fun k => hg.aestronglyMeasurable.mul (L.level_ae hk.measurableSet hd (k+1))
  · exact (hg.continuousOn.integrableOn_compact hk).norm.mul_const D
  · intro k
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    have ha := h z hz (k+1) (Nat.succ_pos _)
    rw [norm_mul, Real.norm_eq_abs (L.level ..),abs_of_pos (hb.trans_le ha.1)]
    exact mul_le_mul_of_nonneg_left ha.2 (norm_nonneg _)
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  exact ((L.level_tendsto (liquid_regular (hd hz))).comp (tendsto_add_atTop_nat 1)).const_mul _

theorem Rule.sum_tendsto (hk : 0 < k) (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (W : ∀ n, ASM n) :
    Tendsto (fun n => L.sum k (W n) g) atTop (𝓝 (∫ z, g z * L.level k z)) := by
  have hr := IsCompact_runs (U := tsupport g) hc (fun z hz => liquid_regular (hd hz))
  obtain ⟨A,C,c,hA,_,_,h⟩ := hr.interior hc (fun z hz => (hd hz).1)
  apply (pointMean_sum (L.tile k) ((k:ℤ),(k:ℤ)) hg hc hd).congr'
  filter_upwards [h,eventually_ge_atTop (k*A)] with n hn hn'
  unfold Rule.sum
  apply congrArg (· / (n:ℝ)^2)
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : meshPoint n p ∈ tsupport g
  · have hf : Fits n (2*k) (lowerCorner p k) := by
      intro i hi
      apply Moves.subset
      apply (hn _ hp).1
      exact smaller_square ((Nat.le_div_iff_mul_le hA).mpr hn') (corner_box.mpr (box_iff.mp hi))
    rw [L.read_mean hk (W n) hf]
    rfl
  rw [image_eq_zero_of_notMem_tsupport hp,zero_mul,zero_mul]

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! Mass law for the physical labels. The limit is the untruncated
local activity and is bounded above and below on compact liquid patches. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MassLaw
open Moves SmoothGrid Edge

private theorem diagonal {F H : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {a D : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      |F n - G n k| ≤ D * (1/(n:ℝ) + 1/(k:ℝ)))
    (hg : ∀ k, 0 < k → Tendsto (fun n => G n k) atTop (𝓝 (H k)))
    (hh : Tendsto (fun k => H (k+1)) atTop (𝓝 a)) : Tendsto F atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => D * (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_mul D
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/4 := by positivity
  obtain ⟨k,hk,hk'⟩ := ((Metric.tendsto_nhds.mp hh _ hp).and
    ((ht.comp (tendsto_add_atTop_nat 1)).eventually_lt_const hp)).exists
  filter_upwards [h,Metric.tendsto_nhds.mp (hg (k+1) (Nat.succ_pos _)) _ hp,
    ht.eventually_lt_const hp] with n hn hn' hD
  have he' := hn (k+1) (Nat.succ_pos _)
  rw [mul_add,← Real.dist_eq] at he'
  change D * (1/((k+1:ℕ):ℝ)) < ε/4 at hk'
  linarith only [hk,hk',hn',he',hD,dist_triangle (F n) (G n (k+1)) a,
    dist_triangle (G n (k+1)) (H (k+1)) a]

variable {Ω : Set Plane} {f g : Plane → ℝ} (L : Rule) (W : ∀ n, ASM n)
    {R : ∀ n, Rank (Board (sites n) (W n))}

theorem Rule.law (hR : ∀ n, L.Realizes (R n)) (hu : Ω ⊆ liquid)
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    Tendsto (fun n => pair ((R n).graph.markWeight ((n:ℝ)^2) (normalizer (sites n) (W n)))
      (sampled (R n) f) (sampled (R n) g)) atTop (𝓝 (∫ z, g z * L.activity z * f z)) := by
  obtain ⟨A,hA,fa⟩ := test_bound hf
  obtain ⟨B,hB,gb⟩ := test_bound hg
  obtain ⟨C,hC⟩ := hf.regular
  have hs : tsupport g ⊆ liquid := hg.2.2.trans hu
  have hr := IsCompact_runs hg.2.1 (fun z hz => liquid_regular (hs hz))
  obtain ⟨D,hd⟩ := L.compare (f := f) (g := g) hr (le_max_of_le_left hA) hB
    (fun x => (fa x).trans (le_max_left _ C)) (fun x y => by
      rw [dist_eq_norm]
      exact (hC.lip x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    gb Set.Subset.rfl
  have h := hf.mul hg.1
  rw [show (fun z => g z * L.activity z * f z) = (fun z => (f*g) z * L.activity z) from
    funext fun z => by rw [Pi.mul_apply]; ring]
  exact diagonal (G := fun n k => L.sum k (W n) (f*g))
    (hd.mono fun n hn => hn (W n) (R n) (hR n))
    (fun _ hk => L.sum_tendsto hk h.1.continuous h.2.1 (h.2.2.trans hu) W)
    (L.integral_limit h.1.continuous h.2.1 (h.2.2.trans hu))

theorem Rule.effective (hR : ∀ n, L.Realizes (R n)) (ho : IsOpen Ω)
    (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    {l : Filter ℕ} (hl : l ≤ atTop) :
    ∃ B : ℝ, Effective.Activity (volume.restrict Ω) Ω L.activity B l
      (fun n => (R n).graph.markWeight ((n:ℝ)^2) (normalizer (sites n) (W n))) (labels R) := by
  obtain ⟨b,D,hb,h⟩ := L.bounds hk hu
  have ha : ∀ᵐ z ∂volume.restrict Ω, b ≤ L.activity z :=
    (ae_restrict_mem ho.measurableSet).mono fun z hz => (h z (subset_closure hz)).1
  refine ⟨1/b,(L.mem hk hu).mono_measure (Measure.restrict_mono subset_closure le_rfl),
    ha.mono fun _ hz => hb.trans_le hz,?_,by positivity,?_⟩
  · filter_upwards [ha] with z hz
    rw [one_div,le_inv_mul_iff₀ hb,mul_one]
    exact hz
  intro f g hf hg
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hg.out hz])]
  exact (L.law W hR (subset_closure.trans hu) hf hg).mono_left hl

end AlternatingHeight.Heat.MassLaw
