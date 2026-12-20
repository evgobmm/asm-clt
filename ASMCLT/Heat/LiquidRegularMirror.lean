module

public import Mathlib.MeasureTheory.Function.Floor
public import ASMCLT.Heat.GridPinned
public import ASMLimitShape.CandidateDomain

@[expose] public section

noncomputable section
/-! One deterministic side sequence for all slopes, positions, and local
tests. On scale m the macroscopic error is at most 1/m² off an event of
probability 1/m. A block occupies approximately 1/m of the side. -/

open ASM.Paper.Surface Finset Filter
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed

def goodScale (n m : ℕ) :=
  m^2 ≤ n ∧ (𝔼 M : ASM n, shapeBad (1/(m:ℝ)^2) M) ≤ 1/(m:ℝ)

def steps (n : ℕ) := Nat.findGreatest (goodScale n) n

def blockSide (n : ℕ) := n / steps n

private theorem available {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, m ≤ n ∧ goodScale n m :=
  (eventually_ge_atTop m).and ((eventually_ge_atTop (m^2)).and
    (shapeBad_eventually (by positivity) (by positivity)))

private theorem steps_large : Tendsto steps atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [available (Nat.succ_pos m)] with n hn
  exact (Nat.le_succ m).trans (Nat.le_findGreatest hn.1 hn.2)

private theorem steps_spec : ∀ᶠ n in atTop,
    goodScale n (steps n) ∧ 0 < steps n ∧ steps n ≤ blockSide n ∧
      blockSide n * steps n ≤ n ∧ n ≤ 2 * blockSide n * steps n := by
  filter_upwards [available (show 0 < 1 by decide),steps_large.eventually (eventually_gt_atTop 0)]
    with n hn hp
  have hg : goodScale n (steps n) := Nat.findGreatest_spec hn.1 hn.2
  have hs : steps n ≤ blockSide n := (Nat.le_div_iff_mul_le hp).mpr (by simpa [sq] using hg.1)
  refine ⟨hg,hp,hs,Nat.div_mul_le_self ..,?_⟩
  have h : n < steps n * (blockSide n + 1) := Nat.lt_mul_div_succ n hp
  rw [mul_comm] at h
  exact h.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem blockSide_large : Tendsto blockSide atTop atTop :=
  tendsto_atTop_mono' _ (steps_spec.mono (fun _ h => h.2.2.1)) steps_large

private theorem steps_small : Tendsto (fun n => 1/(steps n:ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp steps_large

theorem blockSide_small : Tendsto (fun n => (blockSide n:ℝ)/n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ steps_small
  filter_upwards [steps_spec,eventually_gt_atTop 0] with n h hn
  have hp := h.2.1
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h.2.2.2.1

/-- The selected squares dominate the global shape error in probability. -/
theorem blockSide_law {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, (𝔼 M : ASM n, shapeBad δ M) ≤ τ ∧
      2*δ*n ≤ τ*blockSide n := by
  filter_upwards [steps_spec,steps_small.eventually_lt_const (show 0 < τ/4 by positivity)]
    with n hn hsmall
  obtain ⟨hg,hm,_,_,hup⟩ := hn
  refine ⟨_,hg.2.trans (by linarith),?_⟩
  have h' : (n:ℝ) ≤ 2 * blockSide n * steps n := by exact_mod_cast hup
  apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2 * (1/(steps n:ℝ)^2))).trans
  calc
    _ = 4 * (1/(steps n:ℝ)) * blockSide n := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem spatial_scale (F : Tile q → ℝ) {σ ε : ℝ} (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {p : Lattice} {a b : ℝ},
      Fits n (blockSide n) p → a ∈ Set.Icc (2*σ) (1-2*σ) → b ∈ Set.Icc (2*σ) (1-2*σ) →
      PlanarBlock n (blockSide n) p a b τ →
      |spatialMean F n (blockSide n) p - localLimit F a b| ≤ ε := by
  obtain ⟨τ,hτ,L,h⟩ := spatial_finite F hs he
  refine ⟨τ,hτ,?_⟩
  filter_upwards [steps_spec,steps_small.eventually_lt_const (show 0 < τ/4 by positivity),
      blockSide_large.eventually (eventually_ge_atTop L),eventually_gt_atTop 0]
    with n hn hsmall hl hp p a b hfit ha hb ht
  obtain ⟨hg,hm,_,_,hup⟩ := hn
  refine h hp (hg.2.trans (by linarith)) hl hfit ?_ ha hb ht
  have h' : (n:ℝ) ≤ 2 * blockSide n * steps n := by exact_mod_cast hup
  apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2 * (1/(steps n:ℝ)^2))).trans
  calc
    _ = 4 * (1/(steps n:ℝ)) * blockSide n := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Blow up one block at a differentiability point of the limit shape. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Topology Classical

namespace AlternatingHeight.Heat.Embed

variable {n l q : ℕ} {z : Plane} {i p : Lattice} {τ : ℝ}

def locator (n : ℕ) (z : Plane) : Lattice := (⌊n*z.1⌋,⌊n*z.2⌋)

theorem fits_locator (hz : z ∈ openSquare) :
    ∀ᶠ n in atTop, Fits n (blockSide n) (locator n z) := by
  have hd := lt_min (sub_pos.mpr hz.1.2) (sub_pos.mpr hz.2.2)
  filter_upwards [blockSide_small.eventually_lt_const hd,eventually_gt_atTop 0] with n hn hp
  have h (x : ℝ) (hx : (blockSide n:ℝ)/n < 1-x) : ⌊n*x⌋ + blockSide n ≤ (n:ℤ) := by
    rw [div_lt_iff₀ (by positivity)] at hx
    exact_mod_cast (show (⌊n*x⌋:ℝ) + (blockSide n:ℝ) ≤ n by linarith only [hx,Int.floor_le (n*x)])
  exact fits_iff.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hz.1.1.le),
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hz.2.1.le),
    h _ (lt_min_iff.mp hn).1,h _ (lt_min_iff.mp hn).2⟩

theorem dist_locator (hn : 0 < n) (hl : 0 < l) (hi : i ∈ Moves.box l) (z : Plane) :
    dist (meshPoint n (locator n z+i)) z ≤ (l:ℝ)/n := by
  have h (x : ℝ) (j : ℤ) (ha : 0 ≤ j) (hb : j ≤ l) :
      dist (((⌊n*x⌋:ℝ)+j)/n) x ≤ (l:ℝ)/n := by
    rw [Real.dist_eq,div_sub' (by positivity : (n:ℝ) ≠ 0),abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hu : (j:ℝ) ≤ l := by exact_mod_cast hb
    have ht : (1:ℝ) ≤ l := by exact_mod_cast hl
    rw [abs_le]
    constructor <;> linarith only [Int.lt_floor_add_one (n*x),Int.floor_le (n*x),hu,ht,
      show 0 ≤ (j:ℝ) by exact_mod_cast ha]
  obtain ⟨a,b,d,e⟩ := Moves.in_box.mp hi
  simp only [meshPoint,locator,Prod.dist_eq,Prod.fst_add,Prod.snd_add,Int.cast_add]
  exact max_le (h _ _ a d) (h _ _ b e)

private theorem tangent_linear (hn : 0 < n) (p i : Lattice) (z : Plane) :
    let D := fderiv ℝ candidate z
    n * (D (meshPoint n (p+i) - z) - D (meshPoint n p - z)) =
      plane (grad candidate z).1 (grad candidate z).2 i := by
  have h : (n:ℝ) • (meshPoint n (p+i) - meshPoint n p) =
      (i.1:ℝ) • ((1,0) : Plane) + (i.2:ℝ) • ((0,1) : Plane) := by
    ext <;> simp [meshPoint] <;> field_simp <;> ring
  dsimp only [plane,grad]
  rw [← map_sub,sub_sub_sub_cancel_right,← smul_eq_mul,← map_smul,h,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem tangent_block (hd : DifferentiableAt ℝ candidate z) (ht : 0 < τ) :
    ∀ᶠ n in atTop, PlanarBlock n (blockSide n) (locator n z)
      (grad candidate z).1 (grad candidate z).2 τ := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hd.hasFDerivAt.isLittleO.bound (half_pos ht))
  filter_upwards [eventually_gt_atTop 0,blockSide_large.eventually (eventually_gt_atTop 0),
    blockSide_small.eventually_lt_const hδ] with n hn hl hs
  let D := fderiv ℝ candidate z
  have e (i) (hi : i ∈ Moves.box (blockSide n)) :
      |(n:ℝ) * (candidate (meshPoint n (locator n z+i)) - candidate z -
          D (meshPoint n (locator n z+i) - z))| ≤ τ/2 * blockSide n := by
    have hm := dist_locator hn hl hi z
    have ha := h (hm.trans_lt hs)
    rw [Real.norm_eq_abs,← dist_eq_norm] at ha
    rw [abs_mul,Nat.abs_cast]
    apply (mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul_of_nonneg_left hm (half_pos ht).le)) (Nat.cast_nonneg n)).trans_eq
    field_simp
  intro i hi
  have hz := e 0 (box_iff.mpr (box_origin ..))
  rw [add_zero,abs_le] at hz
  have ht' := abs_le.mp (e i hi)
  rw [← tangent_linear hn]
  change |(n:ℝ) * _ - (n:ℝ) * (D _ - D _)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hz,ht']

def spatialAt (F : Tile q → ℝ) (n : ℕ) (z : Plane) :=
  spatialMean F n (blockSide n) (locator n z)

def spatialLimit (F : Tile q → ℝ) (z : Plane) :=
  localLimit F (grad candidate z).1 (grad candidate z).2

theorem spatial_tendsto (F : Tile q → ℝ) (hz : z ∈ openSquare)
    (hd : DifferentiableAt ℝ candidate z) (hg : grad candidate z ∈ openSquare) :
    Tendsto (fun n => spatialAt F n z) atTop (𝓝 (spatialLimit F z)) := by
  obtain ⟨σ,hs,ha,hb⟩ := interior_margin hg.1 hg.2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨τ,ht,h⟩ := spatial_scale F hs (half_pos he)
  filter_upwards [h,fits_locator hz,tangent_block hd ht] with n hn h₁ h₂
  rw [Real.dist_eq]
  exact (hn h₁ ha hb h₂).trans_lt (half_lt_self he)

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Integrated block statistics on measurable subsets of the liquid. -/

open ASM.Paper ASM.Paper.Surface Filter MeasureTheory
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed

variable {q : ℕ} {D : Set Plane} {g : Plane → ℝ}

theorem measurable_locator (n : ℕ) : Measurable (locator n) := by
  unfold locator
  fun_prop

theorem measurable_spatialAt (F : Tile q → ℝ) (n : ℕ) : Measurable (spatialAt F n) :=
  (measurable_of_countable (spatialMean F n (blockSide n))).comp (measurable_locator n)

theorem spatial_ae (F : Tile q → ℝ) (hm : MeasurableSet D) (hd : D ⊆ liquid) :
    ∀ᵐ z ∂volume.restrict D, Tendsto (fun n => spatialAt F n z) atTop (𝓝 (spatialLimit F z)) := by
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae_restrict_of_subset hd regular_liquid]
    with z hz hr
  exact spatial_tendsto F (hd hz).1 hr.1 hr.2.1

theorem spatial_integral (F : Tile q → ℝ) (hm : MeasurableSet D) (hd : D ⊆ liquid)
    (hg : IntegrableOn g D) :
    Tendsto (fun n => ∫ z in D, g z * spatialAt F n z) atTop
      (𝓝 (∫ z in D, g z * spatialLimit F z)) := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * B)
  · exact fun n => hg.aestronglyMeasurable.mul (measurable_spatialAt F n).aestronglyMeasurable
  · exact hg.norm.mul_const B
  · intro n
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_eq_abs (spatialAt ..)]
    exact mul_le_mul_of_nonneg_left (spatialMean_bound F hF _ _ _) (norm_nonneg _)
  · exact (spatial_ae F hm hd).mono (fun z hz => hz.const_mul _)

theorem spatial_compact (F : Tile q → ℝ) (hc : IsCompact D) (hd : D ⊆ liquid)
    (hg : ContinuousOn g D) :
    Tendsto (fun n => ∫ z in D, g z * spatialAt F n z) atTop
      (𝓝 (∫ z in D, g z * spatialLimit F z)) :=
  spatial_integral F hc.measurableSet hd (hg.integrableOn_compact hc)

theorem spatial_full (F : Tile q → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => ∫ z, g z * spatialAt F n z) atTop
      (𝓝 (∫ z, g z * spatialLimit F z)) := by
  have eq (f : Plane → ℝ) : (∫ z, g z * f z) = ∫ z in tsupport g, g z * f z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    exact fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  simp_rw [eq]
  exact spatial_compact F hc hd hg.continuousOn

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Translation in a continuous compactly supported cost removes the
spatial averaging of expected tile observations. -/

open ASM.Paper ASM.Paper.Surface Filter Finset MeasureTheory
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Embed

variable {q n : ℕ} {g : Plane → ℝ} {B ε : ℝ}

/-- A single observation, with no spatial averaging. -/
def pointMean (F : Tile q → ℝ) (n : ℕ) (z : Plane) :=
  𝔼 M : ASM n, F (restrict q (locator n z) M)

theorem locator_translate (hn : 0 < n) (z : Plane) (i : Lattice) :
    locator n (z + meshPoint n i) = locator n z + i := by
  simp only [locator,meshPoint,Prod.fst_add,Prod.snd_add,mul_add,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Int.floor_add_intCast]
  rfl

variable (F : Tile q → ℝ)

theorem spatialAt_eq (hn : 0 < n) (z : Plane) : spatialAt F n z =
    𝔼 c ∈ centers (blockSide n), pointMean F n (z + meshPoint n (c-corner (blockSide n))) := by
  simp only [spatialAt,spatialMean,blockMean,pointMean,locator_translate hn]
  exact expect_comm ..

theorem pointMean_bound (hF : ∀ t, |F t| ≤ B) (n : ℕ) (z : Plane) : |pointMean F n z| ≤ B :=
  (abs_expect_le ..).trans (expect_le univ_nonempty fun _ _ => hF _)

theorem measurable_pointMean (n : ℕ) : Measurable (pointMean F n) :=
  (measurable_of_countable (fun p => 𝔼 M : ASM n, F (restrict q p M))).comp (measurable_locator n)

theorem integrable_pointMean (hg : Integrable g) (n : ℕ) (a : Plane) :
    Integrable (fun z => g z * pointMean F n (z+a)) := by
  obtain ⟨B,_,hF⟩ := tile_bounded F
  apply (hg.norm.mul_const B).mono'
  · exact hg.aestronglyMeasurable.mul
      ((measurable_pointMean F n).comp (measurable_id.add_const a)).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [norm_mul,Real.norm_eq_abs (pointMean ..)]
    exact mul_le_mul_of_nonneg_left (pointMean_bound F hF n _) (norm_nonneg _)

theorem test_shift (hg : Continuous g) (hc : HasCompactSupport g) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ a : Plane, ‖a‖ ≤ δ → ∀ n : ℕ,
      |(∫ z, g z * pointMean F n (z+a)) - ∫ z, g z * pointMean F n z| ≤ ε := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  let D := Metric.cthickening 1 (tsupport g)
  have hD : IsCompact D := IsCompact.cthickening hc
  have hD' : IsCompact (Metric.cthickening 1 D) := hD.cthickening
  let η := ε / (B * (volume.real D + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hD'.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  refine ⟨min 1 δ,lt_min one_pos hδ,?_⟩
  intro a ha n
  have dist (z : Plane) : dist z (z+a) ≤ min 1 δ := by
    simpa only [dist_eq_norm,show z-(z+a) = -a by abel,norm_neg] using ha
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have hi' : Integrable (fun z => g z * pointMean F n z) := by
    simpa only [add_zero] using integrable_pointMean F hi n 0
  let f := fun z => g z * pointMean F n (z+a) - g (z+a) * pointMean F n (z+a)
  have hf (z : Plane) (hz : z ∉ D) : f z = 0 := by
    have h₁ : z ∉ tsupport g := fun he => hz (Metric.mem_cthickening_of_dist_le z z 1 _ he
      (by simp))
    have h₂ : z+a ∉ tsupport g := fun he => hz (Metric.mem_cthickening_of_dist_le z _ 1 _ he
      ((dist z).trans (min_le_left ..)))
    simp only [f,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,
      zero_mul,sub_zero]
  rw [← integral_add_right_eq_self (fun z => g z * pointMean F n z) a,
    ← integral_sub (integrable_pointMean F hi n a) (hi'.comp_add_right a)]
  change |∫ z, f z| ≤ ε
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) hf,← Real.norm_eq_abs]
  apply le_trans (b := η*B*volume.real D)
  · apply norm_setIntegral_le_of_norm_le_const hD.measure_lt_top
    intro z hz
    have h₁ := Metric.mem_cthickening_of_dist_le z z 1 D hz (by simp)
    have h₂ := Metric.mem_cthickening_of_dist_le (z+a) z 1 D hz
      ((dist_comm _ _).trans_le ((dist z).trans (min_le_left ..)))
    have hu := h z h₁ (z+a) h₂ ((dist z).trans (min_le_right ..))
    rw [Real.dist_eq] at hu
    rw [show f z = (g z - g (z+a)) * pointMean F n (z+a) by simp only [f,sub_mul],Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hu (pointMean_bound F hF n _) (abs_nonneg _) hη.le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show B*volume.real D ≤ B*(volume.real D+1) by linarith)
    hη.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem spatialAt_integral (hg : Integrable g) (hn : 0 < n) :
    (∫ z, g z * spatialAt F n z) = 𝔼 c ∈ centers (blockSide n),
      ∫ z, g z * pointMean F n (z + meshPoint n (c-corner (blockSide n))) := by
  simp only [spatialAt_eq F hn,mul_expect]
  simp only [expect_eq_sum_div_card,integral_div]
  rw [integral_finsetSum _ (fun c _ => integrable_pointMean F hg n
    (meshPoint n (c-corner (blockSide n))))]

theorem pointMean_integral (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => ∫ z, g z * pointMean F n z) atTop
      (𝓝 (∫ z, g z * spatialLimit F z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := test_shift F hg hc (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp (spatial_full F hg hc hd) _ (half_pos he),
      blockSide_small.eventually_lt_const hδ,eventually_gt_atTop 0] with n hn hs hp
  apply lt_of_le_of_lt (dist_triangle _ (∫ z, g z * spatialAt F n z) _)
  refine (add_lt_add_of_le_of_lt ?_ hn).trans_eq (add_halves ε)
  have hu : (centers (blockSide n)).Nonempty := card_pos.mp (by exact_mod_cast centers_pos (blockSide n))
  rw [dist_comm,Real.dist_eq,spatialAt_integral F (hg.integrable_of_hasCompactSupport hc) hp,
    ← expect_const hu (∫ z, g z * pointMean F n z),← expect_sub_distrib]
  apply (abs_expect_le ..).trans
  refine expect_le hu (fun c hc' => h _ ?_ n)
  have h₁ := centers_deep (Nat.zero_le _) c hc'
  apply le_trans _ hs.le
  simp only [Trace.Deep,Nat.cast_zero] at h₁
  simp only [meshPoint,Prod.norm_def,Real.norm_eq_abs,abs_div,Nat.abs_cast,Prod.fst_sub,Prod.snd_sub]
  exact max_le (div_le_div_of_nonneg_right
    (by exact_mod_cast (show |c.1-(corner (blockSide n)).1| ≤ blockSide n by rw [abs_le]; omega)) (by positivity))
    (div_le_div_of_nonneg_right
    (by exact_mod_cast (show |c.2-(corner (blockSide n)).2| ≤ blockSide n by rw [abs_le]; omega)) (by positivity))

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! A sequence of arbitrarily flat blowups with a common interior slope
determines the derivative, by flatness improvement on the lattice. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology Classical

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {n : ℕ} {p z y : Plane} {ρ α : ℝ}

private def linearSlope (p : Plane) : Plane →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem linearSlope_apply (v : Plane) :
    linearSlope p v = p.1*v.1 + p.2*v.2 := rfl

theorem mesh_locator (z : Plane) :
    Tendsto (fun n : ℕ => meshPoint n (locator n z)) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hε] with n hn he
  have hi : (0:Lattice) ∈ Moves.box 1 := by simp [Moves.in_box]
  exact lt_of_le_of_lt (by simpa using dist_locator hn one_pos hi z :
    dist (meshPoint n (locator n z)) z ≤ (1:ℝ)/n) he

private theorem candidate_limit (hz : z ∈ openSquare) :
    Tendsto (fun n : ℕ => candidate (meshPoint n (locator n z))) atTop (𝓝 (candidate z)) := by
  have h (a : Plane) (ha : a ∈ openSquare) : ASM.Paper.Surface.clipped candidate a = candidate a := by
    rw [ASM.Paper.Surface.clipped,squareClip_eq ⟨⟨ha.1.1.le,ha.2.1.le⟩,ha.1.2.le,ha.2.2.le⟩]
  rw [← h z hz]
  refine ((clipped_candidate_domain.1.lipschitz.continuous.tendsto z).comp
    (mesh_locator z)).congr' ?_
  filter_upwards [(mesh_locator z).eventually
    ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem hz)] with n hn
  exact h _ hn

private def scaledAt (n : ℕ) (z : Plane) :=
  Board.mean (sites n) (Classical.ofNonempty : ASM n) 0 (locator n z) / n

private theorem scaledAt_limit (hz : z ∈ openSquare) :
    Tendsto (fun n : ℕ => scaledAt n z) atTop (𝓝 (candidate z)) := by
  have h : Tendsto (fun n : ℕ => scaledAt n z - candidate (meshPoint n (locator n z)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [mean_shape (half_pos hε), fits_locator hz, eventually_gt_atTop 0]
      with n hm hf hn
    obtain ⟨ha,hb,hc,hd⟩ := fits_iff.mp hf
    have hb' : locator n z ∈ Moves.box n := Moves.in_box.mpr ⟨ha,hb,by omega,by omega⟩
    rw [Real.dist_eq,sub_zero,scaledAt,div_sub' (by positivity : (n:ℝ) ≠ 0),
      abs_div,Nat.abs_cast, div_lt_iff₀ (by positivity)]
    exact (hm _ _ hb').trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))
  simpa using h.add (candidate_limit hz)

theorem square_of_near {q c : Lattice} (hn : 0 < n)
    (h : dist (meshPoint n q) (meshPoint n c) ≤ ρ) : q ∈ Sweep.square c ⌊ρ*n⌋₊ := by
  simp only [meshPoint, Prod.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast,
    max_le_iff, div_le_iff₀ (by positivity : 0 < (n:ℝ))] at h
  have h₁ (i j : ℤ) (he : |(i:ℝ)-j| ≤ ρ*n) : |i-j| ≤ (⌊ρ*n⌋₊:ℤ) := by
    have ha : (↑(i-j).natAbs : ℝ) ≤ ρ*n := by simpa using he
    simpa using (Int.ofNat_le.mpr (Nat.le_floor ha))
  exact Sweep.mem_square.mpr ⟨h₁ _ _ h.1,h₁ _ _ h.2⟩

private theorem scaled_near (hn : 0 < n) (hα : 0 < α) (hρ : 0 < ρ)
    (h : MeanNear (sites n) (Classical.ofNonempty : ASM n) (locator n z) p α ⌊ρ*n⌋₊)
    (hy : dist (meshPoint n (locator n y)) (meshPoint n (locator n z)) ≤ ρ) :
    |scaledAt n y - scaledAt n z - linearSlope p
      (meshPoint n (locator n y) - meshPoint n (locator n z))| ≤ α*ρ := by
  have hh := h _ (square_of_near hn hy)
  have he (q c : Lattice) : linearSlope p (meshPoint n q - meshPoint n c) =
      planeAt p.1 p.2 (q-c) / n := by
    simp [linearSlope_apply,meshPoint,planeAt]
    ring
  rw [he,scaledAt,scaledAt,← sub_div,← sub_div,abs_div,Nat.abs_cast,
    div_le_iff₀ (by positivity)]
  exact hh.trans ((mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hα.le).trans_eq
    (by ring))

private theorem derivative_of_flat {z p : Plane} (hz : z ∈ openSquare) (hp : p ∈ openSquare)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ∀ y : Plane, dist y z < r →
      |candidate y - candidate z - linearSlope p (y-z)| ≤ ε*r) :
    HasFDerivAt candidate (linearSlope p) z := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro α hα
  obtain ⟨η,hη,r₀,_,hD⟩ := flat_displacement hp (half_pos hα)
  obtain ⟨δ,hδ,hopen⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
  obtain ⟨r,hr,hle,hf⟩ := h (min δ (η/4)) (lt_min hδ (by positivity))
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hloc (y : Plane) (hy : dist y z < 2*ρ) : y ∈ openSquare ∧
      |candidate y - candidate z - linearSlope p (y-z)| ≤ η*ρ/2 := by
    have hi : dist y z < r := hy.trans_eq (by unfold ρ; ring)
    exact ⟨hopen (mem_ball.mpr (hi.trans_le (le_min_iff.mp hle).1)),
      (hf _ hi).trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq
        (by unfold ρ; ring))⟩
  have hi := initial_bound (linearSlope p) hη hρ hloc
  simp only [linearSlope_apply, mul_one, mul_zero, add_zero, zero_add, Prod.mk.eta] at hi
  filter_upwards [Metric.ball_mem_nhds z (half_pos hρ)] with y hy
  rw [Real.norm_eq_abs,← dist_eq_norm]
  have hy' := mem_ball.mp hy
  rcases eq_or_ne y z with rfl|hne
  · simp
  have hd := dist_pos.mpr hne
  have hlarge : Tendsto (fun n : ℕ => 2*dist y z * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have ht := (mesh_locator y).dist (mesh_locator z)
  have ht' := (linearSlope p).continuous.tendsto (y-z)
  have hh := (((scaledAt_limit (hloc y (by linarith)).1).sub (scaledAt_limit hz)).sub
    (ht'.comp ((mesh_locator y).sub (mesh_locator z)))).abs
  apply le_of_tendsto hh
  filter_upwards [hi, (mesh_locator z).eventually (Metric.ball_mem_nhds z hρ),
    hlarge.eventually (eventually_ge_atTop (r₀:ℝ)),
    ht.eventually_lt_const (by linarith : dist y z < 2*dist y z),
    eventually_gt_atTop 0] with n hn hc hge hnear hpos
  obtain ⟨fit,hflat⟩ := hn _ hc Classical.ofNonempty
  have hb := hD fit fit.region_subset hflat _ (Nat.le_floor hge)
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : 2*dist y z ≤ ρ)
      (Nat.cast_nonneg n)))
  exact (scaled_near hpos (half_pos hα) (by positivity) hb hnear.le).trans_eq (by ring)

theorem regular_of_flat {z p : Plane} (hz : z ∈ openSquare) (hp : p ∈ openSquare)
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ∀ y : Plane, dist y z < r →
      |candidate y - candidate z - (p.1*(y.1-z.1) + p.2*(y.2-z.2))| ≤ ε*r) :
    Regular z := by
  have hd := derivative_of_flat hz hp h
  refine ⟨hz,hd.differentiableAt,?_⟩
  simpa only [AlternatingHeight.grad,hd.fderiv,linearSlope_apply,mul_one,mul_zero,add_zero,
    zero_add,Prod.mk.eta] using hp

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Resolvent ASM.Paper.Calibration Set Filter MeasureTheory Real
open scoped Topology

namespace AlternatingHeight.Heat.LiquidRegular

open Metric

variable {z p : Plane} {r E : ℝ}

def err (z p y : Plane) : ℝ :=
  candidate y - candidate z - (p.1*(y.1-z.1) + p.2*(y.2-z.2))

private theorem mirror_x {y : Plane} (hy : y ∈ openSquare) :
    err z p y + err z p (1-y.1,y.2) = 2 * err z p (1/2,y.2) := by
  have hx : y.1 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy.1
  have hv : y.2 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy.2
  have hm := candidate_extension.2.2.2.1 _ (show (1:ℝ)/2 ∈ Icc 0 1 by constructor <;> norm_num) _ hv
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hm
  dsimp only [err]
  rw [candidate_extension.2.2.2.1 _ hx _ hv]
  linarith

private theorem mirror_y {y : Plane} (hy : y ∈ openSquare) :
    err z p y + err z p (y.1,1-y.2) = 2 * err z p (y.1,1/2) := by
  have hx : y.1 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy.1
  have hv : y.2 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy.2
  have hm := candidate_extension.2.2.2.2 _ hx _ (show (1:ℝ)/2 ∈ Icc 0 1 by constructor <;> norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hm
  dsimp only [err]
  rw [candidate_extension.2.2.2.2 _ hx _ hv]
  linarith

private theorem mirror_radius {x y : ℝ} (hx : x ≤ 1/2) (hy : 1/2 ≤ y)
    (hr : |y-x| ≤ r) : |1-y-x| ≤ r ∧ |1/2-x| ≤ r := by
  rw [abs_le] at hr
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem mirror_bound (hx : z.1 ≤ 1/2) (hy : z.2 ≤ 1/2)
    (hs : closedBall z r ⊆ openSquare) (hE : 0 ≤ E)
    (h : ∀ y ∈ closedBall z r, y.1 ≤ 1/2 → y.2 ≤ 1/2 → |err z p y| ≤ E) :
    ∀ y ∈ closedBall z r, |err z p y| ≤ 9 * E := by
  have hd (y : Plane) : y ∈ closedBall z r ↔ |y.1-z.1| ≤ r ∧ |y.2-z.2| ≤ r := by
    simp [Metric.mem_closedBall, Prod.dist_eq,Real.dist_eq]
  have he (y : Plane) (hb : y ∈ closedBall z r) (hv : y.2 ≤ 1/2) : |err z p y| ≤ 3 * E := by
    rcases le_total y.1 (1/2) with ha|ha
    · linarith [h y hb ha hv]
    obtain ⟨hu,hw⟩ := hd y |>.mp hb
    obtain ⟨hm,hn⟩ := mirror_radius hx ha hu
    have h₁ := h (1-y.1,y.2) ((hd _).mpr ⟨hm,hw⟩) (by dsimp; linarith) hv
    have h₂ := h (1/2,y.2) ((hd _).mpr ⟨hn,hw⟩) le_rfl hv
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [mirror_x (z := z) (p := p) (hs hb)]
  intro y hb
  rcases le_total y.2 (1/2) with ha|ha
  · linarith [he y hb ha]
  obtain ⟨hu,hw⟩ := (hd y).mp hb
  obtain ⟨hm,hn⟩ := mirror_radius hy ha hw
  have h₁ := he (y.1,1-y.2) ((hd _).mpr ⟨hu,hm⟩) (by dsimp; linarith)
  have h₂ := he (y.1,1/2) ((hd _).mpr ⟨hu,hn⟩) le_rfl
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [mirror_y (z := z) (p := p) (hs hb)]

theorem regular_mirror (v : Bool) {p : Plane} (hp : p ∈ openSquare)
    (h : SmoothGrid.Regular (flipPoint v p)) : SmoothGrid.Regular p := by
  have he : candidate =ᶠ[𝓝 p] mirrorHeight v candidate := by
    filter_upwards [square_nhds hp] with z hz
    have hx : z.1 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.1,hz.2.1⟩
    have hy : z.2 ∈ Icc (0 : ℝ) 1 := ⟨hz.1.2,hz.2.2⟩
    cases v
    · change candidate (z.1,z.2) = z.2 - candidate (1-z.1,z.2)
      rw [candidate_extension.2.2.2.1 _ hx _ hy, sub_sub_cancel]
    · change candidate (z.1,z.2) = z.1 - candidate (z.1,1-z.2)
      rw [candidate_extension.2.2.2.2 _ hx _ hy, sub_sub_cancel]
  have hg : grad candidate p = flipPoint (!v) (grad candidate (flipPoint v p)) := by
    change gradientOf candidate p = flipPoint (!v) (gradientOf candidate (flipPoint v p))
    rw [← mirror_gradient v h.2.1]
    simp only [gradientOf, he.fderiv_eq]
  refine ⟨hp,?_,hg.symm ▸ flip_open (!v) h.2.2⟩
  rw [he.differentiableAt_iff]
  have hf : DifferentiableAt ℝ (flipPoint v) p := by
    cases v <;> unfold flipPoint <;> simp
  have hc := h.2.1.comp p hf
  cases v
  · exact differentiableAt_snd.sub hc
  · exact differentiableAt_fst.sub hc

end AlternatingHeight.Heat.LiquidRegular
