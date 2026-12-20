module

public import ASMCLT.Heat.SpatialDecorrelate
public import ASMCLT.Heat.SpatialBoardCell

@[expose] public section

noncomputable section
/-! Replacing a tile observable by its local mean in a pairing against
bounded labels of bounded marked energy. -/

open ASM.Paper ASM.Paper.Surface Filter Finset MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Descend Moves Embed SmoothGrid

variable {n k : ℕ} {B E ε : ℝ} {g : Plane → ℝ}

theorem continuous_stat (hg : Continuous g) (hd : tsupport g ⊆ liquid) (F : Tile k → ℝ) :
    Continuous (g * spatialLimit F) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport g
  · have hu := hd hz
    have hp := (liquid_regular hu).2.2
    exact hg.continuousAt.mul ((localLimit_continuousAt F hp.1 hp.2).comp
      (liquid_grad_continuous hu))
  have he : g * spatialLimit F =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.eventually_mem hz] with y hy
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hy,zero_mul]
  exact continuousAt_const.congr he.symm

def fluctuation (g : Plane → ℝ) (F : Tile k → ℝ) (i : Lattice)
    (W : ∀ n, ASM n) (n : ℕ) (x : Board (sites n) (W n)) (p : Lattice) :=
  g (meshPoint n p) * (F (Embed.restrict k (p-i) x.val) - spatialLimit F (meshPoint n p))

theorem fluctuation_mean (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (F : Tile k → ℝ) (i : Lattice) (W : ∀ n, ASM n)
    (N : ℕ) (j : Lattice) :
    Tendsto (fun n => 𝔼 x, |empirical (fluctuation g F i W n) (cell N n j) x|) atTop
      (𝓝 0) := by
  let f := g * SquareHats.hat N j
  let h := f * spatialLimit F
  have hc' : HasCompactSupport f := hc.mul_right
  have hd' : tsupport f ⊆ liquid := tsupport_mul_subset_left.trans hd
  have hf : Continuous f := hg.mul (continuous_hat ..)
  have ht := weightedLocal_board F i hf hc' hd' W
  have hq := quadrature (continuous_stat hf hd' F) hc'.mul_right
    (fun _ hz => (hd' (tsupport_mul_subset_left hz)).1) (fun _ _ => 1)
    one_pos (fun _ _ => by simp)
  let S (n : ℕ) := (∑ p ∈ sites n, h (meshPoint n p))/(n:ℝ)^2
  have hh : Tendsto (fun n => |S n - ∫ z, h z|) atTop (𝓝 0) := by
    simpa only [mul_one,abs_zero] using hq.abs
  have hl := ht.add hh
  rw [zero_add] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => expect_nonneg fun _ _ => abs_nonneg _)
    (Eventually.of_forall fun n => ?_) hl
  have he (x : Board (sites n) (W n)) :
      empirical (fluctuation g F i W n) (cell N n j) x =
        weightedLocal F i f x.val - S n := by
    rw [empirical,weightedLocal]
    unfold S
    rw [← sub_div,← sum_sub_distrib]
    apply congrArg (· / (n:ℝ)^2)
    refine sum_congr rfl fun p _ => ?_
    simp only [fluctuation,cell,f,h,Pi.mul_apply]
    ring
  have hv : (𝔼 x : Board (sites n) (W n), |empirical (fluctuation g F i W n) (cell N n j) x|) ≤
      (𝔼 x : Board (sites n) (W n), |weightedLocal F i f x.val - ∫ z, h z|) +
        |S n - ∫ z, h z| := by
    simp_rw [he]
    rw [abs_sub_comm (S n),← Fintype.expect_const (ι := Board (sites n) (W n))
      |(∫ z, h z) - S n|,← expect_add_distrib]
    exact expect_le_expect fun _ _ => abs_sub_le ..
  exact hv

theorem fluctuation_label (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (F : Tile k → ℝ) (i : Lattice) (W : ∀ n, ASM n)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |u e| ≤ B) →
      markedEnergy u ≤ E →
      (𝔼 x, |empirical (fluctuation g F i W n) (label u x) x|) ≤ ε := by
  obtain ⟨M,hm,hF⟩ := tile_bounded F
  obtain ⟨A,hA⟩ := hg.bounded_above_of_compact_support hc
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  simp only [Real.norm_eq_abs] at hA
  refine decorrelate (fluctuation g F i W) (C := A*(M+M)) hc hd ?_ ?_
    (fun N _ j => fluctuation_mean hg hc hd F i W N j) hB hE he
  · intro n x p _ hn
    by_contra hp
    exact hn (by rw [fluctuation,image_eq_zero_of_notMem_tsupport hp,zero_mul])
  intro n x p _
  by_cases hp : meshPoint n p ∈ tsupport g
  · have hs := (liquid_regular (hd hp)).2.2
    rw [fluctuation,abs_mul]
    exact mul_le_mul (hA _) ((abs_sub _ _).trans
      (add_le_add (hF _) (localLimit_bound F hF hs.1 hs.2))) (abs_nonneg _) ha
  rw [fluctuation,image_eq_zero_of_notMem_tsupport hp,zero_mul,abs_zero]
  positivity

theorem uniform_quadrature (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : Lattice → ℝ, (∀ p, |f p| ≤ B) →
      |(∑ p ∈ sites n, g (meshPoint n p) * f p) / (n:ℝ)^2 -
        ∫ z, g z * f (locator n z)| ≤ ε := by
  let P (n : ℕ) (f : Lattice → ℝ) :=
    |(∑ p ∈ sites n, g (meshPoint n p) * f p) / (n:ℝ)^2 -
        ∫ z, g z * f (locator n z)| ≤ ε
  let Q (n : ℕ) (f : Lattice → ℝ) := (∀ p, |f p| ≤ B) ∧ ¬ P n f
  let F (n : ℕ) := if h : ∃ f, Q n f then h.choose else 0
  have hF (n) (p) : |F n p| ≤ B+1 := by
    unfold F
    split
    · next h => exact (h.choose_spec.1 p).trans (by linarith)
    · simp; linarith
  have ht := quadrature hg hc (fun _ hz => (hd hz).1) F (by positivity) hF
  filter_upwards [Metric.tendsto_nhds.mp ht ε he] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  intro f hf
  by_contra h
  have hq : ∃ f, Q n f := ⟨f,hf,h⟩
  have hp : P n (F n) := hn.le
  unfold F at hp
  rw [dite_eq_left hq] at hp
  exact hq.choose_spec.2 hp

theorem tile_label (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (F : Tile k → ℝ) (i : Lattice) (W : ∀ n, ASM n)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |u e| ≤ B) →
      markedEnergy u ≤ E →
      |(∑ p ∈ sites n, g (meshPoint n p) *
        𝔼 x, label u x p * F (Embed.restrict k (p-i) x.val))/(n:ℝ)^2 -
        ∫ z, g z * spatialLimit F z * meanRead u z| ≤ ε := by
  filter_upwards [fluctuation_label hg hc hd F i W hB hE (half_pos he),
    uniform_quadrature (continuous_stat hg hd F) hc.mul_right
      (tsupport_mul_subset_left.trans hd) hB (half_pos he)] with n hl hq
  intro u hu hm
  have hb (p) : |𝔼 x, label u x p| ≤ B :=
    (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ => label_bound hu hB x p)
  have hh := hq (fun p => 𝔼 x, label u x p) hb
  have ha := (abs_expect_le ..).trans (hl u hu hm)
  refine (abs_sub_le _ _ _).trans ((add_le_add ?_ hh).trans_eq (add_halves ε))
  apply le_trans _ ha
  unfold empirical fluctuation
  rw [← sub_div,← sum_sub_distrib,← expect_div,expect_sum_comm]
  apply le_of_eq
  congr 2
  refine sum_congr rfl fun p _ => ?_
  rw [Pi.mul_apply,mul_expect,mul_expect,← expect_sub_distrib]
  exact expect_congr rfl fun x _ => by ring

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Passing from a bounded tile statistic to the full local activity
in pairings with bounded labels. -/

open ASM.Paper ASM.Paper.Surface Filter Finset MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Descend Moves SmoothGrid Embed

variable {k n : ℕ} {B ε : ℝ} {g : Plane → ℝ} (L : MassLaw.Rule)

private theorem compare_level {W : ASM n} {q : Edge (Board (sites n) W) → ℝ}
    (hk' : 0 < k) (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (hB : 0 ≤ B) (hq : ∀ e, |q e| ≤ B) :
    |(∫ z, g z * L.level k z * meanRead q z) -
      ∫ z, g z * L.activity z * meanRead q z| ≤
      B * ((∫ z, |g z| * L.activity z) - ∫ z, |g z| * L.level k z) := by
  let K := tsupport g
  have hk : IsCompact K := hc
  have he (v : Plane → ℝ) (h : ∀ z ∉ K, v z = 0) :
      (∫ z, v z) = ∫ z in K, v z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm
  have h₁ (a : Plane → ℝ) : (∫ z, g z * a z * meanRead q z) =
      ∫ z in K, g z * a z * meanRead q z := by
    apply he; intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  have h₂ (a : Plane → ℝ) : (∫ z, |g z| * a z) = ∫ z in K, |g z| * a z := by
    apply he; intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,abs_zero,zero_mul]
  rw [h₁,h₁,h₂,h₂]
  have hi : Integrable g (volume.restrict K) := hg.continuousOn.integrableOn_compact hk
  have ha := L.mem hk hd
  have hr : MemLp (meanRead q) ⊤ (volume.restrict K) :=
    memLp_top_of_bound (meanRead_meas q).aestronglyMeasurable B
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (meanRead_abs hB hq z))
  have hl : MemLp (L.level k) ⊤ (volume.restrict K) := by
    obtain ⟨b,D,hb,h⟩ := L.uniform hk hd
    apply memLp_top_of_bound (L.level_ae hk.measurableSet hd k) D
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    have hv := h z hz k hk'
    rw [Real.norm_eq_abs,abs_of_pos (hb.trans_le hv.1)]
    exact hv.2
  erw [← integral_sub ((hi.mul_of_top_left hl).mul_of_top_left hr)
      ((hi.mul_of_top_left ha).mul_of_top_left hr),
    ← integral_sub (hi.abs.mul_of_top_left ha) (hi.abs.mul_of_top_left hl),
    ← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    (((hi.abs.mul_of_top_left ha).sub (hi.abs.mul_of_top_left hl)).const_mul B)
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  have hs := liquid_regular (hd hz)
  have hle : L.level k z ≤ L.activity z :=
    ge_of_tendsto (L.level_tendsto hs) ((eventually_ge_atTop k).mono
      fun _ hk => L.level_mono hs.2.2 hk)
  simp only [Pi.sub_apply,Pi.mul_apply]
  rw [Real.norm_eq_abs,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle),← mul_sub,mul_comm B]
  exact mul_le_mul_of_nonneg_left (meanRead_abs hB hq z)
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hle))

open MassLaw

set_option maxHeartbeats 500000 in
theorem read_integral (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (W : ∀ n, ASM n) (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∀ q : Edge (Board (sites n) (W n)) → ℝ,
      (∀ e, |q e| ≤ B) → markedEnergy q ≤ B →
      |(∑ p ∈ sites n, g (meshPoint n p) *
        𝔼 x, label q x p * L.read (k+1) x p)/(n:ℝ)^2 -
        ∫ z, g z * L.activity z * meanRead q z| ≤ ε := by
  have hd' : tsupport (fun z => |g z|) ⊆ tsupport g :=
    closure_mono (fun z hz h => hz (by simp [show g z = 0 from h]))
  have hc' : HasCompactSupport (fun z => |g z|) :=
    (show IsCompact (tsupport g) from hc).of_isClosed_subset (isClosed_tsupport _) hd'
  have ht := L.integral_limit hg.abs hc' (hd'.trans hd)
  have hv := ((tendsto_const_nhds (x := ∫ z, |g z| * L.activity z)).sub ht).const_mul B
  rw [sub_self,mul_zero] at hv
  filter_upwards [hv.eventually_lt_const (half_pos he)] with j hj
  let k := j+1
  have hk : 0 < k := Nat.succ_pos _
  have hr := IsCompact_runs (U := tsupport g) hc (fun z hz => liquid_regular (hd hz))
  obtain ⟨A,C,c,hA,_,_,h⟩ := hr.interior hc (fun z hz => (hd hz).1)
  filter_upwards [h,eventually_ge_atTop (k*A),tile_label hg hc hd (L.tile k)
    ((k:ℤ),(k:ℤ)) W hB hB (half_pos he)] with n hn hn' hh
  intro q hq hm
  refine (abs_sub_le _ _ _).trans ((add_le_add ?_
    ((compare_level L hk hg hc hd hB hq).trans hj.le)).trans_eq (add_halves ε))
  have hs : (∑ p ∈ sites n, g (meshPoint n p) *
        𝔼 x, label q x p * L.read k x p) =
      ∑ p ∈ sites n, g (meshPoint n p) * 𝔼 x, label q x p *
        L.tile k (Embed.restrict (2*k) (p-((k:ℤ),(k:ℤ))) x.val) := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : meshPoint n p ∈ tsupport g
    · have hf : Fits n (2*k) (lowerCorner p k) := by
        intro i hi
        apply Moves.subset
        apply (hn _ hp).1
        exact smaller_square ((Nat.le_div_iff_mul_le hA).mpr hn') (corner_box.mpr (box_iff.mp hi))
      apply congrArg (g (meshPoint n p) * ·)
      refine expect_congr rfl fun x _ => ?_
      rw [L.read_tile hk x hf,show lowerCorner p k = p - ((k:ℤ),(k:ℤ)) from rfl]
    simp [image_eq_zero_of_notMem_tsupport hp]
  rw [hs]
  exact hh q hq hm

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! The within-cell error still tends to zero with the weight that
counts the moves meeting the halo of each site. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W

def weightedLoss (K : Set Plane) (N A : ℕ) (α B : ℝ)
    (u : Edge (Board (sites n) W) → ℝ) :=
  ∑ p ∈ sites n, 𝔼 x : V, (budget A x.val p : ℝ)^2 * cellError K N α B u x p

theorem weightedLoss_eq (K : Set Plane) (N A : ℕ) (α B : ℝ)
    (u : Edge (Board (sites n) W) → ℝ) :
    weightedLoss K N A α B u =
      c₀ * ∑ x : V, ∑ p ∈ sites n, (budget A x.val p : ℝ)^2 * cellError K N α B u x p := by
  simp only [weightedLoss, Fintype.expect_eq_sum_div_card,normalizer,
    div_eq_inv_mul]
  rw [← mul_sum, sum_comm]

theorem cellError_upper (hn : 0 < n) (hN : 0 < N) (ha : 0 < α) (hB : 0 ≤ B)
    (hu : ∀ e, |u e| ≤ B) (x : V) (p : Lattice) :
    cellError K N α B u x p ≤ 5*B^2 := by
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity : 0 ≤ 5*B^2)
    (cell_sum (n := n) hN (meshRegion N K) p))
  rw [sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (cell_bound ..).1
  have h₀ := (abs_sub (label u x p) (rep N α u x i)).trans
    (add_le_add (label_bound hu hB x p) (rep_bound hn hN ha hB hu x i))
  have hh := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs,rep] at hh
  unfold errSq
  split <;> linarith only [hh,sq_nonneg B]

private theorem young {l v η : ℝ} (hl : 0 ≤ l) (hb : l ≤ 5*B^2) (hη : 0 < η) :
    v^2 * l ≤ η*(5*B^2)*v^4 + η⁻¹*l := by
  have h : v^2 ≤ η*v^4 + η⁻¹ := by
    rw [← sub_le_iff_le_add', ← one_div, le_div_iff₀ hη]
    nlinarith only [sq_nonneg (η*v^2 - 1), sq_nonneg (η*v^2)]
  refine (mul_le_mul_of_nonneg_right h hl).trans ?_
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)) le_rfl

private theorem loss_site {η c : ℝ} (hn : 0 < n) (hN : 0 < N) (ha : 0 < α)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (hη : 0 < η)
    (hC : 0 ≤ C) (hp : p ∈ sites n) (hd : 1/(N:ℝ) ≤ δ)
    (hr : ∀ p, meshPoint n p ∈ cthickening δ K → RunTail (sites n) W p A C c) :
    (𝔼 x : V, (budget A x.val p : ℝ)^2 * cellError K N α B u x p) ≤
      η * (5*B^2) * budgetCost A 4 C c + η⁻¹ * 𝔼 x : V, cellError K N α B u x p := by
  by_cases hx : meshPoint n p ∈ cthickening δ K
  · refine (expect_le_expect fun x _ => young (v := (budget A x.val p:ℝ))
      (cellError_nonneg K N α B u x p) (cellError_upper hn hN ha hB hu x p) hη).trans ?_
    rw [expect_add_distrib,← mul_expect,← mul_expect]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hr p hx).moment 4) (by positivity)) le_rfl
  have hz (x : V) : cellError K N α B u x p = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have h : cell N n i p = 0 :=
      by_contra fun h => hx (mem_filter.mp (cell_in hN hd hi hp h)).2
    exact mul_eq_zero_of_left h _
  have := budgetCost_nonneg A 4 hC c
  simp [hz]
  positivity

theorem GoodThreshold.loss (h : GoodThreshold K α) (hk : IsCompact K) (hu : K ⊆ liquid)
    (hB : 0 ≤ B) (he : 0 ≤ E) (W : ∀ n, ASM n) :
    ∃ A : ℕ, 0 < A ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ,
        (∀ e, |u e| ≤ B) → markedEnergy u ≤ E →
        weightedLoss K N A α B u ≤ ε * (n:ℝ)^2 := by
  obtain ⟨δ,hd,hδ⟩ := hk.exists_cthickening_subset_open open_liquid hu
  obtain ⟨A,C,c,hA,hC,_,hr⟩ :=
    IsCompact_runs hk.cthickening (fun z hz => SmoothGrid.liquid_regular (hδ hz))
  refine ⟨A,hA,fun ε hε => ?_⟩
  let d := 5*B^2 * budgetCost A 4 C c
  have hd' : 0 ≤ d := mul_nonneg (by positivity) (budgetCost_nonneg A 4 hC.le c)
  let η := ε / 2 / (d + 1)
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η * d ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  filter_upwards [h.error hk hu hB he W (by positivity : 0 < η * (ε/2)),
    eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const hd]
    with N h₀ hN hNδ
  filter_upwards [h₀,hr,eventually_gt_atTop 0] with n h₂ h₃ hn
  intro u hb hE
  refine (sum_le_sum fun p hp =>
    loss_site hn hN h.1 hB hb hη hC.le hp hNδ (fun p hp => h₃ p hp (W n))).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_assoc η]
  refine (add_le_add (mul_le_mul (Outer.card_sites_le n) h₁ (mul_nonneg hη.le hd')
    (sq_nonneg _)) (mul_le_mul_of_nonneg_left (h₂ u hb hE) (by positivity))).trans_eq ?_
  rw [mul_assoc η, inv_mul_cancel_left₀ hη.ne']
  ring

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Energy of averages of singleton labels over macroscopic cells.
The transport term costs the mass of the averaging kernel times a
weighted sum of singleton charges. The remaining term vanishes with
the within-cell errors. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Contour
variable {n A : ℕ} {W : ASM n} {S T : Finset Lattice} {p : Lattice}
  {x y : Board S W} {e : Edge (Board S W)} {q : Edge (Board S W) → ℝ}
  {B a : ℝ} {t : Lattice → ℝ}
  {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ} {w m : ι → ℝ} {α D : ℝ}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)
local notation "R" => Board.rank S W

local notation "G" => Rank.graph (Board.rank S W)

private theorem weighted_sq {v u : ι → ℝ} {c : ℝ}
    (hv : ∀ i ∈ I, 0 ≤ v i) (hs : ∑ i ∈ I, v i ≤ c) :
    (∑ i ∈ I, v i * u i)^2 ≤ c * ∑ i ∈ I, v i * (u i)^2 := by
  have ht (i) (hi : i ∈ I) : 0 ≤ v i * (u i)^2 := mul_nonneg (hv i hi) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sum_nonneg ht))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ hv ht (fun _ _ => le_of_eq (by ring))

private def blend (I : Finset ι) (θ : ι → Lattice → ℝ) (w : ι → ℝ) (p : Lattice) :=
  ∑ i ∈ I, w i * θ i p

private theorem blend_nonneg (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D) (hp : p ∈ T) : 0 ≤ blend I θ w p :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (ht i hi p hp)

private theorem blend_sum (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D)
    (hm : ∀ i ∈ I, ∑ p ∈ T, θ i p ≤ 2 * (n:ℝ)^2 * m i) :
    ∑ p ∈ T, blend I θ w p ≤ 2 * (n:ℝ)^2 * ∑ i ∈ I, w i * m i := by
  unfold blend
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hm i hi) (hw i hi).1

private def leak (I : Finset ι) (T : Finset Lattice) (θ : ι → Lattice → ℝ)
    (m : ι → ℝ) (α : ℝ) (q : E → ℝ) (B : ℝ) (w : ι → ℝ) (e : E) (p : Lattice) :=
  ∑ i ∈ I, θ i p * (w i * (err T (θ i) (α*(n:ℝ)^2*m i) q B e.lo p +
     err T (θ i) (α*(n:ℝ)^2*m i) q B e.hi p))

def loss (I : Finset ι) (T : Finset Lattice) (θ : ι → Lattice → ℝ)
    (m : ι → ℝ) (α : ℝ) (q : E → ℝ) (B : ℝ) (x : V) (p : Lattice) :=
  ∑ i ∈ I, θ i p * errSq T (θ i) (α*(n:ℝ)^2*m i) q B x p

theorem loss_nonneg (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p) (x : V)
    (p : Lattice) (hp : p ∈ T) : 0 ≤ loss I T θ m α q B x p :=
  sum_nonneg fun i hi => mul_nonneg (ht i hi p hp) (errSq_nonneg x p)

private theorem leak_sq (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p)
    (hu : ∀ p ∈ T, ∑ i ∈ I, θ i p ≤ 1)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D) (e : E) (hp : p ∈ T) :
    leak I T θ m α q B w e p ^ 2 ≤
      4 * D^2 * (loss I T θ m α q B e.lo p + loss I T θ m α q B e.hi p) := by
  refine le_trans (weighted_sq (u := fun i => w i *
    (err T (θ i) (α*(n:ℝ)^2*m i) q B e.lo p +
     err T (θ i) (α*(n:ℝ)^2*m i) q B e.hi p))
      (fun i hi => ht i hi p hp) (hu p hp)) ?_
  rw [one_mul,loss,loss,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add, mul_left_comm (4*D^2)]
  apply mul_le_mul_of_nonneg_left _ (ht i hi p hp)
  rw [mul_pow, mul_comm 4, mul_assoc (D^2)]
  apply mul_le_mul (pow_le_pow_left₀ (hw i hi).1 (hw i hi).2 2) _ (sq_nonneg _) (sq_nonneg _)
  let a := α * (n:ℝ)^2 * m i
  let t := θ i
  nlinarith only [err_sq (T := T) (t := t) (a := a) (q := q) (B := B) e.hi p,
    err_sq (T := T) (t := t) (a := a) (q := q) (B := B) e.lo p,
    sq_nonneg (err T t a q B e.lo p - err T t a q B e.hi p)]

private theorem leak_total (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p)
    (hu : ∀ p ∈ T, ∑ i ∈ I, θ i p ≤ 1)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D) (e : E) :
    rate e * (∑ p ∈ T ∩ halo e, leak I T θ m α q B w e p)^2 ≤
      72 * D^2 * ∑ p ∈ T ∩ halo e,
        (loss I T θ m α q B e.lo p + loss I T θ m α q B e.hi p) := by
  let f := leak I T θ m α q B w e
  have h : (∑ p ∈ T ∩ halo e, f p)^2 ≤
      (#(halo e) : ℝ) * ∑ p ∈ T ∩ halo e, f p ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show ∑ _ ∈ T ∩ halo e, (1:ℝ) ≤ #(halo e) by
        simpa using (show (#(T ∩ halo e) : ℝ) ≤ #(halo e) from
          Nat.cast_le.mpr (card_le_card inter_subset_right))) (sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  refine (mul_le_mul_of_nonneg_left h (rate_nonneg e)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (rate_card e) (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [show 72 * D^2 = 18 * (4 * D^2) by ring, mul_assoc, mul_sum _ _ (4 * D^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => leak_sq ht hu hw e (mem_inter.mp hp).1)
    (by norm_num)

private theorem J_step (hn : 0 < n) (hα : 0 < α) (hB : 0 ≤ B)
    (hq : ∀ e, |q e| ≤ B) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D)
    (hm : ∀ i ∈ I, 0 < m i) (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p)
    (hu : ∀ p ∈ T, ∑ i ∈ I, θ i p ≤ 1)
    (hs : ∀ i ∈ I, 20 * (n:ℝ) ≤ α * (n:ℝ)^2 * m i) (e : E) :
    α * (n:ℝ)^2 / 2 * |J I T θ m α q w e.hi - J I T θ m α q w e.lo| ≤
      (∑ p ∈ T, blend I θ w p * transport q e p) +
      ∑ p ∈ T ∩ halo e, leak I T θ m α q B w e p := by
  unfold J blend leak
  rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  simp only [sum_mul]
  rw [sum_comm (s := T),sum_comm (s := T ∩ halo e),← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hw' := (hw i hi).1
  have hm' := hm i hi
  have hu' (p) (hp : p ∈ T) : θ i p ≤ 1 :=
    (single_le_sum (f := fun i => θ i p) (fun j hj => ht j hj p hp) hi).trans (hu p hp)
  have h := mul_le_mul_of_nonneg_left
    (cell_drift (ht i hi) hu' (by have := hs i hi; positivity) (hs i hi) hq hB e) hw'
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hw' hm'.le)]
  rw [mul_add, mul_sum, mul_sum] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

private theorem scale_step {N δ ρ a b u c h : ℝ} (hN : 0 < N) (hα : 0 < α)
    (hρ : 0 ≤ ρ) (hd : α * N / 2 * |δ| ≤ a + b)
    (hc : a^2 ≤ 2 * N * u * c) (hh : ρ * b^2 ≤ 72 * D^2 * h) :
    N * ρ * δ^2 ≤ 16 / α^2 * u * (ρ * c) + 576 / α^2 * (D^2 / N) * h := by
  have hs := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow, sq_abs] at hs
  calc
    N * ρ * δ^2 = 4 / (α^2 * N) * (ρ * ((α * N / 2)^2 * δ^2)) := by
      field_simp
      ring
    _ ≤ 4 / (α^2 * N) * (ρ * (2 * a^2 + 2 * b^2)) := by
      gcongr
      nlinarith only [hs, sq_nonneg (a-b)]
    _ ≤ 4 / (α^2 * N) * (ρ * 2 * (2 * N * u * c) + 2 * (72 * D^2 * h)) := by
      rw [mul_add ρ, ← mul_assoc ρ, mul_left_comm ρ 2]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
        (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)
    _ = _ := by field_simp; ring

private theorem transport_total (hT : T ⊆ S)
    (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D)
    (q : E → ℝ) :
    ∑ e : E, rate e * ∑ p ∈ T, blend I θ w p * transport q e p ^ 2 ≤
    ∑ p ∈ T, blend I θ w p * baseCharge (R) q p := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp_rw [mul_left_comm (rate _) (blend I θ w p), ← mul_sum]
  exact mul_le_mul_of_nonneg_left (transport_sum q (hT hp)) (blend_nonneg ht hw hp)

theorem energy (hn : 0 < n) (hA : 0 < A) (hT : T ⊆ S) (hα : 0 < α) (hB : 0 ≤ B)
    (hq : ∀ e, |q e| ≤ B) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ D)
    (hm : ∀ i ∈ I, 0 < m i) (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p)
    (hu : ∀ p ∈ T, ∑ i ∈ I, θ i p ≤ 1)
    (hc : ∀ i ∈ I, ∑ p ∈ T, θ i p ≤ 2 * (n:ℝ)^2 * m i)
    (hs : ∀ i ∈ I, 20 * (n:ℝ) ≤ α * (n:ℝ)^2 * m i) :
    (n:ℝ)^2 * (G).energy (J I T θ m α q w) ≤
      16 / α^2 * (∑ i ∈ I, w i * m i) *
        (∑ p ∈ T, (∑ i ∈ I, w i * θ i p) * baseCharge (R) q p) +
      41472 / α^2 * (D^2 / (n:ℝ)^2) *
        ∑ x : V, ∑ p ∈ T, (Edge.budget A x.val p : ℝ)^2 * loss I T θ m α q B x p := by
  have h (e : E) := scale_step (by positivity) hα (rate_nonneg e)
      (J_step hn hα hB hq hw hm ht hu hs e)
      (weighted_sq (u := transport q e) (fun _ hp => blend_nonneg ht hw hp) (blend_sum hw hc))
      (leak_total ht hu hw e)
  rw [energy_eq, mul_sum]
  simp_rw [← mul_assoc ((n:ℝ)^2) (rate _)]
  refine (sum_le_sum (fun e _ => h e)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (transport_total hT ht hw q)
    (mul_nonneg (by positivity) (sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (hm i hi).le))) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (halo_sum hA (loss_nonneg ht)) (by positivity)) ?_
  exact le_of_eq (by ring)

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! The run budget cut off at a fixed distance is a local observable. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Embed Edge

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}

def weightedBudget (K : Set Plane) (A : ℕ) (g : Plane → ℝ) (x : Board (sites n) W) :=
  (∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 * g (meshPoint n p))/(n:ℝ)^2

def mid (r : ℕ) : Lattice := (7*r,7*r)

def tileHeight (T : Tile (14*r)) (q : Lattice) := 2*T.valAt q - q.1 - q.2

def probe (T : Tile (14*r)) (k : ℕ) : Prop :=
  ∃ v ∈ Sweep.square (mid r) (6*k), ∃ q d, UnitDir d ∧ v ∈ segment q d k ∧
    ∀ i < k, tileHeight T (q + i • d) = tileHeight T q + i

private theorem tile_inside {v q d : Lattice} (hv : v ∈ Sweep.square (mid r) (6*k))
    (hd : UnitDir d) (hp : v ∈ segment q d k) (hk : k ≤ r)
    {i : ℕ} (hi : i < k) : q + i • d ∈ Moves.box (14*r) := by
  obtain ⟨j,hj,rfl⟩ := mem_segment.mp hp
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp [mid,ex,ey,Moves.in_box,Sweep.mem_square,abs_le] at hv ⊢ <;> omega

private theorem probe_iff (a : Lattice) (M : ASM n) (hk : k ≤ r) :
    (∃ v ∈ Sweep.square (a+mid r) (6*k), RawRun M v k) ↔
    probe (Embed.restrict (14*r) a M) k := by
  let T := Embed.restrict (14*r) a M
  have tileHeight' (q) (hq : q ∈ Moves.box (14*r)) :
      signed M (a+q) = tileHeight T q + signed M a := by
    simp only [T,signed,tileHeight,restrict_read _ _ hq,Prod.fst_add,Prod.snd_add]
    ring
  have h (v q d : Lattice) (hv : v ∈ Sweep.square (mid r) (6*k)) (hd : UnitDir d)
      (hp : v ∈ segment q d k) (i) (hi : i < k) :
      signed M (a+q+i • d) = signed M (a+q) + i ↔
        tileHeight T (q+i • d) = tileHeight T q + i := by
    have hq : q ∈ Moves.box (14*r) := by
      simpa using tile_inside hv hd hp hk (show 0 < k by omega)
    rw [add_assoc,tileHeight' _ (tile_inside hv hd hp hk hi),tileHeight' q hq]
    omega
  have he (v q d : Lattice) : a+v ∈ segment (a+q) d k ↔ v ∈ segment q d k := by
    simp only [mem_segment,add_assoc,add_right_inj]
  have hs (v : Lattice) : a+v ∈ Sweep.square (a+mid r) (6*k) ↔
      v ∈ Sweep.square (mid r) (6*k) := by simp [Sweep.mem_square]
  constructor
  · rintro ⟨v,hv,q,d,hd,hp,hu⟩
    obtain ⟨v,rfl⟩ := (Equiv.addLeft a).surjective v
    obtain ⟨q,rfl⟩ := (Equiv.addLeft a).surjective q
    have hv' := (hs v).mp hv
    have hp' := (he v q d).mp hp
    exact ⟨v,hv',q,d,hd,hp',fun i hi => (h v q d hv' hd hp' i hi).mp (hu i hi)⟩
  rintro ⟨v,hv,q,d,hd,hp,hu⟩
  exact ⟨a+v,(hs v).mpr hv,a+q,d,hd,(he v q d).mpr hp,
    fun i hi => (h v q d hv hd hp i hi).mpr (hu i hi)⟩

def truncatedSpan (A r : ℕ) (M : ASM n) (p : Lattice) :=
  ((runs A M p).filter (· ≤ r)).sup id

def budgetTile (A r : ℕ) (T : Tile (14*r)) : ℝ :=
  (↑(128*A*(((Icc 1 r).filter (probe T)).sup id + 1)):ℝ)^62

def shortBudget (A r : ℕ) (M : ASM n) (p : Lattice) : ℝ :=
  (↑(128*A*(truncatedSpan A r M p + 1)):ℝ)^62

theorem budget_read (M : ASM n) (a : Lattice) (hr : 6*r ≤ n/A) (hn : r ≤ 2*n) :
    shortBudget A r M (a+mid r) = budgetTile A r (Embed.restrict (14*r) a M) := by
  have he : (runs A M (a+mid r)).filter (· ≤ r) =
      (Icc 1 r).filter (probe (Embed.restrict (14*r) a M)) := by
    ext k
    simp only [runs,mem_filter,mem_Icc]
    by_cases h : k ≤ r
    · rw [← probe_iff a M h]
      have hs : probes n A (a+mid r) k = Sweep.square (a+mid r) (6*k) :=
        inter_eq_right.mpr (square_le (by omega))
      simp [hs,h,h.trans hn]
    simp [h]
  rw [shortBudget,truncatedSpan,he,budgetTile]

theorem short_le (A r : ℕ) (M : ASM n) (p : Lattice) :
    shortBudget A r M p ≤ (budget A M p:ℝ)^62 := by
  have h : truncatedSpan A r M p ≤ spanAt A M p := sup_mono (filter_subset _ _)
  unfold shortBudget budget
  gcongr

theorem short_error (hA : 0 < A) (M : ASM n) (p : Lattice) (r : ℕ) :
    (r:ℝ) * ((budget A M p:ℝ)^62 - shortBudget A r M p) ≤ (budget A M p:ℝ)^63 := by
  by_cases h : spanAt A M p ≤ r
  · have he : (runs A M p).filter (· ≤ r) = runs A M p := filter_eq_self.mpr
      (fun k hk => le_trans (le_sup (f := id) hk) h)
    rw [shortBudget,truncatedSpan,he,budget,spanAt,sub_self,mul_zero]
    positivity
  have hl : (r:ℝ) ≤ budget A M p := by
    have hu : r ≤ 128*A*(spanAt A M p + 1) := le_trans (by omega)
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 128*A))
    exact_mod_cast hu
  rw [show 63 = 62+1 by rfl,pow_succ' (budget A M p:ℝ) 62]
  exact mul_le_mul hl (sub_le_self _ (by unfold shortBudget; positivity))
    (sub_nonneg.mpr (short_le _ _ _ _)) (Nat.cast_nonneg _)

end AlternatingHeight.Heat.SpatialBoard
