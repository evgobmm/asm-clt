module

public import ASMCLT.Heat.PhysicalMatrixSeparate

@[expose] public section

noncomputable section
/-! The same normalized average can serve both as a function of the
board and as a spatial approximation to the singleton label. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend

variable {n r : ℕ} {W : ASM n} {T U : Finset Lattice}
    {B a C : ℝ} {t : Lattice → ℝ} {p : Lattice} {u : Edge (Board (sites n) W) → ℝ}
    {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ}

theorem errSq_le (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (ht : ∀ p ∈ T, 0 ≤ t p) (ha : 0 < a) (x : Board (sites n) W) (p : Lattice) :
    errSq T t a u B x p ≤ 2*B * err T t a u B x p := by
  have h₀ := (abs_sub (label u x p) (mean T t a u x)).trans
    (add_le_add (label_bound hu hB x p) (mean_bound hu hB ht ha x))
  have h₁ := mul_le_mul_of_nonneg_right h₀
    (abs_nonneg (label u x p - mean T t a u x))
  rw [← sq,sq_abs] at h₁
  unfold errSq err bad
  split <;> linarith only [h₁,sq_nonneg B]

theorem err_le (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (ht : ∀ p ∈ T, 0 ≤ t p ∧ t p ≤ 1) (ha : 0 < a)
    (hs : ∀ q ∈ T, t q ≠ 0 → q ∈ Sweep.square p r)
    (x : Board (sites n) W) :
    err T t a u B x p ≤
      (∑ q ∈ Sweep.square p r, |label u x p - label u x q|) / a + 3*bad T t a B x := by
  let v (q : Lattice) := |label u x p - label u x q|
  have hn : 0 ≤ ∑ q ∈ Sweep.square p r, v q := sum_nonneg fun _ _ => abs_nonneg _
  unfold err bad
  split
  · have he := mean_bound hu hB (fun p hp => (ht p hp).1) ha x
    have h := (abs_sub (label u x p) _).trans (add_le_add (label_bound hu hB x p) he)
    unfold v at hn
    linarith only [h,div_nonneg hn ha.le]
  next hx =>
    have hh := le_of_not_gt hx
    rw [mul_zero,add_zero,add_zero]
    apply le_trans _ (div_le_div_of_nonneg_left hn ha hh)
    have h₀ := ha.trans_le hh
    have he := mean_eq (x := x) (T := T) (t := t) ha u
    rw [max_eq_right hh] at he
    have he' (b : ℝ) : hits T t x * |b| = |hits T t x * b| := by
      rw [abs_mul,abs_of_pos h₀]
    rw [le_div_iff₀ h₀,mul_comm,he',
      mul_sub,he,hits,sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    let S := T.filter fun q => t q ≠ 0
    have hS : S ⊆ Sweep.square p r := fun q hq =>
      hs _ (mem_filter.mp hq).1 (mem_filter.mp hq).2
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := v) hS (fun _ _ _ => abs_nonneg _))
    rw [← sum_subset (show S ⊆ T from filter_subset ..) ?_]
    · refine sum_le_sum fun q hq => ?_
      have ht' := ht q (mem_filter.mp hq).1
      rw [← mul_sub,abs_mul,abs_of_nonneg (seed_nonneg ht'.1 x)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((seed_le ht'.1 x).trans ht'.2)
    · intro q hq hn
      have he : t q = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hq,h⟩)
      simp [seed,he]

theorem errSq_expect (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (ht : ∀ p ∈ T, 0 ≤ t p ∧ t p ≤ 1) (ha : 0 < a)
    (hs : ∀ q ∈ T, t q ≠ 0 → q ∈ Sweep.square p r) :
    (𝔼 x, errSq T t a u B x p) ≤ 2*B *
        ((∑ q ∈ Sweep.square p r, variation u p q) / a +
          3*B*(𝔼 x : Board (sites n) W, bad T t a 1 x)) := by
  have hh (x : Board (sites n) W) :
      errSq T t a u B x p ≤ 2*B * ((∑ q ∈ Sweep.square p r, |label u x p - label u x q|) / a +
        3*B*bad T t a 1 x) := by
    apply (errSq_le hB hu (fun p hp => (ht p hp).1) ha x p).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (err_le hB hu ht ha hs x).trans_eq
    unfold bad
    split <;> ring
  simpa only [← mul_expect,expect_add_distrib,expect_sum_comm,← expect_div,variation]
    using expect_le_expect (s := univ) (fun x _ => hh x)

theorem local_error {ε : ℝ} (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (ha : 0 < a)
    (hε : 0 ≤ ε) (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p ∧ θ i p ≤ 1)
    (hp : p ∈ T) (hm : ∑ i ∈ I, θ i p ≤ 1)
    (hs : ∀ i ∈ I, θ i p ≠ 0 → ∀ q ∈ T, θ i q ≠ 0 → q ∈ Sweep.square p r)
    (hb : ∀ i ∈ I, (𝔼 x : Board (sites n) W, bad T (θ i) a 1 x) ≤ ε) :
    (∑ i ∈ I, θ i p * 𝔼 x, errSq T (θ i) a u B x p) ≤ 2*B *
      ((∑ q ∈ Sweep.square p r, variation u p q)/a + 3*B*ε) := by
  let M := 2*B * ((∑ q ∈ Sweep.square p r, variation u p q)/a + 3*B*ε)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (add_nonneg
    (div_nonneg (sum_nonneg fun _ _ => var_nonneg ..) ha.le) (by positivity))
  refine le_trans (b := ∑ i ∈ I, θ i p * M) (sum_le_sum fun i hi => ?_) ?_
  · by_cases hn : θ i p = 0
    · simp [hn]
    apply mul_le_mul_of_nonneg_left _ (ht i hi p hp).1
    exact (errSq_expect hB hu (ht i hi) ha (hs i hi hn)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hb i hi) (by positivity))) (by positivity))
  · rw [← sum_mul]
    exact mul_le_of_le_one_left hM hm

theorem total_error {ε : ℝ} (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (ha : 0 < a)
    (hε : 0 ≤ ε) (ht : ∀ i ∈ I, ∀ p ∈ T, 0 ≤ θ i p ∧ θ i p ≤ 1)
    (hm : ∀ p ∈ T, ∑ i ∈ I, θ i p ≤ 1)
    (hs : ∀ i ∈ I, ∀ p ∈ T, θ i p ≠ 0 → ∀ q ∈ T, θ i q ≠ 0 → q ∈ Sweep.square p r)
    (hb : ∀ i ∈ I, (𝔼 x : Board (sites n) W, bad T (θ i) a 1 x) ≤ ε)
    (hC : 0 ≤ C) (hv : ∀ d, UnitDir d → ∑ p ∈ U, variation u p (p+d) ≤ C)
    {V : Finset Lattice} (hV : V ⊆ T) (hK : ∀ p ∈ V, Sweep.square p r ⊆ U) :
    (∑ p ∈ V, ∑ i ∈ I, θ i p * 𝔼 x, errSq T (θ i) a u B x p) ≤ 2*B *
      ((2*(r:ℝ)+1)^2 * (2*r*C)/a + #V * (3*B*ε)) := by
  apply (sum_le_sum (fun p hp => local_error hB hu ha hε ht (hV hp) (hm p (hV hp))
    (fun i hi => hs i hi p (hV hp)) hb)).trans
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (var_pairs u hC hv hK) ha.le) le_rfl)
    (by positivity)

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard

section
/-! Pits are visible on tiles of side two. -/

open Moves Embed SmoothGrid

variable {n N : ℕ} {i : Lattice} {K : Set Plane}

open Metric
variable {g : Plane → ℝ} {b : ℝ}

def pitTile (T : Tile 2) : ℝ :=
  if (T.valAt ((1,1)-ex) = T.valAt (1,1) ∧ T.valAt ((1,1)-ey) = T.valAt (1,1)) ∧
      T.valAt (1,1) < T.valAt ((1,1)+ex) ∧ T.valAt (1,1) < T.valAt ((1,1)+ey)
    then 1 else 0

theorem pit_read {p : Lattice} (hp : p ∈ sites n) (M : ASM n) :
    pitTile (Embed.restrict 2 (p-(1,1)) M) = if p ∈ pits M then (1:ℝ) else 0 := by
  let a : Lattice := (1,1)
  have h (q) (hq : q ∈ Moves.box 2) := restrict_read M (p-a) hq
  unfold pitTile
  rw [h (a-ex) (by simp [a,in_box,ex]),h a (by simp [a,in_box]),
    h (a-ey) (by simp [a,in_box,ey]),h (a+ex) (by simp [a,in_box,ex]),
    h (a+ey) (by simp [a,in_box,ey])]
  simp only [sub_add_cancel,← add_sub_assoc,← add_assoc,sub_left_inj,sub_lt_sub_iff_right,
    pits,mem_filter,hp,true_and,pit,backFlat]

def hitLimit (g : Plane → ℝ) := ∫ z, g z * spatialLimit pitTile z

theorem hit_read (g : Plane → ℝ) {W : ASM n} (x : Board (sites n) W) :
    hits (sites n) (fun p => g (meshPoint n p)) x / (n:ℝ)^2 =
      weightedLocal pitTile (1,1) g x.val := by
  unfold hits weightedLocal
  congr 1
  exact sum_congr rfl fun p hp => by rw [pit_read hp,seed,mul_ite,mul_one,mul_zero]

theorem hit_converges (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      |hits (sites n) (fun p => g (meshPoint n p)) x / (n:ℝ)^2 - hitLimit g|) atTop (𝓝 0) := by
  simp_rw [hit_read]
  exact weightedLocal_board pitTile _ hg hc hd W

def PitBound (K : Set Plane) (b : ℝ) (n : ℕ) : Prop :=
  ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
    b ≤ 𝔼 x : Board (sites n) W, if p ∈ pits x.val then (1:ℝ) else 0

theorem compact_pits (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, PitBound K b n := by
  refine hk.induction_on ⟨1,one_pos,Eventually.of_forall fun _ _ hp => hp.elim⟩ ?_ ?_ ?_
  · intro U V h hv
    obtain ⟨b,hb,he⟩ := hv
    exact ⟨b,hb,he.mono fun n hn p hp => hn p (h hp)⟩
  · intro U V h h'
    obtain ⟨b,hb,he⟩ := h
    obtain ⟨c,hc,he'⟩ := h'
    refine ⟨min b c,lt_min hb hc,?_⟩
    filter_upwards [he,he'] with n hn hm
    rintro p (hp|hp) W
    · exact (min_le_left _ _).trans (hn p hp W)
    exact (min_le_right _ _).trans (hm p hp W)
  intro z hz
  obtain ⟨ρ,b,hρ,hb,h⟩ := MassLaw.positive_pits (liquid_regular (hu hz))
  exact ⟨ball z ρ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ),
    b,hb,(h 1).mono fun n hn p hp W => (hn p (mem_ball.mp hp) W).2⟩

theorem hitLimit_lower (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (hp : ∀ z, 0 ≤ g z) (hs : tsupport g ⊆ K) (hb : ∀ᶠ n in atTop, PitBound K b n) :
    b * (∫ z, g z) ≤ hitLimit g := by
  have ht : Tendsto (fun n : ℕ => (∑ p ∈ sites n, g (meshPoint n p))/(n:ℝ)^2)
      atTop (𝓝 (∫ z, g z)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    simpa only [mul_one] using quadrature hg hc (fun _ h => (hd h).1)
      (fun _ _ => 1) one_pos (by simp)
  apply le_of_tendsto_of_tendsto (ht.const_mul b) (weightedLocal_mean pitTile (1,1) hg hc hd)
  filter_upwards [hb] with n hn
  simp only [weightedLocal,← expect_div,expect_sum_comm,← mul_expect,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p h => ?_) (sq_nonneg _)
  by_cases hz : g (meshPoint n p) = 0
  · simp [hz]
  rw [mul_comm b]
  apply mul_le_mul_of_nonneg_left _ (hp _)
  let W : ASM n := Classical.choice inferInstance
  refine (hn p (hs (subset_tsupport _ hz)) W).trans_eq ?_
  exact Fintype.expect_equiv (Board.full W) _ _ (fun x => (pit_read h x.val).symm)
end

section
/-! Exact limiting mass of a mesh hat, including hats meeting the outer boundary. -/

open Moves Embed SquareHats

variable {n N : ℕ} {i : Lattice} {K : Set Plane}

theorem continuous_hat (N : ℕ) (i : Lattice) : Continuous (SquareHats.hat N i) := by
  unfold SquareHats.hat basis Moves.tent
  fun_prop

theorem open_hat (hi : i ∈ sites N) {x : Plane} (hx : SquareHats.hat N i x ≠ 0) :
    x ∈ openSquare := by
  obtain ⟨ha,hb,hc,hd⟩ := interior.mp hi
  have h (j : ℤ) (hj : 0 < j) (hk : j < N) (t : ℝ) (ht : Moves.tent N j t ≠ 0) :
      t ∈ Set.Ioo (0:ℝ) 1 := by
    have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have h₂ : (j:ℝ) + 1 ≤ N := by exact_mod_cast (show j+1 ≤ (N:ℤ) by omega)
    have hu : |N*t-j| < 1 := by_contra fun hn => ht (max_eq_left (by linarith))
    have hn : 0 < (N:ℝ) := by linarith
    obtain ⟨hl,hr⟩ := abs_lt.mp hu
    constructor <;> apply lt_of_mul_lt_mul_left _ hn.le <;> linarith
  exact ⟨h _ ha hc _ (left_ne_zero_of_mul hx),h _ hb hd _ (right_ne_zero_of_mul hx)⟩

theorem hat_integral (hi : i ∈ sites N) :
    (∫ x, SquareHats.hat N i x) = 1/(N:ℝ)^2 := by
  have hn : 0 < N := by have := interior.mp hi; omega
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := AlternatingHeight.square)
    (fun x hx => by_contra fun hh => hx (Tension.mem_square (open_hat hi hh))),
    eq_div_iff (by positivity),mul_comm]
  exact basis_mass hi

private theorem inside_locator (hn : 0 < n) {z : Plane} (hp : locator n z ∈ sites n) :
    z ∈ AlternatingHeight.square := by
  have h (x : ℝ) (ha : 0 < ⌊n*x⌋) (hb : ⌊n*x⌋ < n) : x ∈ Set.Icc (0:ℝ) 1 := by
    have hl : 0 < (⌊n*x⌋ : ℝ) := by exact_mod_cast ha
    have hr : (⌊n*x⌋ : ℝ) + 1 ≤ n := by
      exact_mod_cast (show ⌊n*x⌋ + 1 ≤ (n:ℤ) by omega)
    have h₀ : 0 < (n:ℝ) := by positivity
    constructor <;> apply le_of_mul_le_mul_left _ h₀ <;>
      linarith only [hl,hr,Int.floor_le (n*x),Int.lt_floor_add_one (n*x)]
  obtain ⟨ha,hb,hc,hd⟩ := interior.mp hp
  exact ⟨h _ ha hc,h _ hb hd⟩

theorem hat_sum (hi : i ∈ sites N) :
    Tendsto (fun n : ℕ => (∑ p ∈ sites n, SquareHats.hat N i (meshPoint n p))/(n:ℝ)^2)
      atTop (𝓝 (1/(N:ℝ)^2)) := by
  have hN : 0 < N := by have := interior.mp hi; omega
  have hm : (∫ z in AlternatingHeight.square, SquareHats.hat N i z) = 1/(N:ℝ)^2 := by
    rw [eq_div_iff (by positivity),mul_comm]
    exact basis_mass hi
  let f (n : ℕ) (p : Lattice) := SquareHats.hat N i (meshPoint n p)
  have hh : Tendsto (fun n : ℕ => ∫ z in AlternatingHeight.square, f n (locator n z))
      atTop (𝓝 (∫ z in AlternatingHeight.square, SquareHats.hat N i z)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => ((measurable_of_countable (f n)).comp (measurable_locator n)).aestronglyMeasurable
    · exact integrableOn_const compact_square.measure_lt_top.ne
    · exact fun n => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hat_bound
    exact Eventually.of_forall fun z => ((continuous_hat N i).tendsto z).comp
      (SmoothGrid.mesh_locator z)
  rw [hm] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs (p) (hp : p ∉ sites n) : f n p = 0 :=
    by_contra fun he => hp (mesh_open_site hn (open_hat hi he))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hs _
    (fun hp => hz (inside_locator hn hp)))]
  exact (locator_sum hn (f n) hs).2

theorem hat_sum_le (hi : i ∈ sites N) :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ sites n, SquareHats.hat N i (meshPoint n p) ≤ 2*(n:ℝ)^2/(N:ℝ)^2 := by
  have hN : 0 < N := by have := interior.mp hi; omega
  have ht : 1/(N:ℝ)^2 < 2/(N:ℝ)^2 := by gcongr; norm_num
  filter_upwards [(hat_sum hi).eventually_lt_const ht,eventually_gt_atTop 0] with n hn hp
  exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp hn).le.trans_eq (by ring)
end

section
/-! Uniform thresholds for a mesh of nonnegative hats supported in the liquid. -/

open Moves Embed SmoothGrid

variable {n N : ℕ} {i : Lattice} {K : Set Plane}

open Metric
variable {g : Plane → ℝ} {a d : ℝ}

theorem bad_zero (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (hh : a*d < hitLimit g) (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      bad (sites n) (fun p => g (meshPoint n p)) (a*(n:ℝ)^2*d) 1 x) atTop (𝓝 0) := by
  have hp : 0 < hitLimit g - a*d := sub_pos.mpr hh
  have ht := (hit_converges hg hc hd W).div_const (hitLimit g - a*d)
  rw [zero_div] at ht
  apply squeeze_zero' (Eventually.of_forall fun n =>
    expect_nonneg (fun x _ => bad_nonneg zero_le_one x)) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [expect_div]
  apply expect_le_expect
  intro x _
  rw [le_div_iff₀ hp,bad]
  split
  next h =>
    rw [one_mul,abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    apply sub_le_sub_left
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr (h.le.trans_eq (by ring))
  rw [zero_mul]
  exact abs_nonneg _

theorem hits_law (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ N : ℕ in atTop, ∀ i ∈ Edge.meshRegion N K, ∀ W : ∀ n, ASM n,
      Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
        bad (sites n) (fun p => SquareHats.hat N i (meshPoint n p))
          (α*(n:ℝ)^2*(1/(N:ℝ)^2)) 1 x) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hK⟩ := hk.exists_cthickening_subset_open open_liquid hu
  obtain ⟨b,hb,ht⟩ := compact_pits hk.cthickening hK
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hρ] with N hN hr
  intro i hi W
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  have hs : tsupport (SquareHats.hat N i) ⊆ cthickening ρ K :=
    closure_minimal (fun x hx =>
      mem_cthickening_of_dist_le x (meshPoint N i) ρ K hi'
        ((SquareHats.hat_loc hN hx).trans hr.le)) isClosed_cthickening
  have hc : HasCompactSupport (SquareHats.hat N i) :=
    hk.cthickening.of_isClosed_subset isClosed_closure hs
  apply bad_zero (continuous_hat _ _) hc (hs.trans hK) _ W
  refine lt_of_lt_of_le ?_ (hitLimit_lower (continuous_hat _ _) hc (hs.trans hK)
    (fun _ => SquareHats.hat_nonneg) hs ht)
  rw [hat_integral hi]
  exact mul_lt_mul_of_pos_right (half_lt_self hb) (by positivity)
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Variation and the geometry of a coarse spatial mesh. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend SquareHats

variable {K : Set Plane} {B E : ℝ} {n N r : ℕ} {i p q : Lattice}

def markedEnergy {n : ℕ} {W : ASM n} (u : Edge (Board (sites n) W) → ℝ) :=
  let R := Board.rank (sites n) W
  Edge.normalizer (sites n) W * R.graph.form R.z R.coeff u

theorem spatial_var (hk : IsCompact K) (hu : K ⊆ liquid) (hB : 0 ≤ B) (he : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ),
      (∀ e, |u e| ≤ B) → markedEnergy u ≤ E → ∀ d, UnitDir d →
      ∑ p ∈ Edge.meshRegion n K, variation u p (p+d) ≤ C*n := by
  obtain ⟨D,hD,hd⟩ := gradient hk (fun z hz => SmoothGrid.liquid_regular (hu hz))
  obtain ⟨A,C,hA,hC,h⟩ := weight_bound hk hu
  let M := max D A
  refine ⟨((2^27*E+1)+(C+C))/2,by positivity,?_⟩
  filter_upwards [hd M (le_max_left ..) B hB, h M (le_max_right ..),
    eventually_gt_atTop 0] with n hg hw hn
  intro W u hb he' d hdir
  refine variation_le (D := n/M) hn (filter_subset _ _) u (by positivity) ?_
    ((hg W u hb d hdir).trans (add_le_add (mul_le_mul_of_nonneg_left he' (by positivity))
      le_rfl))
  intro p hp
  have hm := hw p (mem_filter.mp hp).2
  simp only [costWeight,expect_add_distrib]
  exact add_le_add (by simpa using (hm 0 (.inl rfl) W).1) (hm d (.inr hdir) W).1

def cell (N n : ℕ) (i p : Lattice) := SquareHats.hat N i (meshPoint n p)

theorem cell_bound (N n : ℕ) (i p : Lattice) :
    0 ≤ cell N n i p ∧ cell N n i p ≤ 1 :=
  ⟨SquareHats.hat_nonneg,(le_abs_self _).trans SquareHats.hat_bound⟩

theorem cell_sum (hN : 0 < N) (I : Finset Lattice) (p : Lattice) :
    ∑ i ∈ I, cell N n i p ≤ 1 := by
  let x := meshPoint n p
  have h : ∀ i, SquareHats.hat N i x ≠ 0 → i ∈ I ∪ nodes N x :=
    fun _ hi => mem_union_right _ (near_nodes hi)
  exact (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := I) (s₂ := nodes N x))
    (fun _ _ _ => (cell_bound N n _ p).1)).trans_eq (SquareHats.partition hN h)

def meshRadius (N n : ℕ) := ⌊2/(N:ℝ)*n⌋₊

theorem cell_near (hn : 0 < n) (hN : 0 < N)
    (hp : cell N n i p ≠ 0) (hq : cell N n i q ≠ 0) :
    q ∈ Sweep.square p (meshRadius N n) := by
  apply SmoothGrid.square_of_near hn
  have ha := hat_loc (i := i) (x := meshPoint n q) hN hq
  have hb := hat_loc (i := i) (x := meshPoint n p) hN hp
  exact (dist_triangle_right _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem mesh_radius_le (hN : 0 < N) :
    (meshRadius N n:ℝ) ≤ 2/(N:ℝ)*n := Nat.floor_le (by positivity)

theorem cell_in (hN : 0 < N) {δ : ℝ} (hd : 1/(N:ℝ) ≤ δ)
    (hi : i ∈ Edge.meshRegion N K) (hp : p ∈ sites n) (hc : cell N n i p ≠ 0) :
    p ∈ Edge.meshRegion n (cthickening δ K) :=
  mem_filter.mpr ⟨hp,mem_cthickening_of_dist_le _ _ _ _
    (mem_filter.mp hi).2 ((hat_loc hN hc).trans hd)⟩

theorem mesh_inside (hn : 0 < n) (hN : 0 < N) {δ : ℝ} (hd : 2/(N:ℝ) ≤ δ)
    (hu : cthickening δ K ⊆ liquid) (hp : p ∈ Edge.meshRegion n K) :
    Sweep.square p (meshRadius N n) ⊆ Edge.meshRegion n (cthickening δ K) := by
  intro q hq
  have ha := (Edge.mesh_range hn hq).trans (mesh_radius_le hN)
  have hb := (le_of_mul_le_mul_right ha (by positivity : (0:ℝ) < n)).trans hd
  have he := mem_cthickening_of_dist_le (meshPoint n q) (meshPoint n p) δ K
    (mem_filter.mp hp).2 ((dist_comm _ _).trans_le hb)
  exact mem_filter.mpr ⟨mesh_open_site hn (hu he).1,he⟩

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Error of the spatial partition after testing only on enabled singleton moves. -/

open ASM.Paper ASM.Paper.Surface Filter Finset Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend

variable {K : Set Plane} {B C E α ε δ : ℝ} {n N : ℕ} {W : ASM n}

def threshold (N n : ℕ) (α : ℝ) := α*(n:ℝ)^2*(1/(N:ℝ)^2)

def cellError (K : Set Plane) (N : ℕ) (α B : ℝ)
    (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W) (p : Lattice) :=
  ∑ i ∈ Edge.meshRegion N K, cell N n i p *
    errSq (sites n) (cell N n i) (threshold N n α) u B x p

theorem cellError_nonneg (K : Set Plane) (N : ℕ) (α B : ℝ)
    (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W) (p : Lattice) :
    0 ≤ cellError K N α B u x p :=
  sum_nonneg fun _ _ => mul_nonneg (cell_bound ..).1 (errSq_nonneg ..)

theorem cellError_estimate (hn : 0 < n) (hN : 0 < N) (ha : 0 < α) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hd : 1/(N:ℝ) ≤ δ)
    (u : Edge (Board (sites n) W) → ℝ) (hu : ∀ e, |u e| ≤ B)
    (hb : ∀ i ∈ Edge.meshRegion N K, (𝔼 x : Board (sites n) W,
      bad (sites n) (cell N n i) (threshold N n α) 1 x) ≤ ε)
    {U : Finset Lattice}
    (hv : ∀ d, UnitDir d → ∑ p ∈ U, variation u p (p+d) ≤ C*n)
    (hk : ∀ p ∈ Edge.meshRegion n (cthickening δ K), Sweep.square p (meshRadius N n) ⊆ U) :
    ∑ p ∈ sites n, 𝔼 x, cellError K N α B u x p ≤
      2*B * ((2*(meshRadius N n:ℝ)+1)^2 * (2*meshRadius N n*(C*n))/threshold N n α +
        (n:ℝ)^2*(3*B*ε)) := by
  let V := Edge.meshRegion n (cthickening δ K)
  have hs : V ⊆ sites n := filter_subset _ _
  have hc : (#V:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Outer.card_sites_le n)
  have ht : 0 < threshold N n α := by unfold threshold; positivity
  simp only [cellError,expect_sum_comm,← mul_expect]
  rw [← sum_subset hs ?_]
  · apply (total_error (I := Edge.meshRegion N K) (θ := cell N n) (T := sites n)
      (C := C*n) (r := meshRadius N n) hB hu ht he (fun i _ p _ => cell_bound N n i p)
      (fun p _ => cell_sum (n := n) hN (Edge.meshRegion N K) p) (fun _ _ _ _ hp _ _ hq => cell_near hn hN hp hq)
      hb (by positivity) hv hs hk).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)
  intro p hp hv
  apply sum_eq_zero
  intro i hi
  have h : cell N n i p = 0 := by_contra fun h => hv (cell_in hN hd hi hp h)
  rw [h,zero_mul]

private theorem simplify_radius (hN : 0 < N) (hn : N ≤ n) (ha : 0 < α) (hC : 0 ≤ C) :
    (2*(meshRadius N n:ℝ)+1)^2 * (2*meshRadius N n*(C*n))/threshold N n α ≤
      (n:ℝ)^2 * (100*C/α/N) := by
  have hn' := hN.trans_le hn
  have h : 1 ≤ (n:ℝ)/N := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  have ht : 2*(meshRadius N n:ℝ) ≤ 4*((n:ℝ)/N) := by
    rw [show 4*((n:ℝ)/N) = 2*(2/(N:ℝ)*n) by ring]
    exact mul_le_mul_of_nonneg_left (mesh_radius_le hN) (by norm_num)
  have hs : 2*(meshRadius N n:ℝ)+1 ≤ 5*((n:ℝ)/N) := by linarith
  apply le_trans (b := (5*((n:ℝ)/N))^2 * (4*((n:ℝ)/N)*(C*n))/threshold N n α)
  · apply div_le_div_of_nonneg_right _ (by unfold threshold; positivity)
    gcongr
  · apply le_of_eq
    unfold threshold
    field_simp
    ring

def GoodThreshold (K : Set Plane) (α : ℝ) :=
  0 < α ∧ ∀ᶠ N : ℕ in atTop, ∀ i ∈ Edge.meshRegion N K, ∀ W : ∀ n, ASM n,
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      bad (sites n) (cell N n i) (threshold N n α) 1 x) atTop (𝓝 0)

theorem threshold_exists (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ α, GoodThreshold K α := hits_law hk hu

set_option maxHeartbeats 400000 in
theorem GoodThreshold.error (h : GoodThreshold K α) (hk : IsCompact K) (hu : K ⊆ liquid)
    (hB : 0 ≤ B) (he : 0 ≤ E) (W : ∀ n, ASM n) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ,
      (∀ e, |u e| ≤ B) → markedEnergy u ≤ E →
      (∑ p ∈ sites n, 𝔼 x, cellError K N α B u x p) ≤ ε * (n:ℝ)^2 := by
  obtain ⟨a,ha,ha'⟩ := hk.exists_cthickening_subset_open open_liquid hu
  let V := cthickening a K
  have hv : IsCompact V := hk.cthickening
  obtain ⟨b,hb,hb'⟩ := hv.exists_cthickening_subset_open open_liquid ha'
  obtain ⟨C,hC,hv'⟩ := spatial_var hv.cthickening hb' hB he
  let D := 2*B * (100*C/α + 3*B)
  filter_upwards [h.2,eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const ha,
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_lt_const hb,
    (tendsto_const_div_atTop_nhds_zero_nat D).eventually_lt_const hε] with N ht hN h₁ h₂ hD
  have hi : ∀ᶠ n in atTop, ∀ i ∈ Edge.meshRegion N K, (𝔼 x : Board (sites n) (W n),
      bad (sites n) (cell N n i) (threshold N n α) 1 x) ≤ 1/(N:ℝ) := by
    exact (eventually_all_finset _).mpr fun i hi =>
      (ht i hi W).eventually_le_const (by positivity)
  filter_upwards [eventually_ge_atTop N,hv',hi] with n hn hv₀ hi'
  intro u hb₀ he₀
  have hn' := hN.trans_le hn
  apply (cellError_estimate (K := K) (δ := a) (ε := 1/(N:ℝ)) hn' hN h.1 hB hC.le (by positivity) h₁.le u hb₀ hi'
    (hv₀ (W n) u hb₀ he₀) (fun _ hp => mesh_inside (K := V) hn' hN h₂.le hb' hp)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hD.le (sq_nonneg (n:ℝ)))
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (simplify_radius hN hn h.1 hC.le) le_rfl) (by positivity : 0 ≤ 2*B)).trans_eq
      (by unfold D; ring)

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! A centered local statistic still averages to zero when multiplied
by the label read after raising the strict descendants. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Descend Moves

variable {n N : ℕ} {K : Set Plane} {α B C E ε : ℝ} {p : Lattice}
    {W : ASM n} {u : Edge (Board (sites n) W) → ℝ}

def rep (N : ℕ) (α : ℝ) (u : Edge (Board (sites n) W) → ℝ)
    (x : Board (sites n) W) (i : Lattice) :=
  mean (sites n) (cell N n i) (threshold N n α) u x

theorem rep_bound (hn : 0 < n) (hN : 0 < N) (ha : 0 < α)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (x : Board (sites n) W) (i : Lattice) :
    |rep N α u x i| ≤ B :=
  mean_bound hu hB (fun p _ => (cell_bound ..).1) (by unfold threshold; positivity) _

theorem test_error {y : ℝ} (hC : |y| ≤ C) (he : 0 < ε)
    (hy : y ≠ 0 → ∑ i ∈ Edge.meshRegion N K, cell N n i p = 1)
    (u : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W) (α B : ℝ) :
    |y * label u x p - ∑ i ∈ Edge.meshRegion N K, y * cell N n i p * rep N α u x i| ≤
      ε + C^2 / ε * cellError K N α B u x p := by
  by_cases hn : y = 0
  · simpa [hn] using add_nonneg he.le
      (mul_nonneg (by positivity : 0 ≤ C^2 / ε) (cellError_nonneg K N α B u x p))
  have h (i : Lattice) :
      |cell N n i p * (y * label u x p) - y * cell N n i p * rep N α u x i| ≤
      cell N n i p * ε + C^2 / ε * (cell N n i p *
        errSq (sites n) (cell N n i) (threshold N n α) u B x p) := by
    let v := label u x p - rep N α u x i
    have hv : v^2 ≤ errSq (sites n) (cell N n i) (threshold N n α) u B x p :=
      le_add_of_nonneg_right (by split <;> positivity)
    have hl : C * |v| ≤ ε + C^2 / ε * v^2 := by
      rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ he]
      linarith only [sq_nonneg (ε-C*|v|),sq_nonneg ε,sq_nonneg (C*|v|),
        congrArg (C^2 * ·) (sq_abs v)]
    rw [show cell N n i p * (y * label u x p) - y * cell N n i p * rep N α u x i =
        cell N n i p * (y * v) by unfold v; ring,abs_mul,abs_of_nonneg (cell_bound ..).1,
      abs_mul,mul_left_comm (C^2/ε),← mul_add]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hC (abs_nonneg _)).trans
      (hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity)))))
      (cell_bound ..).1
  have hh := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := Edge.meshRegion N K) fun i _ => h i)
  rwa [sum_sub_distrib,← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,hy hn,one_mul,one_mul]
    at hh

def empirical (Y : Board (sites n) W → Lattice → ℝ) (f : Lattice → ℝ)
    (x : Board (sites n) W) :=
  (∑ p ∈ sites n, Y x p * f p)/(n:ℝ)^2

theorem test_board (hn : 0 < n) (hN : 0 < N) (ha : 0 < α) (he : 0 < ε)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    {Y : Board (sites n) W → Lattice → ℝ}
    (hC : ∀ x, ∀ p ∈ sites n, |Y x p| ≤ C)
    (hy : ∀ x, ∀ p ∈ sites n, Y x p ≠ 0 → ∑ i ∈ Edge.meshRegion N K, cell N n i p = 1)
    (x : Board (sites n) W) :
    |empirical Y (label u x) x| ≤
      ε + C^2 / ε * (∑ p ∈ sites n, cellError K N α B u x p) / (n:ℝ)^2 +
      B * ∑ i ∈ Edge.meshRegion N K, |empirical Y (cell N n i) x| := by
  let I := Edge.meshRegion N K
  have herr := (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun p hp => test_error (hC x p hp) he (hy x p hp) u x α B))
  rw [sum_sub_distrib,sum_comm (s := sites n) (t := I),sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum] at herr
  have hh : |empirical Y (label u x) x -
      ∑ i ∈ I, empirical Y (cell N n i) x * rep N α u x i| ≤
      ε + C^2 / ε * (∑ p ∈ sites n, cellError K N α B u x p) / (n:ℝ)^2 := by
    simp only [empirical,div_mul_eq_mul_div,Finset.sum_mul,← sum_div,← sub_div,abs_div,
      abs_of_pos (show 0 < (n:ℝ)^2 by positivity)]
    apply (div_le_div_of_nonneg_right herr (sq_nonneg _)).trans
    rw [add_div]
    exact add_le_add ((div_le_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (Outer.card_sites_le n) he.le).trans_eq (mul_comm ..))) (by rw [div_mul_eq_mul_div])
  rw [← sub_add_cancel (empirical Y (label u x) x)
    (∑ i ∈ I, empirical Y (cell N n i) x * rep N α u x i)]
  refine (abs_add_le _ _).trans (add_le_add hh ?_)
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (rep_bound hn hN ha hB hu x i) (abs_nonneg _)

theorem test_expect (hn : 0 < n) (hN : 0 < N) (ha : 0 < α) (he : 0 < ε)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    {Y : Board (sites n) W → Lattice → ℝ}
    (hC : ∀ x, ∀ p ∈ sites n, |Y x p| ≤ C)
    (hy : ∀ x, ∀ p ∈ sites n, Y x p ≠ 0 → ∑ i ∈ Edge.meshRegion N K, cell N n i p = 1)
    {δ : ℝ} (her : (∑ p ∈ sites n, 𝔼 x, cellError K N α B u x p) ≤ δ*(n:ℝ)^2) :
    (𝔼 x, |empirical Y (label u x) x|) ≤ ε + C^2/ε*δ +
      B * ∑ i ∈ Edge.meshRegion N K, 𝔼 x, |empirical Y (cell N n i) x| := by
  have h := expect_le_expect (s := univ)
    (fun x _ => test_board hn hN ha he hB hu hC hy x)
  simp only [expect_add_distrib,Fintype.expect_const,← expect_div,← mul_expect,
    expect_sum_comm] at h
  refine h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left her (by positivity)

theorem decorrelate {W : ∀ n, ASM n}
    (Y : ∀ n, Board (sites n) (W n) → Lattice → ℝ)
    (hk : IsCompact K) (hu : K ⊆ liquid)
    (hs : ∀ n x, ∀ p ∈ sites n, Y n x p ≠ 0 → meshPoint n p ∈ K)
    (hb : ∀ n x, ∀ p ∈ sites n, |Y n x p| ≤ C)
    (ht : ∀ N : ℕ, 0 < N → ∀ i, Tendsto (fun n =>
      𝔼 x, |empirical (Y n) (cell N n i) x|) atTop (𝓝 0))
    (hB : 0 ≤ B) (hE : 0 ≤ E) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |u e| ≤ B) →
      markedEnergy u ≤ E → (𝔼 x, |empirical (Y n) (label u x) x|) ≤ ε := by
  obtain ⟨ρ,hρ,hK⟩ := hk.exists_cthickening_subset_open open_liquid hu
  let S := cthickening ρ K
  have hS : IsCompact S := hk.cthickening
  obtain ⟨α,ha⟩ := threshold_exists hS hK
  let b := ε/3
  let L := C^2 / b
  have hb' : 0 < b := by unfold b; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hδ : 0 < b/(L+1) := by positivity
  obtain ⟨N,hN,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hρ).and
      (ha.error hS hK hB hE W hδ))).exists
  let I := Edge.meshRegion N S
  have hv : Tendsto (fun n => B * ∑ i ∈ I, 𝔼 x, |empirical (Y n) (cell N n i) x|)
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum I (fun i _ => ht N hN i)).const_mul B
  filter_upwards [eventually_gt_atTop 0,h₂,hv.eventually_lt_const hb'] with n hn h₂' hv'
  intro u hq he'
  have hyp (x) (p) (hp : p ∈ sites n) (hy : Y n x p ≠ 0) :
      ∑ i ∈ I, cell N n i p = 1 := by
    apply SquareHats.partition hN
    intro i hi
    have hm : meshPoint N i ∈ S := mem_cthickening_of_dist_le _ _ _ _ (hs n x p hp hy)
      ((dist_comm _ _).trans_le ((SquareHats.hat_loc hN hi).trans h₁.le))
    exact mem_filter.mpr ⟨mesh_open_site hN (hK hm).1,hm⟩
  apply (test_expect hn hN ha.1 hb' hB hq (hb n) hyp (h₂' u hq he')).trans
  have hl : L * (b/(L+1)) ≤ b := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact (add_le_add (add_le_add le_rfl hl) hv'.le).trans_eq (by unfold b; ring)

end AlternatingHeight.Heat.SpatialBoard
