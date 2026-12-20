module

public import ASMCLT.Heat.SpatialBoard

@[expose] public section

noncomputable section
/-! Pinning sites in a square costs at most the logarithm of the inverse
probability of the pinned values in the variational comparison. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.StrongRun
open Moves Embed Entropy Mosaic SmoothGrid

variable {n s k : ℕ} {T S : Finset Lattice} {W M : ASM n} {a : Lattice}

def size (S : Finset Lattice) (W : ASM n) : ℝ := Fintype.card (Board S W)

theorem size_pos (S : Finset Lattice) (W : ASM n) : 0 < size S W := by
  unfold size
  positivity

theorem size_eq (h : Fixed S W M) : size S M = size S W := by
  let e : Board S M ≃ Board S W :=
    ⟨fun x => ⟨x.val,h.trans x.fixed⟩,fun y => ⟨y.val,h.symm.trans y.fixed⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact congrArg Nat.cast (Fintype.card_congr e)

theorem fixed_of_sub (hT : T ⊆ S) (x : Board T W) : Fixed S W x.val :=
  fun z hz ho => x.fixed z hz fun ht => ho (hT ht)

private theorem mesh_count (fit : Fits n s a) (hT : T ⊆ region s a)
    (hk : 0 < k) (h : k ≤ s) (W : ASM n) :
    Real.log (size T W) ≤ (∑ p ∈ Moves.box (s-k), 𝔼 x : Board T W,
      logCount (restrict k (a+p) x.val)) / (k:ℝ)^2 + 4*s*(s+(k:ℝ)^2)/k := by
  let Y (x : Board T W) : Board (region s a) W := ⟨x.val,fixed_of_sub hT x⟩
  have hf : Function.Injective (fun x : Board T W => restrict s a x.val) := by
    intro x y he
    have hxy : Y x = Y y := fit.read_inj W (Subtype.ext he)
    exact Board.ext (congrArg (fun z : Board (region s a) W => z.val) hxy)
  have ht (b) : Real.log (size T W) ≤
      (∑ p ∈ group s k b, 𝔼 x : Board T W, logCount (restrict k (a+p) x.val)) +
      #(grid s (frames s k b)) := by
    rw [← sum_attach (group s k b),attach_eq_univ]
    exact (offset_layout h b).test_upper a (fun x : Board T W => x.val) hf
  have hh := sum_le_sum (s := cells k) (fun b _ => ht b)
  rw [sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow,sum_add_distrib,sum_offsets s hk] at hh
  have he := hh.trans (add_le_add le_rfl (grid_bound hk h))
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hk : (0:ℝ) < k) 2)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  refine he.trans_eq (congrArg (_ + ·) ?_)
  field_simp

theorem conditional_near (fit : Fits n s a) (hT : T ⊆ region s a)
    (hk : 0 < k) (hl : k ≤ s) (hs : s ≤ k^3)
    (h : Real.log (size (region s a) W) ≤ Real.log (size T W) + rateE s k) :
    NearMax s (SmoothGrid.smooth s (k^2) (Board.mean T W a)) (2 * rateE s k) := by
  have he (x : Board T W) :
      logCount (restrict s a x.val) = Real.log (size (region s a) W) := by
    rw [← size_eq (fixed_of_sub hT x),size,Fintype.card_congr (fit.equiv x.val)]
    rfl
  intro w hw hb
  have hu := (mesh_count fit hT hk hl W).trans (mesh_upper_bound a hk hl W T)
  have hd := competitor_lower T W a hw hk hs hb
  simp only [he,Fintype.expect_const] at hd
  unfold rateE at h ⊢
  linarith only [hd,h,hu,mesh_cost hk hl hs]

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! In a square, two pins have only quadratically many possible labels. -/

open ASM.Paper.Surface Finset Real
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.StrongRun
open SmoothGrid Embed Sweep Moves Contour

variable {n L : ℕ} {S : Finset Lattice} {c p q : Lattice} {t : ℝ}

def inside (c : Lattice) (L : ℕ) := region (2*L) (lowerCorner c L)

def costly (S T : Finset Lattice) (t : ℝ) (W : ASM n) :=
  log (size T W) + t < log (size S W)

private theorem costly_size (W : ASM n) (fit : Fits n (2*L) (lowerCorner c L))
    (hp : p ∈ Sweep.square c L) (hq : q ∈ Sweep.square c L) :
    (𝔼 x : Board (inside c L) W,
      if costly (inside c L) (inside c L \ {p,q}) t x.val then (1:ℝ) else 0) ≤
      (8*(L:ℝ)+1)^2 * exp (-t) := by
  let U := inside c L
  let T := U \ {p,q}
  let a := lowerCorner c L
  let bad := univ.filter (fun x : Board U W => costly U T t x.val)
  let tag (x : Board U W) : Lattice :=
    (signed x.val p - signed W a,signed x.val q - signed W a)
  have ht : (bad : Set (Board U W)).MapsTo tag (Sweep.square 0 (4*L)) := by
    intro x _
    have ha : a ∈ Sweep.square c L := by simp [a,lowerCorner,mem_square]
    have h (z) (hz : z ∈ Sweep.square c L) :
        |signed x.val z - signed W a| ≤ (↑(4*L:ℕ):ℤ) := by
      have hi : signed W a = signed x.val a := by
        have hcorner : table x.val a = table W a := fit.fixed_corner x
        simp only [signed,hcorner]
      rw [hi,abs_le]
      have h₁ := Sweep.lipschitz x.val z a
      have h₂ := Sweep.lipschitz x.val a z
      have h₃ := Sweep.diam hz ha
      have h₄ := Sweep.diam ha hz
      constructor <;> omega
    simpa [mem_square,tag] using And.intro (h p hp) (h q hq)
  have hf (b : Lattice) (_ : b ∈ Sweep.square 0 (4*L)) :
      (#{x ∈ bad | tag x = b}:ℝ) ≤ size U W * exp (-t) := by
    let P := bad.filter (fun x => tag x = b)
    by_cases he : P.Nonempty
    case neg =>
      change (#P:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
      exact mul_nonneg (size_pos ..).le (exp_pos _).le
    obtain ⟨x,hx⟩ := he
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    have hfix (y : ↥P) : Fixed T x.val y.val.val := by
      have heq : tag x = tag y.val := hx''.trans (mem_filter.mp y.property).2.symm
      intro z hz hn
      by_cases hu : z ∈ U
      · have hm : z ∈ ({p,q} : Finset Lattice) :=
          by_contra fun h => hn (mem_sdiff.mpr ⟨hu,h⟩)
        simp only [tag,Prod.mk.injEq,signed] at heq
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl <;> omega
      exact (x.fixed z hz hu).symm.trans (y.val.fixed z hz hu)
    let lift (y : ↥P) : Board T x.val := ⟨y.val.val,hfix y⟩
    have hcard := Fintype.card_le_of_injective lift (fun y z h =>
      Subtype.ext (Board.ext (congrArg (fun w : Board T x.val => w.val) h)))
    rw [Fintype.card_coe] at hcard
    have hc : log (size T x.val) + t < log (size U x.val) := (mem_filter.mp hx').2
    rw [size_eq x.fixed] at hc
    refine (Nat.cast_le.mpr hcard).trans ?_
    change size T x.val ≤ _
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    simpa only [exp_add,exp_log (size_pos ..)] using (exp_le_exp.mpr hc.le)
  have hsum := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,Triangle.card_square,← Nat.cast_sum,← card_eq_sum_card_fiberwise ht]
    at hsum
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ]
  change (#bad:ℝ) / size U W ≤ _
  rw [div_le_iff₀ (size_pos ..)]
  push_cast at hsum
  exact hsum.trans_eq (by ring)

theorem rare (W : ASM n) (fit : Fits n (2*L) (lowerCorner c L))
    (hS : inside c L ⊆ S) (hp : p ∈ Sweep.square c L) (hq : q ∈ Sweep.square c L) :
    (𝔼 x : Board S W,
      if costly (inside c L) (inside c L \ {p,q}) t x.val then (1:ℝ) else 0) ≤
      (8*(L:ℝ)+1)^2 * exp (-t) := by
  rw [← Board.resample hS W (fun M =>
    if costly (inside c L) (inside c L \ {p,q}) t M then (1:ℝ) else 0)]
  exact expect_le univ_nonempty fun x _ => costly_size x.val fit hp hq

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! Keep one smoothing mesh on a bounded range of concentric scales. -/

open Filter
namespace AlternatingHeight.Heat.StrongRun
open SmoothGrid

theorem rates {θ a : ℝ} {M : ℕ} (hθ : 0 < θ) (hu : θ < 1/16) (ha : 0 < a) (hM : 0 < M) :
    ∀ᶠ R : ℕ in atTop, ∀ L : ℕ, R ≤ L → L ≤ M * R →
    ∀ k : ℕ, 0 < k → 2*L ≤ k^3 → k^3 ≤ 8*(2*L) →
    ∀ δ : ℝ, (R:ℝ)^(-(1:ℝ)/20) ≤ δ →
      let D := rateD (2*R) δ
      1 ≤ a*(2*R:ℕ) ∧ k/D ≤ a ∧ 2 * rateE (2*L) k / ((2*δ)^4*((2*R:ℕ):ℝ)^2) ≤ a ∧
        1/((2*δ)^4*k) ≤ a ∧ 2*(k:ℝ)^2 ≤ δ*(2*R:ℕ) ∧
        θ*D/8 + 2*(k:ℝ)^2 ≤ δ/2*2*⌊θ*R⌋₊ := by
  let b := a/(2*(M:ℝ)^2)
  let t := θ/(4*M)
  have hb : 0 < b := by unfold b; positivity
  have ht : 0 < t := by unfold t; positivity
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have he : 2*b*(M:ℝ)^2 = a := by unfold b; field_simp
  have hbm : b*M ≤ a := by
    rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ b*M by positivity),show 0 ≤ b*M by positivity]
  have hba : b ≤ a := (le_mul_of_one_le_right hb.le hm).trans hbm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (grid_rates ht hb)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/θ))] with R hR hr hθR
  intro L hL hmL k hk hk₁ hk₂ δ hd
  have hd' := (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hL)
    (by norm_num : -(1:ℝ)/20 ≤ 0)).trans hd
  have hd₀ : 0 < δ := lt_of_lt_of_le (by positivity) hd
  have hL₀ : 0 < L := hr.trans_le hL
  have huv : (L:ℝ) ≤ M * (R:ℝ) := by exact_mod_cast hmL
  have hi := hN L (hR.trans hL) k hk hk₁ hk₂ δ hd'
  dsimp only [rateD] at hi ⊢
  obtain ⟨i₁,i₂,i₃,i₄,_,i₆⟩ := hi
  have hθ₀ : 4 ≤ θ*R := (div_le_iff₀' hθ).mp hθR
  have hsmall : 2*(k:ℝ)^2 ≤ θ*δ*R/4 := by
    apply (le_add_of_nonneg_left (by positivity)).trans i₆ |>.trans
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ t*L by positivity))
      (by positivity : 0 ≤ δ/2*2)).trans ?_
    refine (mul_le_mul_of_nonneg_left huv (show 0 ≤ δ/2*2*t by positivity) |>.trans_eq ?_) |>.trans' ?_
    · unfold t; field_simp
    · exact le_of_eq (by ring)
  have hcomp : b * (↑(2*L:ℕ):ℝ) ≤ a * (↑(2*R:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left huv hb.le,
      mul_le_mul_of_nonneg_right hbm (Nat.cast_nonneg R)]
  refine ⟨i₁.trans hcomp,?_,?_,i₄.trans hba,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)] at i₂ ⊢
    linarith only [i₂,mul_le_mul_of_nonneg_left hcomp hd₀.le]
  · rw [div_le_iff₀ (by positivity)] at i₃ ⊢
    apply (mul_le_mul_of_nonneg_left i₃ (by norm_num : (0:ℝ) ≤ 2)).trans
    push_cast
    apply le_trans (b := 2 * (b * ((2*δ)^4 * (2*((M:ℝ)*R))^2)))
    · gcongr
    · rw [← he]; exact le_of_eq (by ring)
  · push_cast
    linarith only [hsmall,mul_le_mul_of_nonneg_right (show θ ≤ 8 by linarith) (show 0 ≤ δ*R by positivity)]
  · push_cast
    linarith only [hsmall,mul_le_mul_of_nonneg_left hθ₀ hd₀.le,
      mul_le_mul_of_nonneg_left (Nat.sub_one_lt_floor (θ*R)).le hd₀.le]

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! Interior slope control with extra pins. The flatness tolerance is
independent of both the scale ratio and the allowed logarithmic loss. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Topology

namespace AlternatingHeight.Heat.StrongRun
open SmoothGrid Embed

variable {p₀ : Plane} {α : ℝ}

private theorem large_cost (B : ℝ) : ∀ᶠ r : ℕ in atTop, ∀ L k : ℕ, r ≤ L →
    0 < k → 2*L ≤ k^3 → B*r ≤ rateE (2*L) k := by
  obtain ⟨N,hN⟩ := exists_nat_gt B
  filter_upwards [eventually_gt_atTop (N^3)] with r hr L k hl hk ht
  have hn : N ≤ k := le_of_not_gt fun h => by
    have := Nat.pow_le_pow_left h.le 3
    omega
  have hu : B ≤ (k:ℝ)^2 := hN.le.trans ((Nat.cast_le.mpr hn).trans
    (le_self_pow₀ (by exact_mod_cast hk) (by decide)))
  have hlog : 0 ≤ Real.log ((↑(2*L:ℕ):ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2*L)])
  unfold rateE
  apply (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg r)).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hlog))
  rw [mul_comm _ (r:ℝ)]
  have hrL : (r:ℝ) ≤ L := by exact_mod_cast hl
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) L]

theorem conditional_mean (hp : p₀ ∈ openSquare) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∀ (M : ℕ), 0 < M → ∀ B : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {T : Finset Lattice} {c : Lattice} {L : ℕ},
      r ≤ L → L ≤ M*r → Fits n (2*L) (lowerCorner c L) →
      T ⊆ region (2*L) (lowerCorner c L) →
      Real.log (size (region (2*L) (lowerCorner c L)) W) ≤ Real.log (size T W) + B*r →
      Flat T W c L p₀ η → MeanNear T W c p₀ α r := by
  obtain ⟨θ,C,a,hθ,hu,hC,ha,h⟩ := improvement hp
  let ε := θ*α/12
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨η,hη,r₀,hr₀,hiter⟩ := iterate_flat hθ hu (by positivity : 0 < 2*C)
    (by positivity : 0 < a/2) 0 hε
  refine ⟨η,hη,?_⟩
  intro M hM B
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rates hθ hu ha hM)
  filter_upwards [eventually_ge_atTop r₀,eventually_ge_atTop N,large_cost B] with r hr hn hc
  intro n W T c L hrL hmL fit hT hl hf
  have hr' := hr₀.trans_le hr
  obtain ⟨k,hk,hk',hk₁,hk₂⟩ := mesh_exists (show 0 < 2*L by omega)
  let μ := Board.mean T W (lowerCorner c L)
  let u := SmoothGrid.smooth (2*L) (k^2) μ
  let E := 2 * rateE (2*L) k
  have hv := (mean_valid T W (lowerCorner c L)).box (2*L)
  have hvu : Valid Set.univ u := hv.smooth (pow_pos hk 2)
  have hnear : NearMax (2*L) u E := conditional_near fit hT hk hk' hk₁
    (hl.trans (add_le_add le_rfl (hc L k hrL hk hk₁)))
  let P (R : ℕ) (p : Plane) (δ : ℝ) := R ≤ L ∧ (r ≤ R → Flat T W c R p δ)
  have step (R : ℕ) (p : Plane) (δ : ℝ) (_ : 0 ≤ R)
      (hd : (R:ℝ)^((-1:ℝ)/20) ≤ δ) (hδ : δ ≤ a/2)
      (hp' : ‖p-p₀‖ ≤ a/2) (hb : P R p δ) :
      ∃ q, ‖q-p‖ ≤ 2*C*δ ∧ P ⌊θ*R⌋₊ q (δ/2) := by
    have ht : ⌊θ*R⌋₊ ≤ R := Nat.floor_le_of_le
      (mul_le_of_le_one_left (Nat.cast_nonneg R) (by linarith))
    have hd' : 0 ≤ δ := le_trans (by positivity) hd
    by_cases hR : r ≤ R
    case neg => exact ⟨p,by simpa using (show 0 ≤ 2*C*δ by positivity),
      ht.trans hb.1,fun h' => False.elim (hR (h'.trans ht))⟩
    have hR' := hr'.trans_le hR
    obtain ⟨i₁,i₂,i₃,i₄,i₅,i₆⟩ := hN R (hn.trans hR) L hb.1
      (hmL.trans (Nat.mul_le_mul_left _ hR)) k hk hk₁ hk₂ δ hd
    obtain ⟨b,hb'⟩ := (hb.2 hR).anchored
    let d := lowerCorner c R - lowerCorner c L
    have hdB (z) (hz : z ∈ latticeBox (2*R) (2*R)) : d+z ∈ latticeBox (2*L) (2*L) := by
      rw [← corner_box (c := c),← add_assoc,show lowerCorner c L+d=lowerCorner c R by
        unfold d; abel]
      exact smaller_square hb.1 (corner_box.mpr hz)
    have hclose (z) (hz : z ∈ latticeBox (2*R) (2*R)) :
        |u (d+z) - (Board.mean T W (lowerCorner c R) z + μ d)| ≤ 2*(k:ℝ)^2 := by
      have hg : Board.mean T W (lowerCorner c R) z = μ (d+z) - μ d := by
        have g := mean_shift T W (lowerCorner c L) d z
        rw [show lowerCorner c L+d=lowerCorner c R by unfold d; abel] at g
        exact g
      rw [hg,sub_add_cancel]
      simpa only [Nat.cast_pow] using hv.smooth_close (pow_pos hk 2) (hdB z hz)
    let X : Scene := ⟨2*R,k,p,b+μ d,2*δ,E,fun z => u (d+z)⟩
    have hg : X.Good := by
      refine ⟨by change 0 < 2*R; omega,hk,mul_pos (by norm_num)
        (lt_of_lt_of_le (by positivity) hd),hnear.zero_le hvu,hvu.translated d,
        hnear.subsquare hvu hdB,?_⟩
      intro z hz
      change |u (d+z) - (planeAt p.1 p.2 z + (b+μ d))| ≤ 2*δ*(↑(2*R:ℕ):ℝ)
      rw [← add_assoc]
      apply (abs_sub_le _ (Board.mean T W (lowerCorner c R) z + μ d) _).trans
      rw [add_sub_add_right_eq_sub]
      apply (add_le_add (hclose z hz) (hb' z hz)).trans
      push_cast at i₅ ⊢
      linarith
    obtain ⟨q,hq,b',hbq⟩ := h X hg (hp'.trans (by linarith))
      (show 2*δ ≤ a by linarith) i₁ i₂ i₃ i₄
    refine ⟨q,hq.trans_eq (show C*(2*δ) = 2*C*δ by ring),ht.trans hb.1,fun _ => ?_⟩
    apply Flat.of_shrunk (b := b'-μ d) hR' hθ hu
    intro z hz ht'
    rw [show Board.mean T W (lowerCorner c R) z - (planeAt q.1 q.2 z + (b'-μ d)) =
      Board.mean T W (lowerCorner c R) z + μ d - (planeAt q.1 q.2 z + b') by ring]
    apply (abs_sub_le _ (u (d+z)) _).trans
    rw [abs_sub_comm (Board.mean .. + _),add_comm]
    rw [← mul_assoc]
    exact (add_le_add (hbq z ht') (hclose z hz)).trans i₆
  obtain ⟨t,ht,ht',q,hq,_,hflat⟩ := hiter p₀ P
    (fun _ _ _ _ hδ hP => ⟨hP.1,fun h' => (hP.2 h').mono hδ⟩) step L r p₀ hr hrL
    (by simp; positivity) ⟨le_rfl,fun _ => hf⟩
  exact (hflat ht).displacement hε.le hq ht ht' hu hα rfl

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! Jensen's inequality and resampling transfer the displacement tails
to random conditional means for any subset of the free sites. -/

open ASM.Paper ASM.Paper.Surface Real Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.StrongRun
open SmoothGrid Sweep Moves Contour

variable {n L : ℕ} {S T : Finset Lattice} {W : ASM n} {c : Lattice} {p : Plane} {t η : ℝ}

private theorem exp_mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    exp (𝔼 x, f x) ≤ 𝔼 x, exp (f x) := by
  let m := 𝔼 x, f x
  have h (x : α) : (f x - m + 1) * exp m ≤ exp (f x) := by
    rw [← le_div_iff₀ (exp_pos m),← exp_sub]
    exact add_one_le_exp _
  have he := expect_le_expect (s := univ) (fun x _ => h x)
  rw [← expect_mul,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    Fintype.expect_const,sub_self,zero_add,one_mul] at he
  exact he

private def displacement (S : Finset Lattice) (W : ASM n) (c z : Lattice) :=
  Board.mean S W 0 z - Board.mean S W 0 c

private theorem displacement_eq (S : Finset Lattice) (W : ASM n) (c z : Lattice) :
    displacement S W c z = 𝔼 x : Board S W, Board.disp c z x := by
  simp only [displacement,Board.mean,← expect_sub_distrib]
  refine expect_congr rfl fun _ _ => ?_
  simp [Board.disp,Board.anchored]

private theorem exponential (hT : T ⊆ S) (W : ASM n) (c z : Lattice)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (𝔼 x : Board S W, exp (t * |displacement T x.val c z - displacement S W c z|)) ≤
      2 * exp ((tax c z:ℝ)*t^2) := by
  let f (M : ASM n) := ((table M z - table M c : ℤ) : ℝ) - displacement S W c z
  have h (x : Board S W) :
      displacement T x.val c z - displacement S W c z =
        𝔼 y : Board T x.val, f y.val := by
    unfold f
    rw [expect_sub_distrib,Fintype.expect_const,displacement_eq]
    rfl
  apply le_trans (b := 𝔼 x : Board S W, 𝔼 y : Board T x.val, exp (t * |f y.val|))
  · apply expect_le_expect
    intro x _
    rw [h x]
    apply le_trans _ (exp_mean fun y : Board T x.val => t * |f y.val|)
    rw [← mul_expect]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_expect_le _ _) ht)
  rw [Board.resample hT W (fun M => exp (t * |f M|))]
  unfold f
  rw [displacement_eq]
  exact Board.mg_abs S W c z ht hu

theorem bad_mean (hT : T ⊆ S) (hη : 0 < η) (hu : η ≤ 1) (hm : MeanNear S W c p η L) :
    (𝔼 x : Board S W, if Flat T x.val c L p η then (0:ℝ) else 1) ≤
      (2*(L:ℝ)+1)^2 * (2 * exp (-(η^2/16)*L)) := by
  let f (x : Board S W) (z : Lattice) : ℝ :=
    if η*L ≤ |displacement T x.val c z - displacement S W c z| then 1 else 0
  have hf (x) (z) : 0 ≤ f x z := by unfold f; split <;> norm_num
  have hb (x : Board S W) :
      (if Flat T x.val c L p η then (0:ℝ) else 1) ≤ ∑ z ∈ Sweep.square c L, f x z := by
    split
    · exact sum_nonneg fun z _ => hf x z
    next hx =>
      by_contra! hh
      apply hx
      refine ⟨Board.mean T x.val 0 c - planeAt p.1 p.2 c,fun z hz => ?_⟩
      have hl := (single_le_sum (f := f x) (fun z _ => hf x z) hz).trans_lt hh
      have hg : |displacement T x.val c z - displacement S W c z| < η*L :=
        lt_of_not_ge fun h => by simp [f,h] at hl
      have he := hm z hz
      rw [show planeAt p.1 p.2 (z-c) = planeAt p.1 p.2 z - planeAt p.1 p.2 c by
        simp [planeAt]; ring] at he
      rw [abs_le] at he ⊢
      unfold displacement at hg
      constructor <;> linarith only [he.1,he.2,(abs_lt.mp hg).1,(abs_lt.mp hg).2]
  refine (expect_le_expect fun x _ => hb x).trans ?_
  rw [expect_sum_comm]
  have hs (z) (hz : z ∈ Sweep.square c L) : (𝔼 x, f x z) ≤ 2 * exp (-(η^2/16)*L) := by
    let t := η/8
    have ht : 0 ≤ t := by unfold t; positivity
    have hd : (tax c z : ℝ) ≤ 4*L := by
      exact_mod_cast Sweep.diam (show c ∈ Sweep.square c L by simp [Sweep.mem_square]) hz
    apply le_trans (b := 2 * exp ((tax c z:ℝ)*t^2 - t*(η*L)))
    · rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),expect_mul]
      refine le_trans (expect_le_expect fun x _ => ?_) (exponential hT W c z ht (by unfold t; linarith))
      unfold f
      split
      · next h => rw [one_mul]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
      rw [zero_mul]
      exact (exp_pos _).le
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg η)]
  refine (sum_le_sum hs).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Triangle.card_square]
  push_cast
  rfl

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! A saturated displacement contradicts conditional flatness unless
the pinned values are expensive or the conditional mean is atypical. -/

open ASM.Paper ASM.Paper.Surface Finset Real Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.StrongRun
open Moves Contour Sweep SmoothGrid Embed

variable {n k r L : ℕ} {S : Finset Lattice} {W : ASM n} {c d : Lattice} {p : Plane}
  {α β η : ℝ}

theorem axis_mem (c : Lattice) (hd : UnitDir d) (hr : r ≤ L) :
    c + r • d ∈ Sweep.square c L := by
  rcases hd with rfl|rfl|rfl|rfl <;> simp [ex,ey,mem_square,hr]

private theorem box_point (fit : Fits n (2*L) (lowerCorner c L)) {z : Lattice}
    (hz : z ∈ Sweep.square c L) : z ∈ Moves.box n := by
  have h := fit _ (box_iff.mpr (corner_box.mp
    (show lowerCorner c L + (z-lowerCorner c L) ∈ Sweep.square c L by simpa)))
  rwa [add_sub_cancel] at h

private theorem forbidden (fit : Fits n (2*L) (lowerCorner c L)) (hr : 0 < r)
    (hrL : r ≤ L) (hd : UnitDir d) (ha : 0 < α) (hp : 2*α ≤ depth p)
    (hm : MeanNear (inside c L \ {c,c+r • d}) W c p α r)
    (hs : |signed W (c+r • d) - signed W c| = (r:ℤ)) : False := by
  let T := inside c L \ {c,c+r • d}
  have hq := box_point fit (axis_mem c hd hrL)
  have hc := box_point fit (show c ∈ Sweep.square c L by simp [Sweep.mem_square])
  have e : Board.mean T W 0 (c+r • d) - Board.mean T W 0 c =
      (table W (c+r • d):ℝ) - table W c := by
    rw [Board.mean,Board.mean,← expect_sub_distrib,
      ← Fintype.expect_const (ι := Board T W) ((table W (c+r • d):ℝ) - table W c)]
    apply expect_congr rfl
    intro x _
    simp only [Board.disp,Board.anchored,zero_add,← x.fixed _ hq (by simp [T]),
      ← x.fixed _ hc (by simp [T]),Int.cast_sub]
    ring
  have hh := hm.axis hd
  rw [e,abs_le] at hh
  change 2*α ≤ min (min p.1 (1-p.1)) (min p.2 (1-p.2)) at hp
  simp only [le_min_iff] at hp
  have h₀ := mul_pos ha (show 0 < (r:ℝ) by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hp.1.1 (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right hp.1.2 (Nat.cast_nonneg r)
  have h₃ := mul_le_mul_of_nonneg_right hp.2.1 (Nat.cast_nonneg r)
  have h₄ := mul_le_mul_of_nonneg_right hp.2.2 (Nat.cast_nonneg r)
  have hg : |(signed W (c+r • d):ℝ) - signed W c| = (r:ℝ) := by exact_mod_cast hs
  rw [abs_eq (Nat.cast_nonneg r)] at hg
  rcases hd with rfl|rfl|rfl|rfl <;> simp [planeAt,ex,ey,signed] at hh hg <;>
    rcases hg with hg|hg <;> linarith only [hh.1,hh.2,h₀,h₁,h₂,h₃,h₄,hg]

private def dirs : Finset Lattice := {ex,ey,-ex,-ey}

private theorem estimate (fit : Fits n (2*L) (lowerCorner c L)) (hS : inside c L ⊆ S)
    (hr : 0 < r) (hrL : r ≤ L) (hk : r ≤ k/2)
    (ha : 0 < α) (hp : 2*α ≤ depth p) (hη : 0 < η) (hu : η ≤ 1)
    (hm : MeanNear S W c p η L)
    (hβ : β*r ≤ η^2/16*L)
    (h : ∀ {W : ASM n} {T : Finset Lattice}, T ⊆ inside c L →
      log (size (inside c L) W) ≤ log (size T W) + β*r →
      Flat T W c L p η → MeanNear T W c p α r) :
    (𝔼 x : Board S W, if Edge.RawRun x.val c k then (1:ℝ) else 0) ≤
      12*(8*(L:ℝ)+1)^2 * exp (-β*r) := by
  let T (d : Lattice) := inside c L \ {c,c+r • d}
  let f (x : Board S W) (d : Lattice) :=
    (if costly (inside c L) (T d) (β*r) x.val then (1:ℝ) else 0) +
    (if Flat (T d) x.val c L p η then (0:ℝ) else 1)
  have hf (x) (d) : 0 ≤ f x d := by unfold f; split_ifs <;> norm_num
  have hb (x : Board S W) :
      (if Edge.RawRun x.val c k then (1:ℝ) else 0) ≤ ∑ d ∈ dirs, f x d := by
    split
    next hx =>
      obtain ⟨d,hd,hs⟩ := hx.half hk
      have hg : d ∈ dirs := by simpa [dirs,UnitDir] using hd
      apply le_trans _ (single_le_sum (f := f x) (fun y _ => hf x y) hg)
      unfold f
      split_ifs with he he' he' <;> try norm_num
      exact forbidden fit hr hrL hd ha hp (h sdiff_subset (not_lt.mp he) he') hs
    exact sum_nonneg (fun d _ => hf x d)
  refine (expect_le_expect fun x _ => hb x).trans ?_
  rw [expect_sum_comm]
  have hd (d) (hd : d ∈ dirs) : (𝔼 x, f x d) ≤ 3 * (8*(L:ℝ)+1)^2 * exp (-β*r) := by
    have hd' : UnitDir d := by simpa [dirs,UnitDir] using hd
    unfold f
    rw [expect_add_distrib]
    refine (add_le_add (rare W fit hS (show c ∈ Sweep.square c L by simp [Sweep.mem_square])
      (axis_mem c hd' hrL)) (bad_mean (sdiff_subset.trans hS) hη hu hm)).trans ?_
    rw [neg_mul β]
    have h₁ : (2*(L:ℝ)+1)^2 ≤ (8*L+1)^2 := by gcongr; norm_num
    have h₂ : exp (-(η^2/16)*L) ≤ exp (-(β*r)) := exp_le_exp.mpr (by linarith)
    linarith only [mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (sq_nonneg _)]
  refine (sum_le_sum hd).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show #dirs = 4 by decide]
  push_cast
  ring

private theorem absorb (M : ℕ) (b : ℝ) :
    ∀ᶠ r : ℕ in atTop, 12*(8*(↑(M*r:ℕ):ℝ)+1)^2 * exp (-(b+1)*r) ≤ exp (-b*r) := by
  have ht : Tendsto (fun r : ℕ => exp (r:ℝ) / (r:ℝ)^2) atTop atTop :=
    (tendsto_exp_div_pow_atTop 2).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (12*(8*(M:ℝ)+1)^2))] with r hr hh
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : 8*(↑(M*r:ℕ):ℝ)+1 ≤ (8*(M:ℝ)+1)*r := by push_cast; linarith
  rw [show -(b+1)*(r:ℝ) = -b*r - r by ring,exp_sub,← mul_div_assoc,
    div_le_iff₀ (exp_pos _),mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  change 12*(8*(M:ℝ)+1)^2 ≤ exp r / (r:ℝ)^2 at hh
  rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow] at hh
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
    (by norm_num : (0:ℝ) ≤ 12)).trans hh

theorem large_scale (hp : p ∈ openSquare) (b : ℝ) (hb : 0 < b) :
    ∃ (M : ℕ) (η : ℝ), 0 < M ∧ 0 < η ∧ ∀ᶠ r : ℕ in atTop,
    ∀ {n : ℕ} {S : Finset Lattice} {W : ASM n} {c : Lattice} {k : ℕ},
      r ≤ k/2 → Fits n (2*(M*r)) (lowerCorner c (M*r)) → inside c (M*r) ⊆ S →
      MeanNear S W c p η (M*r) →
      (𝔼 x : Board S W, if Edge.RawRun x.val c k then (1:ℝ) else 0) ≤ exp (-b*r) := by
  have ha := half_pos (Tension.depth_iff.mpr hp)
  obtain ⟨δ,hδ,h⟩ := conditional_mean hp ha
  let η := min δ 1
  have hη : 0 < η := lt_min hδ one_pos
  obtain ⟨M,hM⟩ := exists_nat_gt ((b+1)/(η^2/16))
  have hm : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
  have hm' := (div_lt_iff₀' (by positivity)).mp hM
  refine ⟨M,η,hm,hη,?_⟩
  filter_upwards [eventually_gt_atTop 0,h M hm (b+1),absorb M b] with r hr hl he
  intro n S W c k hk fit hS hmean
  have hL : r ≤ M*r := Nat.le_mul_of_pos_left r hm
  refine (estimate (β := b+1) fit hS hr hL hk ha (by linarith) hη (min_le_right ..)
    hmean ?_ ?_).trans he
  · rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm'.le (Nat.cast_nonneg r)
  · exact fun ht hi hf => hl hL le_rfl fit ht hi (hf.mono (min_le_left ..))

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! Straight saturated stretches through any fixed compact set of regular
points have every prescribed exponential rate up to a macroscopic cutoff. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Real Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.StrongRun
open Moves SmoothGrid Embed

variable {U V : Set Plane} {b : ℝ} {z : Plane}

def Bound (U : Set Plane) (b : ℝ) : Prop :=
  ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ p, meshPoint n p ∈ U → ∀ W : ASM n, ∀ k : ℕ,
      (𝔼 x : Board (sites n) W, if Edge.RawRun x.val p k then (1:ℝ) else 0) ≤
        C * exp (-b*(min k (n/A):ℕ))

private theorem Bound.subset (h : Bound V b) (hu : U ⊆ V) : Bound U b := by
  obtain ⟨A,C,ha,hc,he⟩ := h
  exact ⟨A,C,ha,hc,he.mono fun _ hn p hp => hn p (hu hp)⟩

private theorem Bound.union (hb : 0 < b) (hu : Bound U b) (hv : Bound V b) :
    Bound (U ∪ V) b := by
  obtain ⟨A,C,ha,hc,h⟩ := hu
  obtain ⟨A',C',ha',hc',h'⟩ := hv
  refine ⟨max A A',max C C',ha.trans_le (le_max_left ..),hc.trans_le (le_max_left ..),?_⟩
  filter_upwards [h,h'] with n hn hn'
  rintro p (hp|hp) W k
  · apply (hn p hp W k).trans
    apply mul_le_mul (le_max_left ..) _ (exp_pos _).le (hc.le.trans (le_max_left ..))
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr
      (min_le_min_left _ (Nat.div_le_div_left (le_max_left ..) ha))) (neg_nonpos.mpr hb.le))
  · apply (hn' p hp W k).trans
    apply mul_le_mul (le_max_right ..) _ (exp_pos _).le (hc.le.trans (le_max_left ..))
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr
      (min_le_min_left _ (Nat.div_le_div_left (le_max_right ..) ha'))) (neg_nonpos.mpr hb.le))

theorem around (hz : Regular z) (hb : 0 < b) : ∃ ρ : ℝ, 0 < ρ ∧ Bound (ball z ρ) b := by
  obtain ⟨M,η,hM,hη,h⟩ := large_scale hz.2.2 (3*b) (by positivity)
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp h
  obtain ⟨ρ,hρ,r₀,hr₀,hm⟩ := hz.mean hη
  obtain ⟨δ,hδ,hf⟩ := initial_flatness hz.1 hz.2.1 one_pos
  let t := min ρ δ
  have ht : 0 < t := lt_min hρ hδ
  obtain ⟨A,ha⟩ := exists_nat_gt (M/t)
  have hA : 0 < A := Nat.cast_pos.mp (lt_trans (by positivity) ha)
  have hMA := (div_lt_iff₀' ht).mp ha
  let N := max r₀ r₁
  have hN : 0 < N := hr₀.trans_le (le_max_left ..)
  refine ⟨t,ht,A,exp (b*(3*N)),hA,exp_pos _,?_⟩
  filter_upwards [hm,hf] with n hn fit p hp W k
  have hp' := lt_min_iff.mp (mem_ball.mp hp)
  let r := min (k/2) (n/A)
  let m := min k (n/A)
  by_cases hr : N ≤ r
  · have hr' := hN.trans_le hr
    have hL : (↑(M*r:ℕ):ℝ) ≤ t*n := by
      have hlow : r*A ≤ n := (Nat.le_div_iff_mul_le hA).mp (min_le_right ..)
      have hlow' : (A:ℝ)*r ≤ n := by exact_mod_cast (by rwa [Nat.mul_comm] : A*r ≤ n)
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hMA.le (Nat.cast_nonneg r)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow' ht.le)
    have hf' := nested_fits (Nat.le_floor
      (hL.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg n))))
      (fit p hp'.2 W).1
    have hi := hn p hp'.1 W (M*r)
      (((le_max_left ..).trans hr).trans (Nat.le_mul_of_pos_left r hM))
      (Nat.le_floor (hL.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n))))
    refine (hr₁ r ((le_max_right ..).trans hr) (min_le_left ..) hf' hf'.region_subset hi).trans ?_
    rw [← exp_add,exp_le_exp]
    have hkr : (m:ℝ) ≤ 3*r := by exact_mod_cast (show m ≤ 3*r by unfold m r; unfold r at hr'; omega)
    change -(3*b)*r ≤ b*(3*N) + -b*m
    linarith only [mul_le_mul_of_nonneg_left hkr hb.le,mul_pos hb (Nat.cast_pos.mpr hN)]
  · have hkn : (m:ℝ) ≤ 3*N := by exact_mod_cast (show m ≤ 3*N by unfold m; unfold r at hr; omega)
    apply le_trans (b := (1:ℝ))
    · exact expect_le univ_nonempty fun _ _ => by split <;> norm_num
    rw [← exp_add,one_le_exp_iff]
    change 0 ≤ b*(3*N) + -b*m
    linarith only [mul_le_mul_of_nonneg_left hkn hb.le]

theorem compact (hk : IsCompact U) (hu : ∀ z ∈ U, SmoothGrid.Regular z) (hb : 0 < b) :
    ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ p, meshPoint n p ∈ U → ∀ W : ASM n, ∀ k : ℕ,
        (𝔼 x : Board (sites n) W, if Edge.RawRun x.val p k then (1:ℝ) else 0) ≤
          C * exp (-b*(min k (n/A):ℕ)) := by
  change Bound U b
  refine hk.induction_on ?_ (fun _ _ hs h => h.subset hs) (fun _ _ => Bound.union hb) ?_
  · exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ h => h.elim⟩
  intro z hz
  obtain ⟨ρ,hρ,h⟩ := around (hu z hz) hb
  exact ⟨ball z ρ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ),h⟩

end AlternatingHeight.Heat.StrongRun

end

noncomputable section
/-! The run estimate, used at rate 25 log 2, leaves a geometric tail
after paying the path-counting penalty. -/

open ASM.Paper.Surface Finset Filter Real Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves

variable {n A B D r : ℕ} {K : Set Plane} {C : ℝ} {p : Lattice}

theorem weight_mono (M : ASM n) (p : Lattice) : Monotone (fun k => weight k M p) := by
  intro a b h
  unfold weight
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono h) ?_)
  intro i _ _
  split
  · exact (penalty_pos _).le
  exact le_rfl

theorem weight_nonneg (M : ASM n) (p : Lattice) (k : ℕ) : 0 ≤ weight k M p :=
  zero_le_one.trans (weight_one ..)

private theorem penalty_decay (k : ℕ) :
    penalty k * exp (-(25*log 2)*k) = (1/2:ℝ)^k := by
  have he : 25 * log 2 * k = ↑(25*k:ℕ) * log 2 := by push_cast; ring
  rw [neg_mul,he,exp_neg,exp_nat_mul,exp_log (by norm_num),penalty,one_div,inv_pow,
    ← div_eq_mul_inv,div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff (by positivity),
    ← pow_add]
  congr 1
  omega

private theorem decay (W : ASM n)
    (ht : ∀ k : ℕ, (𝔼 x : Board (sites n) W,
      if Edge.RawRun x.val p k then (1:ℝ) else 0) ≤ C * exp (-(25*log 2)*(min k (n/A):ℕ)))
    (hr : r ≤ D) (hD : D ≤ n/A) :
    (𝔼 x : Board (sites n) W, (weight D x.val p - weight r x.val p)) ≤
      C * ((1/2:ℝ)^r - (1/2:ℝ)^D) := by
  induction D,hr using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hu := mul_le_mul_of_nonneg_left (ht (k+1)) (penalty_pos (k+1)).le
    rw [min_eq_left hD,mul_left_comm,penalty_decay,mul_expect] at hu
    have he (x : Board (sites n) W) : weight (k+1) x.val p - weight r x.val p =
        weight k x.val p - weight r x.val p +
          penalty (k+1) * (if Edge.RawRun x.val p (k+1) then (1:ℝ) else 0) := by
      simp only [weight,sum_range_succ,mul_ite,mul_one,mul_zero]
      ring
    simp_rw [he]
    rw [expect_add_distrib]
    exact (add_le_add (ih (by omega)) hu).trans_eq (by rw [pow_succ]; ring)

def WeightEstimate (K : Set Plane) (B : ℕ) (C : ℝ) (n : ℕ) :=
  ∀ p, meshPoint n p ∈ K → ∀ d, d = 0 ∨ UnitDir d → ∀ W : ASM n,
    (𝔼 x : Board (sites n) W, weight (n/B) x.val (p+d)) ≤ C ∧
    ∀ r ≤ n/B, (𝔼 x : Board (sites n) W, |weight (n/B) x.val (p+d) - weight r x.val (p+d)|) ≤
      C * (1/2:ℝ)^r

theorem weight_bound (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 0 < C ∧ ∀ B ≥ A, ∀ᶠ n in atTop, WeightEstimate K B C n := by
  obtain ⟨ρ,hρ,hK⟩ := hk.exists_cthickening_subset_open open_liquid hu
  obtain ⟨A,C,hA,hC,h⟩ := StrongRun.compact (U := cthickening ρ K) hk.cthickening
    (fun _ hz => SmoothGrid.liquid_regular (hK hz))
    (mul_pos (by norm_num : (0:ℝ) < 25) (log_pos (by norm_num : (1:ℝ)<2)))
  refine ⟨A,1+C,hA,by positivity,?_⟩
  intro B hB
  filter_upwards [h,eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hρ] with n hn hn' hδ
  intro p hp d hd W
  have hm : p+d ∈ Sweep.square p 1 := by
    rcases hd with rfl|rfl|rfl|rfl|rfl <;> simp [Sweep.mem_square,ex,ey]
  have ht := Edge.mesh_range hn' hm
  rw [Nat.cast_one,← le_div_iff₀ (by positivity : (0:ℝ) < n),dist_comm] at ht
  have hc := mem_cthickening_of_dist_le _ _ ρ K hp (ht.trans hδ.le)
  have hb {r : ℕ} (hr : r ≤ n/B) := decay W (hn _ hc W) hr (Nat.div_le_div_left hB hA)
  constructor
  · have h₀ := hb (Nat.zero_le _)
    simp only [expect_sub_distrib,show ∀ M : ASM n, weight 0 M (p+d) = 1 from
      fun _ => by simp [weight],Fintype.expect_const,pow_zero] at h₀
    linarith only [h₀,show 0 ≤ C*(1/2:ℝ)^(n/B) by positivity]
  intro r hr
  refine (expect_le_expect (fun x _ => (abs_of_nonneg
    (sub_nonneg.mpr (weight_mono x.val (p+d) hr))).le)).trans ((hb hr).trans ?_)
  linarith only [show 0 ≤ C*(1/2:ℝ)^(n/B) by positivity,show 0 ≤ (1/2:ℝ)^r by positivity]

end AlternatingHeight.Heat.Descend
