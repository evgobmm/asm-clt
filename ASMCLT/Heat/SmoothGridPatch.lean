module

public import ASMLimitShape.EntropyConcavity
public import ASMCLT.Heat.GridImproveScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
/-! Smoothing increases the sum of local entropies up to boundary strips. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour

variable {s k R : ℕ} {w : Lattice → ℝ}

theorem clamped_grad {p : Lattice} (hp : p ∈ cells s) :
    grad (w ∘ clamp s) p = grad w p := by
  have := mem_cells.mp hp
  have h₀ : p ∈ latticeBox s s := box_membership.mpr (by omega)
  have h₁ : p+ex ∈ latticeBox s s := box_membership.mpr (by simp [ex]; omega)
  have h₂ : p+ey ∈ latticeBox s s := box_membership.mpr (by simp [ey]; omega)
  simp only [grad,diff,Function.comp_apply,clamp_eq h₀,clamp_eq h₁,clamp_eq h₂]

theorem entropy_range (h : Valid Set.univ w) (p : Lattice) :
    entropy (grad w p) ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := entropy_bounds (h.grad p)
  exact ⟨hl,hu.trans (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])⟩

theorem partial_sum {ι : Type} (D : Finset ι) (e : ι → Lattice)
    (hinj : Set.InjOn e D) (hfit : ∀ i ∈ D, e i ∈ cells s)
    {f : Lattice → ℝ} (hf : ∀ p ∈ cells s, f p ≤ 1) :
    ∑ p ∈ cells s, f p ≤ (∑ i ∈ D, f (e i)) + ((s:ℝ)^2 - D.card) := by
  have h : (∑ i ∈ D, (1 - f (e i))) ≤ ∑ p ∈ cells s, (1 - f p) :=
    sum_le_sum_of_injOn e hinj (image_subset_iff.mpr hfit) (fun _ _ => le_rfl)
      (fun p hp _ => sub_nonneg.mpr (hf p hp))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,cells_card,Nat.cast_pow] at h
  linarith

theorem strip_area (h : k ≤ s) (he : s ≤ k + R) :
    (s:ℝ)^2 - (k:ℝ)^2 ≤ 2*s*R := by
  have h₁ : (k:ℝ) ≤ s := by exact_mod_cast h
  have h₂ : (s:ℝ) - k ≤ R := sub_le_iff_le_add'.mpr (by exact_mod_cast he)
  have hl := mul_le_mul (show (s:ℝ)+k ≤ 2*s by linarith) h₂ (sub_nonneg.mpr h₁)
    (by positivity)
  linarith

private theorem shift_sum (h : Valid Set.univ w) {z : Lattice} (hz : z ∈ cells R) :
    ∑ p ∈ cells s, entropy (grad w p) ≤
      (∑ p ∈ cells s, entropy (grad w (p+z))) + 2*s*R := by
  have hf (p) (hp : p ∈ cells (s-R)) : p+z ∈ cells s := by
    have := mem_cells.mp hp
    have := mem_cells.mp hz
    simp only [mem_cells,Prod.fst_add,Prod.snd_add]
    omega
  refine (partial_sum (cells (s-R)) (· + z) (add_left_injective z).injOn hf
    (fun p _ => (entropy_range h p).2)).trans (add_le_add ?_ ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have := mem_cells.mp hp
      exact mem_cells.mpr (by omega)
    exact fun p _ _ => (entropy_range h _).1
  rw [cells_card,Nat.cast_pow]
  exact strip_area (Nat.sub_le s R) (by omega)

private theorem shift_jensen (h : Valid Set.univ w) (hR : 0 < R) (p : Lattice) :
    (𝔼 z ∈ cells R, entropy (grad w (p+z))) ≤ entropy (grad (average R w) p) := by
  have hc : (#(cells R):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cells_nonempty hR).card_pos.ne'
  let a := (#(cells R):ℝ)⁻¹
  have he (f : Lattice → ℝ) : ∑ z ∈ cells R, a • f z = 𝔼 z ∈ cells R, f z := by
    simp only [smul_eq_mul,← mul_sum,expect_eq_sum_div_card,div_eq_inv_mul,a]
  have hp : (∑ z ∈ cells R, a • grad w (p+z)) = grad (average R w) p := by
    ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      grad,diff_average,average,he]
  have hj := entropy_concave.le_map_sum (t := cells R) (w := fun _ => a)
    (fun _ _ => by unfold a; positivity) (by simp [a,hc]) (fun z _ => h.grad (p+z))
  rwa [hp,he] at hj

theorem smooth_sum (h : Valid (latticeBox s s) w) (hR : 0 < R) :
    ∑ p ∈ cells s, entropy (grad w p) ≤
      (∑ p ∈ cells s, entropy (grad (smooth s R w) p)) + 2*s*R := by
  have he := expect_le_expect (s := cells R) (fun z hz => shift_sum (s := s) h.clamped hz)
  rw [expect_const (cells_nonempty hR),expect_add_distrib,
    expect_const (cells_nonempty hR),expect_sum_comm] at he
  have eq : (∑ p ∈ cells s, entropy (grad w p)) =
      ∑ p ∈ cells s, entropy (grad (w ∘ clamp s) p) :=
    sum_congr rfl (fun _ hp => by rw [clamped_grad hp])
  rw [eq]
  exact he.trans (add_le_add (sum_le_sum fun p _ => shift_jensen h.clamped hR p) le_rfl)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Recover the directed metric inequality from the two forward increments. -/

open ASM.Paper ASM.Paper.Surface

namespace AlternatingHeight.Heat.SmoothGrid
open Moves

variable {s : ℕ} {p : Lattice} {v : Lattice → ℝ}

private theorem line_steps (f : ℤ → ℝ)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ s → f (i+1) - f i ∈ Set.Icc (0:ℝ) 1)
    {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ s) (he : a ≤ b) :
    f a ≤ f b ∧ f b ≤ f a + (↑(b-a):ℝ) := by
  induction hn : (b-a).toNat using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases e : a = b
    · simp [e]
    have hi := ih (b-a-1).toNat (by omega) (b := b-1) (by omega) (by omega) (by omega)
    have hu := h (b-1) (by omega) (by omega)
    rw [sub_add_cancel] at hu
    push_cast at hi ⊢
    constructor <;> linarith only [hi.1,hi.2,hu.1,hu.2]

private theorem line_cost (f : ℤ → ℝ)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ s → f (i+1) - f i ∈ Set.Icc (0:ℝ) 1)
    {a b : ℤ} (ha : 0 ≤ a) (ha' : a ≤ s) (hb : 0 ≤ b) (hb' : b ≤ s) :
    f a ≤ f b + (↑(max (a-b) 0):ℝ) := by
  rcases le_total a b with he | he
  · rw [max_eq_right (sub_nonpos.mpr he),Int.cast_zero,add_zero]
    exact (line_steps f h ha hb' he).1
  rw [max_eq_left (sub_nonneg.mpr he)]
  exact (line_steps f h hb ha' he).2

theorem valid_of_grad (h : ∀ p ∈ latticeBox s s, grad v p ∈ ASM.Paper.square) :
    Valid (latticeBox s s) v := by
  rintro ⟨x,y⟩ hp ⟨a,b⟩ hq
  obtain ⟨hx,hx',hy,hy'⟩ := box_membership.mp hp
  obtain ⟨ha,ha',hb,hb'⟩ := box_membership.mp hq
  have h₁ := line_cost (fun i => v (i,y)) (fun i hi hi' => by
    have ht := h (i,y) (box_membership.mpr ⟨hi,hi',hy,hy'⟩)
    exact ⟨by simpa [grad,diff,ex] using ht.1.1, by simpa [grad,diff,ex] using ht.2.1⟩)
    hx hx' ha ha'
  have h₂ := line_cost (fun j => v (a,j)) (fun j hj hj' => by
    have ht := h (a,j) (box_membership.mpr ⟨ha,ha',hj,hj'⟩)
    exact ⟨by simpa [grad,diff,ey] using ht.1.2, by simpa [grad,diff,ey] using ht.2.2⟩)
    hy hy' hb hb'
  simp only [distanceCost,Int.cast_add]
  linarith only [h₁,h₂]

theorem grad_clamp (v : Lattice → ℝ) (hp : p ∈ cells s) :
    grad (v ∘ clamp s) p = grad v p := clamped_grad hp

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! The normalized excess over a test function is controlled by its
boundary maximum on any subsquare with the divergence sign. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {X : Scene} {φ : Plane → ℝ} {a y : Lattice} {t : ℕ} {r c C : ℝ}

def Scene.residual (X : Scene) (φ : Plane → ℝ) (r : ℝ) (p : Lattice) :=
  r * (X.F p - φ (loc X.s p))

theorem Scene.residual_eq (hg : X.Good) (φ : Plane → ℝ) (r : ℝ) (p : Lattice) :
    X.residual φ r p = r * (X.u p - X.sample φ p) / X.D := by
  unfold residual F sample
  have := hg.D_pos
  field_simp
  ring

theorem Scene.maximum (hg : X.Good) (hr : r = 1 ∨ r = -1) (hc : 0 < c)
    (hC : 0 < C) (ht : t ≤ X.s)
    (ha : ∀ p ∈ latticeBox t t, a+p ∈ latticeBox X.s X.s)
    (hs : ∀ p ∈ latticeBox t t, X.Test φ r c C (a+p)) (hy : y ∈ latticeBox t t) :
    ∃ z ∈ latticeBoundary t t, X.residual φ r (a+y) ≤ X.residual φ r (a+z) +
      (4*X.m + √(√(barrierCost X.s X.m X.E c C))) / X.D := by
  let u p := X.u (a+p)
  let v p := X.sample φ (a+p)
  let A p := X.field φ (a+p)
  have he (p) : grad v p = grad (X.sample φ) (a+p) := by simp [grad,diff,v,add_assoc]
  have hv : Valid (latticeBox t t) v := by
    apply valid_of_grad
    intro p hp
    rw [he]
    have h := (hs p hp).1
    exact ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  have hd (p) (hp : p ∈ sites t) : r * divFlux A p ≤ 0 := by
    simpa only [A,divFlux,add_sub_assoc] using (hs p (box_iff.mp (Moves.subset hp))).2.2
  obtain ⟨z,hz,hm⟩ := boundary_max (fun p => r*(u p - v p)) t
  let w p := (v ∘ clamp t) p + (u z - v z)
  have hw (p) (hp : p ∈ latticeBox t t) : w p = v p + (u z - v z) := by
    simp only [w,Function.comp_apply,clamp_eq hp]
  have hq (p) (hp : p ∈ cells t) : Tension.Support (grad w p) (A p) c C := by
    have h₀ : grad w p = grad (v ∘ clamp t) p := by simp only [w,grad,diff,add_sub_add_right_eq_sub]
    rw [h₀,grad_clamp v hp,he]
    have := mem_cells.mp hp
    exact (hs p (box_membership.mpr (by omega))).2.1
  have hb (p) (hp : p ∈ latticeBoundary t t) : r * (u p - w p) ≤ 0 := by
    rw [hw _ hp.1]
    linarith only [hm _ hp]
  have h := barrier (hg.valid.translated a) (hv.clamped.offset (u z - v z))
    (hg.near.subsquare hg.valid ha) hr hg.levels hc hC.le hq hd hb hy
  have hle : max 0 (r * (u y - w y) - 4*X.m) ≤ √(√(barrierCost X.s X.m X.E c C)) := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact h.trans (barrierCost_mono ht hg.nonneg hc hC.le)
  refine ⟨z,hz,?_⟩
  rw [residual_eq hg,residual_eq hg,← add_div,div_le_div_iff_of_pos_right hg.D_pos]
  rw [hw _ hy] at hle
  change r*(u y - v y) ≤ r*(u z - v z) + _
  linarith only [(le_max_right _ _).trans hle]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! A uniform limit of normalized excesses solves the frozen equation. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

theorem Scale.viscosity {ι : Type*} {l : Filter ι} {X : ι → Scene} {p₀ : Plane}
    {G : Plane → ℝ} (h : Scale l X p₀) [l.NeBot] (hp : p₀ ∈ openSquare)
    (hc : ContinuousOn G (closedBall 0 (1/8)))
    (hg : OnGrid l (fun i => (X i).s) (fun i => (X i).F) G) :
    Viscosity (fderiv ℝ (fderiv ℝ tension) p₀) G := by
  intro x hx φ hφ r hr hm
  by_contra! hn
  obtain ⟨c,C,ε,hc',hC,hε,he⟩ := h.tests hp hφ hn
  let H (y) := r*(G y - φ y)
  have hH : ContinuousOn H (closedBall 0 (1/8)) :=
    continuousOn_const.mul (hc.sub hφ.continuous.continuousOn)
  obtain ⟨d,hd,hs⟩ := contact hx hH hm hε
  have hd' : 0 < d/4 := by positivity
  obtain ⟨i,hi,ht,hj,hk,hl⟩ := (h.good.and (he.and ((h.side.eventually hs).and
    ((hg (d/4) hd').and ((h.cost hc' hC).eventually (gt_mem_nhds hd')))))).exists
  obtain ⟨a,t,hts,hy,ha,hb⟩ := hj
  have hq (z) (hz : z ∈ latticeBox t t) :
      |(X i).residual φ r (a+z) - H (loc (X i).s (a+z))| ≤ d/4 := by
    unfold Scene.residual H
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,
      show |r| = 1 by rcases hr with rfl|rfl <;> simp,one_mul]
    exact hk _ (ha _ hz).2.1
  obtain ⟨z,hz,hw⟩ := Scene.maximum hi hr hc' hC hts (fun p hp => (ha p hp).1)
    (fun p hp => ht _ (ha p hp).2.2) hy
  have h₁ := (abs_le.mp (hq _ hy)).1
  have h₂ := (abs_le.mp (hq _ hz.1)).2
  rw [add_sub_cancel] at hw h₁
  linarith only [hw,hl,h₁,h₂,hb z hz,hd]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! One-step improvement of flatness at every interior slope. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary

namespace AlternatingHeight.Heat.SmoothGrid

theorem improvement {p₀ : Plane} (hp : p₀ ∈ openSquare) :
    ∃ θ C a : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < C ∧ 0 < a ∧ ∀ X : Scene, X.Good →
      ‖X.p-p₀‖ ≤ a → X.δ ≤ a → 1 ≤ a*X.s → (X.m:ℝ)/X.D ≤ a →
      X.E/(X.δ^4*(X.s:ℝ)^2) ≤ a → 1/(X.δ^4*X.m) ≤ a → X.Improves θ C :=
  improvement_of_viscosity hp fun h hc hg => h.viscosity hp hc hg

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Uniform rates for transferring one improvement step from a smoothed
mean to the original mean. We write the radius as the twentieth power
of a real scale t. Then k ≥ t⁶ and δ ≥ 1/t. -/

open Filter

namespace AlternatingHeight.Heat.SmoothGrid

def rateD (s : ℕ) (δ : ℝ) := 2*δ*s
def rateE (s k : ℕ) := (660:ℝ)*s*(k:ℝ)^2*(1+Real.log (s+2))

private theorem log_rate {R t : ℝ} (ht : 1 ≤ t) (hr : t^20 = R) :
    1 + Real.log (2*R+2) ≤ 20*t := by
  have ht' : 0 < t := by linarith
  have hR : 1 ≤ R := hr ▸ one_le_pow₀ ht
  have hR' : 0 < R := by linarith
  have h := Real.log_le_log (by positivity : 0 < 2*R+2)
    (show 2*R+2 ≤ 4*R by linarith)
  rw [Real.log_mul (by norm_num) hR'.ne',← hr,Real.log_pow] at h
  rw [← hr]
  push_cast at h
  linarith only [h, Real.log_le_sub_one_of_pos ht',
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

private theorem scale_rate {R t k δ : ℝ} (ht : 1 ≤ t) (hr : t^20 = R)
    (hk : 2*R ≤ k^3) (hk' : 0 < k) (hd : t⁻¹ ≤ δ) :
    t ≤ δ*k ∧ t^2 ≤ δ^4*k := by
  have ht' : 0 < t := by linarith
  have hk6 : t^6 ≤ k := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hk'.le
    have hu : t^(6*3) ≤ t^20 := pow_le_pow_right₀ ht (by decide)
    rw [pow_mul,hr] at hu
    linarith only [hu,hk,show 0 ≤ R from hr ▸ by positivity]
  have h1 := mul_le_mul hd hk6 (by positivity) ((inv_pos.mpr ht').le.trans hd)
  have h4 := mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4) hk6
    (by positivity) (by positivity)
  refine ⟨le_trans ?_ h1,le_trans ?_ h4⟩
  · rw [le_inv_mul_iff₀ ht',← sq]
    exact pow_le_pow_right₀ ht (by decide)
  · field_simp
    exact le_rfl

private theorem mesh_rate {x y s k : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hk : 0 < k) (hu : k^3 ≤ 8*s) (h : x ≤ y*k) :
    x * k^2 ≤ 8 * y * s := by
  apply le_of_mul_le_mul_right _ hk
  linarith only [mul_le_mul_of_nonneg_left hu hx,mul_le_mul_of_nonneg_right h hs]

private theorem error_rate {s k δ a t : ℝ} (hs : 0 < s) (hd : 0 < δ)
    (ht : 0 < t) (ha : 6600 ≤ a*t) (hl : 1 + Real.log (s+2) ≤ 20*t)
    (hm : t^2 * k^2 ≤ 8 * δ^4 * s) :
    660*s*k^2*(1 + Real.log (s+2)) / ((2*δ)^4*s^2) ≤ a := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ t * (660*s*k^2*(20*t)) := by gcongr
    _ = 13200*s*(t^2*k^2) := by ring
    _ ≤ 13200*s*(8*δ^4*s) := by gcongr
    _ = 6600*((2*δ)^4*s^2) := by ring
    _ ≤ a*t*((2*δ)^4*s^2) := by gcongr
    _ = _ := by ring

private theorem floor_rate {R θ δ k t : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hR : 0 ≤ R) (hr : 4 ≤ θ*R) (hθ : 128 ≤ θ*t)
    (hm : t*k^2 ≤ 8*δ*(2*R)) :
    θ*(2*δ*(2*R))/8 + 2*k^2 ≤ δ/2*2*⌊θ*R⌋₊ := by
  have hb : 2*k^2 ≤ θ*δ*(2*R)/8 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hm,mul_le_mul_of_nonneg_right hθ (show 0 ≤ δ*R by positivity)]
  linarith only [hb,mul_le_mul_of_nonneg_right hr hd.le,
    mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor (θ*R)).le hd.le]

theorem grid_rates {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∀ᶠ R : ℕ in atTop, ∀ k : ℕ, 0 < k → 2*R ≤ k^3 → k^3 ≤ 8*(2*R) →
      ∀ δ : ℝ, (R:ℝ)^(-(1:ℝ)/20) ≤ δ →
      let s := 2*R
      let D := rateD s δ
      let E := rateE s k
      1 ≤ a*s ∧ k/D ≤ a ∧ E/((2*δ)^4*(s:ℝ)^2) ≤ a ∧
        1/((2*δ)^4*k) ≤ a ∧ 2*(k:ℝ)^2 ≤ δ*s ∧
        θ*D/8 + 2*(k:ℝ)^2 ≤ δ/2*2*⌊θ*R⌋₊ := by
  have hl : Tendsto (fun R : ℕ => (R:ℝ)^((1:ℝ)/20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 16),
    hl.eventually (eventually_ge_atTop (6600/a)),
    hl.eventually (eventually_ge_atTop (128/θ))] with R ht hta htθ
  let t := (R:ℝ)^((1:ℝ)/20)
  change 16 ≤ t at ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hat : 6600 ≤ a*t := (div_le_iff₀' ha).mp hta
  have hθt : 128 ≤ θ*t := (div_le_iff₀' hθ).mp htθ
  have hr : t^20 = (R:ℝ) := by
    unfold t
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg R)]
    norm_num
  have hR : t ≤ (R:ℝ) := hr ▸ le_self_pow₀ ht1 (by decide : 20 ≠ 0)
  have hR' := ht0.trans_le hR
  have hθR := hθt.trans (mul_le_mul_of_nonneg_left hR hθ.le)
  intro k hk h₁ h₂ δ hd
  rw [neg_div,Real.rpow_neg (Nat.cast_nonneg R)] at hd
  have hd0 := (inv_pos.mpr ht0).trans_le hd
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (k:ℝ)^3 ≤ 8*(2*R) := by exact_mod_cast h₂
  have hs : (0:ℝ) < 2*R := by positivity
  obtain ⟨h,h'⟩ := scale_rate ht1 hr (by exact_mod_cast h₁) hk0 hd
  have hm := mesh_rate ht0.le hs.le hk0 hu h
  have hm' := mesh_rate (sq_nonneg _) hs.le hk0 hu h'
  dsimp only [rateD,rateE]
  push_cast
  refine ⟨?_,?_,error_rate hs hd0 ht0 hat (log_rate ht1 hr) hm',?_,?_,
    floor_rate ht0 hd0 hR'.le (by linarith only [hθR]) hθt hm⟩
  · linarith only [hat,mul_le_mul_of_nonneg_left hR ha.le]
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ht0
    have hh : (k:ℝ) ≤ (k:ℝ)^2 := le_self_pow₀ hk1 (by decide)
    linarith only [mul_le_mul_of_nonneg_left hh ht0.le,hm,
      mul_le_mul_of_nonneg_left (show 4 ≤ a*t by linarith only [hat])
        (show 0 ≤ δ*(2*R) by positivity)]
  · rw [div_le_iff₀ (by positivity)]
    have hh : t ≤ t^2 := le_self_pow₀ ht1 (by decide)
    linarith only [hat,mul_le_mul_of_nonneg_left (hh.trans h') ha.le]
  · linarith only [hm,mul_le_mul_of_nonneg_right ht (sq_nonneg (k:ℝ))]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Iteration of flatness improvement at concentric radii. The potential
pays for the slope changes and replenishes the admissible error at each
new radius, without choosing the number of scales in advance. -/

open ASM.Paper Filter
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid
namespace Iteration

private def floorError (R : ℕ) := (R:ℝ)^((-1:ℝ)/20)
private def ratio := (2:ℝ)^((-1:ℝ)/20)
private def reserve : ℝ := 2/(1-ratio)
private def budget (r R : ℕ) (δ : ℝ) := 2*δ + reserve*(floorError r - floorError R)

private theorem ratio_lt : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem reserve_pos : 0 < reserve := div_pos (by norm_num) (sub_pos.mpr ratio_lt)

variable {R₀ R t r : ℕ} {θ C δ₀ δ : ℝ} {p p₀ : Plane}

private theorem error_pos (hR : 0 < R) : 0 < floorError R :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem error_le (hr : 0 < r) (hR : r ≤ R) : floorError R ≤ floorError r :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hR) (by norm_num)

private theorem budget_ge (hr : 0 < r) (hR : r ≤ R) (hδ : floorError R ≤ δ) :
    δ ≤ budget r R δ := by
  have hn := mul_nonneg reserve_pos.le (sub_nonneg.mpr (error_le hr hR))
  unfold budget
  linarith only [hn,hδ,error_pos (hr.trans_le hR)]

private theorem budget_step (r : ℕ) (δ : ℝ) (ht : 0 < t) (ht' : 2*t ≤ R) :
    budget r t (δ/2 + floorError t) + δ ≤ budget r R δ := by
  have hc : floorError R ≤ ratio * floorError t := by
    have h := error_le (show 0 < 2*t by positivity) ht'
    simpa only [floorError,ratio,Nat.cast_mul,Nat.cast_ofNat,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg t)] using h
  have he : reserve*(1-ratio) = 2 := div_mul_cancel₀ _ (sub_pos.mpr ratio_lt).ne'
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hc reserve_pos.le,
    congrArg (fun x => x * floorError t) he]

private theorem shrink (hθ : 0 < θ) (hθ' : θ < 1/16) (hr : 0 < r)
    (hn : 2*(r:ℝ) < θ*R) :
    r ≤ ⌊θ*R⌋₊ ∧ 2*⌊θ*R⌋₊ ≤ R ∧ ⌊θ*R⌋₊ < R := by
  have h₁ : r ≤ ⌊θ*R⌋₊ := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have h₂ : 2*⌊θ*R⌋₊ ≤ R := by
    have h := Nat.floor_le (show 0 ≤ θ*R by positivity)
    have hg := mul_le_mul_of_nonneg_right hθ'.le (Nat.cast_nonneg R)
    exact_mod_cast (show 2*(⌊θ*R⌋₊:ℝ) ≤ R by linarith [Nat.cast_nonneg (α := ℝ) R])
  exact ⟨h₁,h₂,by omega⟩

private theorem triangle_bound (x y z : Plane) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem descend (hθ : 0 < θ) (hθ' : θ < 1/16) (hC : 0 < C)
    (Flat : ℕ → Plane → ℝ → Prop)
    (mono : ∀ R p δ δ', δ ≤ δ' → Flat R p δ → Flat R p δ')
    (step : ∀ R p δ, R₀ ≤ R → (R:ℝ)^((-1:ℝ)/20) ≤ δ → δ ≤ δ₀ →
      ‖p-p₀‖ ≤ δ₀ → Flat R p δ → ∃ q, ‖q-p‖ ≤ C*δ ∧ Flat ⌊θ*R⌋₊ q (δ/2))
    (hr : 0 < r) (hr₀ : R₀ ≤ r) (hR : r ≤ R) (hδ : floorError R ≤ δ)
    (hd : budget r R δ ≤ δ₀) (hp : ‖p-p₀‖ + C*budget r R δ ≤ δ₀) (hf : Flat R p δ) :
    ∃ t : ℕ, r ≤ t ∧ θ*t ≤ 2*r ∧ ∃ q,
      ‖q-p‖ ≤ C*budget r R δ ∧ Flat t q (budget r R δ) := by
  induction R using Nat.strong_induction_on generalizing p δ with
  | h R ih =>
    have hg := budget_ge hr hR hδ
    have h₀ := (error_pos (hr.trans_le hR)).le.trans hδ
    have hn := mul_nonneg hC.le (h₀.trans hg)
    by_cases hs : θ*R ≤ 2*(r:ℝ)
    · exact ⟨R,hR,hs,p,by simpa using hn,mono _ _ _ _ hg hf⟩
    obtain ⟨ht,ht',htr⟩ := shrink hθ hθ' hr (lt_of_not_ge hs)
    obtain ⟨q,hq,hfq⟩ := step R p δ (hr₀.trans hR) hδ (hg.trans hd)
      (by linarith only [hp,hn]) hf
    have hb := budget_step r δ (hr.trans_le ht) ht'
    have hb' := (le_add_of_nonneg_right h₀).trans hb
    have hbc := mul_le_mul_of_nonneg_left hb hC.le
    rw [mul_add] at hbc
    have hm : δ/2 ≤ δ/2 + floorError ⌊θ*R⌋₊ :=
      le_add_of_nonneg_right (error_pos (hr.trans_le ht)).le
    obtain ⟨t,ha,ha',u,hu,hfu⟩ := ih _ htr ht
      (le_add_of_nonneg_left (div_nonneg h₀ (by norm_num))) (hb'.trans hd)
      (by linarith only [triangle_bound q p p₀,hp,hq,hbc]) (mono _ _ _ _ hm hfq)
    exact ⟨t,ha,ha',u,by linarith only [triangle_bound u q p,hu,hq,hbc],mono _ _ _ _ hb' hfu⟩

private theorem error_limit : Tendsto floorError atTop (𝓝 0) := by
  change Tendsto (fun R : ℕ => (R:ℝ)^((-1:ℝ)/20)) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_div] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

end Iteration

open Iteration

theorem iterate_flat {θ C δ₀ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/16)
    (hC : 0 < C) (hd : 0 < δ₀) (R₀ : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ (p₀ : Plane) (Flat : ℕ → Plane → ℝ → Prop),
    (∀ R p δ δ', δ ≤ δ' → Flat R p δ → Flat R p δ') →
    (∀ R p δ, R₀ ≤ R → (R:ℝ)^((-1:ℝ)/20) ≤ δ → δ ≤ δ₀ →
      ‖p-p₀‖ ≤ δ₀ → Flat R p δ → ∃ q, ‖q-p‖ ≤ C*δ ∧ Flat ⌊θ*R⌋₊ q (δ/2)) →
    ∀ R r p, r₀ ≤ r → r ≤ R → ‖p-p₀‖ ≤ δ₀/2 → Flat R p η →
    ∃ t : ℕ, r ≤ t ∧ θ*t ≤ 2*r ∧ ∃ q, ‖q-p‖ ≤ ε ∧ Flat t q ε := by
  have hk := reserve_pos
  let η := min ε (δ₀/2) / ((2+reserve)*(1+C))
  have hη : 0 < η := by unfold η; positivity
  have ha : (2+reserve)*η + C*((2+reserve)*η) = min ε (δ₀/2) := by
    rw [show (2+reserve)*η + C*((2+reserve)*η) = η*((2+reserve)*(1+C)) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (error_limit.eventually (gt_mem_nhds hη))
  refine ⟨η,hη,max 1 (max R₀ N),by omega,?_⟩
  intro p₀ Flat mono step R r p hr₀ hR hp hf
  have hr : 0 < r := by omega
  have hδ := (show floorError r < η from hN r (by omega)).le
  have hb : budget r R η ≤ (2+reserve)*η := by
    unfold budget
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (error_pos (hr.trans_le hR)).le).trans hδ) hk.le)
  have hu : budget r R η ≤ min ε (δ₀/2) := by
    rw [← ha]
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  have hv : C*budget r R η ≤ min ε (δ₀/2) := by
    rw [← ha]
    exact (mul_le_mul_of_nonneg_left hb hC.le).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨t,ht,ht',q,hq,hfq⟩ := descend hθ hθ' hC Flat mono step hr (by omega)
    hR ((error_le hr hR).trans hδ) (by linarith only [(le_min_iff.mp hu).2,hd])
    (by linarith only [hp,(le_min_iff.mp hv).2]) hf
  exact ⟨t,ht,ht',q,hq.trans (le_min_iff.mp hv).1,mono _ _ _ _ (le_min_iff.mp hu).1 hfq⟩

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Matching a rounded competitor to the random perimeter. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Embed Entropy

variable {n s k : ℕ} {a p q : Lattice} {w : Lattice → ℝ}

theorem Valid.rounded (hw : Valid (latticeBox s s) w) :
    compatible (latticeBox s s) (fun p => ⌊w p⌋) := by
  intro p hp q hq
  simpa only [Int.floor_add_intCast] using Int.floor_mono (hw p hp q hq)

def Valid.tile (hw : Valid (latticeBox s s) w) : Tile s :=
  toPatch _ hw.rounded

theorem Valid.tile_read (hw : Valid (latticeBox s s) w) (hp : p ∈ latticeBox s s) :
    hw.tile.valAt p = ⌊w p⌋ - ⌊w 0⌋ :=
  toPatch_read hw.rounded hp

theorem Valid.tile_diff (hw : Valid (latticeBox s s) w)
    (hp : p ∈ latticeBox s s) (hq : q ∈ latticeBox s s) :
    |(hw.tile.valAt p:ℝ) - hw.tile.valAt q - (w p - w q)| ≤ 1 := by
  rw [hw.tile_read hp,hw.tile_read hq,Int.cast_sub,Int.cast_sub,abs_le]
  constructor <;> linarith only [Int.floor_le (w p),Int.floor_le (w q),
    Int.lt_floor_add_one (w p),Int.lt_floor_add_one (w q)]

theorem Valid.tile_error (hw : Valid (latticeBox s s) w) (hp : p ∈ latticeBox s s) :
    |(hw.tile.valAt p:ℝ) - (w p - w 0)| ≤ 1 := by
  have h := hw.tile_diff hp (box_origin s s)
  rw [hw.tile.origin,Int.cast_zero,sub_zero,Prod.mk_zero_zero] at h
  exact h

def competitor (hw : Valid (latticeBox s s) w) (hk : 0 < k) : Tile s :=
  ((hw.smooth (pow_pos hk 2)).box s).tile

theorem competitor_error (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hw : Valid (latticeBox s s) w) (hk : 0 < k)
    (he : Set.EqOn w (smooth s (k^2) (Board.mean S W a)) (latticeBoundary s s))
    (hp : p ∈ latticeBoundary s s) :
    |((competitor hw hk).valAt p:ℝ) - Board.mean S W a p| ≤ 1+8*(k:ℝ)^2 := by
  let u := smooth s (k^2) w
  have h (p) (hp : p ∈ latticeBoundary s s) : |u p - Board.mean S W a p| ≤ 4*(k:ℝ)^2 := by
    have h₁ := hw.smooth_close (pow_pos hk 2) hp.1
    have h₂ := ((mean_valid S W a).box s).smooth_close (pow_pos hk 2) hp.1
    apply (abs_sub_le _ (w p) _).trans
    rw [he hp] at h₁ ⊢
    push_cast at h₁ h₂
    unfold u
    linarith only [h₁,h₂]
  have hz := h 0 ⟨box_origin ..,Or.inl rfl⟩
  rw [Board.mean_zero,sub_zero] at hz
  have ht : |((competitor hw hk).valAt p:ℝ) - (u p - u 0)| ≤ 1 :=
    ((hw.smooth (pow_pos hk 2)).box s).tile_error hp.1
  have hv := h p hp
  rw [abs_le] at ht hz hv ⊢
  constructor <;> linarith

theorem competitor_cost (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hw : Valid (latticeBox s s) w) (hk : 0 < k) (hs : s ≤ k^3)
    (he : Set.EqOn w (smooth s (k^2) (Board.mean S W a)) (latticeBoundary s s)) :
    logCount (competitor hw hk) ≤ (𝔼 x : Board S W, logCount (Embed.restrict s a x.val)) +
      price s * (18*(k:ℝ)^2) := by
  rw [add_comm,← sub_le_iff_le_add]
  refine (abs_le.mp (compare_cube _ S W a hk hs
    (fun _ hp => competitor_error S W a hw hk he hp))).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (price_nonneg _)
  linarith only [one_le_pow₀ (show (1:ℝ) ≤ k by exact_mod_cast hk) (n := 2)]

end AlternatingHeight.Heat.SmoothGrid
