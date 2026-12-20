module

public import ASMCLT.Heat.Resolvent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Curry

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology Classical
namespace AlternatingHeight.Heat

section
/-! Local resolvent estimates with the large-size limit taken first. -/

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
  {s t : ℝ}

/-- A step through a collar. X and Y are the old and new squared masses. -/
def CollarStep (t C e X Y : ℝ) : Prop :=
  0 ≤ X ∧ ∃ v : ℝ, v ^ 4 ≤ C * X ^ 3 ∧ Y ≤ e + t * v

/-- L majorizes the cutoff cost on the good marks. The residual e
also pays for any links crossing the collar in one jump. -/
theorem Links.collar {c : E → E → ℝ} {k : E → ℝ} (h : Links μ K c k)
    (ht : 0 ≤ t) (w χ ψ L : E → ℝ) {C e : ℝ}
    (hm : ∑ x, μ x * ((ψ x * w x)^2 * L x ^ 4) ≤ C)
    (he : pair μ (χ * (χ * w)) (shift K t w) +
      t * ∑ x, w x ^ 2 * ((∑ y, c x y * (χ x - χ y)^2) / 2 - μ x * ψ x ^ 2 * L x) ≤ e) :
    CollarStep t C e (pair μ (ψ * w) (ψ * w)) (pair μ (χ * w) (χ * w)) := by
  have hx := h.reversible.sq_nonneg (ψ * w)
  refine ⟨hx, pair μ (ψ * w) ((ψ * w) * L), ?_, ?_⟩
  · apply (pair_mul_four (fun x => (h.mass_pos x).le) (ψ * w) L).trans
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hx _)
  have A := (le_add_of_nonneg_right (mul_nonneg ht
    (h.reversible.psd (χ * w)))).trans (h.cutoff ht w χ)
  have B : (∑ x, w x ^ 2 * ((∑ y, c x y * (χ x - χ y)^2) / 2 - μ x * ψ x ^ 2 * L x)) =
      (∑ x, w x ^ 2 * ∑ y, c x y * (χ x - χ y)^2) / 2 - pair μ (ψ * w) ((ψ * w) * L) := by
    rw [pair, div_eq_mul_inv (∑ _, _), sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [B] at he
  linarith only [A, he]

theorem CollarStep.advance {C e X Y a b : ℝ} (h : CollarStep t C e X Y)
    (ht : 0 ≤ t) (hc : 0 ≤ C) (hx : X ≤ a) (hb : 0 ≤ b) (hab : C * a ^ 3 ≤ b ^ 4) :
    Y ≤ e + t * b := by
  obtain ⟨hp, v, hv, hy⟩ := h
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hx 3) hc
  have h' := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hb (hv.trans (hle.trans hab))
  exact hy.trans (add_le_add_right (mul_le_mul_of_nonneg_left h' ht) _)

/-- Three collars give a gain over t². Use t=r⁴, and allow
an error C r⁹ at each step, small only at fixed r. -/
theorem three_collars {r C X Y Z W : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 0 ≤ C)
    (hx : X ≤ C) (h₁ : CollarStep (r^4) C (C * r^9) X Y)
    (h₂ : CollarStep (r^4) C (C * r^9) Y Z)
    (h₃ : CollarStep (r^4) C (C * r^9) Z W) :
    W ≤ 4 * C * r * (r^4)^2 := by
  have ht := pow_nonneg hr 4
  have hy : Y ≤ 2 * C * r^4 := by
    have A := h₁.advance ht hc hx hc (by exact le_of_eq (by ring))
    have B := pow_le_pow_of_le_one hr hr' (by decide : 4 ≤ 9)
    linarith only [A, mul_le_mul_of_nonneg_left B hc]
  have hz : Z ≤ 3 * C * r^7 := by
    have hb : 0 ≤ 2 * C * r^3 := mul_nonneg (mul_nonneg (by norm_num) hc) (pow_nonneg hr _)
    have A := h₂.advance ht hc hy hb (by
      linarith only [mul_nonneg (pow_nonneg hc 4) (pow_nonneg hr 12)])
    have B := pow_le_pow_of_le_one hr hr' (by decide : 7 ≤ 9)
    linarith only [A, mul_le_mul_of_nonneg_left B hc]
  have hb : 0 ≤ 3 * C * r^5 := mul_nonneg (mul_nonneg (by norm_num) hc) (pow_nonneg hr _)
  have B := pow_le_pow_of_le_one hr hr' (by decide : 20 ≤ 21)
  have A := h₃.advance ht hc hz hb (by
    linarith only [mul_le_mul_of_nonneg_left B (pow_nonneg hc 4),
      mul_nonneg (pow_nonneg hc 4) (pow_nonneg hr 20)])
  linarith only [A]

/-- Half of the local link energy of a cutoff, before dividing by mass. -/
def linkCost (c : E → E → ℝ) (χ : E → ℝ) (x : E) : ℝ :=
  (∑ y, c x y * (χ x - χ y)^2) / 2

def linkMoment (μ : E → ℝ) (c : E → E → ℝ) (χ : E → ℝ) : ℝ :=
  ∑ x, μ x * (linkCost c χ x / μ x)^4

/-- Only links changing χ outside the plateau of ψ are charged. -/
def escape (c : E → E → ℝ) (ψ χ : E → ℝ) : ℝ :=
  ∑ x, (1 - ψ x ^ 2) * linkCost c χ x

/-- Defect of constancy, including killing for a nonzero constant. -/
def defect (μ k f χ : E → ℝ) (a : ℝ) : ℝ :=
  ∑ x, χ x ^ 2 * (μ x * |f x - a| + k x * |a|)

/-- B bounds the fourth moment uniformly in size. Both errors need
only be small for fixed t. The cutoffs are ordered from outer to inner. -/
structure Collar (μ : E → ℝ) (c : E → E → ℝ) (k f ψ χ : E → ℝ)
    (a B e : ℝ) : Prop where
  bound : ∀ x, |χ x| ≤ 1
  moment : linkMoment μ c χ ≤ B
  source : defect μ k f χ a ≤ e
  leak : escape c ψ χ ≤ e

def remainder (K : Module.End ℝ (E → ℝ)) (t : ℝ) (f : E → ℝ) (a : ℝ) :=
  res K t f - (fun _ => a)

namespace Links

variable {c : E → E → ℝ} {k : E → ℝ} (h : Links μ K c k)
    {a B r : ℝ} {f ψ χ : E → ℝ}
include h

theorem linkCost_nonneg (χ : E → ℝ) (x : E) : 0 ≤ linkCost c χ x :=
  div_nonneg (sum_nonneg fun y _ => mul_nonneg (h.nonneg x y) (sq_nonneg _)) (by norm_num)

theorem rem_bound (ht : 0 ≤ t) (hf : ∀ x, |f x| + |a| ≤ B) (x : E) :
    |remainder K t f a x| ≤ B := by
  have hr := h.reversible.res_bound ht (fun y => le_sub_iff_add_le.mpr (hf y)) x
  exact (abs_sub _ _).trans (le_sub_iff_add_le.mp hr)

theorem rem_eq (ht : 0 ≤ t) (f : E → ℝ) (a : ℝ) (x : E) :
    μ x * shift K t (remainder K t f a) x = μ x * (f x - a) - t * (k x * a) := by
  have hk : μ x * K (fun _ => a) x = k x * a := by simp [h.action]
  rw [remainder, map_sub, h.reversible.shift_res ht, shift_apply]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hk]
  ring

theorem rem_defect (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ x, |f x| + |a| ≤ B)
    (χ : E → ℝ) :
    let w := remainder K t f a
    pair μ (χ * (χ * w)) (shift K t w) ≤ B * defect μ k f χ a := by
  let w := remainder K t f a
  dsimp only [pair, defect]
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hm := (h.mass_pos x).le
  have hk := h.kill x
  have he : |μ x * shift K t w x| ≤ μ x * |f x - a| + k x * |a| := by
    rw [show w = remainder K t f a from rfl, h.rem_eq ht]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul t, abs_mul (k x), abs_of_nonneg hm, abs_of_nonneg ht, abs_of_nonneg hk]
    exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg hk (abs_nonneg _)) ht') _
  change μ x * (χ x * (χ x * w x) * shift K t w x) ≤ _
  rw [show μ x * (χ x * (χ x * w x) * shift K t w x) =
    w x * (χ x ^ 2 * (μ x * shift K t w x)) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul (χ x ^ 2), abs_of_nonneg (sq_nonneg (χ x))]
  exact mul_le_mul (h.rem_bound ht hf x) (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (h.rem_bound ht hf x))

theorem rem_moment (ht : 0 ≤ t) (hf : ∀ x, |f x| + |a| ≤ B) (hψ : ∀ x, |ψ x| ≤ 1)
    (χ : E → ℝ) :
    (∑ x, μ x * ((ψ x * remainder K t f a x)^2 * (linkCost c χ x / μ x)^4)) ≤
      B ^ 2 * linkMoment μ c χ := by
  rw [linkMoment, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hw : |ψ x * remainder K t f a x| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hψ x)).trans (h.rem_bound ht hf x)
  rw [mul_left_comm (B^2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hw.trans (le_abs_self _)))
      (pow_nonneg (div_nonneg (h.linkCost_nonneg χ x) (h.mass_pos x).le) _)) (h.mass_pos x).le

theorem rem_escape (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ x, |f x| + |a| ≤ B)
    (hψ : ∀ x, |ψ x| ≤ 1) (χ : E → ℝ) :
    t * (∑ x, remainder K t f a x ^ 2 *
      (linkCost c χ x - μ x * ψ x ^ 2 * (linkCost c χ x / μ x))) ≤ B^2 * escape c ψ χ := by
  rw [escape, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : linkCost c χ x - μ x * ψ x ^ 2 * (linkCost c χ x / μ x) =
      (1 - ψ x ^ 2) * linkCost c χ x := by
    rw [mul_comm (μ x), mul_assoc, mul_div_cancel₀ _ (h.mass_pos x).ne']
    ring
  have hp : ψ x ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr ((hψ x).trans (le_abs_self 1))
  rw [he, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sub_nonneg.mpr hp) (h.linkCost_nonneg χ x))
  exact (mul_le_of_le_one_left (sq_nonneg _) ht').trans
    (sq_le_sq.mpr ((h.rem_bound ht hf x).trans (le_abs_self _)))

theorem rem_step (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ B) (hf : ∀ x, |f x| + |a| ≤ B)
    (hψ : ∀ x, |ψ x| ≤ 1) {e : ℝ} (he : 0 ≤ e) (hχ : Collar μ c k f ψ χ a B e) :
    let w := remainder K t f a
    CollarStep t (B + B^2 + B^3) ((B + B^2 + B^3) * e)
      (pair μ (ψ * w) (ψ * w)) (pair μ (χ * w) (χ * w)) := by
  apply h.collar ht _ _ _ (fun x => linkCost c χ x / μ x)
  · apply (h.rem_moment ht hf hψ χ).trans
    linarith only [mul_le_mul_of_nonneg_left hχ.moment (sq_nonneg B), hb, sq_nonneg B]
  · apply (add_le_add (h.rem_defect ht ht' hf χ) (h.rem_escape ht ht' hf hψ χ)).trans
    linarith only [mul_le_mul_of_nonneg_left hχ.source hb,
      mul_le_mul_of_nonneg_left hχ.leak (sq_nonneg B), mul_nonneg (pow_nonneg hb 3) he]

theorem rem_initial (ht : 0 ≤ t) (hb : 0 ≤ B) (hm : ∑ x, μ x ≤ B)
    (hf : ∀ x, |f x| + |a| ≤ B) :
    let w := remainder K t f a
    pair μ (1 * w) (1 * w) ≤ B + B^2 + B^3 := by
  dsimp only
  rw [one_mul, pair]
  apply le_trans (b := (∑ x, μ x) * B^2)
  · rw [sum_mul]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (h.mass_pos x).le
    rw [← sq]
    exact sq_le_sq.mpr ((h.rem_bound ht hf x).trans (le_abs_self _))
  linarith only [hb, sq_nonneg B, mul_le_mul_of_nonneg_right hm (sq_nonneg B)]

theorem defect_sq (hf : ∀ x, |f x| + |a| ≤ B) (χ : E → ℝ) :
    pair μ (χ * (f - fun _ => a)) (χ * (f - fun _ => a)) ≤ B * defect μ k f χ a := by
  rw [pair, defect, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hB := (abs_sub (f x) a).trans (hf x)
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hB (abs_nonneg (f x - a)))
    (mul_nonneg (sq_nonneg (χ x)) (h.mass_pos x).le)
  have h2 := mul_nonneg (mul_nonneg ((abs_nonneg _).trans hB) (sq_nonneg (χ x)))
    (mul_nonneg (h.kill x) (abs_nonneg a))
  rw [← sq, sq_abs] at h1
  simp only [Pi.mul_apply, Pi.sub_apply]
  linarith only [h1, h2]

theorem local_grad (ht : 0 ≤ t) (hf : ∀ x, |f x| + |a| ≤ B) (χ : E → ℝ) :
    let u := χ * K (res K t f)
    let v := χ * remainder K t f a
    t ^ 2 * pair μ u u ≤ 2 * (B * defect μ k f χ a + pair μ v v) := by
  let v := χ * remainder K t f a
  let z := χ * (f - fun _ => a)
  let u := χ * K (res K t f)
  have eq : t • u = z - v := by
    funext x
    have H : f x - res K t f x = t * K (res K t f) x :=
      congrFun (h.reversible.diff_eq ht f) x
    simp only [u, z, v, remainder, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
    rw [mul_left_comm t, ← H]
    ring
  have eq' : t ^ 2 * pair μ u u = pair μ (z - v) (z - v) := by
    rw [← eq, pair_smul, pair_comm μ (t • _), pair_smul, sq, mul_assoc]
  have H : pair μ (z - v) (z - v) ≤ 2 * (pair μ z z + pair μ v v) := by
    rw [pair, pair, pair, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [Pi.sub_apply]
    linarith only [mul_nonneg (h.mass_pos x).le (sq_nonneg (z x + v x))]
  exact eq'.le.trans (H.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (h.defect_sq hf χ) _) (by norm_num)))

/-- A quantitative version of the local L² resolvent estimate.
The constant a may be nonzero. For exterior estimates take a=0. -/
theorem localized {χ₁ χ₂ χ₃ : E → ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 ≤ B) (hm : ∑ x, μ x ≤ B)
    (hf : ∀ x, |f x| + |a| ≤ B) (h₁ : Collar μ c k f 1 χ₁ a B (r^9))
    (h₂ : Collar μ c k f χ₁ χ₂ a B (r^9)) (h₃ : Collar μ c k f χ₂ χ₃ a B (r^9)) :
    let u := χ₃ * K (res K (r^4) f)
    pair μ u u ≤ 10 * (B + B^2 + B^3) * r := by
  have ht := pow_pos hr 4
  have ht' := pow_le_one₀ hr.le hr' (n := 4)
  have he := pow_nonneg hr.le 9
  have hc : 0 ≤ B + B^2 + B^3 := add_nonneg (add_nonneg hb (sq_nonneg _)) (pow_nonneg hb _)
  have H := three_collars hr.le hr' hc (h.rem_initial ht.le hb hm hf)
    (h.rem_step ht.le ht' hb hf (fun x => by simp) he h₁)
    (h.rem_step ht.le ht' hb hf h₁.bound he h₂)
    (h.rem_step ht.le ht' hb hf h₂.bound he h₃)
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  apply (h.local_grad ht.le hf χ₃).trans
  linarith only [H, mul_le_mul_of_nonneg_left h₃.source hb,
    mul_nonneg (add_nonneg (sq_nonneg B) (pow_nonneg hb 3)) he]

end Links

def localMass (μ : E → ℝ) (K : Module.End ℝ (E → ℝ)) (f χ : E → ℝ) (t : ℝ) : ℝ :=
  pair μ (χ * K (res K t f)) (χ * K (res K t f))

theorem localMass_mono {χ ψ : E → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h : ∀ x, |χ x| ≤ |ψ x|)
    (f : E → ℝ) (t : ℝ) : localMass μ K f χ t ≤ localMass μ K f ψ t := by
  unfold localMass pair
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
  rw [← sq, ← sq, Pi.mul_apply, Pi.mul_apply, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h x)) (sq_nonneg _)

section Limits

variable {ι : Type*} {T : ι → Type*} [∀ i, Fintype (T i)]
    {l : Filter ι} {m : ∀ i, T i → ℝ} {A : ∀ i, Module.End ℝ (T i → ℝ)}
    {c : ∀ i, T i → T i → ℝ} {k F ψ χ χ₁ χ₂ χ₃ : ∀ i, T i → ℝ}
    {a : ι → ℝ} {B : ℝ}

/-- All collar conditions are independent of the resolvent parameter. -/
structure CollarLimit (l : Filter ι) (m : ∀ i, T i → ℝ) (c : ∀ i, T i → T i → ℝ)
    (k F ψ χ : ∀ i, T i → ℝ) (a : ι → ℝ) (B : ℝ) : Prop where
  bound : ∀ᶠ i in l, ∀ x, |χ i x| ≤ 1
  moment : ∀ᶠ i in l, linkMoment (m i) (c i) (χ i) ≤ B
  source : Tendsto (fun i => defect (m i) (k i) (F i) (χ i) (a i)) l (𝓝 0)
  leak : Tendsto (fun i => escape (c i) (ψ i) (χ i)) l (𝓝 0)

theorem CollarLimit.eventually (h : CollarLimit l m c k F ψ χ a B) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, Collar (m i) (c i) (k i) (F i) (ψ i) (χ i) (a i) B e := by
  filter_upwards [h.bound, h.moment, h.source.eventually (gt_mem_nhds he),
    h.leak.eventually (gt_mem_nhds he)] with i hi hm hs he'
  exact ⟨hi, hm, le_of_lt hs, le_of_lt he'⟩

/-- Size first, then t down to zero. The finite state spaces, masses,
operators and constants can all vary with the size index. -/
theorem tendsto_localized (hb : 0 ≤ B) (h : ∀ᶠ i in l, Links (m i) (A i) (c i) (k i))
    (hm : ∀ᶠ i in l, ∑ x, m i x ≤ B)
    (hf : ∀ᶠ i in l, ∀ x, |F i x| + |a i| ≤ B)
    (h₁ : CollarLimit l m c k F 1 χ₁ a B) (h₂ : CollarLimit l m c k F χ₁ χ₂ a B)
    (h₃ : CollarLimit l m c k F χ₂ χ₃ a B) :
    Tendsto (fun p : ℝ × ι => localMass (m p.2) (A p.2) (F p.2) (χ₃ p.2) p.1)
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => 10 * (B + B^2 + B^3) * √(√t)) (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa only [Real.sqrt_zero, mul_zero] using H.sqrt.sqrt.const_mul (10 * (B + B^2 + B^3))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hlim.eventually (gt_mem_nhds hε)]
    with t ht ht' hsmall
  have ht₀ : 0 < t := ht
  let r := √(√t)
  have hr : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 ht₀)
  have hr' : r ≤ 1 := Real.sqrt_le_one.2 (Real.sqrt_le_one.2 (le_of_lt ht'))
  have heq : r ^ 4 = t := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
    simp [r, Real.sq_sqrt ht₀.le]
  have he := pow_pos hr 9
  filter_upwards [h, hm, hf, h₁.eventually he, h₂.eventually he, h₃.eventually he]
    with i hi hmi hfi h₁i h₂i h₃i
  change dist (localMass (m i) (A i) (F i) (χ₃ i) t) 0 < ε
  have H : 0 ≤ localMass (m i) (A i) (F i) (χ₃ i) t := hi.reversible.sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg H, ← heq]
  exact lt_of_le_of_lt (hi.localized hr hr' hb hmi hfi h₁i h₂i h₃i) hsmall

/-- L² locality with the size index varying inside the time limit. -/
abbrev Localized (l : Filter ι) (m : ∀ i, T i → ℝ) (A : ∀ i, Module.End ℝ (T i → ℝ))
    (F χ : ∀ i, T i → ℝ) : Prop :=
  Tendsto (fun p : ℝ × ι => localMass (m p.2) (A p.2) (F p.2) (χ p.2) p.1)
    ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0)

namespace Localized

variable (H : Localized l m A F χ)
include H

theorem mono (hm : ∀ᶠ i in l, ∀ x, 0 ≤ m i x)
    (hs : ∀ᶠ i in l, ∀ x, |ψ i x| ≤ |χ i x|) : Localized l m A F ψ := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · rw [eventually_curry_iff]
    exact Eventually.of_forall fun _ => hm.mono fun i hi => pair_nonneg hi _
  rw [eventually_curry_iff]
  exact Eventually.of_forall fun t => (hm.and hs).mono fun i hi =>
    localMass_mono hi.1 hi.2 (F i) t

/-- Transfer to the error of a pinned approximation. The additive error
can account for long marks crossing a fixed collar. -/
theorem approximation {G U : ℝ × ι → ℝ} {C : ℝ}
    (hU : Tendsto U ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0))
    (hg : ∀ᶠ p in (𝓝[>] (0 : ℝ)).curry l, 0 ≤ G p ∧
      G p ≤ C * localMass (m p.2) (A p.2) (F p.2) (χ p.2) p.1 + U p) :
    Tendsto G ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
  have hlim := (H.const_mul C).add hU
  rw [mul_zero, zero_add] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2)

/-- The second factor can depend on both size and time. -/
theorem test (hm : ∀ᶠ i in l, ∀ x, 0 ≤ m i x)
    (V : ∀ p : ℝ × ι, T p.2 → ℝ)
    (hv : ∀ᶠ p in (𝓝[>] (0 : ℝ)).curry l, pair (m p.2) (V p) (V p) ≤ B) :
    Tendsto (fun p : ℝ × ι =>
      pair (m p.2) (A p.2 (res (A p.2) p.1 (F p.2))) (χ p.2 * V p))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
  have hlim := H.mul_const B
  rw [zero_mul] at hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm' : ∀ᶠ p in (𝓝[>] (0 : ℝ)).curry l, ∀ x, 0 ≤ m p.2 x :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => hm)
  filter_upwards [hm', hv, hlim.eventually (gt_mem_nhds (pow_pos hε 2))] with p hp hb he
  let u := A p.2 (res (A p.2) p.1 (F p.2))
  have eq : pair (m p.2) u (χ p.2 * V p) = pair (m p.2) (χ p.2 * u) (V p) := by
    unfold pair
    exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [Real.dist_eq, sub_zero, eq, ← Real.sqrt_sq_eq_abs, Real.sqrt_lt' hε]
  exact lt_of_le_of_lt ((pair_sq_le hp _ _).trans
    (mul_le_mul_of_nonneg_left hb (pair_nonneg hp _))) he

end Localized
end Limits

/-! Normalizing all masses and conductances by the same constant leaves
the operator fixed. In particular the estimates apply after division
by the number of boards. -/

theorem Links.scale {c : E → E → ℝ} {k : E → ℝ} (h : Links μ K c k)
    {b : ℝ} (hb : 0 < b) :
    Links (b • μ) K (b • c) (b • k) where
  mass_pos x := mul_pos hb (h.mass_pos x)
  nonneg x y := mul_nonneg hb.le (h.nonneg x y)
  symm x y := by simp only [Pi.smul_apply, smul_eq_mul, h.symm x y]
  kill x := mul_nonneg hb.le (h.kill x)
  action f x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, h.action, mul_add, mul_sum]

theorem pair_scale (b : ℝ) (μ f g : E → ℝ) : pair (b • μ) f g = b * pair μ f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem linkCost_scale (b : ℝ) (c : E → E → ℝ) (χ : E → ℝ) (x : E) :
    linkCost (b • c) χ x = b * linkCost c χ x := by
  simp only [linkCost, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_div_assoc]
end

section
/-! Antisymmetric link tests for the sharp lower bound on the energy.
Both orientations are counted, each with half the conductance. -/

variable {E : Type*} {ι : Type*}

def linkWeight (c : E → E → ℝ) (p : E × E) := c p.1 p.2 / 2

def linkDiff (q : E → ℝ) (p : E × E) := q p.1 - q p.2

def linkDet (f g : E → ℝ) (p : E × E) := f p.1 * g p.2 - f p.2 * g p.1

variable [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
  {c : E → E → ℝ} {k : E → ℝ}

theorem pair_sum (μ f : E → ℝ) (s : Finset ι) (g : ι → E → ℝ) :
    pair μ f (∑ i ∈ s, g i) = ∑ i ∈ s, pair μ f (g i) := by
  simp only [pair, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem pair_sum_left (μ : E → ℝ) (s : Finset ι) (f : ι → E → ℝ) (g : E → ℝ) :
    pair μ (∑ i ∈ s, f i) g = ∑ i ∈ s, pair μ (f i) g := by
  rw [pair_comm, pair_sum]
  exact sum_congr rfl fun i _ => pair_comm _ _ _

theorem linkPair_eq (c : E → E → ℝ) (u v : E × E → ℝ) :
    pair (linkWeight c) u v = (∑ x, ∑ y, c x y * (u (x,y) * v (x,y))) / 2 := by
  rw [pair, Fintype.sum_prod_type, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by simp only [linkWeight]; ring

def detTest (μ : E → ℝ) (K : Module.End ℝ (E → ℝ)) (q f g : E → ℝ) :=
  pair μ f (K (q * g)) - pair μ g (K (q * f))

def detGram (μ : E → ℝ) (K : Module.End ℝ (E → ℝ)) (f g u v : E → ℝ) :=
  pair μ (f * v) (K (g * u)) - pair μ (f * u) (K (g * v))

namespace Links

variable (h : Links μ K c k)
include h

theorem linkWeight_nonneg (p : E × E) : 0 ≤ linkWeight c p :=
  div_nonneg (h.nonneg _ _) (by norm_num)

/-- The killing term in the energy can be discarded in the lower bound. -/
theorem linkDiff_le (q : E → ℝ) :
    pair (linkWeight c) (linkDiff q) (linkDiff q) ≤ pair μ q (K q) := by
  rw [linkPair_eq, h.form]
  exact le_add_of_nonneg_left (sum_nonneg fun x _ => mul_nonneg (h.kill x) (mul_self_nonneg _))

theorem detTest_eq (q f g : E → ℝ) :
    detTest μ K q f g = pair (linkWeight c) (linkDiff q) (linkDet f g) := by
  have e : (∑ x, k x * (f x * (q * g) x)) = ∑ x, k x * (g x * (q * f) x) :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [detTest, h.form, h.form, e, add_sub_add_left_eq_sub, ← sub_div,
    ← sum_sub_distrib, linkPair_eq]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by simp only [Pi.mul_apply, linkDiff, linkDet]; ring

theorem detGram_eq (f g u v : E → ℝ) :
    detGram μ K f g u v = pair (linkWeight c) (linkDet f g) (linkDet u v) := by
  have e : (∑ x, k x * ((f * v) x * (g * u) x)) =
      ∑ x, k x * ((f * u) x * (g * v) x) :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [detGram, h.form, h.form, e, add_sub_add_left_eq_sub, ← sub_div,
    ← sum_sub_distrib, linkPair_eq]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by simp only [Pi.mul_apply, linkDet]; ring

theorem detGram_sum (s : Finset ι) (f g : ι → E → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, detGram μ K (f i) (g i) (f j) (g j)) =
      pair (linkWeight c) (∑ i ∈ s, linkDet (f i) (g i))
        (∑ j ∈ s, linkDet (f j) (g j)) := by
  rw [pair_sum_left]
  simp only [pair_sum, h.detGram_eq]

end Links

section Limit
variable {α : Type*} {l : Filter α} [l.NeBot] {T : α → Type*} [∀ n, Fintype (T n)]
  {m : ∀ n, T n → ℝ} {A : ∀ n, Module.End ℝ (T n → ℝ)}
  {w : ∀ n, T n → T n → ℝ} {b q : ∀ n, T n → ℝ}
  {f g : ∀ n, ι → T n → ℝ}

end Limit
end

end AlternatingHeight.Heat

end

noncomputable section
/-! Weighted product bounds and scalar contractions for a graph with killing. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
  {c : E → E → ℝ} {k f g : E → ℝ} {A B T : ℝ}

/-- Include a link to zero of weight k at each vertex. -/
def bondWeight (c : E → E → ℝ) (k : E → ℝ) : E ⊕ (E × E) → ℝ :=
  Sum.elim k (linkWeight c)

def bondDiff (f : E → ℝ) : E ⊕ (E × E) → ℝ :=
  Sum.elim f (linkDiff f)

def clip (T x : ℝ) := max (min x T) (-T)

theorem clip_bound (hT : 0 ≤ T) (x : ℝ) : |clip T x| ≤ T :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self hT)⟩

theorem clip_zero (hT : 0 ≤ T) : clip T 0 = 0 := by
  simp only [clip, min_eq_left hT, max_eq_left (neg_nonpos.mpr hT)]

theorem clip_diff (T x y : ℝ) : |clip T x - clip T y| ≤ |x - y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] using
    abs_min_sub_min_le_max x T y T

theorem clip_abs (hT : 0 ≤ T) (x : ℝ) : |clip T x| ≤ |x| := by
  simpa only [clip_zero hT, sub_zero] using clip_diff T x 0

theorem clip_error (hT : 0 ≤ T) (x : ℝ) : T * |x - clip T x| ≤ x * x := by
  rcases le_total x T with hx | hx
  · rw [clip, min_eq_left hx]
    rcases le_total (-T) x with hy | hy
    · rw [max_eq_left hy, sub_self, abs_zero, mul_zero]
      exact mul_self_nonneg _
    rw [max_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hy)]
    nlinarith only [sq_nonneg (x + T / 2), sq_nonneg T]
  rw [clip, min_eq_right hx, max_eq_left (neg_le_self hT), abs_of_nonneg (sub_nonneg.mpr hx)]
  nlinarith only [sq_nonneg (x - T / 2), sq_nonneg T]

theorem clip_l1 (hm : ∀ x, 0 ≤ μ x) (hT : 0 ≤ T) (q : E → ℝ) :
    T * (∑ x, μ x * |q x - clip T (q x)|) ≤ pair μ q q := by
  rw [mul_sum, pair]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (clip_error hT _) (hm _)

theorem clip_l2 (hm : ∀ x, 0 ≤ μ x) (hT : 0 ≤ T) (q : E → ℝ) :
    pair μ (clip T ∘ q) (clip T ∘ q) ≤ pair μ q q := by
  unfold pair
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hm _)
  rw [← sq, ← sq]
  exact sq_le_sq.mpr (clip_abs hT _)

theorem mul_l2 (hm : ∀ x, 0 ≤ μ x) (hg : ∀ x, |g x| ≤ B) (f : E → ℝ) :
    pair μ (f * g) (f * g) ≤ B ^ 2 * pair μ f f := by
  rw [pair, pair, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hb := sq_le_sq.mpr ((hg x).trans (le_abs_self B))
  simp only [Pi.mul_apply]
  nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (hm x) (sq_nonneg (f x)))]

namespace Links

variable (h : Links μ K c k)
include h

theorem bondWeight_nonneg (p : E ⊕ (E × E)) : 0 ≤ bondWeight c k p := by
  cases p with
  | inl x => exact h.kill x
  | inr p => exact h.linkWeight_nonneg p

theorem bond_form (f g : E → ℝ) :
    pair μ f (K g) = pair (bondWeight c k) (bondDiff f) (bondDiff g) := by
  rw [h.form, pair, Fintype.sum_sum_type]
  exact congrArg ((∑ x, k x * (f x * g x)) + ·) (linkPair_eq c (linkDiff f) (linkDiff g)).symm

theorem energy_cauchy (f g : E → ℝ) :
    pair μ f (K g) ^ 2 ≤ pair μ f (K f) * pair μ g (K g) := by
  rw [h.bond_form, h.bond_form, h.bond_form]
  exact pair_sq_le h.bondWeight_nonneg _ _

theorem clip_energy (hT : 0 ≤ T) (q : E → ℝ) :
    pair μ (clip T ∘ q) (K (clip T ∘ q)) ≤ pair μ q (K q) := by
  rw [h.bond_form, h.bond_form, pair, pair]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (h.bondWeight_nonneg p)
  rw [← sq, ← sq]
  apply sq_le_sq.mpr
  cases p with
  | inl x => exact clip_abs hT _
  | inr p => exact clip_diff T _ _

/-- The inequality between the square and its cubic primitive holds with
a nonnegative fourth power remainder on each bond. -/
theorem square_cubic (f : E → ℝ) :
    pair μ (f * f) (K (f * f)) ≤ pair μ f (K (fun x => 4 / 3 * f x ^ 3)) := by
  rw [h.bond_form, h.bond_form, pair, pair]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (h.bondWeight_nonneg p)
  have aux (x y : ℝ) :
      (x*x - y*y) * (x*x - y*y) ≤ (x-y) * (4/3*x^3 - 4/3*y^3) := by
    nlinarith only [sq_nonneg ((x - y)^2)]
  cases p with
  | inl x =>
    change f x * f x * (f x * f x) ≤ f x * (4/3 * f x^3)
    simpa using aux (f x) 0
  | inr p => exact aux (f p.1) (f p.2)

theorem cost_form (g : E → ℝ) :
    pair μ g (K g) = (∑ x, k x * (g x * g x)) + ∑ x, linkCost c g x := by
  rw [h.form]
  simp only [linkCost, sq, div_eq_mul_inv, sum_mul]

/-- Localize f without a pointwise bound on f. The cutoff derivative
is charged only where the cutoff changes. -/
theorem mul_cost (hg : ∀ x, |g x| ≤ B) (f : E → ℝ) :
    pair μ (f * g) (K (f * g)) ≤
      2 * (B ^ 2 * pair μ f (K f) + ∑ x, f x ^ 2 * linkCost c g x) := by
  have hb (x : E) := sq_le_sq.mpr ((hg x).trans (le_abs_self B))
  rw [h.cost_form, h.cost_form, mul_add (B ^ 2), add_assoc, mul_add]
  apply add_le_add
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [Pi.mul_apply]
    have H := mul_nonneg (h.kill x) (sq_nonneg (f x))
    nlinarith only [mul_le_mul_of_nonneg_left (hb x) H, mul_nonneg H (sq_nonneg B)]
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [linkCost, Pi.mul_apply, div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have C := h.nonneg x y
  nlinarith only [mul_nonneg C (sq_nonneg
    (f x * (g x - g y) - g y * (f x - f y))),
    mul_le_mul_of_nonneg_left (hb y) (mul_nonneg C (sq_nonneg (f x - f y)))]

theorem mul_energy (hf : ∀ x, |f x| ≤ A) (hg : ∀ x, |g x| ≤ B) :
    pair μ (f * g) (K (f * g)) ≤
      2 * (B ^ 2 * pair μ f (K f) + A ^ 2 * pair μ g (K g)) := by
  apply (h.mul_cost hg f).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  rw [h.cost_form]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sum_nonneg fun x _ => mul_nonneg (h.kill x)
      (mul_self_nonneg (g x)))) (sq_nonneg A))
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((hf x).trans (le_abs_self A))) (h.linkCost_nonneg g x)

end Links
end AlternatingHeight.Heat
