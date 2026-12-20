module

public import ASMCLT.Heat.RecoveryDensity

@[expose] public section

noncomputable section
open Filter
open scoped Topology Classical
namespace AlternatingHeight.Heat

section
/-! Freeze the resolvent parameter against a family of tests with bounded
energy. A limit along the iterated filter suffices. -/

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
  {c : E → E → ℝ} {k : E → ℝ} {s t : ℝ}

/-- The energy distance between two resolvents is controlled by the
drop of their individual energies. -/
theorem Reversible.res_energy_drop (h : Reversible μ K) (ht : 0 ≤ t) (hts : t ≤ s)
    (f : E → ℝ) :
    pair μ (res K t f - res K s f) (K (res K t f - res K s f)) ≤
    pair μ (res K t f) (K (res K t f)) - pair μ (res K s f) (K (res K s f)) := by
  rcases hts.eq_or_lt with e | hts
  · subst s
    simp [pair]
  let d := res K t f - res K s f
  have hd : 0 ≤ pair μ d (K (res K s f)) := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hts)
    have eq : (s - t) * pair μ d (K (res K s f)) =
        pair μ d d + t * pair μ d (K d) := by
      change _ = pair μ d (res K t f - res K s f) + t * pair μ d (K (res K t f - res K s f))
      rw [map_sub, pair_sub, pair_sub]
      linarith only [h.weak ht f d, h.weak (ht.trans hts.le) f d]
    rw [eq]
    exact add_nonneg (h.sq_nonneg _) (mul_nonneg ht (h.psd _))
  dsimp [d] at hd
  rw [pair_sub_left] at hd
  simp only [map_sub, pair_sub, pair_sub_left]
  linarith only [hd, h.energy_symm (res K t f) (res K s f)]

theorem Links.freeze (h : Links μ K c k) (ht : 0 ≤ t) (hts : t ≤ s) (hs : 0 < s)
    (f z : E → ℝ) :
    pair μ (res K t f) (K z) ^ 2 ≤
      2 * ((pair μ (res K t f) (K (res K t f)) - pair μ (res K s f) (K (res K s f))) *
        pair μ z (K z) + pair μ f f / s ^ 2 * pair μ z z) := by
  have hd := (h.energy_cauchy (res K t f - res K s f) z).trans
    (mul_le_mul_of_nonneg_right (h.reversible.res_energy_drop ht hts f) (h.reversible.psd z))
  rw [pair_sub_left] at hd
  have hop : pair μ (K (res K s f)) (K (res K s f)) ≤ pair μ f f / s ^ 2 := by
    rw [le_div_iff₀ (pow_pos hs 2), mul_comm]
    exact h.reversible.op_bound hs.le f
  have hz := (pair_sq_le (fun x => (h.mass_pos x).le) (K (res K s f)) z).trans
    (mul_le_mul_of_nonneg_right hop (h.reversible.sq_nonneg z))
  rw [← h.reversible.symm] at hz
  linarith only [hd, hz, sq_nonneg (pair μ (res K t f) (K z) - 2 * pair μ (res K s f) (K z))]

section Iterated

variable {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ n, Fintype (T n)]
  {m : ∀ n, T n → ℝ} {A : ∀ n, Module.End ℝ (T n → ℝ)}
  {w : ∀ n, T n → T n → ℝ} {b F : ∀ n, T n → ℝ} {C M B : ℝ}

/-- Select one fixed parameter whose energy is close, with board size
taken to the limit first. No fixed-parameter limit is required. -/
theorem freeze_scale {J : ℝ → ι → ℝ}
    (hJ : Tendsto (fun p : ℝ × ι => J p.1 p.2) ((𝓝[>] (0 : ℝ)).curry l) (𝓝 C)) {ε : ℝ} (he : 0 < ε) :
    ∃ s > 0, ∀ᶠ p in ((𝓝[>] (0 : ℝ)).curry l), 0 ≤ p.1 ∧ p.1 ≤ s ∧ J p.1 p.2 - J s p.2 ≤ ε := by
  have hs := hJ.eventually (lt_mem_nhds (by linarith : C - ε / 2 < C))
  rw [eventually_curry_iff] at hs
  obtain ⟨s, hJs, hs⟩ := (hs.and self_mem_nhdsWithin).exists
  change 0 < s at hs
  refine ⟨s, hs, ?_⟩
  have hu := hJ.eventually (gt_mem_nhds (by linarith : C < C + ε / 2))
  rw [eventually_curry_iff] at hu ⊢
  filter_upwards [hu, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
    with t ht ht0 hts
  filter_upwards [ht, hJs] with n hn hn'
  exact ⟨le_of_lt ht0, le_of_lt hts, by
    change J t n < C + ε / 2 at hn
    change C - ε / 2 < J s n at hn'
    linarith⟩

def resEnergy (μ : E → ℝ) (K : Module.End ℝ (E → ℝ)) (f : E → ℝ) (t : ℝ) :=
  pair μ (res K t f) (K (res K t f))

variable (h : ∀ᶠ n in l, Links (m n) (A n) (w n) (b n))
  (hf : ∀ᶠ n in l, pair (m n) (F n) (F n) ≤ M)
  (hJ : Tendsto (fun p : ℝ × ι => resEnergy (m p.2) (A p.2) (F p.2) p.1)
    ((𝓝[>] (0 : ℝ)).curry l) (𝓝 C))

include h hf hJ

theorem tendsto_frozen_zero (Z : ∀ p : ℝ × ι, T p.2 → ℝ)
    (hz : Tendsto (fun p : ℝ × ι => pair (m p.2) (Z p) (Z p))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0))
    (hb : ∀ᶠ p in ((𝓝[>] (0 : ℝ)).curry l), pair (m p.2) (Z p) (A p.2 (Z p)) ≤ B) :
    Tendsto (fun p : ℝ × ι => pair (m p.2) (res (A p.2) p.1 (F p.2)) (A p.2 (Z p)))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < |B| + 1 := by positivity
  let δ := ε ^ 2 / 4 / (|B| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s, hs, hs'⟩ := freeze_scale
    (J := fun t n => resEnergy (m n) (A n) (F n) t) hJ hd
  have hsmall := hz.const_mul (M / s ^ 2)
  rw [mul_zero] at hsmall
  have hl : ∀ᶠ p in ((𝓝[>] (0 : ℝ)).curry l), Links (m p.2) (A p.2) (w p.2) (b p.2) ∧
      pair (m p.2) (F p.2) (F p.2) ≤ M :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => h.and hf)
  have hx := hsmall.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 4 by positivity))
  refine ((hl.and hb).and (hs'.and hx)).mono ?_
  rintro p ⟨⟨hi, hB⟩, ht, hZ⟩
  rw [Real.dist_eq, sub_zero, ← Real.sqrt_sq_eq_abs, Real.sqrt_lt' hε]
  apply lt_of_le_of_lt (hi.1.freeze ht.1 ht.2.1 hs (F p.2) (Z p))
  have D := (mul_le_mul_of_nonneg_right ht.2.2 (hi.1.reversible.psd (Z p))).trans
    (mul_le_mul_of_nonneg_left (hB.trans ((le_abs_self B).trans
      (le_add_of_nonneg_right zero_le_one))) hd.le)
  dsimp [δ, resEnergy] at D
  rw [div_mul_cancel₀ _ hp.ne'] at D
  have E := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi.2 (sq_nonneg s))
    (hi.1.reversible.sq_nonneg (Z p))).trans_lt hZ
  linarith only [D, E]

/-- Replace the second input to an energy test by any approximation
whose error vanishes in mass and stays bounded in energy. -/
theorem tendsto_frozen_test (Y Z : ∀ p : ℝ × ι, T p.2 → ℝ)
    (hz : Tendsto (fun p : ℝ × ι => pair (m p.2) (Z p - Y p) (Z p - Y p))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0))
    (hb : ∀ᶠ p in ((𝓝[>] (0 : ℝ)).curry l), pair (m p.2) (Z p - Y p) (A p.2 (Z p - Y p)) ≤ B)
    {a : ℝ} (ha : Tendsto (fun p : ℝ × ι =>
      pair (m p.2) (res (A p.2) p.1 (F p.2)) (A p.2 (Y p))) ((𝓝[>] (0 : ℝ)).curry l) (𝓝 a)) :
    Tendsto (fun p : ℝ × ι =>
      pair (m p.2) (res (A p.2) p.1 (F p.2)) (A p.2 (Z p))) ((𝓝[>] (0 : ℝ)).curry l) (𝓝 a) := by
  have H := (tendsto_frozen_zero h hf hJ (fun p : ℝ × ι => Z p - Y p) hz hb).add ha
  simpa only [map_sub, pair_sub, sub_add_cancel, zero_add] using H

end Iterated
end

section
/-! Strong convergence of product tests in the marked energy. -/

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
  {c : E → E → ℝ} {k : E → ℝ}

theorem pair_add_left (μ f g h : E → ℝ) :
    pair μ (f + g) h = pair μ f h + pair μ g h := by
  rw [pair_comm, pair_add, pair_comm μ h f, pair_comm μ h g]

theorem pair_smul_left (μ : E → ℝ) (a : ℝ) (f g : E → ℝ) :
    pair μ (a • f) g = a * pair μ f g := by
  rw [pair_comm, pair_smul, pair_comm μ g f]

theorem Reversible.sub_energy_le (h : Reversible μ K) (f g : E → ℝ) :
    pair μ (f - g) (K (f - g)) ≤ 2 * (pair μ f (K f) + pair μ g (K g)) := by
  have e := h.psd (f + g)
  simp only [map_add, pair_add_left, pair_add] at e
  simp only [map_sub, pair_sub_left, pair_sub]
  linarith only [e]

theorem Links.square_defect (h : Links μ K c k) (f z : E → ℝ) :
    pair μ (f * f - z) (K (f * f - z)) ≤
      pair μ f (K (fun x => 4 / 3 * f x ^ 3)) - 2 * pair μ z (K (f * f)) + pair μ z (K z) := by
  simp only [map_sub, pair_sub_left, pair_sub]
  linarith only [h.square_cubic f, h.reversible.energy_symm z (f * f)]

theorem Reversible.product_defect (h : Reversible μ K) (f g : E → ℝ)
    {p m z : E → ℝ} (he : p - m = (4 : ℝ) • z) :
    pair μ (f * g - z) (K (f * g - z)) ≤
      (pair μ ((f + g) * (f + g) - p) (K ((f + g) * (f + g) - p)) +
       pair μ ((f - g) * (f - g) - m) (K ((f - g) * (f - g) - m))) / 8 := by
  have eq : (f + g) * (f + g) - p - ((f - g) * (f - g) - m) = (4 : ℝ) • (f * g - z) := by
    funext x
    have ex := congrFun he x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at ex ⊢
    linarith only [ex]
  have H := h.sub_energy_le ((f + g) * (f + g) - p) ((f - g) * (f - g) - m)
  rw [eq, map_smul, pair_smul_left, pair_smul] at H
  linarith only [H]

/-- Dual form of the sharp inequality. This variant also applies on a
single compact set before global finiteness of the energy is known. -/
theorem Links.detTest_dual (h : Links μ K c k) {α : Type*} (s : Finset α)
    (q : E → ℝ) (f g : α → E → ℝ) :
    2 * (∑ i ∈ s, detTest μ K q (f i) (g i)) -
      (∑ i ∈ s, ∑ j ∈ s, detGram μ K (f i) (g i) (f j) (g j)) ≤ pair μ q (K q) := by
  rw [h.detGram_sum]
  simp only [h.detTest_eq, ← pair_sum]
  let W := ∑ i ∈ s, linkDet (f i) (g i)
  have H := pair_nonneg h.linkWeight_nonneg (linkDiff q - W)
  simp only [pair_sub, pair_sub_left] at H
  rw [pair_comm _ W (linkDiff q)] at H
  exact le_trans (by dsimp [W] at H; linarith only [H]) (h.linkDiff_le q)

section Limits

variable {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ n, Fintype (T n)]
  {m : ∀ n, T n → ℝ} {A : ∀ n, Module.End ℝ (T n → ℝ)}
  {w : ∀ n, T n → T n → ℝ} {b : ∀ n, T n → ℝ} {a B C : ℝ}
  (h : ∀ᶠ n in l, Links (m n) (A n) (w n) (b n))

/-- Convergence of the squared energy of a varying family of labels. -/
abbrev EnergyLimit (l : Filter ι) (m : ∀ n, T n → ℝ) (A : ∀ n, Module.End ℝ (T n → ℝ))
    (F : ∀ n, T n → ℝ) (a : ℝ) :=
  Tendsto (fun n => pair (m n) (F n) (A n (F n))) l (𝓝 a)

include h

/-- The three scalar limits come from testing the cubic primitive,
the square and its comparison label, respectively. -/
theorem tendsto_square_defect (F Z : ∀ n, T n → ℝ)
    (hc : Tendsto (fun n => pair (m n) (F n) (A n (fun x => 4 / 3 * F n x ^ 3))) l (𝓝 a))
    (hs : Tendsto (fun n => pair (m n) (Z n) (A n (F n * F n))) l (𝓝 a))
    (hz : EnergyLimit l m A Z a) :
    EnergyLimit l m A (fun n => F n * F n - Z n) 0 := by
  have H := (hc.sub (hs.const_mul 2)).add hz
  rw [show a - 2 * a + a = 0 by ring] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (h.mono fun n hn => hn.reversible.psd _) (h.mono fun n hn => hn.square_defect (F n) (Z n))

/-- Polarize the two square estimates to obtain the product rule. -/
theorem tendsto_product_defect (F G P M Z : ∀ n, T n → ℝ)
    (he : ∀ᶠ n in l, P n - M n = (4 : ℝ) • Z n)
    (hp : EnergyLimit l m A (fun n => (F n + G n) * (F n + G n) - P n) 0)
    (hm : EnergyLimit l m A (fun n => (F n - G n) * (F n - G n) - M n) 0) :
    EnergyLimit l m A (fun n => F n * G n - Z n) 0 := by
  have H := (hp.add hm).div_const 8
  rw [zero_add, zero_div] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (h.mono fun n hn => hn.reversible.psd _)
    ((h.and he).mono fun n hn => hn.1.reversible.product_defect (F n) (G n) hn.2)

theorem tendsto_energy_error (X Y : ∀ n, T n → ℝ)
    (hx : EnergyLimit l m A X 0) (hy : ∀ᶠ n in l, pair (m n) (Y n) (A n (Y n)) ≤ B) :
    Tendsto (fun n => pair (m n) (X n) (A n (Y n))) l (𝓝 0) := by
  have H := hx.mul_const B
  rw [zero_mul] at H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hy, H.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn hb he
  rw [Real.dist_eq, sub_zero, ← Real.sqrt_sq_eq_abs, Real.sqrt_lt' hε]
  exact lt_of_le_of_lt ((hn.energy_cauchy _ _).trans
    (mul_le_mul_of_nonneg_left hb (hn.reversible.psd _))) he

/-- Replace both arguments in a limiting pairing. Applied twice, this
identifies each Gram entry of the finite determinant estimate. -/
theorem tendsto_energy_pair (X Y U V : ∀ n, T n → ℝ)
    (hx : EnergyLimit l m A (fun n => X n - U n) 0)
    (hy : EnergyLimit l m A (fun n => Y n - V n) 0)
    (hu : ∀ᶠ n in l, pair (m n) (U n) (A n (U n)) ≤ B)
    (hv : ∀ᶠ n in l, pair (m n) (V n) (A n (V n)) ≤ C)
    (ha : Tendsto (fun n => pair (m n) (U n) (A n (V n))) l (𝓝 a)) :
    Tendsto (fun n => pair (m n) (X n) (A n (Y n))) l (𝓝 a) := by
  have hb : ∀ᶠ n in l, pair (m n) (Y n) (A n (Y n)) ≤ 2 * (C + 1) := by
    filter_upwards [h, hv, hy.eventually (gt_mem_nhds zero_lt_one)] with n hn hc he
    have E : pair (m n) (V n - (Y n - V n)) (A n (V n - (Y n - V n))) ≥ 0 :=
      hn.reversible.psd _
    change pair (m n) (Y n - V n) (A n (Y n - V n)) < 1 at he
    simp only [map_sub, pair_sub, pair_sub_left] at E he
    linarith only [E, he, hc]
  have dX := tendsto_energy_error h (fun n => X n - U n) Y hx hb
  have dY := tendsto_energy_error h (fun n => Y n - V n) U hy hu
  have H := (dX.add dY).add ha
  rw [zero_add, zero_add] at H
  refine H.congr' (h.mono fun n hn => ?_)
  rw [hn.reversible.energy_symm (Y n - V n), map_sub, pair_sub, pair_sub_left]
  ring

/-- The test family can depend on size, so approximations on a compact
exhaustion may be chosen along a diagonal. -/
theorem detTest_dual_limit [l.NeBot] {α : Type*} (s : Finset α)
    (Q : ∀ n, T n → ℝ) (F G : ∀ n, α → T n → ℝ) {D : ι → ℝ}
    (hd : ∀ᶠ n in l, pair (m n) (Q n) (A n (Q n)) ≤ D n)
    (hD : Tendsto D l (𝓝 C))
    (ht : Tendsto (fun n => 2 * (∑ i ∈ s, detTest (m n) (A n) (Q n) (F n i) (G n i)) -
      (∑ i ∈ s, ∑ j ∈ s, detGram (m n) (A n) (F n i) (G n i) (F n j) (G n j))) l (𝓝 a)) :
    a ≤ C :=
  le_of_tendsto_of_tendsto ht hD ((h.and hd).mono fun n hn =>
    (hn.1.detTest_dual s (Q n) (F n) (G n)).trans hn.2)

end Limits
end

end AlternatingHeight.Heat

end

noncomputable section
/-! Approximation by bounded-energy products at a fixed spatial
resolution. The resolution can depend on the frozen time but is
chosen before taking the short-time limit. -/

open Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat

variable {M B C : ℝ}

section Single

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
    {c : E → E → ℝ} {k f : E → ℝ} {s t : ℝ}

theorem Reversible.fixed_test_l1 (h : Reversible μ K) (hs : 0 < s)
    (hf : ∀ x, |f x| ≤ M) (z : E → ℝ) :
    |pair μ (res K s f) (K z)| ≤ (2*M/s) * ∑ x, μ x * |z x| := by
  rw [h.symm,pair,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_pos (h.mass_pos x),abs_mul,mul_left_comm (2*M/s)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' hs).mpr (h.grad_bound hs.le hf x)) (abs_nonneg _))
    (h.mass_pos x).le

theorem Links.freeze_l1 {ε δ : ℝ} (h : Links μ K c k) (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : 0 < s) (hf : ∀ x, |f x| ≤ M) (z : E → ℝ)
    (hd : resEnergy μ K f t - resEnergy μ K f s ≤ δ)
    (he : pair μ z (K z) ≤ B) (hδ : δ * B < ε^2) (hε : 0 < ε) :
    |pair μ (res K t f) (K z)| < ε + (2*M/s) * ∑ x, μ x * |z x| := by
  have h1 := (h.energy_cauchy (res K t f - res K s f) z).trans
    (mul_le_mul_of_nonneg_right ((h.reversible.res_energy_drop ht hts f).trans hd)
      (h.reversible.psd z))
  have h2 := (mul_le_mul_of_nonneg_left he
    ((h.reversible.psd _).trans ((h.reversible.res_energy_drop ht hts f).trans hd)))
  have hx : |pair μ (res K t f - res K s f) (K z)| < ε := by
    rw [← Real.sqrt_sq_eq_abs,Real.sqrt_lt' hε]
    exact (h1.trans h2).trans_lt hδ
  rw [pair_sub_left] at hx
  have hy := h.reversible.fixed_test_l1 hs hf z
  calc
    _ = |pair μ (res K t f) (K z) - pair μ (res K s f) (K z) +
        pair μ (res K s f) (K z)| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ < _ := add_lt_add_of_lt_of_le hx hy

end Single

variable {ι α : Type*} {l : Filter ι} {a : Filter α} [a.NeBot]
    {T : ι → Type*} [∀ n, Fintype (T n)]
    {m : ∀ n, T n → ℝ} {A : ∀ n, Module.End ℝ (T n → ℝ)}
    {w : ∀ n, T n → T n → ℝ} {b F q : ∀ n, T n → ℝ}
    {Y : α → ∀ n, T n → ℝ} {v δ : α → ℝ} {x : ℝ}

def resPair (m : ∀ n, T n → ℝ) (A : ∀ n, Module.End ℝ (T n → ℝ))
    (F q : ∀ n, T n → ℝ) (p : ℝ × ι) :=
  pair (m p.2) (res (A p.2) p.1 (F p.2)) (A p.2 (q p.2))

theorem reconstruction
    (h : ∀ᶠ n in l, Links (m n) (A n) (w n) (b n))
    (hf : ∀ᶠ n in l, ∀ x, |F n x| ≤ M) (hm : 0 ≤ M)
    (hJ : Tendsto (fun p : ℝ × ι => resEnergy (m p.2) (A p.2) (F p.2) p.1)
      (shortTime l) (𝓝 C))
    (he : ∀ᶠ j in a, ∀ᶠ n in l,
      pair (m n) (q n - Y j n) (A n (q n - Y j n)) ≤ B)
    (he' : ∀ᶠ j in a, ∀ᶠ n in l, ∑ z, m n z * |q n z - Y j n z| ≤ δ j)
    (hd : Tendsto δ a (𝓝 0))
    (ha : ∀ j, Tendsto (resPair m A F (Y j)) (shortTime l) (𝓝 (v j)))
    (hv : Tendsto v a (𝓝 x)) :
    Tendsto (resPair m A F q) (shortTime l) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ep : 0 < ε/4 := by positivity
  have hB : 0 < |B|+1 := by positivity
  have hρ : 0 < (ε/4)^2/2/(|B|+1) := by positivity
  obtain ⟨s,hs,hS⟩ := freeze_scale
    (J := fun t n => resEnergy (m n) (A n) (F n) t) hJ hρ
  have hr : (ε/4)^2/2/(|B|+1)*(|B|+1) < (ε/4)^2 := by
    rw [div_mul_cancel₀ _ hB.ne']
    exact half_lt_self (by positivity)
  have hl := hd.const_mul (2*M/s)
  rw [mul_zero] at hl
  obtain ⟨j,hb,hj,hl',hx⟩ :=
    (he.and (he'.and ((hl.eventually (gt_mem_nhds ep)).and (Metric.tendsto_nhds.mp hv _ ep)))).exists
  filter_upwards [hS,shortTime.size.eventually h,shortTime.size.eventually hf,
    shortTime.size.eventually hb,shortTime.size.eventually hj,
    Metric.tendsto_nhds.mp (ha j) _ ep] with p hp ht hf' hb' hj' hy
  have hu := ht.freeze_l1 hp.1 hp.2.1 hs hf' (q p.2 - Y j p.2) hp.2.2
    (hb'.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) hr ep
  have hu' := hu.trans_le (add_le_add_right
    ((mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 2*M/s)).trans hl'.le) (ε/4))
  rw [map_sub,pair_sub,abs_lt] at hu'
  rw [Real.dist_eq,abs_lt] at hx hy ⊢
  unfold resPair at hy ⊢
  constructor <;> linarith only [hu',hx,hy]

end AlternatingHeight.Heat

end

noncomputable section
/-! Calculus of bounded labels and equivalence in mass. The families
may live on the original size filter or the short-time filter. -/

open Filter
open scoped Topology Classical

namespace AlternatingHeight.Heat

variable {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ n, Fintype (T n)]
    {m : ∀ n, T n → ℝ} {A : ∀ n, Module.End ℝ (T n → ℝ)}
    {w : ∀ n, T n → T n → ℝ} {b F G H J : ∀ n, T n → ℝ}
    (hl : ∀ᶠ n in l, Links (m n) (A n) (w n) (b n))

abbrev liftLabel {B : ι → Type*} (q : ∀ n, B n) (p : ℝ × ι) := q p.2

structure LabelBound (l : Filter ι) (m : ∀ n, T n → ℝ)
    (A : ∀ n, Module.End ℝ (T n → ℝ)) (F : ∀ n, T n → ℝ) : Prop where
  sup : ∃ M, ∀ᶠ n in l, ∀ x, |F n x| ≤ M
  energy : ∃ B, ∀ᶠ n in l, pair (m n) (F n) (A n (F n)) ≤ B

def MassClose (l : Filter ι) (m : ∀ n, T n → ℝ) (F G : ∀ n, T n → ℝ) :=
  Tendsto (fun n => pair (m n) (F n - G n) (F n - G n)) l (𝓝 0)

theorem LabelBound.lift (h : LabelBound l m A F) :
    LabelBound (shortTime l) (liftLabel m) (liftLabel A) (liftLabel F) := by
  obtain ⟨M,hM⟩ := h.sup
  obtain ⟨B,hB⟩ := h.energy
  exact ⟨⟨M,shortTime.size.eventually hM⟩,⟨B,shortTime.size.eventually hB⟩⟩

theorem MassClose.lift (h : MassClose l m F G) :
    MassClose (shortTime l) (liftLabel m) (liftLabel F) (liftLabel G) :=
  by unfold MassClose at h; exact h.comp shortTime.size

theorem MassClose.refl (m F : ∀ n, T n → ℝ) : MassClose l m F F := by
  simp [MassClose,pair]
  exact tendsto_const_nhds

theorem MassClose.symm (h : MassClose l m F G) : MassClose l m G F := by
  apply Tendsto.congr _ h
  intro n
  simp only [pair_sub_left,pair_sub]
  ring

include hl

theorem LabelBound.mul (h : LabelBound l m A F) (k : LabelBound l m A G) :
    LabelBound l m A (F*G) := by
  obtain ⟨M,hM⟩ := h.sup
  obtain ⟨N,hN⟩ := k.sup
  obtain ⟨B,hB⟩ := h.energy
  obtain ⟨C,hC⟩ := k.energy
  refine ⟨⟨M*N,?_⟩,⟨2*(N^2*B + M^2*C),?_⟩⟩
  · filter_upwards [hM,hN] with n hm hn x
    rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hm _) (hn _) (abs_nonneg _) ((abs_nonneg _).trans (hm x))
  filter_upwards [hl,hM,hN,hB,hC] with n hi hm hn hb hc
  exact (hi.mul_energy hm hn).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hc (sq_nonneg _))) (by norm_num))

theorem LabelBound.smooth (h : LabelBound l m A F) :
    LabelBound (shortTime l) (liftLabel m) (liftLabel A) (smoothed A F) := by
  obtain ⟨M,hM⟩ := h.sup
  obtain ⟨B,hB⟩ := h.energy
  refine ⟨⟨M,?_⟩,⟨B,?_⟩⟩
  · filter_upwards [shortTime.pos,shortTime.size.eventually hl,shortTime.size.eventually hM]
      with p ht hi hm
    exact hi.reversible.res_bound ht.le hm
  filter_upwards [shortTime.pos,shortTime.size.eventually hl,shortTime.size.eventually hB]
    with p ht hi hb
  exact (hi.reversible.energy_le ht.le _).trans hb

theorem LabelBound.close (h : LabelBound l m A F) :
    MassClose (shortTime l) (liftLabel m) (smoothed A F) (liftLabel F) := by
  obtain ⟨B,hB⟩ := h.energy
  have h0 := (shortTime.zero (l := l)).mul_const B
  rw [zero_mul] at h0
  apply MassClose.symm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · exact (shortTime.size.eventually hl).mono fun _ hi => hi.reversible.sq_nonneg _
  filter_upwards [shortTime.pos,shortTime.size.eventually hl,shortTime.size.eventually hB]
    with p ht hi hb
  exact (hi.reversible.res_close ht.le _).trans (mul_le_mul_of_nonneg_left hb ht.le)

theorem MassClose.trans (h : MassClose l m F G) (k : MassClose l m G H) :
    MassClose l m F H := by
  have h0 := (Tendsto.add h k).const_mul 2
  rw [add_zero,mul_zero] at h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · exact hl.mono fun _ hi => hi.reversible.sq_nonneg _
  filter_upwards [hl] with n hi
  have h1 := hi.reversible.sq_nonneg ((F n - G n) - (G n - H n))
  simp only [pair_sub_left,pair_sub] at h1 ⊢
  linarith only [h1]

theorem MassClose.mul_const (h : MassClose l m F G) (k : LabelBound l m A H) :
    MassClose l m (F*H) (G*H) := by
  obtain ⟨M,hM⟩ := k.sup
  have h0 := Tendsto.const_mul (M^2) h
  rw [mul_zero] at h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · exact hl.mono fun _ hi => hi.reversible.sq_nonneg _
  filter_upwards [hl,hM] with n hi hm
  simp only [Pi.mul_apply,← sub_mul]
  exact mul_l2 (fun x => (hi.mass_pos x).le) hm _

theorem MassClose.mul (h : MassClose l m F G) (k : MassClose l m H J)
    (hg : LabelBound l m A G) (hh : LabelBound l m A H) :
    MassClose l m (F*H) (G*J) := by
  apply (h.mul_const hl hh).trans hl
  rw [mul_comm G H,mul_comm G J]
  exact k.mul_const hl hg

theorem MassClose.replace {M C a : ℝ}
    {Y Z : ∀ p : ℝ × ι, T p.2 → ℝ}
    (hf : ∀ᶠ n in l, pair (m n) (F n) (F n) ≤ M)
    (he : EnergyLimit (shortTime l) (liftLabel m) (liftLabel A) (smoothed A F) C)
    (h : MassClose (shortTime l) (liftLabel m) Z Y)
    (hy : LabelBound (shortTime l) (liftLabel m) (liftLabel A) Y)
    (hz : LabelBound (shortTime l) (liftLabel m) (liftLabel A) Z)
    (ha : Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed A F p) (A p.2 (Y p)))
      (shortTime l) (𝓝 a)) :
    Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed A F p) (A p.2 (Z p)))
      (shortTime l) (𝓝 a) := by
  obtain ⟨B,hB⟩ := hz.energy
  obtain ⟨D,hD⟩ := hy.energy
  apply tendsto_frozen_test (B := 2*(B+D)) hl hf he Y Z h _ ha
  filter_upwards [shortTime.size.eventually hl,hB,hD] with p hi hb hd
  exact (hi.reversible.sub_energy_le _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hb hd) (by norm_num))

end AlternatingHeight.Heat

end

noncomputable section
/-! Limit of the link determinant estimate in the continuum variables.
All matrices are multiplied directly on a finite coordinate basis. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective

variable {D : Type*} [Fintype D]

section Pointwise
variable (M : D → D → ℝ) (u v w : D → ℝ)

theorem dot_add (r s : ℝ) :
    dot M (r • u + s • v) w = r * dot M u w + s * dot M v w := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_sub (r s : ℝ) :
    dot M (r • u - s • v) w = r * dot M u w - s * dot M v w := by
  simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_add_right (r s : ℝ) :
    dot M u (r • v + s • w) = r * dot M u v + s * dot M u w := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_sub_right (r s : ℝ) :
    dot M u (r • v - s • w) = r * dot M u v - s * dot M u w := by
  simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {f g h k : X → ℝ} (e : Basis D ℝ X)

omit [Fintype D] in
theorem grad_prod (hf : Test Ω f) (hg : Test Ω g) (x : X) :
    grad e (f*g) x = f x • grad e g x + g x • grad e f x :=
  funext (grad_mul e hf.1 hg.1 x)

omit [Fintype D] in
theorem wedge_eq (f g : X → ℝ) (x : X) :
    wedge e f g x = g x • grad e f x - f x • grad e g x := rfl

def prodField (u : X → ℝ) (V : X → D → ℝ) (g : X → ℝ) (x : X) :=
  u x • grad e g x + g x • V x

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : X → D → D → ℝ} {C : ℝ} {u : X → ℝ} {V : X → D → ℝ}

omit [Fintype D] [IsFiniteMeasure μ] in
theorem prodField_mem (hu : MemLp u 2 μ) (hv : Fields μ V) (hg : Test Ω g) :
    Fields μ (prodField e u V g) := by
  intro i
  have h := hg.grad e i
  have h1 := h.1.continuous.memLp_top_of_hasCompactSupport h.2.1 μ
  have h2 := hg.1.continuous.memLp_top_of_hasCompactSupport hg.2.1 μ
  exact (hu.mul h1).add (h2.mul (hv i))

theorem Coeff.test_eq (ha : Coeff μ A C) (hu : MemLp u 2 μ) (hv : Fields μ V)
    (hf : Test Ω f) (hg : Test Ω g) :
    integralForm μ A (grad e f) (prodField e u V g) -
    integralForm μ A (grad e g) (prodField e u V f) =
    integralForm μ A (wedge e f g) V := by
  unfold integralForm
  rw [← integral_sub (ha.integ (hf.fields e) (prodField_mem e hu hv hg))
    (ha.integ (hg.fields e) (prodField_mem e hu hv hf))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [prodField,wedge_eq,dot_add_right,dot_sub]
  rw [dot_symm (ha.symm x) (grad e g x) (grad e f x)]
  ring

theorem Coeff.gram_eq (ha : Coeff μ A C)
    (hf : Test Ω f) (hg : Test Ω g) (hh : Test Ω h) (hk : Test Ω k) :
    mixed e μ A (f*k) (g*h) - mixed e μ A (f*h) (g*k) =
    integralForm μ A (wedge e f g) (wedge e h k) := by
  change integralForm μ A (grad e (f*k)) (grad e (g*h)) -
    integralForm μ A (grad e (f*h)) (grad e (g*k)) = _
  unfold integralForm
  rw [← integral_sub (ha.integ ((hf.mul hk.1).fields e) ((hg.mul hh.1).fields e))
    (ha.integ ((hf.mul hh.1).fields e) ((hg.mul hk.1).fields e))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [grad_prod e hf hk,grad_prod e hf hh,grad_prod e hg hh,grad_prod e hg hk,
    wedge_eq,dot_add,dot_add_right,dot_sub,dot_sub_right]
  rw [dot_symm (ha.symm x) (grad e k x) (grad e g x),
    dot_symm (ha.symm x) (grad e h x) (grad e g x),
    dot_symm (ha.symm x) (grad e k x) (grad e h x)]
  ring

def DualBound (μ : Measure X) (Ω : Set X) (A : X → D → D → ℝ) (V : X → D → ℝ) (B : ℝ) :=
  ∀ W, VectorTest Ω W → 2 * integralForm μ A W V - integralForm μ A W W ≤ B

variable [FiniteDimensional ℝ X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → Type*} [∀ n, Fintype (T n)]
    {m : ∀ n, T n → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)}
    {w : ∀ n, T n → T n → ℝ} {b q : ∀ n, T n → ℝ} {B : ℝ} {R : ι → ℝ}
    {r : (X → ℝ) → ∀ n, T n → ℝ}

/-- The only limits needed are the mixed test against the product of a
label and a trial, and the energy pairing of two products of trials. -/
theorem det_dual (ho : IsOpen Ω) (ha : Coeff μ A C) (hu : MemLp u 2 μ)
    (hv : Fields μ V) (hl : ∀ᶠ n in l, Links (m n) (K n) (w n) (b n))
    (hd : ∀ᶠ n in l, pair (m n) (q n) (K n (q n)) ≤ R n) (hR : Tendsto R l (𝓝 B))
    (ht : ∀ f g, Test Ω f → Test Ω g →
      Tendsto (fun n => pair (m n) (r f n) (K n (q n * r g n))) l
        (𝓝 (integralForm μ A (grad e f) (prodField e u V g))))
    (hp : ∀ f g h k, Test Ω f → Test Ω g → Test Ω h → Test Ω k →
      Tendsto (fun n => pair (m n) (r f n * r g n) (K n (r h n * r k n))) l
        (𝓝 (mixed e μ A (f*g) (h*k)))) :
    DualBound μ Ω A V B := by
  intro W hW
  obtain ⟨F,G,hF,hG,h⟩ := wedges_span e ho hW
  let Y := fun i => wedge e (F i) (G i)
  have he : W = ∑ i, Y i := funext fun x => by rw [Finset.sum_apply]; exact (h x).symm
  have hY (i : D ⊕ D) : Fields μ (Y i) := (wedge_test e (hF i) (hG i)).mem
  rw [he,ha.sum_left Y hY hv,ha.sum_quad Y hY]
  apply detTest_dual_limit hl univ q (fun n i => r (F i) n) (fun n i => r (G i) n) hd hR
  apply Tendsto.sub
  · apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro i _
    rw [show Y i = wedge e (F i) (G i) from rfl,← ha.test_eq e hu hv (hF i) (hG i)]
    exact (ht _ _ (hF i) (hG i)).sub (ht _ _ (hG i) (hF i))
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  dsimp only [Y]
  rw [← ha.gram_eq e (hF i) (hG i) (hF j) (hG j)]
  exact (hp _ _ _ _ (hF i) (hG j) (hG i) (hF j)).sub
    (hp _ _ _ _ (hF i) (hF j) (hG i) (hG j))

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! The strong product rule for resolvent trials. On the input side
only equivalence in mass is required. The cubic test then gives
equivalence in the full energy, including killing terms. -/

open Finset Filter MeasureTheory Module
open scoped Topology Classical

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [Fintype D] {μ : Measure X} {Ω : Set X} {f g h k : X → ℝ}
    {e : Basis D ℝ X} {A : X → D → D → ℝ}

theorem mixed_cubic (e : Basis D ℝ X) (μ : Measure X) (A : X → D → D → ℝ)
    (hf : Test Ω f) : 4/3 * mixed e μ A f (f*f*f) = mixed e μ A (f*f) (f*f) := by
  unfold mixed
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [grad_mul (f := f*f) e (hf.1.mul hf.1) hf.1,grad_mul e hf.1 hf.1,Pi.mul_apply,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ n, Fintype (T n)]
    {m : ∀ n, T n → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)}
    {w : ∀ n, T n → T n → ℝ} {b : ∀ n, T n → ℝ}
    {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)}

structure TrialLabels (e : Basis D ℝ X) (μ : Measure X) (Ω : Set X)
    (A : X → D → D → ℝ) (l : Filter ι) (m : ∀ n, T n → ℝ)
    (K : ∀ n, Module.End ℝ (T n → ℝ)) (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)) : Prop where
  bound : ∀ f, Test Ω f → LabelBound l m K (v f)
  mass : ∀ f, Test Ω f → ∃ B, ∀ᶠ n in l, pair (m n) (v f n) (v f n) ≤ B
  prod : ∀ f g, Test Ω f → Test Ω g → MassClose l m (v f * v g) (v (f*g))
  both : ∀ f g, Test Ω f → Test Ω g →
    Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed K (v f) p)
      (K p.2 (smoothed K (v g) p))) (shortTime l) (𝓝 (mixed e μ A f g))

namespace TrialLabels

variable (R : TrialLabels e μ Ω A l m K v)
    (hl : ∀ᶠ n in l, Links (m n) (K n) (w n) (b n))

include R hl

theorem test (hf : Test Ω f) (hg : Test Ω g) {Y : ∀ p : ℝ × ι, T p.2 → ℝ}
    (hy : LabelBound (shortTime l) (liftLabel m) (liftLabel K) Y)
    (hd : MassClose (shortTime l) (liftLabel m) Y (liftLabel (v g))) :
    Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed K (v f) p) (K p.2 (Y p)))
      (shortTime l) (𝓝 (mixed e μ A f g)) := by
  obtain ⟨_,hm⟩ := R.mass _ hf
  have hx := hd.trans (shortTime.size.eventually hl) (((R.bound _ hg).close hl).symm)
  exact hx.replace hl hm (R.both _ _ hf hf) ((R.bound _ hg).smooth hl) hy (R.both _ _ hf hg)

theorem square (hf : Test Ω f) :
    EnergyLimit (shortTime l) (liftLabel m) (liftLabel K)
      (fun p => smoothed K (v f) p * smoothed K (v f) p - smoothed K (v (f*f)) p) 0 := by
  have hff := hf.mul hf.1
  have hl' : ∀ᶠ p in shortTime l, Links (liftLabel m p) (liftLabel K p)
      (liftLabel w p) (liftLabel b p) := shortTime.size.eventually hl
  have hb := (R.bound _ hf).smooth hl
  have hb₂ := hb.mul hl' hb
  have hc := (R.bound _ hf).close hl
  have hc₂ := (hc.mul hl' hc (R.bound _ hf).lift hb).trans hl' (R.prod _ _ hf hf).lift
  have hc₃ := (hc₂.mul hl' hc (R.bound _ hff).lift hb).trans hl' (R.prod _ _ hff hf).lift
  apply tendsto_square_defect hl' (smoothed K (v f)) (smoothed K (v (f*f))) _
    (R.test hl hff hff hb₂ hc₂) (R.both _ _ hff hff)
  have ht := (R.test hl hf (hff.mul hf.1) (hb₂.mul hl' hb) hc₃).const_mul (4/3)
  rw [mixed_cubic e μ A hf] at ht
  apply ht.congr
  intro p
  have he : (fun x => 4 / 3 * smoothed K (v f) p x ^ 3) =
      (4 / 3 : ℝ) • (smoothed K (v f) p * smoothed K (v f) p * smoothed K (v f) p) := by
    ext x
    simp [pow_succ]
  rw [he,map_smul,pair_smul]
  rfl

theorem product (hf : Test Ω f) (hg : Test Ω g) :
    EnergyLimit (shortTime l) (liftLabel m) (liftLabel K)
      (fun p => smoothed K (v f) p * smoothed K (v g) p - smoothed K (v (f*g)) p) 0 := by
  apply tendsto_product_defect (shortTime.size.eventually hl)
    (smoothed K (v f)) (smoothed K (v g)) (smoothed K (v ((f+g)*(f+g))))
    (smoothed K (v ((f-g)*(f-g)))) (smoothed K (v (f*g)))
  · have he : (f+g)*(f+g) - (f-g)*(f-g) = (4:ℝ) • (f*g) := by
      ext x
      simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    filter_upwards with p
    simp only [smoothed,← map_sub,← Pi.sub_apply,he,map_smul,Pi.smul_apply]
  · simpa only [smoothed,map_add,Pi.add_apply] using R.square hl (hf.add hg)
  simpa only [smoothed,map_sub,Pi.sub_apply] using R.square hl (hf.sub hg)

theorem gram (hf : Test Ω f) (hg : Test Ω g) (hh : Test Ω h) (hk : Test Ω k) :
    Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed K (v f) p * smoothed K (v g) p)
      (K p.2 (smoothed K (v h) p * smoothed K (v k) p)))
      (shortTime l) (𝓝 (mixed e μ A (f*g) (h*k))) := by
  obtain ⟨_,h1⟩ := ((R.bound _ (hf.mul hg.1)).smooth hl).energy
  obtain ⟨_,h2⟩ := ((R.bound _ (hh.mul hk.1)).smooth hl).energy
  exact tendsto_energy_pair (shortTime.size.eventually hl)
    (smoothed K (v f) * smoothed K (v g)) (smoothed K (v h) * smoothed K (v k))
    (smoothed K (v (f*g))) (smoothed K (v (h*k)))
    (R.product hl hf hg) (R.product hl hh hk) h1 h2 (R.both _ _ (hf.mul hg.1) (hh.mul hk.1))

end TrialLabels
end AlternatingHeight.Heat.Effective
