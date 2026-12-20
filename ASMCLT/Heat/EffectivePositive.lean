module

public import ASMCLT.Heat.HeatFlow
public import ASMCLT.Heat.EnergyProduct
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

noncomputable section
/-! Endpoint averages and the discrete product rule with the normalizations
of the scaled gradient and divergence. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Network

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  (G : Network V E) {b : ℝ} (c : ℝ)

def bar (F : V → ℝ) (e : E) := (F (G.src e) + F (G.dst e)) / 2

/-- Incident mass, half at each endpoint. -/
def read (q : E → ℝ) (x : V) :=
  ∑ e, ((if G.src e = x then G.mass e else 0) +
    (if G.dst e = x then G.mass e else 0)) * q e / 2

def direction (q : E → ℝ) (H : V → ℝ) := G.read (q * G.d H)

omit [Fintype E] in
theorem sum_ends (F : V → ℝ) (q : E → ℝ) (e : E) :
    (∑ x, F x * (((if G.src e = x then G.mass e else 0) +
      (if G.dst e = x then G.mass e else 0)) * q e / 2)) =
      G.mass e * (G.bar F e * q e) := by
  simp [bar, div_eq_mul_inv, add_mul, mul_add, mul_ite, ite_mul, sum_add_distrib]
  ring

theorem read_pair (F : V → ℝ) (q : E → ℝ) :
    pair (fun _ => c) F (G.read q) = c * pair G.mass (G.bar F) q := by
  simp only [pair, read, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => G.sum_ends F q e

omit [Fintype V] [Fintype E] in
theorem D_mul (b : ℝ) (F H : V → ℝ) :
    G.D b (H * F) = G.D b F * G.bar H + G.D b H * G.bar F := by
  funext e
  simp only [Pi.add_apply, Pi.mul_apply, D_apply, d, bar]
  ring

theorem adjoint_scaled (hb : b ≠ 0) (F : V → ℝ) (q : E → ℝ) :
    pair ((c / b) • G.mass) (G.D b F) q = pair (fun _ => c) F (G.div q) := by
  rw [pair_scale, G.D_adjoint, ← mul_assoc, div_mul_cancel₀ _ hb]
  simp [pair, mul_sum]

theorem direction_pair (hb : b ≠ 0) (F H : V → ℝ) (q : E → ℝ) :
    pair (fun _ => c) F (G.direction q H) =
      pair ((c / b) • G.mass) (G.D b H) (q * G.bar F) := by
  rw [direction, G.read_pair, pair_scale, pair, pair, mul_sum, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.mul_apply, D_apply]
  field_simp

/-- Formula (5), valid for arbitrary board and mark fields. -/
theorem product_rule (hb : b ≠ 0) (F H : V → ℝ) (q : E → ℝ) :
    pair ((c / b) • G.mass) (G.D b F) (q * G.bar H) =
      pair (fun _ => c) (H * F) (G.div q) - pair (fun _ => c) F (G.direction q H) := by
  rw [← G.adjoint_scaled c hb, G.D_mul, G.direction_pair c hb, eq_sub_iff_add_eq]
  unfold pair
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => by simp only [Pi.mul_apply, Pi.add_apply]; ring

theorem dirichlet_pair (hb : b ≠ 0) (F H : V → ℝ) :
    pair (fun _ => c) F (G.A b H) = pair ((c / b) • G.mass) (G.D b F) (G.D b H) := by
  rw [G.adjoint_scaled c hb, G.div_D]

end AlternatingHeight.Heat.Network

end

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat

section
/-! The projection on slow observables. For the first term in the product
rule, a resolvent commutator avoids cutting off either spatial test. -/

variable {E : Type*} [Fintype E] {μ : E → ℝ} {A : Module.End ℝ (E → ℝ)} {s t : ℝ}

namespace Reversible

variable (h : Reversible μ A)
include h

theorem scale {c : ℝ} (hc : 0 < c) : Reversible (c • μ) A where
  mass_pos x := mul_pos hc (h.mass_pos x)
  symm f g := by rw [pair_scale, pair_scale, h.symm]
  psd f := by rw [pair_scale]; exact mul_nonneg hc.le (h.psd f)
  maximum := h.maximum

theorem energy_drop (hs : 0 ≤ s) (hst : s ≤ t) (F : E → ℝ) :
    (t - s) * pair μ (res A t F) (A (res A t F)) ≤
      pair μ F (res A s F) - pair μ F (res A t F) := by
  linarith only [h.trial hs F (res A t F), h.dissipation (hs.trans hst) F,
    h.sq_nonneg (res A t F - res A s F), mul_nonneg hs (h.psd (res A t F - res A s F))]

end Reversible

namespace Network

variable {V I : Type} [Fintype V] [Fintype I] (G : Network V I) {b c : ℝ}

theorem A_prob (hb : 0 < b) (hc : 0 < c) : Reversible (fun _ => c) (G.A b) := by
  rw [show (fun _ : V => c) = c • (fun _ => (1:ℝ)) by ext; simp]
  exact (G.A_reversible b hb).scale hc

end Network

private def kernel (μ : E → ℝ) (A : Module.End ℝ (E → ℝ)) (t : ℝ) (p : E × E) :=
  μ p.1 * res A t (Pi.single p.2 1) p.1

private theorem kernel_sum (μ : E → ℝ) (A : Module.End ℝ (E → ℝ)) (t : ℝ)
    (F G : E → ℝ) :
    ∑ p, kernel μ A t p * (F p.1 * G p.2) = pair μ F (res A t G) := by
  have eq : (∑ y, G y • (Pi.single y (1 : ℝ))) = G := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg (res A t) eq
  rw [Fintype.sum_prod_type, pair, ← h]
  refine sum_congr rfl fun x _ => ?_
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => by unfold kernel; ring

namespace Reversible

variable (h : Reversible μ A)
include h

private theorem kernel_nonneg (ht : 0 ≤ t) (p : E × E) : 0 ≤ kernel μ A t p := by
  apply mul_nonneg (h.mass_pos _).le
  apply h.res_nonneg ht _ p.1
  intro z
  simp only [Pi.single_apply, Pi.zero_apply]
  split <;> norm_num

private theorem kernel_fst (ht : 0 ≤ t) {F : E → ℝ} (hf : 0 ≤ F) :
    ∑ p, kernel μ A t p * F p.1 ≤ ∑ x, μ x * F x := by
  have H := kernel_sum μ A t F 1
  simp only [Pi.one_apply, mul_one] at H
  rw [H, pair]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (hf x) (h.res_le_const ht zero_le_one (fun _ => le_rfl) x))
      (h.mass_pos x).le

private theorem kernel_snd (ht : 0 ≤ t) {F : E → ℝ} (hf : 0 ≤ F) :
    ∑ p, kernel μ A t p * F p.2 ≤ ∑ x, μ x * F x := by
  have H := kernel_sum μ A t 1 F
  simp only [Pi.one_apply, one_mul, pair] at H
  rw [H]
  exact h.res_mass_le ht hf

private theorem kernel_cost (ht : 0 ≤ t) (H : E → ℝ) :
    ∑ p, kernel μ A t p * (H p.1 - H p.2)^2 ≤ 2 * (t * pair μ H (A H)) := by
  have hf : 0 ≤ (fun x => H x * H x) := fun x => mul_self_nonneg _
  have he : (∑ p, kernel μ A t p * (H p.1 - H p.2)^2) =
      (∑ p, kernel μ A t p * (H p.1 * H p.1)) + (∑ p, kernel μ A t p * (H p.2 * H p.2)) -
      2 * pair μ H (res A t H) := by
    rw [← kernel_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  have hd := h.res_drop ht H
  change (∑ x, μ x * (H x * H x)) - pair μ H (res A t H) ≤ _ at hd
  linarith only [hd, h.kernel_fst ht hf, h.kernel_snd ht hf]

private theorem kernel_four (ht : 0 ≤ t) (F G : E → ℝ) :
    ∑ p, kernel μ A t p * (F p.2 * G p.1)^2 ≤
      ((∑ x, μ x * F x ^ 4) + ∑ x, μ x * G x ^ 4) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (add_le_add (h.kernel_snd ht (F := fun x => F x ^ 4)
    (fun x => show 0 ≤ F x ^ 4 by positivity))
    (h.kernel_fst ht (F := fun x => G x ^ 4) (fun x => show 0 ≤ G x ^ 4 by positivity)))
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  linarith only [mul_nonneg (h.kernel_nonneg ht p) (_root_.sq_nonneg (F p.2 ^ 2 - G p.1 ^ 2))]

/-- Moving a bounded-energy factor across a resolvent costs order
square root of time, uniformly over pairs of fourth-moment tests. -/
theorem commutator_sq (ht : 0 ≤ t) (H F G : E → ℝ) :
    (pair μ (H * res A t F) G - pair μ (H * F) (res A t G)) ^ 2 ≤
      t * pair μ H (A H) * ((∑ x, μ x * F x ^ 4) + ∑ x, μ x * G x ^ 4) := by
  let u := fun p : E × E => H p.1 - H p.2
  let v := fun p : E × E => F p.2 * G p.1
  have he : pair μ (H * res A t F) G - pair μ (H * F) (res A t G) =
      pair (kernel μ A t) u v := by
    have e : pair μ (H * res A t F) G = pair μ (H * G) (res A t F) :=
      sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
    rw [e, h.res_symm ht (H * F), pair_comm μ _ G, ← kernel_sum, ← kernel_sum,
      ← sum_sub_distrib, pair]
    exact sum_congr rfl fun p _ => by simp only [u,v,Pi.mul_apply]; ring
  rw [he]
  have hc : pair (kernel μ A t) u u ≤ 2 * (t * pair μ H (A H)) := by
    simpa only [u, pair, sq] using h.kernel_cost ht H
  have hm : pair (kernel μ A t) v v ≤
      ((∑ x, μ x * F x ^ 4) + ∑ x, μ x * G x ^ 4) / 2 := by
    simpa only [v, pair, sq] using h.kernel_four ht F G
  apply (pair_sq_le (h.kernel_nonneg ht) u v).trans
  apply (mul_le_mul hc hm (pair_nonneg (h.kernel_nonneg ht) v)
    ((pair_nonneg (h.kernel_nonneg ht) u).trans hc)).trans
  exact le_of_eq (by ring)

theorem project_sq (ht : 0 ≤ t) (F G : E → ℝ) :
    (pair μ F G - pair μ F (res A t G))^2 ≤
      t * pair μ F (A F) * pair μ G G := by
  rw [h.res_symm ht, ← pair_sub_left]
  exact (pair_sq_le (fun x => (h.mass_pos x).le) _ _).trans
    (mul_le_mul_of_nonneg_right (h.res_close ht F) (h.sq_nonneg G))

end Reversible

theorem pair_mul_swap (μ H F G : E → ℝ) :
    pair μ (H * F) G = pair μ (H * G) F :=
  sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring

theorem pair_mul_le {H : E → ℝ} {C : ℝ} (hm : ∀ x, 0 ≤ μ x) (hH : ∀ x, |H x| ≤ C)
    (G : E → ℝ) : pair μ (H * G) (H * G) ≤ C ^ 2 * pair μ G G := by
  rw [pair, pair, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Pi.mul_apply, ← sq, mul_pow, mul_left_comm (C^2), ← sq (G x)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hH x).trans (le_abs_self _)))
      (sq_nonneg _)) (hm x)

theorem Reversible.product_project_sq (h : Reversible μ A) (ht : 0 ≤ t)
    {H F G : E → ℝ} {C B Q L : ℝ}
    (hH : ∀ x, |H x| ≤ C) (hE : pair μ H (A H) ≤ B)
    (hQ : pair μ G G ≤ Q) (hL : (∑ x, μ x * F x ^ 4) + (∑ x, μ x * G x ^ 4) ≤ L) :
    (pair μ (H * F) G - pair μ (H * F) (res A t G)) ^ 2 ≤
      2 * (t * pair μ F (A F) * (C ^ 2 * Q) + t * B * L) := by
  have he := h.psd H
  have hf := h.psd F
  have hm x := (h.mass_pos x).le
  have hm' := (pair_mul_le hm hH G).trans (mul_le_mul_of_nonneg_left hQ (_root_.sq_nonneg _))
  have hs := (h.project_sq ht F (H * G)).trans
    (mul_le_mul_of_nonneg_left hm' (mul_nonneg ht hf))
  rw [h.res_symm ht F, pair_comm μ F, pair_comm μ (res A t F),
    pair_mul_swap μ H G, pair_mul_swap μ H G] at hs
  have hc := (h.commutator_sq ht H F G).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hE ht) hL
    (add_nonneg (sum_nonneg fun x _ => mul_nonneg (hm x) (by positivity))
      (sum_nonneg fun x _ => mul_nonneg (hm x) (by positivity))) (mul_nonneg ht (he.trans hE)))
  linarith only [hs,hc,_root_.sq_nonneg (pair μ (H * F) G - 2 * pair μ (H * res A t F) G +
    pair μ (H * F) (res A t G))]
end

section
/-! The size limit precedes the short time limit. None of the finite
spaces, probability weights or operators need to stay fixed. -/

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι}

abbrev shortTime (l : Filter ι) := (𝓝[>] (0 : ℝ)).curry l

theorem shortTime.pos : ∀ᶠ p in shortTime l, 0 < p.1 := by
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Eventually.of_forall fun _ => ht

theorem shortTime.size : Tendsto Prod.snd (shortTime l) l :=
  tendsto_snd.mono_left curry_le_prod

theorem shortTime.time : Tendsto Prod.fst (shortTime l) (𝓝[>] (0:ℝ)) :=
  tendsto_fst.mono_left curry_le_prod

theorem shortTime.zero : Tendsto Prod.fst (shortTime l) (𝓝 (0:ℝ)) :=
  time.mono_right nhdsWithin_le_nhds

theorem shortTime.limit {f : ℝ → ι → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 x)) (hf : ∀ t, 0 < t → Tendsto (f t) l (𝓝 (g t))) :
    Tendsto (fun p => f p.1 p.2) (shortTime l) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hg _ (half_pos hε)] with t ht hd
  filter_upwards [Metric.tendsto_nhds.mp (hf t ht) _ (half_pos hε)] with i hi
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hi hd).trans_eq (add_halves _))

theorem bounded_ultralimit {a b : ℝ} {f : ι → ℝ}
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Set.Icc a b) :
    Tendsto f (U : Filter ι) (𝓝 (limUnder (U : Filter ι) f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f)
    (show Set.Icc a b ∈ U.map f from hf)
  exact ⟨x,hx⟩

theorem zero_of_sq_le {u v : ι → ℝ} (hv : Tendsto v l (𝓝 0))
    (h : ∀ᶠ i in l, u i ^ 2 ≤ v i) : Tendsto u l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hv.eventually (gt_mem_nhds (pow_pos hε 2))] with i hi he
  rw [Real.dist_eq, sub_zero, ← Real.sqrt_sq_eq_abs, Real.sqrt_lt' hε]
  exact hi.trans_lt he

variable {V : ι → Type*} [∀ i, Fintype (V i)]
  {μ : ∀ i, V i → ℝ} {A : ∀ i, Module.End ℝ (V i → ℝ)} {F G H : ∀ i, V i → ℝ}
  {B C Q L : ℝ}

def selfMoment (μ : ∀ i, V i → ℝ) (A : ∀ i, Module.End ℝ (V i → ℝ))
    (F : ∀ i, V i → ℝ) (t : ℝ) (i : ι) := pair (μ i) (F i) (res (A i) t (F i))

/-- A common limit on all positive-time slices suffices. -/
theorem selfMoment_limit [l.NeBot] (h : ∀ᶠ i in l, Reversible (μ i) (A i))
    (hf : ∀ᶠ i in l, pair (μ i) (F i) (F i) ≤ B) {a : ℝ → ℝ}
    (ha : ∀ t, 0 < t → Tendsto (selfMoment μ A F t) l (𝓝 (a t))) :
    ∃ x : ℝ, Tendsto (fun p => selfMoment μ A F p.1 p.2) (shortTime l) (𝓝 x) := by
  have hm : AntitoneOn a (Set.Ioi 0) := by
    intro s hs t ht hst
    apply le_of_tendsto_of_tendsto (ha t ht) (ha s hs)
    exact h.mono fun i hi => hi.res_pair_anti (le_of_lt hs) hst (F i)
  have hb : BddAbove (a '' Set.Ioi 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    apply le_of_tendsto (ha t ht)
    exact (h.and hf).mono fun i hi => (hi.1.res_pair_le (le_of_lt ht) (F i)).trans hi.2
  exact ⟨_, shortTime.limit (hm.tendsto_nhdsGT hb) ha⟩

theorem selfMoment_ultra (h : ∀ᶠ i in (U : Filter ι), Reversible (μ i) (A i))
    (hf : ∀ᶠ i in (U : Filter ι), pair (μ i) (F i) (F i) ≤ B) :
    ∃ x : ℝ, Tendsto (fun p => selfMoment μ A F p.1 p.2)
      (shortTime (U : Filter ι)) (𝓝 x) := by
  apply selfMoment_limit h hf (a := fun t => limUnder (U : Filter ι) (selfMoment μ A F t))
  intro t ht
  apply bounded_ultralimit (a := 0) (b := B)
  exact (h.and hf).mono fun i hi =>
    ⟨hi.1.res_pair_nonneg ht.le _, (hi.1.res_pair_le ht.le _).trans hi.2⟩

theorem shortTime.half : Tendsto (fun p => (p.1 / 2, p.2)) (shortTime l) (shortTime l) := by
  have ht : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.mono_right
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).div_const 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact half_pos (show 0 < t from ht)
  intro s hs
  exact ht.eventually (mem_curry_iff.mp hs)

/-- The only property of the testing family needed for projection. -/
def Slow (l : Filter ι) (μ : ∀ i, V i → ℝ) (A : ∀ i, Module.End ℝ (V i → ℝ))
    (T : ∀ p : ℝ × ι, V p.2 → ℝ) : Prop :=
  Tendsto (fun p => p.1 * pair (μ p.2) (T p) (A p.2 (T p))) (shortTime l) (𝓝 0)

abbrev smoothed (A : ∀ i, Module.End ℝ (V i → ℝ))
    (F : ∀ i, V i → ℝ) (p : ℝ × ι) := res (A p.2) p.1 (F p.2)

theorem slow_res (h : ∀ᶠ i in l, Reversible (μ i) (A i)) {x : ℝ}
    (hlim : Tendsto (fun p => selfMoment μ A F p.1 p.2) (shortTime l) (𝓝 x)) :
    Slow l μ A (smoothed A F) := by
  have he := ((hlim.comp shortTime.half).sub hlim).const_mul 2
  rw [sub_self,mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact (shortTime.pos.and (shortTime.size.eventually h)).mono fun _ hp =>
      mul_nonneg hp.1.le (hp.2.psd _)
  filter_upwards [shortTime.pos,shortTime.size.eventually h] with p ht hi
  dsimp only [selfMoment, Function.comp_apply, smoothed]
  linarith only [hi.energy_drop (half_pos ht).le (half_le_self ht.le) (F p.2)]

namespace Slow

variable {T : ∀ p : ℝ × ι, V p.2 → ℝ} (ht : Slow l μ A T)
    (h : ∀ᶠ i in l, Reversible (μ i) (A i))

theorem of_energy (h : ∀ᶠ i in l, Reversible (μ i) (A i))
    (hE : ∀ᶠ p in shortTime l, pair (μ p.2) (T p) (A p.2 (T p)) ≤ B) :
    Slow l μ A T := by
  have he := (shortTime.zero (l := l)).mul_const B
  rw [zero_mul] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact (shortTime.pos.and (shortTime.size.eventually h)).mono fun _ hp =>
      mul_nonneg hp.1.le (hp.2.psd _)
  exact (shortTime.pos.and hE).mono fun _ hp => mul_le_mul_of_nonneg_left hp.2 hp.1.le

include ht h

theorem project (hg : ∀ᶠ i in l, pair (μ i) (G i) (G i) ≤ Q) :
    Tendsto (fun p : ℝ × ι => pair (μ p.2) (T p) (G p.2) -
      pair (μ p.2) (T p) (smoothed A G p)) (shortTime l) (𝓝 0) := by
  unfold Slow at ht
  have he := ht.mul_const Q
  rw [zero_mul] at he
  apply zero_of_sq_le he
  filter_upwards [shortTime.pos,shortTime.size.eventually h,shortTime.size.eventually hg]
    with p hp hi hg'
  exact (hi.project_sq hp.le (T p) (G p.2)).trans
    (mul_le_mul_of_nonneg_left hg' (mul_nonneg hp.le (hi.psd _)))

theorem product_project (hg : ∀ᶠ i in l, pair (μ i) (G i) (G i) ≤ Q)
    (hf : ∀ᶠ p in shortTime l,
      (∑ x, μ p.2 x * T p x ^ 4) + ∑ x, μ p.2 x * G p.2 x ^ 4 ≤ L)
    (hH : ∀ᶠ i in l, ∀ x, |H i x| ≤ C) (hE : ∀ᶠ i in l, pair (μ i) (H i) (A i (H i)) ≤ B) :
    Tendsto (fun p : ℝ × ι => pair (μ p.2) (H p.2 * T p) (G p.2) -
      pair (μ p.2) (H p.2 * T p) (smoothed A G p)) (shortTime l) (𝓝 0) := by
  unfold Slow at ht
  have he := ((ht.mul_const (C ^ 2 * Q)).add
    (((shortTime.zero (l := l)).mul_const B).mul_const L)).const_mul 2
  simp only [zero_mul,zero_add,mul_zero] at he
  apply zero_of_sq_le he
  filter_upwards [shortTime.pos, shortTime.size.eventually h, shortTime.size.eventually hg, hf,
    shortTime.size.eventually hH, shortTime.size.eventually hE] with p hp hi hq hl hc hb
  exact hi.product_project_sq hp.le hc hb hq hl

end Slow

/-- Fixed-time approximations in iterated L². The first time s may be
fixed before taking the second time to zero. -/
theorem res_cauchy (h : ∀ᶠ i in l, Reversible (μ i) (A i)) {a ε : ℝ}
    (hl : Tendsto (fun p => selfMoment μ A F p.1 p.2) (shortTime l) (𝓝 a)) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ p in shortTime l,
      let d := smoothed A F p - res (A p.2) s (F p.2)
      pair (μ p.2) d d < ε := by
  have hx := Metric.tendsto_nhds.mp hl _ (half_pos he)
  filter_upwards [self_mem_nhdsWithin,eventually_curry_iff.mp hx] with s hs hsmall
  have hs' : 0 < s := hs
  filter_upwards [shortTime.pos, shortTime.zero.eventually (gt_mem_nhds hs'), hx,
    shortTime.size.eventually hsmall, shortTime.size.eventually h] with p hp hps h1 h2 hi
  apply lt_of_le_of_lt (hi.res_compare hp.le (show p.1 ≤ s from le_of_lt hps) (F p.2))
  rw [Real.dist_eq, abs_lt] at h1 h2
  unfold selfMoment at h1 h2
  linarith only [h1.2,h2.1]

/-- Symmetry without convergence assumptions on either scalar moment. -/
theorem first_symm (h : ∀ᶠ i in l, Reversible (μ i) (A i))
    (hE : ∀ᶠ i in l, pair (μ i) (H i) (A i (H i)) ≤ B)
    (hL : ∀ᶠ i in l, (∑ x, μ i x * F i x ^ 4) + ∑ x, μ i x * G i x ^ 4 ≤ L) :
    Tendsto (fun p : ℝ × ι => pair (μ p.2) (H p.2 * smoothed A F p) (G p.2) -
      pair (μ p.2) (H p.2 * smoothed A G p) (F p.2)) (shortTime l) (𝓝 0) := by
  have he := ((shortTime.zero (l := l)).mul_const B).mul_const L
  simp only [zero_mul] at he
  apply zero_of_sq_le he
  filter_upwards [shortTime.pos, shortTime.size.eventually h, shortTime.size.eventually hE,
    shortTime.size.eventually hL] with p hp hi he' hl
  rw [pair_mul_swap _ _ (smoothed A G p)]
  have hm x := (hi.mass_pos x).le
  exact (hi.commutator_sq hp.le (H p.2) (F p.2) (G p.2)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left he' hp.le) hl
    (add_nonneg (sum_nonneg fun x _ => mul_nonneg (hm x) (by positivity))
      (sum_nonneg fun x _ => mul_nonneg (hm x) (by positivity)))
    (mul_nonneg hp.le ((hi.psd _).trans he')))

theorem first_project (h : ∀ᶠ i in l, Reversible (μ i) (A i)) {a : ℝ}
    (hlim : Tendsto (fun p => selfMoment μ A F p.1 p.2) (shortTime l) (𝓝 a))
    (hg : ∀ᶠ i in l, pair (μ i) (G i) (G i) ≤ Q)
    (hL : ∀ᶠ i in l, (∑ x, μ i x * F i x ^ 4) + ∑ x, μ i x * G i x ^ 4 ≤ L)
    (hH : ∀ᶠ i in l, ∀ x, |H i x| ≤ C) (hE : ∀ᶠ i in l, pair (μ i) (H i) (A i (H i)) ≤ B) :
    Tendsto (fun p : ℝ × ι => pair (μ p.2) (H p.2 * smoothed A F p) (G p.2) -
      pair (μ p.2) (H p.2 * smoothed A F p) (smoothed A G p)) (shortTime l) (𝓝 0) := by
  refine (slow_res h hlim).product_project h hg (L := L) ?_ hH hE
  filter_upwards [shortTime.pos,shortTime.size.eventually h,shortTime.size.eventually hL]
    with p hp hi hl
  exact le_trans (add_le_add_left (hi.res_four hp.le (F p.2)) _) hl

theorem res_pair_ultra (h : ∀ᶠ i in (U : Filter ι), Reversible (μ i) (A i))
    (hf : ∀ᶠ i in (U : Filter ι), pair (μ i) (F i) (F i) ≤ B)
    (hg : ∀ᶠ i in (U : Filter ι), pair (μ i) (G i) (G i) ≤ Q) :
    ∃ x : ℝ, Tendsto (fun p : ℝ × ι => pair (μ p.2) (G p.2) (smoothed A F p))
      (shortTime (U : Filter ι)) (𝓝 x) := by
  have hh : ∀ᶠ i in (U : Filter ι), pair (μ i) ((F + G) i) ((F + G) i) ≤ 2 * (B + Q) := by
    filter_upwards [h,hf,hg] with i hi h1 h2
    have h3 := hi.sq_nonneg (F i - G i)
    rw [pair_sub_left, pair_sub, pair_sub] at h3
    rw [Pi.add_apply, pair_add, pair_comm, pair_add, pair_comm _ (F i + G i) (G i), pair_add]
    linarith only [h1,h2,h3]
  obtain ⟨a,ha⟩ := selfMoment_ultra h hf
  obtain ⟨b,hb⟩ := selfMoment_ultra h hg
  obtain ⟨c,hc⟩ := selfMoment_ultra h hh
  refine ⟨_, ((((hc.sub ha).sub hb).div_const 2)).congr' ?_⟩
  filter_upwards [shortTime.pos,shortTime.size.eventually h] with p hp hi
  dsimp only [smoothed,selfMoment,Pi.add_apply]
  rw [map_add, pair_add]
  have hadd (v : V p.2 → ℝ) : pair (μ p.2) (F p.2 + G p.2) v =
      pair (μ p.2) (F p.2) v + pair (μ p.2) (G p.2) v := by
    rw [pair_comm, pair_add, pair_comm _ v, pair_comm _ v]
  rw [hadd, hadd, hi.res_symm hp.le (F p.2) (G p.2), pair_comm _ _ (G p.2)]
  ring

/-- The first product-rule term, its transpose, and the pairing with
the product of the two smoothed fields all have the same limit. -/
theorem first_limits {R : ℝ}
    (h : ∀ᶠ i in (U : Filter ι), Reversible (μ i) (A i))
    (hf : ∀ᶠ i in (U : Filter ι), pair (μ i) (F i) (F i) ≤ R)
    (hg : ∀ᶠ i in (U : Filter ι), pair (μ i) (G i) (G i) ≤ Q)
    (hL : ∀ᶠ i in (U : Filter ι), (∑ x, μ i x * F i x ^ 4) + ∑ x, μ i x * G i x ^ 4 ≤ L)
    (hH : ∀ᶠ i in (U : Filter ι), ∀ x, |H i x| ≤ C)
    (hE : ∀ᶠ i in (U : Filter ι), pair (μ i) (H i) (A i (H i)) ≤ B) :
    ∃ x : ℝ,
      Tendsto (fun p : ℝ × ι => pair (μ p.2) (H p.2 * smoothed A F p) (G p.2))
        (shortTime (U : Filter ι)) (𝓝 x) ∧
      Tendsto (fun p : ℝ × ι => pair (μ p.2) (H p.2 * smoothed A G p) (F p.2))
        (shortTime (U : Filter ι)) (𝓝 x) ∧
      Tendsto (fun p : ℝ × ι => pair (μ p.2) (H p.2 * smoothed A F p) (smoothed A G p))
        (shortTime (U : Filter ι)) (𝓝 x) := by
  have hHG : ∀ᶠ i in (U : Filter ι), pair (μ i) ((H * G) i) ((H * G) i) ≤ C ^ 2 * Q := by
    filter_upwards [h,hH,hg] with i hi hhi hgi
    exact (pair_mul_le (fun x => (hi.mass_pos x).le) hhi (G i)).trans
      (mul_le_mul_of_nonneg_left hgi (sq_nonneg _))
  obtain ⟨a,ha⟩ := selfMoment_ultra h hf
  obtain ⟨x,hx⟩ := res_pair_ultra h hf hHG
  have ht := hx.congr (fun p => pair_mul_swap (μ p.2) (H p.2) (G p.2) (smoothed A F p))
  refine ⟨x,ht,?_,?_⟩
  · simpa only [sub_zero, sub_sub_cancel] using ht.sub (first_symm h hE hL)
  · simpa only [sub_zero, sub_sub_cancel] using ht.sub (first_project h ha hg hL hH hE)
end

end AlternatingHeight.Heat

end

noncomputable section
/-! Weak compactness of bounded mesh densities on a finite-measure compact.
Use the same ultrafilter in every entry and every gradient test. -/

open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace AlternatingHeight.Heat.Effective

variable {ι : Type*} {U : Ultrafilter ι} {C : ℝ}

section Hilbert

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem weak_limit {f : ι → Y} (hf : ∀ᶠ i in (U : Filter ι), ‖f i‖ ≤ C) :
    ∃ y : Y, ∀ x : Y, Tendsto (fun i => ⟪f i,x⟫_ℝ) (U : Filter ι) (𝓝 ⟪y,x⟫_ℝ) := by
  let L (x : Y) := limUnder (U : Filter ι) (fun i => ⟪f i,x⟫_ℝ)
  have hl (x : Y) : Tendsto (fun i => ⟪f i,x⟫_ℝ) (U : Filter ι) (𝓝 (L x)) := by
    apply bounded_ultralimit (a := -(C*‖x‖)) (b := C*‖x‖)
    filter_upwards [hf] with i hi
    exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  let T : Y →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun x y => tendsto_nhds_unique (hl (x+y)) (by
        simpa only [inner_add_right] using (hl x).add (hl y))
      map_smul' := fun a x => tendsto_nhds_unique (hl (a • x)) (by
        simpa only [inner_smul_right,RingHom.id_apply,smul_eq_mul] using (hl x).const_mul a) }
  have ht (x : Y) : ‖T x‖ ≤ C * ‖x‖ := by
    apply le_of_tendsto (hl x).norm
    filter_upwards [hf] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ Y).surjective (T.mkContinuous C ht)
  refine ⟨y,fun x => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply,hy]
  exact hl x

end Hilbert

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem weak_density {f : ι → Lp ℝ 2 μ} (hc : 0 ≤ C)
    (hf : ∀ᶠ i in (U : Filter ι), ∀ᵐ x ∂μ, |f i x| ≤ C) :
    ∃ y : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |y x| ≤ C) ∧
    ∀ z : Lp ℝ 2 μ, Tendsto (fun i => ⟪f i,z⟫_ℝ) (U : Filter ι) (𝓝 ⟪y,z⟫_ℝ) := by
  have hb := hf.mono fun i hi => Lp.norm_le_of_ae_bound (f := f i) hc
    (by simpa only [Real.norm_eq_abs] using hi)
  obtain ⟨y,hy⟩ := weak_limit hb
  have hm (s : Set X) (hs : MeasurableSet s) (ht : μ s < ⊤) :
      Tendsto (fun i => ∫ x in s, f i x ∂μ) (U : Filter ι) (𝓝 (∫ x in s, y x ∂μ)) := by
    have hv := hy (indicatorConstLp 2 hs ht.ne (1:ℝ))
    simpa only [real_inner_comm (indicatorConstLp 2 hs ht.ne (1:ℝ)) _,
      L2.inner_indicatorConstLp_one hs ht.ne] using hv
  have hi (v : Lp ℝ 2 μ) : Integrable v μ := (Lp.memLp v).integrable (by norm_num)
  have hu : (y : X → ℝ) ≤ᵐ[μ] fun _ => C := by
    apply ae_le_of_forall_setIntegral_le (hi y) (integrable_const _)
    intro s hs ht
    apply le_of_tendsto (hm s hs ht)
    filter_upwards [hf] with i hi'
    exact integral_mono_ae (hi (f i)).integrableOn (integrable_const _)
      (ae_restrict_of_ae (hi'.mono fun x hx => (abs_le.mp hx).2))
  have hd : (fun _ => -C) ≤ᵐ[μ] (y : X → ℝ) := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) (hi y)
    intro s hs ht
    apply ge_of_tendsto (hm s hs ht)
    filter_upwards [hf] with i hi'
    exact integral_mono_ae (integrable_const _) (hi (f i)).integrableOn
      (ae_restrict_of_ae (hi'.mono fun x hx => (abs_le.mp hx).1))
  exact ⟨y,(hd.and hu).mono fun x hx => abs_le.mpr hx,hy⟩

variable {D : Type*} [Fintype D]

def pairing (A W : D → D → Lp ℝ 2 μ) :=
  ∑ a, ∑ b, ⟪A a b,W a b⟫_ℝ

theorem weak_matrix {A : ι → D → D → Lp ℝ 2 μ} (hc : 0 ≤ C)
    (hs : ∀ a b, ∀ᶠ i in (U : Filter ι), A i a b = A i b a)
    (hf : ∀ a b, ∀ᶠ i in (U : Filter ι), ∀ᵐ x ∂μ, |A i a b x| ≤ C) :
    ∃ y : D → D → Lp ℝ 2 μ,
      (∀ a b, y a b = y b a) ∧ (∀ a b, ∀ᵐ x ∂μ, |y a b x| ≤ C) ∧
      ∀ W : D → D → Lp ℝ 2 μ, ∀ V : ι → D → D → Lp ℝ 2 μ,
        (∀ a b, Tendsto (fun i => V i a b) (U : Filter ι) (𝓝 (W a b))) →
        Tendsto (fun i => pairing (A i) (V i)) (U : Filter ι) (𝓝 (pairing y W)) := by
  choose y hb hl using fun a b => weak_density hc (hf a b)
  refine ⟨y,?_,hb,?_⟩
  · intro a b
    apply ext_inner_right ℝ
    intro z
    apply tendsto_nhds_unique (hl a b z)
    apply (hl b a z).congr'
    filter_upwards [hs a b] with i hi
    rw [hi]
  intro W V hv
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  have hz := ((hv a b).sub_const (W a b)).norm
  rw [sub_self,norm_zero] at hz
  have hu := (hf a b).mono fun i hi => Lp.norm_le_of_ae_bound (f := A i a b) hc
    (by simpa only [Real.norm_eq_abs] using hi)
  apply (tendsto_iff_norm_sub_tendsto_zero.mpr ?_ : Tendsto _ _ (𝓝 _))
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hl a b (W a b))
  have h2 := hz.const_mul ((measureUnivNNReal μ : ℝ) ^ (2:ℝ)⁻¹ * C)
  rw [mul_zero] at h2
  have h := h2.add h1
  rw [zero_add] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [hu] with i hi
  have hi' : ‖A i a b‖ ≤ (measureUnivNNReal μ : ℝ) ^ (2:ℝ)⁻¹ * C := by
    simpa using hi
  rw [← sub_add_sub_cancel _ ⟪A i a b,W a b⟫_ℝ, ← inner_sub_right]
  exact (norm_add_le _ _).trans (add_le_add_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hi' (norm_nonneg _))) _)

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Nonnegativity on squares of compactly supported smooth bumps
determines the sign of an integrable coefficient on an open set. -/

open Filter MeasureTheory Metric Function Set
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Ω : Set X} {f : X → ℝ}

def Test (Ω : Set X) (φ : X → ℝ) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

omit [IsFiniteMeasure μ] in
theorem bump_nonneg_compact (ho : IsOpen Ω) (hf : Integrable f μ)
    (h : ∀ φ, Test Ω φ → 0 ≤ ∫ x, φ x ^ 2 * f x ∂μ) {K : Set X}
    (hk : IsCompact K) (hu : K ⊆ Ω) : 0 ≤ ∫ x in K, f x ∂μ := by
  obtain ⟨u, -, hu', ht⟩ : ∃ u, StrictAnti u ∧ (∀ n : ℕ, u n ∈ Ioo 0 (1:ℝ))
      ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto' zero_lt_one
  have hx (n : ℕ) : ∃ φ, Test Ω φ ∧ range φ ⊆ Icc 0 1 ∧
      (∀ x ∈ K, φ x = 1) ∧ support φ ⊆ thickening (u n) K := by
    obtain ⟨V,hV,hKV,hVU,hcv⟩ := exists_open_between_and_isCompact_closure hk
      (ho.inter isOpen_thickening) (subset_inter hu (self_subset_thickening (hu' n).1 K))
    obtain ⟨φ,hd,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff
      (n := ⊤) hV hk.isClosed hKV
    refine ⟨φ,⟨hd,?_,?_⟩,hr,fun x hx => (h1 x).mp hx,?_⟩
    · rwa [hasCompactSupport_def,hs]
    · rw [tsupport,hs]
      exact hVU.trans inter_subset_left
    · rw [hs]
      exact subset_closure.trans (hVU.trans inter_subset_right)
  choose φ hp hr h1 hs using hx
  have ha n := ((hp n).1.continuous.pow 2).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖φ n x ^ 2 * f x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    have hφ := hr n (mem_range_self x)
    rw [norm_mul,norm_pow,Real.norm_of_nonneg hφ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hφ.1 hφ.2)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x ^ 2 * f x) atTop (𝓝 (K.indicator f x)) := by
    filter_upwards with x
    by_cases hm : x ∈ K
    · simp [fun n => h1 n x hm,indicator_of_mem hm f]
    obtain ⟨ε,he,hn⟩ : ∃ ε, 0 < ε ∧ x ∉ thickening ε K := by
      rw [← hk.isClosed.closure_eq, closure_eq_iInter_thickening K] at hm
      simpa using hm
    rw [indicator_of_notMem hm f]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds he)] with n hu
    have h0 : φ n x = 0 := notMem_support.mp fun hx =>
      hn (thickening_mono (le_of_lt hu) K (hs n hx))
    simp [h0]
  rw [← integral_indicator hk.measurableSet]
  exact ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    ha hf.norm hbound hl) (Eventually.of_forall fun n => h _ (hp n))

theorem bump_nonneg (ho : IsOpen Ω) (hf : Integrable f μ)
    (h : ∀ φ, Test Ω φ → 0 ≤ ∫ x, φ x ^ 2 * f x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ Ω → 0 ≤ f x := by
  let g := hf.aemeasurable.mk f
  have hg : Measurable g := hf.aemeasurable.measurable_mk
  have he : f =ᵐ[μ] g := hf.aemeasurable.ae_eq_mk
  suffices hv : μ (Ω ∩ {x | g x < 0}) = 0 by
    filter_upwards [he,ae_iff.mpr (show μ {x | ¬ x ∉ Ω ∩ {x | g x < 0}} = 0 by
      simp only [not_not]; exact hv)] with x hx hn
    intro hm
    rw [hx]
    exact le_of_not_gt fun hl => hn ⟨hm,hl⟩
  by_contra hμ
  obtain ⟨K,hK,hk,hp⟩ :=
    (ho.measurableSet.inter (measurableSet_lt hg measurable_const)).exists_lt_isCompact_of_ne_top
      (measure_ne_top μ _) (pos_iff_ne_zero.mpr hμ)
  have h0 := bump_nonneg_compact ho hf h hk (hK.trans inter_subset_left)
  have h1 : 0 < ∫ x in K, -g x ∂μ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((hf.congr he).neg.integrableOn)).mpr ?_
    · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      exact neg_nonneg.mpr (le_of_lt (hK hx).2)
    rw [inter_eq_self_of_subset_right]
    · exact hp
    exact fun x hx => neg_ne_zero.mpr (ne_of_lt (hK hx).2)
  rw [integral_neg,← integral_congr_ae (ae_restrict_of_ae he)] at h1
  exact (not_lt_of_ge h0) (neg_pos.mp h1)

end AlternatingHeight.Heat.Effective
