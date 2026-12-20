module

public import ASMCLT.Heat.EffectivePositive

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat

section
/-! Estimates on the directional term in the product rule, including
the truncation argument for projection against regular tests. -/

section Weighted

variable {X : Type*} [Fintype X] {m : X → ℝ}

/-- Two applications of Cauchy-Schwarz interpolate the second and
fourth moments of the field against an incident length count. -/
theorem weighted_four (hm : ∀ x, 0 ≤ m x) (F W : X → ℝ) :
    pair m (F * F) W ^ 4 ≤
      pair m F F ^ 2 * ((∑ x, m x * F x ^ 4) * ∑ x, m x * W x ^ 4) := by
  have h := pair_sq_le hm F (F * W)
  have he : pair m F (F * W) = pair m (F * F) W :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [he] at h
  have h' := pair_sq_le hm (F * F) (W * W)
  have he' : pair m (F * F) (W * W) = pair m (F * W) (F * W) :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  have hv (u : X → ℝ) : pair m (u * u) (u * u) = ∑ x, m x * u x ^ 4 :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [he',hv,hv] at h'
  rw [show 4 = 2*2 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

theorem weighted_small (hm : ∀ x, 0 ≤ m x) (F : X → ℝ) {W : X → ℝ}
    (hw : ∀ x, 0 ≤ W x) :
    pair m (F * F) W ^ 4 ≤
      (∑ x, m x * F x ^ 4)^2 * ((∑ x, m x * W x) * ∑ x, m x * W x ^ 3) := by
  have h := pair_sq_le hm (F * F) W
  have hv : pair m (F * F) (F * F) = ∑ x, m x * F x ^ 4 :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [hv] at h
  have h' : pair m W W ^ 2 ≤ (∑ x, m x * W x) * ∑ x, m x * W x ^ 3 := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hm x) (hw x))
      (fun x _ => mul_nonneg (hm x) (pow_nonneg (hw x) _)) (fun x _ => le_of_eq (by ring))
  rw [show 4 = 2*2 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

end Weighted

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E) {b c : ℝ}

def sample (b : ℝ) (q r : E → ℝ) := b⁻¹ • G.read (q * r)

def density (b : ℝ) (q : E → ℝ) := G.sample b q q

omit [Fintype V] in
theorem sample_eq (hb : b ≠ 0) (q : E → ℝ) (H : V → ℝ) :
    G.sample b q (G.D b H) = G.direction q H := by
  funext x
  simp only [sample, direction, read, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, D_apply, mul_sum]
  exact sum_congr rfl fun e _ => by field_simp

omit [Fintype V] in
theorem density_nonneg (hb : 0 < b) (q : E → ℝ) (x : V) : 0 ≤ G.density b q x := by
  apply mul_nonneg (inv_nonneg.mpr hb.le)
  refine sum_nonneg fun e _ => ?_
  simp only [Pi.mul_apply]
  have := G.mass_pos e
  exact div_nonneg (mul_nonneg (add_nonneg (by split <;> positivity)
    (by split <;> positivity)) (mul_self_nonneg _)) (by norm_num)

theorem sample_pair (c b : ℝ) (F : V → ℝ) (q r : E → ℝ) :
    pair (fun _ => c) F (G.sample b q r) =
      pair ((c / b) • G.mass) r (q * G.bar F) := by
  rw [sample, pair_smul, G.read_pair, pair_scale, pair, pair, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun e _ => by simp only [Pi.mul_apply]; ring

theorem density_sum (c b : ℝ) (q : E → ℝ) :
    (∑ x, c * G.density b q x) = pair ((c / b) • G.mass) q q := by
  simpa [pair,bar,density] using G.sample_pair c b 1 q q

theorem sample_sq (hb : 0 < b) (hc : 0 < c) (F : V → ℝ) (q r : E → ℝ) :
    pair (fun _ => c) F (G.sample b q r) ^ 2 ≤
      pair ((c / b) • G.mass) r r * pair (fun _ => c) (F * F) (G.density b q) := by
  have hm (e : E) : 0 ≤ ((c / b) • G.mass) e :=
    mul_nonneg (div_nonneg hc.le hb.le) (G.mass_pos _).le
  rw [G.sample_pair,density,G.sample_pair]
  apply (pair_sq_le hm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (pair_nonneg hm r)
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hm e)
  simp only [Pi.mul_apply, bar]
  linarith only [sq_nonneg (q e * (F (G.src e) - F (G.dst e)))]

theorem direction_sq (hb : 0 < b) (hc : 0 < c) (F H : V → ℝ) (q : E → ℝ) :
    pair (fun _ => c) F (G.direction q H) ^ 2 ≤
      pair (fun _ => c) H (G.A b H) * pair (fun _ => c) (F * F) (G.density b q) := by
  rw [← G.sample_eq hb.ne', G.dirichlet_pair c hb.ne']
  exact G.sample_sq hb hc F q _

theorem direction_eighth (hb : 0 < b) (hc : 0 < c) (F H : V → ℝ) (q : E → ℝ) :
    pair (fun _ => c) F (G.direction q H) ^ 8 ≤
      pair (fun _ => c) H (G.A b H) ^ 4 *
        (pair (fun _ => c) F F ^ 2 * ((∑ x, c * F x ^ 4) * ∑ x, c * G.density b q x ^ 4)) := by
  rw [show 8 = 2*4 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (G.direction_sq hb hc F H q) 4).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (weighted_four (fun _ => hc.le) F _) (by positivity)

/-- Clip the scaled derivative and retain only marks up to length L. -/
def trim (L T : ℝ) (r : E → ℝ) (e : E) := if G.len e ≤ L then clip T (r e) else 0

def omitted (L T : ℝ) (q r : E → ℝ) (e : E) :=
  if G.len e ≤ L ∧ |r e| ≤ T then 0 else q e

omit [Fintype V] [Fintype E] in
theorem trim_sub {T : ℝ} (L : ℝ) (ht : 0 ≤ T) (r : E → ℝ) (e : E) :
    |r e - G.trim L T r e| ≤ |r e| := by
  unfold trim
  split
  · rw [clip]
    rcases le_total (r e) T with h|h
    · rw [min_eq_left h]
      rcases le_total (-T) (r e) with h'|h'
      · rw [max_eq_left h',sub_self,abs_zero]
        exact abs_nonneg _
      · rw [max_eq_right h',abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonpos
            (h'.trans (neg_nonpos.mpr ht))]
        linarith
    rw [min_eq_right h,max_eq_left (neg_le_self ht),abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (ht.trans h)]
    exact sub_le_self _ ht
  · simp

omit [Fintype V] in
theorem omitted_sub (b L T : ℝ) (q r : E → ℝ) :
    G.sample b q r - G.sample b q (G.trim L T r) =
      G.sample b (G.omitted L T q r) (r - G.trim L T r) := by
  funext x
  simp only [sample,read,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,← mul_sub,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [omitted]
  by_cases h : G.len e ≤ L ∧ |r e| ≤ T
  · rw [ite_eq_left h,trim,ite_eq_left h.1,clip,min_eq_left (abs_le.mp h.2).2,
      max_eq_left (abs_le.mp h.2).1]
    ring
  · rw [ite_eq_right h]
    ring

omit [Fintype V] in
theorem omitted_density (hb : 0 < b) (L T : ℝ) (q r : E → ℝ) (x : V) :
    G.density b (G.omitted L T q r) x ≤ G.density b q x := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
  refine sum_le_sum fun e _ => div_le_div_of_nonneg_right ?_ (by norm_num)
  have := G.mass_pos e
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (by split <;> positivity) (by split <;> positivity))
  simp only [Pi.mul_apply, omitted]
  split
  · simp [mul_self_nonneg]
  · exact le_rfl

def tailCost (c b L : ℝ) (q : E → ℝ) :=
  ∑ e, if G.len e ≤ L then 0 else ((c / b) • G.mass) e * (q e * q e)

theorem omitted_sum (hb : 0 < b) (hc : 0 < c) {T C : ℝ} (ht : 0 < T)
    (L : ℝ) {q : E → ℝ} (hq : ∀ e, |q e| ≤ C) (H : V → ℝ) :
    ∑ x, c * G.density b (G.omitted L T q (G.D b H)) x ≤
      G.tailCost c b L q + (C / T) ^ 2 * pair (fun _ => c) H (G.A b H) := by
  rw [G.density_sum, G.dirichlet_pair c hb.ne', pair, pair, tailCost, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hm : 0 ≤ ((c / b) • G.mass) e :=
    mul_nonneg (div_nonneg hc.le hb.le) (G.mass_pos _).le
  have hh := sq_le_sq.mpr ((hq e).trans (le_abs_self _))
  have hg := mul_nonneg (sq_nonneg (C / T)) (mul_nonneg hm (mul_self_nonneg (G.D b H e)))
  by_cases h : G.len e ≤ L
  · rw [ite_eq_left h, zero_add, omitted]
    by_cases hs : |G.D b H e| ≤ T
    · simpa only [ite_eq_left (And.intro h hs),zero_mul,mul_zero] using hg
    rw [ite_eq_right (fun hs' => hs hs'.2), mul_left_comm ((C / T)^2), ← sq, ← sq]
    apply mul_le_mul_of_nonneg_left _ hm
    apply hh.trans
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos ht 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rw [abs_of_pos ht]; exact (lt_of_not_ge hs).le))
      (sq_nonneg _)
  · rw [ite_eq_right h, omitted, ite_eq_right (fun hs => h hs.1)]
    exact le_add_of_nonneg_right hg

def truncated (b L T : ℝ) (q : E → ℝ) (H : V → ℝ) :=
  G.sample b q (G.trim L T (G.D b H))

theorem trim_eighth (hb : 0 < b) (hc : 0 < c) {T : ℝ} (ht : 0 ≤ T)
    (L : ℝ) (q : E → ℝ) (F H : V → ℝ) :
    pair (fun _ => c) F (G.direction q H - G.truncated b L T q H) ^ 8 ≤
      pair (fun _ => c) H (G.A b H) ^ 4 * ((∑ x, c * F x ^ 4)^2 *
        ((∑ x, c * G.density b (G.omitted L T q (G.D b H)) x) *
          ∑ x, c * (G.density b q x)^3)) := by
  let Q := G.omitted L T q (G.D b H)
  let r := G.D b H - G.trim L T (G.D b H)
  have h0 : 0 ≤ pair (fun _ => c) (F * F) (G.density b Q) :=
    sum_nonneg fun x _ => mul_nonneg hc.le
      (mul_nonneg (mul_self_nonneg (F x)) (G.density_nonneg hb Q x))
  have hr : pair ((c / b) • G.mass) r r ≤ pair (fun _ => c) H (G.A b H) := by
    rw [G.dirichlet_pair c hb.ne']
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (div_nonneg hc.le hb.le) (G.mass_pos e).le)
    rw [← sq, ← sq]
    exact sq_le_sq.mpr (G.trim_sub L ht _ e)
  rw [← G.sample_eq hb.ne',truncated,G.omitted_sub, show 8 = 2*4 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) ((G.sample_sq hb hc F Q r).trans
    (mul_le_mul_of_nonneg_right hr h0)) 4).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (weighted_small (fun _ => hc.le) F (G.density_nonneg hb Q)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun x _ =>
    mul_nonneg hc.le (G.density_nonneg hb Q x))
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (G.density_nonneg hb Q x) (G.omitted_density hb L T q _ x) 3) hc.le

end Network
end

section
/-! Projection of the directional term using the bounded energy
of its fixed truncations. -/

theorem four_sub_le {X : Type*} [Fintype X] {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    (u v : X → ℝ) :
    ∑ x, m x * ((u - v) x)^4 ≤ 8 * ((∑ x, m x * u x ^ 4) + ∑ x, m x * v x ^ 4) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add, mul_left_comm (8:ℝ), Pi.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (hm _)
  have h : (u x - v x)^2 ≤ 2 * (u x ^ 2 + v x ^ 2) := by
    linarith only [sq_nonneg (u x + v x)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (u x ^ 2 - v x ^ 2)]

theorem abs_lt_of_eighth_lt {x y : ℝ} (hy : 0 < y) (h : x ^ 8 < y ^ 8) : |x| < y := by
  by_contra! hn
  have hh := pow_le_pow_left₀ hy.le hn 8
  rw [(show Even (8:ℕ) from ⟨4,rfl⟩).pow_abs] at hh
  exact h.not_ge hh

namespace Network

section Single

variable {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {b c K r L : ℝ} {H F : V → ℝ} {q : E → ℝ}

private theorem trim_bound (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hq : ∀ e, |q e| ≤ K) (hH : pair (fun _ => c) H (G.A b H) ≤ K)
    (hF : ∑ x, c * F x ^ 4 ≤ 16 * K) (hd : ∑ x, c * G.density b q x ^ 3 ≤ K)
    (hl : G.tailCost c b L q ≤ r) :
    pair (fun _ => c) F (G.direction q H - G.truncated b L (1/r) q H) ^ 8 ≤
      K ^ 4 * ((16 * K)^2 * ((r + (K * r)^2 * K) * K)) := by
  have h0 := (G.A_prob hb hc).psd H
  have hk := h0.trans hH
  have ht : 0 < 1 / r := by positivity
  have he := (G.omitted_sum hb hc ht L hq H).trans
    (add_le_add hl (mul_le_mul_of_nonneg_left hH (sq_nonneg _)))
  rw [show K / (1/r) = K * r by rw [one_div,div_inv_eq_mul]] at he
  apply (G.trim_eighth hb hc ht.le L q F H).trans
  refine mul_le_mul (pow_le_pow_left₀ h0 hH 4) ?_ ?_ (by positivity)
  · refine mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg hc.le (by positivity))
      hF 2) ?_ ?_ (sq_nonneg _)
    · exact mul_le_mul he hd (sum_nonneg fun x _ => mul_nonneg hc.le
        (pow_nonneg (G.density_nonneg hb q x) _)) (by positivity)
    · exact mul_nonneg (sum_nonneg fun x _ => mul_nonneg hc.le (G.density_nonneg hb _ x))
        (sum_nonneg fun x _ => mul_nonneg hc.le (pow_nonneg (G.density_nonneg hb _ x) _))
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg
      (sum_nonneg fun x _ => mul_nonneg hc.le (G.density_nonneg hb _ x))
      (sum_nonneg fun x _ => mul_nonneg hc.le (pow_nonneg (G.density_nonneg hb _ x) _)))

end Single

variable {ι : Type*} {V E : ι → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {l : Filter ι} {G : ∀ i, Network (V i) (E i)}
    {b c : ι → ℝ} {H F : ∀ i, V i → ℝ} {q : ∀ i, E i → ℝ} {K : ℝ}

abbrev boardOp (G : ∀ i, Network (V i) (E i)) (b : ι → ℝ) (i : ι) := (G i).A (b i)

abbrev boardWeight (V : ι → Type) (c : ι → ℝ) (i : ι) (_ : V i) := c i

abbrev dirField (G : ∀ i, Network (V i) (E i)) (q : ∀ i, E i → ℝ)
    (H : ∀ i, V i → ℝ) (i : ι) := (G i).direction (q i) (H i)

abbrev trimField (G : ∀ i, Network (V i) (E i)) (b : ι → ℝ) (L T : ℝ)
    (q : ∀ i, E i → ℝ) (H : ∀ i, V i → ℝ) (i : ι) :=
  (G i).truncated (b i) L T (q i) (H i)

/-- The slow field estimate required of the board comparisons at
fixed length cutoff L and clipping height T. -/
def RegularDirection (l : Filter ι) (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (q : ∀ i, E i → ℝ) (H : ∀ i, V i → ℝ) : Prop :=
  ∀ L T : ℝ, 0 < L → 0 < T → ∃ M : ℝ, ∀ᶠ i in l,
    let u := trimField G b L T q H i
    pair (boardWeight V c i) u (boardOp G b i u) ≤ M

def TightMarks (l : Filter ι) (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (q : ∀ i, E i → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in l, (G i).tailCost (c i) (b i) L (q i) ≤ ε

theorem regular_project (hb : ∀ᶠ i in l, 0 < b i) (hc : ∀ᶠ i in l, 0 < c i)
    (hq : ∀ᶠ i in l, ∀ e, |q i e| ≤ K)
    (hH : ∀ᶠ i in l, pair (boardWeight V c i) (H i) (boardOp G b i (H i)) ≤ K)
    (hF : ∀ᶠ i in l, pair (boardWeight V c i) (F i) (F i) ≤ K)
    (h4 : ∀ᶠ i in l, ∑ x, c i * F i x ^ 4 ≤ K)
    (hd : ∀ᶠ i in l, ∑ x, c i * (G i).density (b i) (q i) x ^ 3 ≤ K)
    (hl : TightMarks l G b c q) (hr : RegularDirection l G b c q H) :
    Tendsto (fun p : ℝ × ι => pair (boardWeight V c p.2) (F p.2) (dirField G q H p.2) -
      pair (boardWeight V c p.2) (smoothed (boardOp G b) F p) (dirField G q H p.2))
        (shortTime l) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd₀ : Tendsto (fun r : ℝ => K ^ 4 * ((16 * K)^2 * ((r + (K * r)^2 * K) * K)))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using (((h.add (((h.const_mul K).pow 2).mul_const K)).mul_const K).const_mul
      ((16 * K)^2)).const_mul (K ^ 4)
  obtain ⟨r,hr₀,he⟩ := (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧
      K ^ 4 * ((16 * K)^2 * ((r + (K * r)^2 * K) * K)) < (ε / 2)^8 from
    Eventually.and self_mem_nhdsWithin
      (hd₀.eventually (gt_mem_nhds (pow_pos (half_pos hε) 8)))).exists
  obtain ⟨L,hL,ht⟩ := hl r hr₀
  obtain ⟨M,hM⟩ := hr L (1/r) hL (by positivity)
  let T := trimField G b L (1/r) q H
  have hA : ∀ᶠ i in l, Reversible (boardWeight V c i) (boardOp G b i) :=
    (hb.and hc).mono fun i hi => (G i).A_prob hi.1 hi.2
  have hs : Slow l (boardWeight V c) (boardOp G b) (fun p => T p.2) :=
    Slow.of_energy hA (B := M) (shortTime.size.eventually hM)
  have hp := Metric.tendsto_nhds.mp (hs.project hA hF) _ (half_pos hε)
  filter_upwards [hp,shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc,
    shortTime.size.eventually hq,shortTime.size.eventually hH,shortTime.size.eventually h4,
    shortTime.size.eventually hd,shortTime.size.eventually ht] with p hp' ht' hb' hc' hq' hH' h4' hd' hl'
  let u := F p.2 - smoothed (boardOp G b) F p
  have hf : ∑ x, c p.2 * u x ^ 4 ≤ 16 * K := by
    apply (four_sub_le (fun _ => hc'.le) (F p.2) (smoothed (boardOp G b) F p)).trans
    have hres := ((G p.2).A_prob hb' hc').res_four ht'.le (F p.2)
    unfold smoothed boardOp
    linarith only [hres, h4']
  have he' := abs_lt_of_eighth_lt (half_pos hε)
    (((G p.2).trim_bound hb' hc' hr₀ hq' hH' hf hd' hl').trans_lt he)
  rw [Real.dist_eq, sub_zero, ← pair_sub, pair_comm] at hp'
  rw [Real.dist_eq, sub_zero, ← pair_sub_left]
  change |pair (boardWeight V c p.2) u (dirField G q H p.2)| < ε
  change |pair (boardWeight V c p.2) u (dirField G q H p.2 - T p.2)| < _ at he'
  rw [pair_sub] at he'
  change |pair (boardWeight V c p.2) u (T p.2)| < _ at hp'
  rw [abs_lt] at hp' he' ⊢
  constructor <;> linarith only [hp',he']

end Network
end

section
/-! Removal of regularity from directional symmetry. Freeze the time of
one smoothed test before sending the time of the board weight to zero. -/

namespace Network

section Single

variable {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {b c K r s t M δ ε : ℝ} {H F : V → ℝ} {q : E → ℝ}

theorem direction_swap (hb : b ≠ 0) (c : ℝ) (F H : V → ℝ) (q : E → ℝ) :
    pair (fun _ => c) F (G.direction q H) =
      pair (fun _ => c) H (F * G.div q) - pair (fun _ => c) H (G.direction q F) := by
  have he := G.product_rule c hb F H q
  rw [← G.direction_pair c hb] at he
  have hp : pair (fun _ => c) (H * F) (G.div q) = pair (fun _ => c) H (F * G.div q) :=
    sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  linarith only [hp,he]

private theorem direction_small (hb : 0 < b) (hc : 0 < c) (he : 0 < ε)
    (hF : pair (fun _ => c) F F ≤ δ) (hf : ∑ x, c * F x ^ 4 ≤ 16 * K)
    (hH : pair (fun _ => c) H (G.A b H) ≤ M)
    (hd : ∑ x, c * G.density b q x ^ 4 ≤ K) (hs : M ^ 4 * (δ ^ 2 * (16 * K * K)) < ε ^ 8) :
    |pair (fun _ => c) F (G.direction q H)| < ε := by
  have hr := G.A_prob hb hc
  have hf' : 0 ≤ ∑ x, c * F x ^ 4 := sum_nonneg fun _ _ => by positivity
  have hd' : 0 ≤ ∑ x, c * G.density b q x ^ 4 := sum_nonneg fun _ _ => by positivity
  apply abs_lt_of_eighth_lt he
  apply (G.direction_eighth hb hc F H q).trans_lt
  apply lt_of_le_of_lt _ hs
  have hm := mul_le_mul hf hd hd' (hf'.trans hf)
  have h1 := pow_le_pow_left₀ (hr.sq_nonneg F) hF 2
  have h2 := pow_le_pow_left₀ (hr.psd H) hH 4
  exact mul_le_mul h2 (mul_le_mul h1 hm (mul_nonneg hf' hd') (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (mul_nonneg hf' hd')) (by positivity)

omit [Fintype E] in
private theorem product_small {D : V → ℝ} (hc : 0 < c) (he : 0 < ε)
    (hH : pair (fun _ => c) H H ≤ δ)
    (hf : ∑ x, c * F x ^ 4 ≤ K) (hd : ∑ x, c * D x ^ 4 ≤ K)
    (hs : δ * K < ε ^ 2) : |pair (fun _ => c) H (F * D)| < ε := by
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' he]
  have hm (_ : V) := hc.le
  apply (pair_sq_le hm H (F * D)).trans_lt
  refine lt_of_le_of_lt (mul_le_mul hH ?_ (pair_nonneg hm _) ((pair_nonneg hm H).trans hH)) hs
  have H' : 2 * pair (fun _ => c) (F * D) (F * D) ≤
      (∑ x, c * F x ^ 4) + ∑ x, c * D x ^ 4 := by
    rw [pair, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [Pi.mul_apply]
    linarith only [mul_nonneg hc.le (sq_nonneg (F x ^ 2 - D x ^ 2))]
  linarith only [H',hf,hd]

private theorem replace_smooth (hb : 0 < b) (hc : 0 < c) (he : 0 < ε)
    (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF : pair (fun _ => c) F F ≤ K) (hf : ∑ x, c * F x ^ 4 ≤ K)
    (hH : pair (fun _ => c) H (G.A b H) ≤ K) (hh : ∑ x, c * H x ^ 4 ≤ K)
    (hd : ∑ x, c * G.density b q x ^ 4 ≤ K) (hg : ∑ x, c * G.div q x ^ 4 ≤ K)
    (hu : let u := res (G.A b) t F - res (G.A b) r F
          pair (fun _ => c) u u ≤ δ)
    (h1 : K ^ 4 * (δ ^ 2 * (16 * K * K)) < (ε / 4) ^ 8)
    (h2 : (K/r) ^ 4 * ((s*K) ^ 2 * (16 * K * K)) < (ε / 4) ^ 8)
    (h3 : s * K * K < (ε / 4)^2) :
    |pair (fun _ => c) (res (G.A b) t F) (G.direction q H) -
      pair (fun _ => c) (res (G.A b) t F) (G.direction q (res (G.A b) s H))| < ε := by
  let m := fun _ : V => c
  let v := res (G.A b) r F
  let u := res (G.A b) t F - v
  let w := res (G.A b) s H
  let J := H - w
  have ha := G.A_prob hb hc
  have ep : 0 < ε/4 := by positivity
  have hv : ∑ x, c * v x ^ 4 ≤ K := (ha.res_four hr.le F).trans hf
  have hu4 : ∑ x, c * u x ^ 4 ≤ 16 * K := by
    refine (four_sub_le (fun _ => hc.le) _ v).trans ?_
    linarith only [hv, (ha.res_four ht F).trans hf]
  have hJ4 : ∑ x, c * J x ^ 4 ≤ 16 * K := by
    refine (four_sub_le (fun _ => hc.le) H w).trans ?_
    have hw : ∑ x, c * w x ^ 4 ≤ K := (ha.res_four hs H).trans hh
    linarith only [hw,hh]
  have hJ : pair m J J ≤ s*K :=
    (ha.res_close hs H).trans (mul_le_mul_of_nonneg_left hH hs)
  have hvE : pair m v (G.A b v) ≤ K/r := by
    rw [le_div_iff₀ hr,mul_comm]
    exact (ha.energy_bound hr.le F).trans hF
  have e1 := G.direction_small hb hc ep hu hu4 hH hd h1
  have e2 := G.direction_small hb hc ep hu hu4 ((ha.energy_le hs H).trans hH) hd h1
  have e3 := G.direction_small hb hc ep hJ hJ4 hvE hd h2
  have e4 := product_small hc ep hJ hv hg h3
  rw [abs_lt, pair_sub_left] at e1 e2
  dsimp only [J] at e3 e4
  rw [abs_lt, pair_sub_left] at e3 e4
  rw [abs_lt]
  have e5 := G.direction_swap hb.ne' c v H q
  have e6 := G.direction_swap hb.ne' c v w q
  dsimp only [m,w,v] at e1 e2 e3 e4 e5 e6
  constructor <;> linarith only [e1,e2,e3,e4,e5,e6]

end Single

variable {ι : Type*} {V E : ι → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {l : Filter ι} {U : Ultrafilter ι} {G : ∀ i, Network (V i) (E i)}
    {b c : ι → ℝ} {H : ∀ i, V i → ℝ} {f g : ∀ i, E i → ℝ} {K : ℝ}

abbrev source (G : ∀ i, Network (V i) (E i)) (f : ∀ i, E i → ℝ) (i : ι) := (G i).div (f i)

abbrev regularized (G : ∀ i, Network (V i) (E i)) (b : ι → ℝ)
    (H : ∀ i, V i → ℝ) (s : ℝ) (i : ι) := res (boardOp G b i) s (H i)

def secondTerm (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (f g : ∀ i, E i → ℝ) (p : ℝ × ι) :=
  pair (boardWeight V c p.2) (smoothed (boardOp G b) (source G f) p) (dirField G g H p.2)

def rawTerm (G : ∀ i, Network (V i) (E i)) (c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (f g : ∀ i, E i → ℝ) (i : ι) :=
  pair (boardWeight V c i) (source G f i) (dirField G g H i)

structure BoardControl (l : Filter ι) (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (K : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < b i
  weight : ∀ᶠ i in l, 0 < c i
  energy : ∀ᶠ i in l, pair (boardWeight V c i) (H i) (boardOp G b i (H i)) ≤ K
  fourth : ∀ᶠ i in l, ∑ x, c i * H i x ^ 4 ≤ K

structure MarkControl (l : Filter ι) (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (f : ∀ i, E i → ℝ) (K : ℝ) : Prop where
  second : ∀ᶠ i in l, pair (boardWeight V c i) (source G f i) (source G f i) ≤ K
  fourth : ∀ᶠ i in l, ∑ x, c i * source G f i x ^ 4 ≤ K
  incident : ∀ᶠ i in l, ∑ x, c i * (G i).density (b i) (f i) x ^ 4 ≤ K

theorem BoardControl.rev (hh : BoardControl l G b c H K) :
    ∀ᶠ i in l, Reversible (boardWeight V c i) (boardOp G b i) :=
  (hh.pos.and hh.weight).mono fun i hi => (G i).A_prob hi.1 hi.2

private theorem positive_time : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin

private theorem choose_delta (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ K ^ 4 * (δ ^ 2 * (16 * K * K)) < ε ^ 8 := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hd := ((h.pow 2).mul_const (16 * K * K)).const_mul (K ^ 4)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero] at hd
  exact (Eventually.and positive_time (hd.eventually (gt_mem_nhds (pow_pos he 8)))).exists

/-- The time of the board regularization can be chosen outside both
the time of the score and the size limit. -/
theorem second_smooth (hh : BoardControl l G b c H K)
    (hf : MarkControl l G b c f K) (hg : MarkControl l G b c g K) {a ε : ℝ}
    (hl : Tendsto (fun p => selfMoment (boardWeight V c) (boardOp G b) (source G f) p.1 p.2)
      (shortTime l) (𝓝 a)) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ p in shortTime l,
      |secondTerm G b c H f g p - secondTerm G b c (regularized G b H s) f g p| < ε := by
  have ep : 0 < ε / 4 := by positivity
  obtain ⟨δ,hδ,h1⟩ := choose_delta K ep
  obtain ⟨r,hr,hu⟩ := (Eventually.and positive_time (res_cauchy hh.rev hl hδ)).exists
  have h0 : Tendsto (fun s : ℝ => s*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_right
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const K
  have h2 := ((h0.pow 2).mul_const (16*K*K)).const_mul ((K/r)^4)
  have h3 := h0.mul_const K
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero] at h2 h3
  filter_upwards [self_mem_nhdsWithin,h2.eventually (gt_mem_nhds (pow_pos ep 8)),
    h3.eventually (gt_mem_nhds (pow_pos ep 2))] with s hs h2' h3'
  filter_upwards [shortTime.pos,hu,shortTime.size.eventually hh.pos,
    shortTime.size.eventually hh.weight,shortTime.size.eventually hh.energy,
    shortTime.size.eventually hh.fourth,shortTime.size.eventually hf.second,
    shortTime.size.eventually hf.fourth,shortTime.size.eventually hg.fourth,
    shortTime.size.eventually hg.incident] with p hp hu' hb hc hH h4h hF h4f h4g hd
  exact (G p.2).replace_smooth hb hc he (show 0 < r from hr) (show 0 ≤ s from le_of_lt hs)
    hp.le hF h4f hH h4h hd h4g (le_of_lt hu') h1 h2' h3'

theorem shortTime_neBot [l.NeBot] : (shortTime l).NeBot := by
  refine ⟨fun he => ?_⟩
  have h : ∀ᶠ _ in shortTime l, False := by simp [he]
  obtain ⟨_,hs⟩ := (eventually_curry_iff.mp h).exists
  exact hs.exists.choose_spec

private theorem limit_by_approx {X : Type*} {u : Filter X} [u.NeBot] {v : X → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ᶠ x in u, |v x - a| < ε) :
    ∃ x : ℝ, Tendsto v u (𝓝 x) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨a,ha⟩ := h _ (half_pos he)
  refine ⟨{x | |x - a| < ε/2},ha,fun x hx y hy => ?_⟩
  apply lt_of_le_of_lt (dist_triangle x a y)
  rw [dist_comm a y,Real.dist_eq,Real.dist_eq]
  exact (add_lt_add (show |x - a| < ε/2 from hx) hy).trans_eq (add_halves _)

/-- No regularity of the directional test is required for existence. -/
theorem second_limit (hh : BoardControl (U : Filter ι) G b c H K)
    (hf : MarkControl (U : Filter ι) G b c f K) (hg : MarkControl (U : Filter ι) G b c g K) :
    ∃ x : ℝ, Tendsto (secondTerm G b c H f g) (shortTime (U : Filter ι)) (𝓝 x) := by
  have := shortTime_neBot (l := (U : Filter ι))
  obtain ⟨a,ha⟩ := selfMoment_ultra hh.rev hf.second
  apply limit_by_approx
  intro ε he
  obtain ⟨δ,hδ,h1⟩ := choose_delta K (half_pos he)
  obtain ⟨r,hr,hu⟩ := (positive_time.and (res_cauchy hh.rev ha hδ)).exists
  let v := fun i => secondTerm G b c H f g (r,i)
  let M := K^4 * (K^2 * (K*K))
  have hb : ∀ᶠ i in (U : Filter ι), v i ∈ Set.Icc (-(M+1)) (M+1) := by
    filter_upwards [hh.pos,hh.weight,hh.energy,hf.second,hf.fourth,hg.incident]
      with i hb hc hE h2 h4 hd
    let X := res (boardOp G b i) r (source G f i)
    have hi := (G i).A_prob hb hc
    have hX : pair (boardWeight V c i) X X ≤ K := (hi.res_l2 hr.le _).trans h2
    have hY : ∑ x, c i * X x ^ 4 ≤ K := (hi.res_four hr.le _).trans h4
    have hy : 0 ≤ ∑ x, c i * X x ^ 4 := sum_nonneg fun _ _ => by positivity
    have hz : 0 ≤ ∑ x, c i * (G i).density (b i) (g i) x ^ 4 :=
      sum_nonneg fun _ _ => by positivity
    have hv : (v i)^8 ≤ M := by
      apply ((G i).direction_eighth hb hc X (H i) (g i)).trans
      exact mul_le_mul (pow_le_pow_left₀ (hi.psd _) hE 4)
        (mul_le_mul (pow_le_pow_left₀ (hi.sq_nonneg X) hX 2)
          (mul_le_mul hY hd hz (hy.trans hY)) (mul_nonneg hy hz) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (mul_nonneg hy hz)) (by positivity)
    apply abs_le.mp
    rcases le_total |v i| 1 with hv'|hv'
    · exact hv'.trans (le_add_of_nonneg_left ((show 0 ≤ (v i)^8 by positivity).trans hv))
    have hw := pow_le_pow_right₀ hv' (by decide : 1 ≤ 8)
    rw [pow_one,(show Even (8:ℕ) from ⟨4,rfl⟩).pow_abs] at hw
    exact (hw.trans hv).trans (le_add_of_nonneg_right zero_le_one)
  let z := limUnder (U : Filter ι) v
  have hz := Metric.tendsto_nhds.mp (bounded_ultralimit hb) _ (half_pos he)
  refine ⟨z, ?_⟩
  filter_upwards [hu,shortTime.pos,shortTime.size.eventually hz,shortTime.size.eventually hh.pos,
    shortTime.size.eventually hh.weight,shortTime.size.eventually hh.energy,
    shortTime.size.eventually hf.fourth,shortTime.size.eventually hg.incident]
    with p hu' ht hz' hb' hc' hE h4 hd
  have hi := (G p.2).A_prob hb' hc'
  have hd4 : ∑ x, c p.2 * ((smoothed (boardOp G b) (source G f) p -
      regularized G b (source G f) r p.2) x)^4 ≤ 16*K := by
    apply (four_sub_le (fun _ => hc'.le) _ _).trans
    dsimp only [smoothed,regularized,boardOp]
    linarith only [(hi.res_four ht.le _).trans h4, (hi.res_four hr.le _).trans h4]
  have hx := (G p.2).direction_small hb' hc' (half_pos he) (le_of_lt hu') hd4 hE hd h1
  rw [pair_sub_left] at hx
  rw [← Real.dist_eq]
  apply lt_of_le_of_lt (dist_triangle _ (v p.2) _)
  rw [Real.dist_eq]
  exact (add_lt_add hx hz').trans_eq (add_halves _)

/-- Additional inputs for replacing the regular directional field by
a bounded-energy truncation. -/
structure DirectionControl (l : Filter ι) (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (q : ∀ i, E i → ℝ) (K : ℝ) : Prop where
  bound : ∀ᶠ i in l, ∀ e, |q i e| ≤ K
  third : ∀ᶠ i in l, ∑ x, c i * (G i).density (b i) (q i) x ^ 3 ≤ K
  tail : TightMarks l G b c q
  regular : ∀ s, 0 < s → RegularDirection l G b c q (regularized G b H s)

theorem raw_project (hh : BoardControl l G b c H K)
    (hf : MarkControl l G b c f K) (hg : DirectionControl l G b c H g K) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun p : ℝ × ι => rawTerm G c (regularized G b H s) f g p.2 -
      secondTerm G b c (regularized G b H s) f g p) (shortTime l) (𝓝 0) := by
  refine regular_project hh.pos hh.weight hg.bound ?_ hf.second hf.fourth hg.third hg.tail
    (hg.regular s hs)
  exact (hh.rev.and hh.energy).mono fun i hi => (hi.1.energy_le hs.le _).trans hi.2

def RawSymmetry (l : Filter ι) (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (f g : ∀ i, E i → ℝ) : Prop :=
  ∀ s, 0 < s → Tendsto (fun i => rawTerm G c (regularized G b H s) f g i -
    rawTerm G c (regularized G b H s) g f i) l (𝓝 0)

/-- From the cancellation of distant pairs to symmetry for arbitrary
bounded-energy H. The size index uses a common ultrafilter. -/
theorem second_symm (hh : BoardControl (U : Filter ι) G b c H K)
    (hf : MarkControl (U : Filter ι) G b c f K) (hg : MarkControl (U : Filter ι) G b c g K)
    (df : DirectionControl (U : Filter ι) G b c H f K)
    (dg : DirectionControl (U : Filter ι) G b c H g K)
    (hraw : RawSymmetry (U : Filter ι) G b c H f g) :
    Tendsto (fun p => secondTerm G b c H f g p - secondTerm G b c H g f p)
      (shortTime (U : Filter ι)) (𝓝 0) := by
  obtain ⟨_,hlf⟩ := selfMoment_ultra hh.rev hf.second
  obtain ⟨_,hlg⟩ := selfMoment_ultra hh.rev hg.second
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε/5 := by positivity
  obtain ⟨s,hs,ha,hb⟩ := (positive_time.and ((second_smooth hh hf hg hlf ep).and
    (second_smooth hh hg hf hlg ep))).exists
  have hc := Metric.tendsto_nhds.mp (raw_project hh hf dg hs) _ ep
  have hd := Metric.tendsto_nhds.mp (raw_project hh hg df hs) _ ep
  have he' := Metric.tendsto_nhds.mp ((hraw s hs).comp (shortTime.size
    (l := (U : Filter ι)))) _ ep
  filter_upwards [ha,hb,hc,hd,he'] with p h1 h2 h3 h4 h5
  simp only [Function.comp_apply,Real.dist_eq,sub_zero,abs_lt] at h1 h2 h3 h4 h5 ⊢
  constructor <;> linarith only [h1,h2,h3,h4,h5]

end Network
end

end AlternatingHeight.Heat
