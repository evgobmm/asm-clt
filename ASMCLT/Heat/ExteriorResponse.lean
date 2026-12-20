module

public import ASMCLT.Heat.ExteriorLong

@[expose] public section

noncomputable section
/-! Keep the Dirichlet term in the last step of localization.
The exterior part then contributes vanishing energy, even when
the original marked label has no energy bound. -/

open Filter Finset
open scoped Classical Topology

namespace AlternatingHeight.Heat

section Single
variable {E : Type*} [Fintype E] {μ k f χ ψ : E → ℝ}
    {K : Module.End ℝ (E → ℝ)} {c : E → E → ℝ} {t r B e : ℝ}

private theorem energy_step (h : Links μ K c k) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 0 ≤ B) (hf : ∀ x, |f x| + |(0:ℝ)| ≤ B) (hψ : ∀ x, |ψ x| ≤ 1)
    (he : 0 ≤ e) (hχ : Collar μ c k f ψ χ 0 B e) :
    let w := remainder K t f 0
    CollarStep t (B+B^2+B^3) ((B+B^2+B^3)*e)
      (pair μ (ψ*w) (ψ*w)) (t * pair μ (χ*w) (K (χ*w))) := by
  let w := remainder K t f 0
  let L (x) := linkCost c χ x / μ x
  have hx := h.reversible.sq_nonneg (ψ*w)
  refine ⟨hx, pair μ (ψ*w) ((ψ*w)*L), ?_, ?_⟩
  · apply (pair_mul_four (fun x => (h.mass_pos x).le) (ψ*w) L).trans
    rw [mul_comm (B+B^2+B^3)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx _)
    apply (h.rem_moment ht hf hψ χ).trans
    linarith only [mul_le_mul_of_nonneg_left hχ.moment (sq_nonneg B),hb,sq_nonneg B]
  have hh := (le_add_of_nonneg_left (h.reversible.sq_nonneg (χ*w))).trans (h.cutoff ht w χ)
  have hm := h.rem_defect ht ht' hf χ
  have hl := h.rem_escape ht ht' hf hψ χ
  have hsum :
      (∑ x, w x ^ 2 * (linkCost c χ x - μ x * ψ x ^ 2 * L x)) =
        (∑ x, w x ^ 2 * ∑ y, c x y * (χ x - χ y)^2) / 2 - pair μ (ψ*w) ((ψ*w)*L) := by
    rw [pair,div_eq_mul_inv (∑ _, _),sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [linkCost,Pi.mul_apply]; ring
  change t * (∑ x, w x ^ 2 * (linkCost c χ x - μ x * ψ x ^ 2 * L x)) ≤ _ at hl
  rw [hsum] at hl
  change t * pair μ (χ*w) (K (χ*w)) ≤ (B+B^2+B^3)*e + t * pair μ (ψ*w) ((ψ*w)*L)
  linarith only [hh,hm,hl,mul_le_mul_of_nonneg_left hχ.source hb,
    mul_le_mul_of_nonneg_left hχ.leak (sq_nonneg B),mul_nonneg (pow_nonneg hb 3) he]

def exteriorEnergy (μ : E → ℝ) (K : Module.End ℝ (E → ℝ)) (f χ : E → ℝ) (t : ℝ) :=
  pair μ (χ * res K t f) (K (χ * res K t f))

theorem Links.exterior_energy (h : Links μ K c k) {χ₁ χ₂ χ₃ : E → ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 ≤ B) (hm : ∑ x, μ x ≤ B)
    (hf : ∀ x, |f x| + |(0:ℝ)| ≤ B) (h₁ : Collar μ c k f 1 χ₁ 0 B (r^9))
    (h₂ : Collar μ c k f χ₁ χ₂ 0 B (r^9)) (h₃ : Collar μ c k f χ₂ χ₃ 0 B (r^9)) :
    exteriorEnergy μ K f χ₃ (r^4) ≤ 4 * (B+B^2+B^3) * r := by
  have ht := pow_pos hr 4
  have ht' := pow_le_one₀ hr.le hr' (n := 4)
  have he := pow_nonneg hr.le 9
  have hc : 0 ≤ B+B^2+B^3 := by positivity
  have H := three_collars hr.le hr' hc (h.rem_initial ht.le hb hm hf)
    (h.rem_step ht.le ht' hb hf (fun x => by simp) he h₁)
    (h.rem_step ht.le ht' hb hf h₁.bound he h₂)
    (energy_step h ht.le ht' hb hf h₂.bound he h₃)
  have hz : remainder K (r^4) f 0 = res K (r^4) f := sub_zero _
  rw [hz] at H
  apply le_of_mul_le_mul_left _ ht
  refine H.trans ?_
  rw [sq (r^4),← mul_assoc,mul_comm (4 * _ * r)]
  exact mul_le_of_le_one_right (by positivity) ht'

end Single

variable {ι : Type*} {T : ι → Type*} [∀ i, Fintype (T i)]
    {l : Filter ι} {m : ∀ i, T i → ℝ} {A : ∀ i, Module.End ℝ (T i → ℝ)}
    {c : ∀ i, T i → T i → ℝ} {k F χ₁ χ₂ χ₃ : ∀ i, T i → ℝ} {B : ℝ}

theorem tendsto_exterior (hb : 0 ≤ B) (h : ∀ᶠ i in l, Links (m i) (A i) (c i) (k i))
    (hm : ∀ᶠ i in l, ∑ x, m i x ≤ B)
    (hf : ∀ᶠ i in l, ∀ x, |F i x| + |(0:ℝ)| ≤ B)
    (h₁ : CollarLimit l m c k F 1 χ₁ 0 B) (h₂ : CollarLimit l m c k F χ₁ χ₂ 0 B)
    (h₃ : CollarLimit l m c k F χ₂ χ₃ 0 B) :
    Tendsto (fun p : ℝ × ι => exteriorEnergy (m p.2) (A p.2) (F p.2) (χ₃ p.2) p.1)
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => 4 * (B + B^2 + B^3) * √(√t)) (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa only [Real.sqrt_zero, mul_zero] using H.sqrt.sqrt.const_mul (4 * (B + B^2 + B^3))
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
  filter_upwards [h,hm,hf,h₁.eventually he,h₂.eventually he,h₃.eventually he]
    with i hi hmi hfi h₁i h₂i h₃i
  change dist (exteriorEnergy (m i) (A i) (F i) (χ₃ i) t) 0 < ε
  have H : 0 ≤ exteriorEnergy (m i) (A i) (F i) (χ₃ i) t := hi.reversible.psd _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg H,← heq]
  exact lt_of_le_of_lt (hi.exterior_energy hr hr' hb hmi hfi h₁i h₂i h₃i) hsmall

end AlternatingHeight.Heat

end

noncomputable section
/-! Off the support of a test, a spatial cutoff of its evolved label has
vanishing marked energy in the iterated short-time limit. -/

open ASM.Paper.Surface ASM.Paper.Calibration Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves SpatialCollar

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {O : Set Plane} {f : Plane → ℝ} {δ : ℝ} {l : Filter ℕ}

set_option maxHeartbeats 400000 in
theorem exterior_mask (hl : l ≤ atTop) (he : 0 < δ) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (ho : IsOpen O) (hdO : O ⊆ liquid) (hf : Effective.Test O f) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ O ∧ ∃ χ : Plane → ℝ,
      (∀ z, |χ z| ≤ 1) ∧ (∀ z, χ z ≠ 1 → z ∈ K) ∧
      Tendsto (fun p : ℝ × ℕ => exteriorEnergy (scaledMass (R p.2)) (operator (R p.2))
        (sampled (R p.2) f) (sampleMark χ) p.1) (shortTime l) (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := test_bound hf
  obtain ⟨K,hK,hU,s,L,hL,hB,hd,hz,hk⟩ := distance hf.2.1 ho hf.2.2 B
  obtain ⟨h₁,h₂,h₃⟩ := three (φ := f) (a := 0) hL
    (fun x => by simpa using (hb x).trans hB) hd (Or.inr ⟨rfl,hk⟩)
    (fun x hx => (hz _ (subset_tsupport f hx)).le)
  refine ⟨K,hK,hU,SpatialCollar.ramp s 5,SpatialCollar.ramp_bound _ _,fun z hne => hk z ?_,?_⟩
  · have := lt_of_not_ge (mt SpatialCollar.ramp_one hne)
    linarith only [this]
  have hr : ∀ x ∈ K, SmoothGrid.Regular x :=
    fun _ hx => SmoothGrid.liquid_regular (hdO (hU hx))
  obtain ⟨u,hu⟩ := collar_limit hl he h hK hr h₁
  obtain ⟨v,hv⟩ := collar_limit hl he h hK hr h₂
  obtain ⟨w,hw⟩ := collar_limit hl he h hK hr h₃
  have hi : (fun n => sampleMark (W := W n) (S := sites n) (1 : Plane → ℝ)) = 1 := by
    funext n e
    rfl
  rw [hi] at hu
  let M := max (max L 6) (max u (max v w))
  have hm : 6 ≤ M := le_max_of_le_left (le_max_right _ _)
  refine tendsto_exterior (l := l)
    (m := fun n => scaledMass (R n)) (A := fun n => operator (R n))
    (c := fun n => scaledLink (R n)) (k := fun n => scaledKill (R n))
    (F := fun n => sampled (R n) f)
    (χ₁ := fun _ => sampleMark (SpatialCollar.ramp s 1))
    (χ₂ := fun _ => sampleMark (SpatialCollar.ramp s 3))
    (χ₃ := fun _ => sampleMark (SpatialCollar.ramp s 5))
    (by linarith only [hm] : 0 ≤ M)
    ((h.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ hn => hn.1.links hn.2)
    (h.mono fun _ hn => hn.mass_bound.trans hm)
    (h.mono fun _ hn e => (hn.sample_bound h₁.bound e).trans
      (le_max_of_le_left (le_max_left _ _))) (hu M ?_) (hv M ?_) (hw M ?_)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! The short-time pairing with the Poisson solution of an exterior
observable vanishes. The exterior part is estimated in energy, and
only long crossing marks can contribute to the interior part. -/

open ASM.Paper.Surface ASM.Paper.Calibration Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {O : Set Plane} {l : Filter ℕ} {δ H : ℝ} {f : Plane → ℝ}
    {Y : ∀ n, Board (sites n) (W n) → ℝ}
    {q : ∀ n, Edge (Board (sites n) (W n)) → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)

set_option maxHeartbeats 400000 in
private theorem pairing_div (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hq : ∀ᶠ n in l, (R n).graph.div (q n) = Y n) :
    ∀ᶠ p in shortTime l, resPair m₀ A₀ (labels R f) q p =
      pair (fun _ => scale W p.2) (Y p.2) ((R p.2).graph.div
        (res (operator (R p.2)) p.1 (sampled (R p.2) f))) := by
  have he := label_evolves hl h f
  filter_upwards [shortTime.pos,shortTime.size.eventually he,shortTime.size.eventually h,
    shortTime.size.eventually hq,shortTime.size.eventually (diffusion_pos hl),
    shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl)] with p ht hx hr hy hd hn
  rw [resPair,(hr.links hn).reversible.symm,← hx _ ht.le]
  unfold Network.scoreGrad smoothed Network.source Network.boardOp
  rw [scaledMass,Network.markWeight,(R p.2).graph.adjoint_scaled _ hd.ne',hy,pair_comm,operator,
    (R p.2).graph.div_res _ _ _ hd (R p.2).curl (R p.2).M_nonpos hr.kill ht.le]
  rfl

private theorem div_split {V E : Type} [Fintype E] (G : Network V E) (χ w : E → ℝ) :
    G.div w = G.div (χ * w) + G.div (w - χ * w) := by
  funext x
  simp only [Network.div,Pi.add_apply,Pi.sub_apply,mul_sub,sum_sub_distrib]
  abel

set_option maxHeartbeats 600000 in
theorem Exterior.zero (hY : Exterior l O Y) (hl : l ≤ atTop) (he : 0 < δ)
    (h : ∀ᶠ n in l, Bulk (R n) δ) (ho : IsOpen O) (hu : O ⊆ liquid)
    (hH : 0 ≤ H) (hy : ∀ᶠ n in l, pair (fun _ => scale W n) (Y n) (Y n) ≤ H)
    (hq : ∀ᶠ n in l, (R n).graph.div (q n) = Y n) (hf : Effective.Test O f) :
    Tendsto (resPair m₀ A₀ (labels R f) q) (shortTime l) (𝓝 0) := by
  obtain ⟨K,hK,hO,χ,hχ,hk,hx⟩ := exterior_mask hl he h ho hu hf
  let w (p : ℝ × ℕ) := res (operator (R p.2)) p.1 (sampled (R p.2) f)
  let v (p : ℝ × ℕ) := sampleMark χ * w p
  let F (p : ℝ × ℕ) (u : Edge (Board (sites p.2) (W p.2)) → ℝ) :=
    pair (fun _ => scale W p.2) (Y p.2) ((R p.2).graph.div u)
  have hout : Tendsto (fun p => F p (v p)) (shortTime l) (𝓝 0) := by
    apply zero_of_sq_le (by simpa only [mul_zero] using hx.const_mul H :
      Tendsto (fun p : ℝ × ℕ => H * exteriorEnergy (scaledMass (R p.2)) (operator (R p.2))
        (sampled (R p.2) f) (sampleMark χ) p.1) (shortTime l) (𝓝 0))
    filter_upwards [shortTime.size.eventually hy,
      shortTime.size.eventually (diffusion_pos hl)] with p hp hb
    have hc : 0 < scale W p.2 := normalizer_pos _ _
    have hd := (R p.2).graph.scaled_div (R p.2).z (R p.2).coeff hb hc
      (fun i => ((R p.2).coeff_pos i).le) (v p)
    exact (pair_sq_le (fun _ => hc.le) _ _).trans (mul_le_mul hp hd
      (sum_nonneg fun x _ => mul_nonneg hc.le (mul_self_nonneg _)) hH)
  obtain ⟨B,_,hb⟩ := test_bound hf
  have hin : Tendsto (fun p => F p (w p - v p)) (shortTime l) (𝓝 0) := by
    refine hY.long_limit (R := R) (B := B+B) hl (h.mono fun _ r => r.toLocalRule)
      ho hu hK hO hH hy (fun p => w p - v p) ?_
    filter_upwards [shortTime.size.eventually h,shortTime.pos,
      shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl)] with p hr ht hn e
    have hw : |w p e| ≤ B := (hr.links hn).reversible.res_bound ht.le (hr.sample_abs hb) e
    dsimp only [Pi.sub_apply,v,Pi.mul_apply,sampleMark]
    refine ⟨(abs_sub _ _).trans (add_le_add hw ?_),fun hne => hk _ ?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ _)).trans hw
    intro he'
    exact hne (by rw [he',one_mul,sub_self])
  have hlim := hout.add hin
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [pairing_div (f := f) hl h hq] with p hp
  rw [hp,div_split _ (sampleMark χ),pair_add]

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! An exterior observable reads a harmonic response after dividing by
the local activity. No continuity of the limiting reading is required. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Effective

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {O Λ : Set Plane} {δ : ℝ}
    {m F : Plane → ℝ} {M : Plane → Fin 2 → Fin 2 → ℝ}
    {Y : ∀ n, Board (sites n) (W n) → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "μ" => volume.restrict Λ
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ

private theorem identify_response [IsFiniteMeasure μ] {u : Plane → ℝ} {V : Plane → Fin 2 → ℝ}
    (hΛ : IsOpen Λ) (hf : MemLp F 2 μ) (hm : MemLp m ⊤ μ)
    (hpos : ∀ᵐ z ∂μ, 0 < m z) (hu : Sobolev e₂ μ Λ u V)
    (hr : ∀ φ, Effective.Test Λ φ → (∫ z, φ z * m z * u z ∂μ) = ∫ z, φ z * F z ∂μ) :
    Sobolev e₂ μ Λ (F / m) V := by
  have hi : MemLp (fun z => u z * m z) 2 μ := hu.value.mul hm
  have hz : ∀ᵐ z ∂μ, z ∈ Λ → u z * m z - F z = 0 := by
    refine ae_zero_of_tests (f := fun z => u z * m z - F z) hΛ
      ((hi.sub hf).integrable (by norm_num)) ?_
    intro φ hφ
    have h1 : Integrable (fun z => φ z * (u z * m z)) μ := hφ.mem.integrable_mul hi
    have h2 : Integrable (fun z => φ z * F z) μ := hφ.mem.integrable_mul hf
    simp only [mul_sub,integral_sub h1 h2]
    apply sub_eq_zero.mpr
    simp_rw [mul_comm (u _) (m _),← mul_assoc]
    exact hr φ hφ
  have he : u =ᵐ[μ] F / m := by
    filter_upwards [ae_restrict_mem hΛ.measurableSet,hpos,hz] with z h h1 h2
    exact (eq_div_iff h1.ne').mpr (sub_eq_zero.mp (h2 h))
  refine ⟨hu.value.ae_eq he,hu.field,?_⟩
  intro φ hφ i
  rw [integral_congr_ae (he.symm.mono fun z hz => congrArg (Effective.grad e₂ φ z i * ·) hz)]
  exact hu.parts φ hφ i

theorem Exterior.mono {l l' : Filter ℕ} (h : Exterior l O Y) (hl : l' ≤ l) :
    Exterior l' O Y := fun K hk hu => (h K hk hu).filter_mono hl

set_option maxHeartbeats 600000 in
theorem Exterior.harmonic (hY : Exterior ℓ O Y) (hl : ℓ ≤ atTop) (hδ : 0 < δ)
    (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hM : Represents e₂ ν liquid M (physicalForm U R))
    (hp : ∀ Ω : Set Plane, IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ liquid →
      Effective.Patch e₂ ν Ω m M (physicalForm U R) ℓ m₀ A₀ (labels R))
    (ho : IsOpen O) (hu : O ⊆ liquid)
    (hb : ∃ B, ∀ᶠ n in ℓ, 𝔼 x, (Y n x)^2 ≤ B)
    (ha : AEStronglyMeasurable F (volume.restrict O))
    (hf : ∀ K : Set Plane, IsCompact K → K ⊆ O → ∃ B : ℝ, ∀ z ∈ K, |F z| ≤ B)
    (hread : ∀ φ, Effective.Test O φ → Tendsto (fun n => 𝔼 x, Y n x * meshScore (W n) φ x) ℓ
      (𝓝 (∫ z, φ z * F z)))
    (hΛ : IsOpen Λ) (hk : IsCompact (closure Λ)) (hd : closure Λ ⊆ O) :
    ∃ V, Sobolev e₂ μ Λ (F / m) V ∧ Harmonic e₂ μ Λ M V := by
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_square.measure_lt_top⟩
  have hO : Λ ⊆ O := subset_closure.trans hd
  have hL := hd.trans hu
  have ht : (ν).restrict Λ = μ :=
    Measure.restrict_restrict_of_subset ((hO.trans hu).trans liquid_subset)
  have hlinks : ∀ᶠ n in ℓ, Links (m₀ n) (A₀ n) (scaledLink (R n)) (scaledKill (R n)) :=
    (h.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ h' => h'.1.links h'.2
  obtain ⟨B,hb⟩ := hb
  obtain ⟨q,hq,hl2,he⟩ := fluct_poisson hl hδ h hb
  have hP := hp Λ hΛ hk hL
  obtain ⟨_,hm⟩ := hP.activity
  obtain ⟨_,hJ,hc⟩ := hP.controls
  obtain ⟨_,hA⟩ := hM.coeff hΛ hk hL
  have hT := hP.trials hM (hO.trans hu)
  obtain ⟨u,V,hr,hs,_,_,_,hEq⟩ := hT.recover hlinks hm hl2 hΛ
    (ae_restrict_mem hΛ.measurableSet) hA hc hJ hP.regular hP.equation
    (d := fun _ => B) he tendsto_const_nhds
  have h0 := hm.pos
  have hw := hm.mem
  rw [ht] at hr hs h0 hw hEq
  refine ⟨V,?_,?_⟩
  · let : IsFiniteMeasure μ := ht ▸ inferInstanceAs (IsFiniteMeasure ((ν).restrict Λ))
    obtain ⟨C,hC⟩ := hf _ hk hd
    have hF : MemLp F 2 μ := by
      apply MemLp.of_bound (ha.mono_measure (Measure.restrict_mono hO le_rfl)) C
      filter_upwards [ae_restrict_mem hΛ.measurableSet] with z hz
      exact (Real.norm_eq_abs _).trans_le (hC z (subset_closure hz))
    apply identify_response hΛ hF hw h0 hs
    intro φ hφ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hφ.out hz])
      (f := fun z => φ z * F z)]
    apply tendsto_nhds_unique (hr _ hφ)
    apply (hread _ (hφ.mono hO)).congr'
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl,hq] with n hn hq'
    exact (fluct_mesh hn hq' φ).symm
  have hB : 0 ≤ B := by
    obtain ⟨n,hn⟩ := hb.exists
    exact (expect_nonneg fun _ _ => sq_nonneg _).trans hn
  have hy := hb.mono fun n hn => (fluct_le (Y n)).trans hn
  have := Network.shortTime_neBot (l := ℓ)
  intro φ hφ
  exact tendsto_nhds_unique (hEq φ hφ)
    (hY.fluct.zero hl hδ h ho hu hB hy hq (hφ.mono hO))

end AlternatingHeight.Heat.Edge
