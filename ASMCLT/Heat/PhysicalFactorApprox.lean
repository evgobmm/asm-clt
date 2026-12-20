module

public import ASMCLT.Heat.ParallelCost

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace AlternatingHeight.Heat.Network

section
/-! The antisymmetric part of two raw directional tests. Subtract the
reading at the shared board from each endpoint average in the near-pair
identity. The common reading contributes a symmetric bilinear form. -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    (far : E → E → Prop) (f g : E → ℝ) (H : V → ℝ)

def nearSide (x : V) (e : E) :=
  ∑ i, G.nearInc far x e i * (f e - f i)

def sideLabel (e : E) :=
  g e * (G.nearSide far f (G.dst e) e + G.nearSide far f (G.src e) e)

private def centeredPair (x : V) (e i : E) :=
  G.nearWeight far x e i * (f e-f i) * (g e * (G.meanEnds H e - H x))

omit [Fintype V] [Fintype E] in
private theorem center_inc (x : V) (e : E) :
    2 * G.inc x e * (G.meanEnds H e - H x) = -G.touch x e * G.jump H e := by
  simp only [inc,touch,meanEnds,jump]
  split_ifs <;> try simp_all only
  all_goals ring

private theorem center_sum :
    2 * (∑ x, ∑ e, ∑ i, G.centeredPair far f g H x e i) =
      -∑ e, G.edgeCov H (G.sideLabel far f g) e := by
  rw [sum_comm,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  calc
    _ = -(∑ x, G.touch x e * G.nearSide far f x e) * G.jump H e * g e := by
      simp only [nearSide,centeredPair,nearWeight,mul_sum,← sum_neg_distrib,sum_mul]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      linear_combination G.nearInc far x e i * (f e-f i) * g e * G.center_inc H x e
    _ = _ := by
      rw [G.sum_touch (fun x => G.nearSide far f x e)]
      simp only [sideLabel,edgeCov,jump]
      ring

private def localPair (x : V) (e i : E) :=
  G.nearWeight far x e i * (f e-f i) * (g e-g i)

variable {G far f}

private theorem center_pair (hf : G.FarCancel far f) (g : E → ℝ) (H : V → ℝ) :
    (∑ x, ∑ e, ∑ i, G.nearWeight far x e i * (f e-f i) *
      (g e * G.meanEnds H e - g i * G.meanEnds H i)) =
    (∑ x, ∑ e, ∑ i, H x * G.localPair far f g x e i) -
      ∑ e, G.edgeCov H (G.sideLabel far f g) e := by
  rw [sub_eq_add_neg,← G.center_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  let F := G.centeredPair far f g H x
  have hs : (∑ e, ∑ i, F i e) = ∑ e, ∑ i, F e i := sum_comm
  suffices he : (∑ e, ∑ i, G.nearWeight far x e i * (f e-f i) *
      (g e * G.meanEnds H e - g i * G.meanEnds H i)) =
      ∑ e, ∑ i, (H x * G.localPair far f g x e i + F e i + F i e) by
    simp only [sum_add_distrib,← mul_sum] at he ⊢
    unfold F at hs he
    linarith only [he,hs]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  simp only [F,centeredPair,localPair,hf.weight_symm x i e]
  ring

private theorem expand_raw (hf : G.FarCancel far f) (g : E → ℝ) (H : V → ℝ) :
    (∑ x, G.div f x * G.along g H x) =
      (∑ x, H x * G.div f x * G.div g x) -
      (∑ e, G.mult e * G.unitJump e * f e * (g e * G.meanEnds H e)) +
      ((∑ x, ∑ e, ∑ i, H x * G.localPair far f g x e i) -
        ∑ e, G.edgeCov H (G.sideLabel far f g) e)/2 := by
  have ht := hf.near_pair (fun e => g e * G.meanEnds H e)
  rw [center_pair hf] at ht
  have he : (∑ e, G.edgeCov (G.div f) (fun i => g i * G.meanEnds H i) e) =
      ∑ e, G.edgeCov (G.div f) g e * G.meanEnds H e :=
    sum_congr rfl fun _ _ => by unfold edgeCov; ring
  rw [he,G.product_along] at ht
  linarith only [ht]

theorem raw_antisym (hf : G.FarCancel far f) {g : E → ℝ} (hg : G.FarCancel far g)
    (H : V → ℝ) :
    (∑ x, (G.div f x * G.along g H x - G.div g x * G.along f H x)) =
      ((∑ e, G.edgeCov H (G.sideLabel far g f) e) -
        ∑ e, G.edgeCov H (G.sideLabel far f g) e)/2 := by
  rw [sum_sub_distrib,expand_raw hf,expand_raw hg]
  have h₁ (x) : H x * G.div g x * G.div f x = H x * G.div f x * G.div g x := by ring
  have h₂ (e) : G.mult e * G.unitJump e * g e * (f e * G.meanEnds H e) =
      G.mult e * G.unitJump e * f e * (g e * G.meanEnds H e) := by ring
  have h₃ (x e i) : G.localPair far g f x e i = G.localPair far f g x e i := by
    unfold localPair
    ring
  simp only [h₁,h₂,h₃]
  ring
end

section
/-! A finite raw-pair estimate using board energy and the second moment
of the incident label differences. -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    {c n : ℝ} {H : V → ℝ}

omit [Fintype V] in
private theorem raw_young (hn : 0 < n) (H : V → ℝ) (q : E → ℝ) :
    n * |∑ e, G.edgeCov H q e| ≤ n^2 * G.energy H + pair G.mass q q := by
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hn.le)
  rw [mul_sum,energy,mul_sum,pair,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hm := G.mass_pos e
  have h₀ : G.edgeCov H q e = G.mass e * (G.d H e * q e) := by
    have := G.len_pos e
    unfold edgeCov mass d
    field_simp
  rw [h₀,abs_mul,abs_of_pos hm,mul_comm n,mul_assoc]
  calc
    _ = G.mass e * |n * (G.d H e * q e)| := by rw [abs_mul n,abs_of_pos hn,mul_comm n]
    _ ≤ G.mass e * ((n * G.d H e)^2 + (q e)^2) := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      rw [abs_le]
      constructor <;> nlinarith only [sq_nonneg (n * G.d H e + q e),
        sq_nonneg (n * G.d H e - q e),sq_nonneg (n * G.d H e),sq_nonneg (q e)]
    _ = _ := by ring

variable {G} {far : E → E → Prop} {f g : E → ℝ}

theorem raw_energy (hf : G.FarCancel far f) (hg : G.FarCancel far g)
    (hn : 0 < n) (hc : 0 < c) {C K : ℝ}
    (he : pair (fun _ => c) H (G.A (n^2) H) ≤ C)
    (hfg : c * pair G.mass (G.sideLabel far f g) (G.sideLabel far f g) ≤ K)
    (hgf : c * pair G.mass (G.sideLabel far g f) (G.sideLabel far g f) ≤ K) :
    |pair (fun _ => c) (G.div f) (G.direction g H) -
      pair (fun _ => c) (G.div g) (G.direction f H)| ≤ (C+K)/n := by
  have ha : c * (n^2 * G.energy H) ≤ C := by
    rw [← G.energy_eq,mul_sum,mul_sum]
    refine (sum_congr rfl fun x _ => ?_).le.trans he
    rw [A_apply]
    ring
  have hb (q : E → ℝ) (h : c * pair G.mass q q ≤ K) :
      n * (c * |∑ e, G.edgeCov H q e|) ≤ C + K := by
    linarith only [ha,h,mul_le_mul_of_nonneg_left (G.raw_young hn H q) hc.le]
  rw [G.direction_cancel,raw_antisym hf hg,abs_mul,abs_of_pos hc,abs_div,
    abs_of_pos (show (0:ℝ)<2 by norm_num),le_div_iff₀ hn]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)) hc.le) hn.le)
  linarith only [hb _ hfg,hb _ hgf]
end

end AlternatingHeight.Heat.Network

end

noncomputable section
/-! The local cost in the raw skew term is bounded using the variation
of the first label and the support of the second one. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {R : Rank (Board S W)}
  {p : Lattice} {L : ℝ} {e : Edge (Board S W)} {f g : Edge (Board S W) → ℝ}

private theorem side_bound (h : Root R p A L f)
    (he : e ∈ patch e.lo p A) {y : Board S W} (hy : Close e.lo y) :
    |R.graph.nearSide Far f y e| ≤ 16*L*load A e.lo.val p^2 := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (h.side_sum hy he))
  exact le_of_eq (sum_congr rfl fun i _ => by rw [abs_mul,abs_sub_comm,← abs_mul])

theorem Root.side_cost (h : Root R p A L f) (hp : p ∈ e.support) (hg : |g e| ≤ 1) :
    R.graph.mass e * (R.graph.sideLabel Far f g e * R.graph.sideLabel Far f g e) ≤
      4096 * L^2 * (budget A e.lo.val p:ℝ)^60 := by
  have he : e ∈ patch e.lo p A := in_patch h.pos (mem_through.mpr ⟨Or.inl rfl,hp⟩)
  have hi : Incident e.lo e := Or.inl rfl
  have hd : |R.graph.sideLabel Far f g e| ≤ 32*L*load A e.lo.val p^2 := by
    rw [Network.sideLabel,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hg).trans
    apply (abs_add_le ..).trans
    exact (add_le_add (side_bound h he (hi.close (.inr rfl)))
      (side_bound h he (Close.refl e.lo))).trans_eq (by ring)
  have hm : R.graph.mass e ≤ 4 * load A e.lo.val p := by
    rw [Network.mass,h.rule.len]
    exact mul_le_mul (h.rule.mult e) (h.length_bound he) (by positivity) (by norm_num)
  rw [← sq,← sq_abs]
  refine (mul_le_mul hm (pow_le_pow_left₀ (abs_nonneg _) hd 2) (sq_nonneg _)
    ((R.graph.mass_pos e).le.trans hm)).trans_eq ?_
  unfold load
  ring

section Sample
variable {K : Set Plane} {C c : ℝ} {φ ψ : Plane → ℝ}
  {R : Rank (Board (sites n) W)}

private theorem tax_lip (hL : 0 ≤ L) (hφ : ∀ x y, |φ x-φ y| ≤ L * dist x y) (p q : Lattice) :
    |(φ ∘ meshPoint n) p - (φ ∘ meshPoint n) q| ≤
      (((A:ℝ)+L)/n) * (Sweep.tax p q:ℝ) := by
  refine (hφ _ _).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg A)) _ dist_nonneg (by positivity)
  simp only [meshPoint,Prod.dist_eq,Real.dist_eq,← sub_div,abs_div,Nat.abs_cast,Sweep.tax,
    Int.cast_add,Int.cast_abs,Int.cast_sub,max_le_iff]
  constructor <;> gcongr <;> simp

def rawConstant (A : ℕ) (L C c : ℝ) := (8 * budgetCost A (60+2) C c) * (4096*((A:ℝ)+L)^2)

theorem sample_side_cost (h : LocalRule R) (hA : 0 < A) (hC : 0 ≤ C)
    (ht : ∀ p, meshPoint n p ∈ K → Sweep.square p (n/A) ⊆ sites n ∧
      RunTail (sites n) W p A C c)
    (hφ : ∀ x, |φ x| ≤ 1) (hψ : ∀ x, |ψ x| ≤ 1)
    (hs : ∀ x, ψ x ≠ 0 → x ∈ K)
    (hL : 0 ≤ L) (hl : ∀ x y, |φ x-φ y| ≤ L * dist x y)
    (hn : (A:ℝ) + L ≤ n) :
    let u := R.graph.sideLabel Far (sampled R φ) (sampled R ψ)
    normalizer (sites n) W * pair R.graph.mass u u ≤ rawConstant A L C c := by
  let T := (sites n).filter (fun p => meshPoint n p ∈ K)
  let u := R.graph.sideLabel Far (sampled R φ) (sampled R ψ)
  let w (e : Edge (Board (sites n) W)) := R.graph.mass e * (u e * u e)
  let B := ((A:ℝ)+L)/n
  have h₀ : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hb : (A:ℝ) ≤ B*n := by unfold B; rw [div_mul_cancel₀ _ h₀.ne']; linarith
  have hw (e) (he : w e ≠ 0) : ∃ p ∈ e.support, p ∈ T ∧
      w e ≤ 4096*B^2*(budget A e.lo.val p:ℝ)^60 := by
    have hne : sampled R ψ e ≠ 0 := fun he' => he (by simp [w,u,Network.sideLabel,he'])
    obtain ⟨p,hp,hk⟩ : ∃ p ∈ e.support, meshPoint n p ∈ K := by
      by_contra! hx
      apply hne
      rw [sampled,h.avg_eq,sum_eq_zero,zero_div]
      exact fun p hp => by_contra fun h' => hx p hp (hs _ h')
    have hroot : Root R p A B (sampled R φ) := h.root hA (ht p hk).1 hb
      ((div_le_one h₀).mpr hn) (fun p => hφ _) (tax_lip hL hl)
    exact ⟨p,hp,mem_filter.mpr ⟨e.support_site hp,hk⟩,hroot.side_cost hp (h.sample_abs hψ e)⟩
  refine (weighted_charge (T := T) hA (fun p hp => (ht p (mem_filter.mp hp).2).2) 60
    (fun _ => 4096*B^2) w (fun _ => by positivity) hw).trans ?_
  rw [sum_const,nsmul_eq_mul,rawConstant]
  have hc := budgetCost_nonneg A (60+2) hC c
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcard := (Nat.cast_le.mpr (card_le_card (show T ⊆ sites n from filter_subset ..))).trans
    (Outer.card_sites_le n)
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4096*B^2)).trans_eq ?_
  unfold B
  field_simp

end Sample
end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Symmetry at vanishing mesh for two spatial labels and every family
of board observables with bounded diffusive energy. -/

open ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {δ C L : ℝ} {K : Set Plane} {f g : Plane → ℝ}
    {H : ∀ n, Board (sites n) (W n) → ℝ}

theorem raw_symmetry (hl : l ≤ atTop) (_hδ : 0 < δ) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hh : BoardControl l (fun n => (R n).graph) diffusive (scale W) H C)
    (hk : IsCompact K) (hu : K ⊆ liquid) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (hs : ∀ x, f x ≠ 0 → x ∈ K) (ht : ∀ x, g x ≠ 0 → x ∈ K)
    (hL : 0 ≤ L) (h₁ : ∀ x y, |f x-f y| ≤ L * dist x y)
    (h₂ : ∀ x y, |g x-g y| ≤ L * dist x y) :
    RawSymmetry l (fun n => (R n).graph) diffusive (scale W) H (labels R f) (labels R g) := by
  have hr (z) (hz : z ∈ K) := SmoothGrid.liquid_regular (hu hz)
  obtain ⟨A,D,d,hA,hD,_,hm⟩ := (IsCompact_runs hk hr).interior hk (fun z hz => (hr z hz).1)
  intro s hpos
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (C + rawConstant A L D d)).mono_left hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [h,hh.energy,hh.rev,hm.filter_mono hl,
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((A:ℝ)+L))).filter_mono hl]
    with n hn he hv hmn hsize
  have h₀ : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hsize
  have htail (p) (hp : meshPoint n p ∈ K) := And.intro (hmn p hp).1 ((hmn p hp).2 (W n))
  have hfg := sample_side_cost hn.toLocalRule hA hD.le htail hf hg ht hL h₁ hsize
  have hgf := sample_side_cost hn.toLocalRule hA hD.le htail hg hf hs hL h₂ hsize
  rw [Real.norm_eq_abs]
  exact raw_energy (far_separation.linear_cancel (R n) (f ∘ meshPoint n))
    (far_separation.linear_cancel (R n) (g ∘ meshPoint n)) h₀ (normalizer_pos _ _)
    ((hv.energy_le hpos.le _).trans he) hfg hgf

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Localized approximation of a pair of smooth tests. -/

open ASM.Paper.Surface Filter Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network SquareHats

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε B C A M ρ σ : ℝ} {K D Ω : Set Plane} {f g : Plane → ℝ}
    {H : ∀ n, Board (sites n) (W n) → ℝ} {q : ∀ n, Edge (Board (sites n) (W n)) → ℝ}

theorem physical_approx (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hk : IsCompact K) (hu : K ⊆ liquid) (hσ : 0 < σ)
    (hΩ : ∀ x ∈ Ω, ∀ y, dist y x ≤ σ → y ∈ K)
    (hD : IsCompact D) (hv : D ⊆ liquid) (hρ : 0 < ρ)
    (hKD : ∀ x ∈ K, ∀ y, dist y x ≤ ρ → y ∈ D)
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g)
    (hq : ∀ᶠ n in l, pair (scaledMass (R n)) (q n) (operator (R n) (q n)) ≤ B)
    (hs : SpreadBound l (fun n => scaledLink (R n)) (fun _ => jumpSq D) q M)
    (hA : 1 ≤ A) (ha : ∀ᶠ N in atTop, ∀ i : Grid N K,
      MarkControl l (fun n => (R n).graph) diffusive (scale W) (hats R N K i) A)
    (hC : 6 ≤ C) (hc : A+1 ≤ C)
    (hh : BoardControl l (fun n => (R n).graph) diffusive (scale W) H C)
    (hr : ∀ φ : Plane → ℝ, (∀ z, |φ z| ≤ 1) → ∀ s, 0 < s →
      RegularDirection l (fun n => (R n).graph) diffusive (scale W)
        (labels R φ) (regularized (fun n => (R n).graph) diffusive H s))
    (δ : ℝ) (hd : 0 < δ) :
    Approximation l (fun n => (R n).graph) diffusive (scale W) H q
      (labels R f) (labels R g) C δ := by
  obtain ⟨d,ht,hi⟩ := interpolation_cost hl h hk hu hσ hΩ hf hg
  obtain ⟨P,hP⟩ := partition_test hl he h hk hu hσ hΩ hf hg
  have hd' := IsCompact_runs hD (fun _ hx => SmoothGrid.liquid_regular (hv hx))
  obtain ⟨J,hJ,hj⟩ := density_budget hl h hd' hKD
  obtain ⟨m,hm,hme⟩ := screen_error B M C P J hd hρ
  obtain ⟨N,hN,⟨hNρ,hNδ⟩,hiN,hNd,hPN,haN⟩ :=
    ((eventually_gt_atTop 0).and (hme.and
      (hi.and ((ht.eventually_lt_const hd).and (hP.and ha))))).exists
  have hsN : 0 < SquareHats.step N := by unfold SquareHats.step; positivity
  have hρ' : 6 * SquareHats.step N ≤ ρ :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans hNρ
  have hnρ : SquareHats.step N ≤ ρ := by linarith
  have hmark (i : Grid N K) := (haN i).mono (show A ≤ C by linarith)
  refine Approximation.of_partition (χ := screens W m)
    ⟨hPN C hC,hmark,?_,?_,?_,?_,div_budget hl h hq hs hKD hm hN hNρ,
      hj N hN hnρ⟩ (by positivity) hNδ
    (hiN.mono fun _ ht => ht.1.trans hNd.le) (hiN.mono fun _ ht => ht.2.trans hNd.le)
  · intro i
    exact (direction_control hl h hD hv (fun _ => hat_bound) (hat_mem hKD hN hnρ i)
      hA (haN i) (hr _ fun _ => hat_bound)).mono hc
  · intro i j
    exact raw_symmetry hl he h hh hD hv (fun _ => hat_bound) (fun _ => hat_bound)
      (hat_mem hKD hN hnρ i) (hat_mem hKD hN hnρ j)
      (show 0 ≤ 2*(N:ℝ) by positivity) (fun _ _ => hat_lip) (fun _ _ => hat_lip)
  · intro p
    apply hat_box hl he h hv hKD hC hm hN hρ' p _ _ (hmark _)
    simp [mem_neighbors,Sweep.mem_square]
  · exact fun p => hat_box hl he h hv hKD hC hm hN hρ' p _ p.property (hmark _)

end AlternatingHeight.Heat.Edge
