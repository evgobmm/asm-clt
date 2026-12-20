module

public import ASMCLT.Heat.ResolventLocal

@[expose] public section

noncomputable section
/-! Linear spatial labels, read by averaging over the interval of a move. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Edge
open Moves

def labels {W : ∀ n, ASM n} (R : ∀ n, Rank (Board (sites n) (W n))) :
    (Plane → ℝ) →ₗ[ℝ] (∀ n, Edge (Board (sites n) (W n)) → ℝ) where
  toFun φ n := sampled (R n) φ
  map_add' f g := by
    funext n e
    simp only [sampled,Network.d,Board.linear,Function.comp_apply,Pi.add_apply,add_mul,
      sum_add_distrib]
    ring
  map_smul' r f := by
    funext n e
    simp only [sampled,Network.d,Board.linear,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_assoc,← mul_sum]
    ring

theorem labels_apply {W : ∀ n, ASM n} (R : ∀ n, Rank (Board (sites n) (W n)))
    (φ : Plane → ℝ) (n : ℕ) : labels R φ n = sampled (R n) φ := rfl

variable {n : ℕ} {W : ASM n} {S : Finset Lattice} {R : Rank (Board S W)}
  {e : Edge (Board S W)} {K : Set Plane} {φ : Plane → ℝ} {B L : ℝ}

theorem LocalRule.sample_abs (h : LocalRule R) (hb : ∀ x, |φ x| ≤ B) (e : Edge (Board S W)) :
    |sampled R φ e| ≤ B := by simpa using h.sample_bound (a := 0) (by simpa using hb) e

theorem LocalRule.sample_support (h : LocalRule R) (hf : Effective.Test K φ)
    (he : sampled R φ e ≠ 0) : ∃ p ∈ e.support, meshPoint n p ∈ K := by
  by_contra! hx
  apply he
  rw [sampled,h.avg_eq,sum_eq_zero,zero_div]
  intro p hp
  change φ (meshPoint n p) = 0
  exact image_eq_zero_of_notMem_tsupport (fun ht => hx p hp (hf.2.2 ht))

theorem LocalRule.sample_diff (hn : 0 < n) (h : LocalRule R) (hf : Effective.Regular φ L)
    {p : Lattice} (hp : p ∈ e.support) :
    |sampled R φ e - φ (meshPoint n p)| ≤ L * (#e.support / (n:ℝ)) := by
  apply h.avg_bound
  intro q hq
  apply (hf.lip _ _).trans
  apply mul_le_mul_of_nonneg_left _ hf.pos
  rw [← dist_eq_norm,dist_comm,le_div_iff₀ (by positivity)]
  exact mesh_range hn (small_diam hp hq).mem

theorem test_bound (hf : Effective.Test K φ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |φ x| ≤ B := by
  obtain ⟨B,hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
  exact ⟨B,(norm_nonneg _).trans (hB 0),by simpa [Real.norm_eq_abs] using hB⟩

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Products of spatial readings differ from the reading of a product
only by interval oscillations. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n A : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
    {f g : Plane → ℝ} {B D L M C c : ℝ} {K : Set Plane}

local notation "Mark" => Edge (Board (sites n) W)

theorem LocalRule.sample_product (h : LocalRule R) (hn : 0 < n)
    (hf : Effective.Regular f L) (hg : Effective.Regular g M)
    (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |g x| ≤ D) (e : Mark) :
    |sampled R f e * sampled R g e - sampled R (f*g) e| ≤
      (B*M+D*L) * (#e.support/(n:ℝ)) := by
  rw [abs_sub_comm]
  apply h.avg_bound
  intro p hp
  let x := meshPoint n p
  change |f x*g x - _| ≤ _
  rw [show f x*g x - sampled R f e * sampled R g e =
    sampled R f e * (g x - sampled R g e) + g x * (f x - sampled R f e) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm,abs_sub_comm (f x),add_mul,mul_assoc,mul_assoc]
  exact add_le_add
    (mul_le_mul (h.sample_abs hB _) (h.sample_diff hn hg hp)
      (abs_nonneg _) ((abs_nonneg _).trans (hB x)))
    (mul_le_mul (hD x) (h.sample_diff hn hf hp) (abs_nonneg _) ((abs_nonneg _).trans (hD x)))

private theorem product_estimate (h : LocalRule R) (hn : 0 < n)
    (hA : 0 < A) (hC : 0 ≤ C) (ht : ∀ p, meshPoint n p ∈ K → RunTail (sites n) W p A C c)
    (hf : Effective.Test K f) (hfg : Effective.Test K (f*g))
    (hd : ∀ e : Mark, |sampled R f e * sampled R g e - sampled R (f*g) e| ≤
      B * (#e.support/(n:ℝ))) :
    let u := sampled R f * sampled R g - sampled R (f*g)
    pair (scaledMass R) u u ≤ 8 * (4 * B^2) * budgetCost A (3+2) C c / (n:ℝ)^2 := by
  let u := sampled R f * sampled R g - sampled R (f*g)
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (b := (normalizer (sites n) W / (n:ℝ)^2) *
    ∑ e, R.graph.mass e * ((n:ℝ)*u e)^2) ?_
    (charge_bound hn hA hC (by positivity) ht 3 _ ?_)
  · simp only [pair,scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_le_sum fun e _ => le_of_eq (by ring)
  intro e he
  obtain ⟨p,hp,hk⟩ : ∃ p ∈ e.support, meshPoint n p ∈ K := by
    by_cases ha : sampled R f e = 0
    · exact h.sample_support hfg (fun hv => he (by simp [u,ha,hv]))
    exact h.sample_support hf ha
  refine ⟨p,hp,hk,?_⟩
  have hs : (n:ℝ)*|u e| ≤ B * #e.support := by
    rw [← le_div_iff₀' (by positivity),mul_div_assoc]
    exact hd e
  have hu : ((n:ℝ)*u e)^2 ≤ (B * #e.support)^2 :=
    sq_le_sq.mpr (by rw [abs_mul,Nat.abs_cast]; exact hs.trans (le_abs_self _))
  have hm : R.graph.mass e ≤ 4 * #e.support := by
    rw [Network.mass,h.len]
    exact mul_le_mul_of_nonneg_right (h.mult e) (by positivity)
  refine (mul_le_mul hm hu (sq_nonneg _) (by positivity)).trans ?_
  rw [show 4 * (#e.support:ℝ) * (B * #e.support)^2 = 4 * B^2 * (#e.support:ℝ)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (length_budget hA hp) 3) (by positivity)

theorem mass_close {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {δ : ℝ} (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hr : ∀ x ∈ K, SmoothGrid.Regular x)
    (hf : Effective.Test K f) (hg : Effective.Test K g) :
    MassClose l (fun n => scaledMass (R n)) (labels R f * labels R g) (labels R (f*g)) := by
  obtain ⟨A,C,c,hA,hC,_,ht⟩ := IsCompact_runs hf.2.1 (fun x hx => hr x (hf.2.2 hx))
  obtain ⟨B,_,hB⟩ := test_bound hf
  obtain ⟨D,_,hD⟩ := test_bound hg
  obtain ⟨L,hL⟩ := hf.regular
  obtain ⟨M,hM⟩ := hg.regular
  let b := 8 * (4 * (B*M+D*L)^2) * budgetCost A (3+2) C c
  have hu : Tendsto (fun n : ℕ => b / (n:ℝ)^2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.mono_left hl))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with n hn hn'
    exact (hn.links hn').reversible.sq_nonneg _
  filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl,ht.filter_mono hl] with n hn hn' ht'
  have hf' : Effective.Test (tsupport f) f := ⟨hf.1,hf.2.1,Set.Subset.rfl⟩
  exact product_estimate hn.toLocalRule hn' hA hC.le (fun p hp => ht' p hp _)
    hf' (hf'.mul hg.1) (hn.sample_product hn' hL hM hB hD)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Sum local mark estimates with a site-dependent weight. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n A : ℕ} {W : ASM n} {T : Finset Lattice} {C c : ℝ}

local notation "Mark" => Edge (Board (sites n) W)

theorem weighted_charge (hA : 0 < A) (ht : ∀ p ∈ T, RunTail (sites n) W p A C c)
    (j : ℕ) (g : Lattice → ℝ) (w : Mark → ℝ) (hg : ∀ p, 0 ≤ g p)
    (hw : ∀ e, w e ≠ 0 → ∃ p ∈ e.support, p ∈ T ∧
      w e ≤ g p * (budget A e.lo.val p : ℝ)^j) :
    normalizer (sites n) W * ∑ e, w e ≤ (8 * budgetCost A (j+2) C c) * ∑ p ∈ T, g p := by
  let u (x : Board (sites n) W) (p : Lattice) (e : Mark) :=
    if e ∈ through x p then g p * (budget A x.val p : ℝ)^j else 0
  have hu (x p e) : 0 ≤ u x p e := by
    unfold u
    split
    · exact mul_nonneg (hg _) (by positivity)
    exact le_rfl
  have h₁ : (∑ e, w e) ≤ ∑ x, ∑ p ∈ T, ∑ e, u x p e := by
    simp_rw [sum_comm (s := T)]
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun e _ => ?_
    by_cases he : w e = 0
    · rw [he]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu ..
    obtain ⟨p,hp,ht,hh⟩ := hw e he
    have hf : e ∈ through e.lo p := mem_through.mpr ⟨Or.inl rfl,hp⟩
    refine le_trans (b := u e.lo p e) (by simpa [u,hf] using hh) ?_
    exact (single_le_sum (f := fun q => u e.lo q e) (fun _ _ => hu ..) ht).trans
      (single_le_sum (f := fun x => ∑ q ∈ T, u x q e)
        (fun _ _ => sum_nonneg fun _ _ => hu ..) (mem_univ e.lo))
  have h₂ (x : Board (sites n) W) (p : Lattice) :
      ∑ e, u x p e ≤ (8*g p)*(budget A x.val p:ℝ)^(j+2) := by
    have h : (#(through x p):ℝ) ≤ 8 * (budget A x.val p:ℝ)^2 := by
      exact_mod_cast through_card (x := x) (p := p) (fun _ he => length_le_budget hA he)
    simp only [u,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (hg _) (by positivity))).trans_eq
      (by rw [pow_add]; ring)
  refine (mul_le_mul_of_nonneg_left h₁ (normalizer_pos _ _).le).trans ?_
  rw [normalizer,← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card,expect_sum_comm,mul_sum]
  refine sum_le_sum fun p hp => (expect_le_expect fun x _ => h₂ x p).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left ((ht p hp).moment (j+2))
    (mul_nonneg (by norm_num) (hg _))).trans_eq (by ring)

end AlternatingHeight.Heat.Edge

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Edge
open Moves

section
/-! First-order estimates on linked readings. The spatial gradient is
evaluated at a single site, while all higher derivatives are absorbed in
a term that vanishes as the board size grows. -/

variable {n A : ℕ} {W : ASM n} {S : Finset Lattice} {R : Rank (Board S W)}
    {φ : Plane → ℝ} {L : ℝ} {p : Lattice} {e f : Edge (Board S W)}

local notation "Mark" => Edge (Board S W)

private theorem taylor_mesh (hn : 0 < n) (hf : Effective.Regular φ L)
    {x y : Plane} {b : ℝ} (hb : 1 ≤ b) (hd : dist x y * n ≤ b ^ 2) :
    (n:ℝ) * |φ y - φ x| ≤ (‖fderiv ℝ φ x‖ + L/n)*b^4 := by
  have h₀ := hf.pos
  have h₁ := hf.taylor x y
  have h₂ := (fderiv ℝ φ x).le_opNorm (x-y)
  rw [Real.norm_eq_abs] at h₂
  have h₃ := (abs_sub_le (φ x-φ y) (fderiv ℝ φ x (x-y)) 0)
  simp only [sub_zero] at h₃
  rw [dist_eq_norm] at hd
  rw [abs_sub_comm]
  have h₄ := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr hd
  have h₅ : ‖x-y‖ ≤ b^4/(n:ℝ) := h₄.trans
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hb (by decide)) (by positivity))
  refine (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add h₁ h₂)) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₄ 2) h₀)
    (mul_le_mul_of_nonneg_left h₅ (norm_nonneg _))) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp
  ring

private theorem taylor_sample (hn : 0 < n) (h : LocalRule R) (hf : Effective.Regular φ L)
    {b : ℕ} (hb : 1 ≤ (b:ℝ)) (hd : e.support ⊆ Sweep.square p (b^2)) :
    (n:ℝ) * |sampled R φ e - φ (meshPoint n p)| ≤
      (‖fderiv ℝ φ (meshPoint n p)‖ + L/n)*(b:ℝ)^4 := by
  rw [← le_div_iff₀' (by positivity)]
  apply h.avg_bound
  intro q hq
  rw [le_div_iff₀' (by positivity)]
  exact taylor_mesh hn hf hb (by simpa only [Nat.cast_pow] using mesh_range hn (hd hq))

theorem link_taylor (hn : 0 < n) (h : LocalRule R) (hf : Effective.Regular φ L)
    (hA : 0 < A) (hp : p ∈ e.support) (hl : 0 < R.graph.link R.z R.coeff e f) :
    (n:ℝ)^2 * (sampled R φ e - sampled R φ f)^2 ≤
      4 * (‖fderiv ℝ φ (meshPoint n p)‖ + L/n)^2 * (budget A e.lo.val p:ℝ)^8 := by
  have hb := budget_one hA e.lo.val p
  have h₁ : e.support ⊆ Sweep.square p (budget A e.lo.val p^2) := by
    have hs := length_le_budget hA (mem_through.mpr ⟨Or.inl rfl,hp⟩)
    have ht : 1 ≤ budget A e.lo.val p := by exact_mod_cast hb
    exact fun _ hq => square_le (hs.trans (le_self_pow₀ ht (by decide : 2 ≠ 0)))
      (small_diam hp hq).mem
  have h₂ := h.link_range_side hA hp (Or.inl rfl) hl
  have h₃ := taylor_sample hn h hf hb h₁
  have h₄ := taylor_sample hn h hf hb h₂
  have h₅ := mul_le_mul_of_nonneg_left
    (abs_sub_le (sampled R φ e) (φ (meshPoint n p)) (sampled R φ f)) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add,abs_sub_comm (φ _)] at h₅
  have h₆ := pow_le_pow_left₀ (by positivity) (h₅.trans (add_le_add h₃ h₄)) 2
  rw [mul_pow,sq_abs] at h₆
  exact h₆.trans_eq (by ring)

theorem link_square (hn : 0 < n) (h : LocalRule R) (hf : Effective.Regular φ L)
    (hA : 0 < A) (hp : p ∈ e.support) :
    (n:ℝ)^2 * (∑ f, R.graph.link R.z R.coeff e f * (sampled R φ e - sampled R φ f)^2) ≤
      2048 * (‖fderiv ℝ φ (meshPoint n p)‖ + L/n)^2 * (budget A e.lo.val p:ℝ)^44 := by
  have hu (f : Mark) : (n:ℝ)^2 * (R.graph.link R.z R.coeff e f *
      (sampled R φ e - sampled R φ f)^2) ≤
      (if f.support = e.support then 0 else R.graph.link R.z R.coeff e f) *
      (4 * (‖fderiv ℝ φ (meshPoint n p)‖ + L/n)^2 * (budget A e.lo.val p:ℝ)^8) := by
    split
    next he => simp [sampled,h.avg_eq,he]
    rw [mul_left_comm]
    rcases (R.link_nonneg e f).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (link_taylor hn h hf hA hp he) he.le
  rw [mul_sum]
  refine (sum_le_sum fun f _ => hu f).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (h.link_mass hA hp) (by positivity)).trans_eq (by ring)
end

section
/-! Bound the physical energy by charging each changing link to a mark
with nonzero reading. The boundary term pays an extra power of the
local budget and tends to zero. -/

variable {n A : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
  {φ : Plane → ℝ} {B C c L : ℝ} {p : Lattice} {e : Edge (Board (sites n) W)}
  {D : Set Plane}

local notation "Mark" => Edge (Board (sites n) W)

private theorem wall_cost (h : LocalRule R) (hA : 0 < A) (hn : A ≤ n)
    (hp : p ∈ e.support) (hs : Sweep.square p (n/A) ⊆ sites n)
    (hb : ∀ x, |φ x| ≤ B) :
    (n:ℝ)^2 * (R.graph.kappa R.z R.coeff e * sampled R φ e ^ 2) ≤
      (32 * A^4 * B^2 / (n:ℝ)^2) * (budget A e.lo.val p:ℝ)^60 := by
  have h₀ : 0 < n := hA.trans_le hn
  have ht : Root R p A ((A:ℝ)/n) 0 := by
    refine ⟨h,hA,hs,(div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).ge,
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hn),by simp,?_⟩
    intro x e f _ _
    simp only [Pi.zero_apply,sub_self,abs_zero]
    unfold load
    positivity
  have hu := ht.wall_power (x := e.lo) (in_patch hA
    (mem_through.mpr ⟨Or.inl rfl,hp⟩)) 4
  have hm := mul_le_mul (h.mult e) hu (abs_nonneg _) (by norm_num)
  have hk := (mul_le_mul_of_nonneg_left (le_abs_self _) (R.graph.mult_pos e).le).trans hm
  have hf := sq_le_sq.mpr ((h.sample_abs hb e).trans (le_abs_self _))
  rw [R.kappa_val _ _ R.curl,← Rank.unitJump_eq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hk hf (sq_nonneg _) (by unfold load; positivity))
    (sq_nonneg _)).trans_eq ?_
  unfold load
  field_simp
  ring

def localEnergy (R : Rank (Board (sites n) W)) (u : Mark → ℝ) (e : Mark) :=
  if u e = 0 then 0 else
    (n:ℝ)^2 * ((∑ f, R.graph.link R.z R.coeff e f * (u e-u f)^2) +
      R.graph.kappa R.z R.coeff e * u e^2)

theorem localEnergy_sum (R : Rank (Board (sites n) W)) (u : Mark → ℝ) :
    (n:ℝ)^2 * R.graph.form R.z R.coeff u ≤ ∑ e, localEnergy R u e := by
  let g (e : Mark) := if u e = 0 then (0:ℝ) else 1
  have hs := Network.split_linkCost (χ := u) (R.graph.link_symm _ _) R.link_nonneg
    (fun _ => 1) g (by
      intro e f _ h
      unfold g
      split_ifs <;> norm_num
      exact False.elim (h (by simp_all)))
  simp only [mul_one] at hs
  rw [R.graph.form_dirichlet,Finset.sum_div]
  refine (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (sq_nonneg _)).trans_eq ?_
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : u e = 0
  · simp [localEnergy,g,he]
  rw [localEnergy,ite_eq_right he,linkCost,show g e = 1 from ite_eq_right he]
  ring

def localSlope (φ : Plane → ℝ) (n : ℕ) (D : ℝ) (p : Lattice) :=
  4096 * (‖fderiv ℝ φ (meshPoint n p)‖^2 + D / (n:ℝ)^2)

theorem localEnergy_le (h : LocalRule R) (hA : 0 < A) (hn : A ≤ n)
    (hp : p ∈ e.support) (hs : Sweep.square p (n/A) ⊆ sites n)
    (hf : Effective.Regular φ L) (hb : ∀ x, |φ x| ≤ B) :
    localEnergy R (sampled R φ) e ≤
      localSlope φ n (L^2 + A^4*B^2) p * (budget A e.lo.val p:ℝ)^60 := by
  unfold localEnergy localSlope
  split
  · positivity
  rw [mul_add]
  have hj := link_square (hA.trans_le hn) h hf hA hp
  have hh := pow_le_pow_right₀ (budget_one hA e.lo.val p) (by decide : 44 ≤ 60)
  refine (add_le_add (hj.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
    (wall_cost h hA hn hp hs hb)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_div,← div_pow,mul_assoc 32,mul_div_assoc 32]
  linarith only [sq_nonneg (‖fderiv ℝ φ (meshPoint n p)‖ - L/n),
    show 0 ≤ (A:ℝ)^4*B^2/(n:ℝ)^2 by positivity]

def slopeSum (φ : Plane → ℝ) (n : ℕ) :=
  (∑ p ∈ sites n, ‖fderiv ℝ φ (meshPoint n p)‖^2) / (n:ℝ)^2

theorem sample_energy (h : LocalRule R) (hA : 0 < A) (hn : A ≤ n) (hC : 0 ≤ C)
    (ht : ∀ p, meshPoint n p ∈ D → Sweep.square p (n/A) ⊆ sites n ∧
      RunTail (sites n) W p A C c)
    (hφ : Effective.Test D φ) (hf : Effective.Regular φ L) (hb : ∀ x, |φ x| ≤ B) :
    pair (scaledMass R) (sampled R φ) (operator R (sampled R φ)) ≤
      (8 * budgetCost A (60+2) C c * 4096) *
        (slopeSum φ n + (L^2+A^4*B^2)/(n:ℝ)^2) := by
  have h₀ := hA.trans_le hn
  let u := sampled R φ
  let T := (sites n).filter fun p => meshPoint n p ∈ D
  let d := L^2+(A:ℝ)^4*B^2
  have hd : 0 ≤ d := by unfold d; positivity
  have hs (p) : 0 ≤ localSlope φ n d p := by unfold localSlope; positivity
  have hw (e : Mark) (he : localEnergy R u e ≠ 0) : ∃ p ∈ e.support, p ∈ T ∧
      localEnergy R u e ≤ localSlope φ n d p * (budget A e.lo.val p:ℝ)^60 := by
    obtain ⟨p,hp,hk⟩ := h.sample_support hφ (e := e)
      (fun hu => he (by simp [u,localEnergy,hu]))
    exact ⟨p,hp,mem_filter.mpr ⟨e.support_site hp,hk⟩,
      localEnergy_le h hA hn hp (ht p hk).1 hf hb⟩
  have hc := budgetCost_nonneg A 62 hC c
  rw [scaledMass,operator,R.graph.scaled_form _ _ (by positivity),← mul_le_mul_iff_right₀
    (by positivity : 0 < (n:ℝ)^2),mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (localEnergy_sum R u) (normalizer_pos _ _).le).trans ?_
  refine (weighted_charge hA (fun p hp => (ht p (mem_filter.mp hp).2).2) 60
    _ _ hs hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun p => meshPoint n p ∈ D) (sites n)) (fun p _ _ => hs p)) (by positivity)).trans ?_
  simp only [localSlope,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hM := mul_le_mul_of_nonneg_right (Outer.card_sites_le n)
    (by positivity : 0 ≤ d/(n:ℝ)^2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hM) (by positivity)) (by positivity)).trans_eq ?_
  unfold slopeSum d
  field_simp
end

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Slope and support estimates on a hat sampled on the finer mesh. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves MeshCut

variable {n N : ℕ} {T : Finset Lattice} {x : Plane}

theorem hat_count (hN : 0 < N) (hn : N ≤ n)
    (h : ∀ p ∈ T, dist (meshPoint n p) x ≤ 1/(N:ℝ)) :
    (#T:ℝ)*(2*(N:ℝ)/n+1/n)^2 ≤ 729 := by
  have hn' := hN.trans_le hn
  have hd (i : T) : |(i.val.1:ℝ)*(1/n) - x.1| ≤ 1/(N:ℝ) ∧
      |(i.val.2:ℝ)*(1/n) - x.2| ≤ 1/(N:ℝ) := by
    simpa only [meshPoint,Prod.dist_eq,Real.dist_eq,max_le_iff,mul_one_div]
      using h i i.property
  have ht := grid_growth (x := x.1) (y := x.2) (d := fun _ : T => 1/(N:ℝ)) (fun i : T => i.val) (fun _ => ())
    (fun _ _ he => Subtype.ext ((Prod.mk.inj he).1)) (by positivity)
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr hn)) hd (1/(N:ℝ)) le_rfl
  have hi : inside (1/(N:ℝ)) (1/N) = 1 :=
    ite_eq_left (by linarith [show 0 < 1/(N:ℝ) by positivity])
  simp only [hi,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe,
    Fintype.card_unit,Nat.cast_one] at ht
  have hu : 2*(N:ℝ)+1 ≤ 3*N := by linarith [show (1:ℝ) ≤ N by exact_mod_cast hN]
  rw [← add_div,← mul_one_div (2*(N:ℝ)+1),mul_pow]
  calc
    _ = (1/(n:ℝ))^2 * (#T:ℝ) * (2*(N:ℝ)+1)^2 := by ring
    _ ≤ 81 * (1/(N:ℝ))^2 * (3*(N:ℝ))^2 :=
      mul_le_mul ht (pow_le_pow_left₀ (by positivity) hu 2) (by positivity) (by positivity)
    _ = 729 := by field_simp; ring

theorem sample_tax (hn : 0 < n) {φ : Plane → ℝ}
    (hf : ∀ x y, |φ x - φ y| ≤ 2*(N:ℝ) * dist x y) (p q : Lattice) :
    |φ (meshPoint n p)-φ (meshPoint n q)| ≤ (2*(N:ℝ)/n) * (Sweep.tax p q:ℝ) := by
  refine (hf _ _).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [meshPoint,Prod.dist_eq,Real.dist_eq,← sub_div,abs_div,Nat.abs_cast,Sweep.tax,
    Int.cast_add,Int.cast_abs,Int.cast_sub,max_le_iff]
  constructor <;> gcongr <;> simp

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Uniform smooth bounds over bounded sets of coefficients. -/

open ASM.Paper.Surface Finset Metric
open scoped Classical BigOperators Topology ContDiff

namespace AlternatingHeight.Heat.Edge
variable {ι : Type} [Fintype ι] {K : Set Plane} {f : ι → Plane → ℝ}

theorem sum_test (hk : IsCompact K) (hf : ∀ i, Effective.Test K (f i)) (t : ι → ℝ) :
    Effective.Test K (∑ i, t i • f i) := by
  have hs : tsupport (∑ i, t i • f i) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro z hz
    by_contra h
    have he (i) : f i z = 0 := image_eq_zero_of_notMem_tsupport fun hu => h ((hf i).2.2 hu)
    exact hz (by simp [Finset.sum_apply,he])
  refine ⟨?_,hk.of_isClosed_subset isClosed_closure hs,hs⟩
  rw [show (∑ i, t i • f i) = fun z => ∑ i, t i * f i z by ext; simp]
  exact ContDiff.sum fun i _ => contDiff_const.mul (hf i).1

theorem lift_regular (hf : ∀ i, Effective.Test K (f i)) (M : ℝ) :
    ∃ L B : ℝ, ∀ t : ι → ℝ, (∀ i, |t i| ≤ M) →
      Effective.Regular (∑ i, t i • f i) L ∧ ∀ z, |(∑ i, t i • f i) z| ≤ B := by
  choose A ha using fun i => (hf i).regular
  choose b hb hb' using fun i => test_bound (hf i)
  let L := ∑ i, |M| * A i
  refine ⟨L,∑ i, |M| * b i,?_⟩
  intro t ht
  let φ := ∑ i, t i • f i
  have ht' i := (ht i).trans (le_abs_self M)
  have hd (i z) : DifferentiableAt ℝ (f i) z := (hf i).1.differentiable (by simp) z
  have hφ (z) : DifferentiableAt ℝ φ z :=
    DifferentiableAt.sum (fun i _ => (hd i z).const_smul (t i))
  have eq (x) : fderiv ℝ φ x = ∑ i, t i • fderiv ℝ (f i) x := by
    unfold φ
    rw [fderiv_sum fun i _ => (hd i x).const_smul (t i)]
    simp_rw [fun i => fderiv_const_smul (hd i x) (t i)]
  have h₀ (x) : ‖fderiv ℝ φ x‖ ≤ L := by
    rw [eq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (ht' i) ((ha i).bound x) (norm_nonneg _) (abs_nonneg M)
  have h₁ (x y) : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ L * ‖x-y‖ := by
    rw [eq,eq,← sum_sub_distrib]
    unfold L
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have hs : t i • fderiv ℝ (f i) x - t i • fderiv ℝ (f i) y =
        t i • (fderiv ℝ (f i) x - fderiv ℝ (f i) y) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [mul_sub]
    rw [hs,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (ht' i) ((ha i).diff x y) (norm_nonneg _) (abs_nonneg M)
  have hc := (norm_nonneg _).trans (h₀ 0)
  refine ⟨⟨hc,h₀,?_,h₁,?_⟩,?_⟩
  · intro x y
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφ z) (fun z _ => h₀ z) (Set.mem_univ y) (Set.mem_univ x)
  · intro x y
    rw [← Real.norm_eq_abs,sq,← mul_assoc]
    refine (convex_closedBall x ‖x-y‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hφ z) (fun z hz => (h₁ z x).trans (mul_le_mul_of_nonneg_left ?_ hc))
      ?_ (mem_closedBall_self (norm_nonneg _))
    · simpa only [mem_closedBall,dist_eq_norm] using hz
    rw [mem_closedBall,dist_comm,dist_eq_norm]
  · intro z
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul (ht' i) (hb' i z) (abs_nonneg _) (abs_nonneg _)

end AlternatingHeight.Heat.Edge
