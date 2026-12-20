module

public import ASMCLT.Heat.ResolventLocalBudget
public import ASMCLT.Heat.ResolventLocalSum

@[expose] public section

noncomputable section
/-! Positive links cannot leave the range visible to a local jump.
Test the intertwining with a single height. Its reading is nonnegative
and vanishes off the marks containing the chosen site. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {x y : Board S W}
    {e f : Edge (Board S W)} {p q : Lattice} {R : Rank (Board S W)}
local notation "Mark" => Edge (Board S W)

theorem near_extent (hA : 0 < A) (hp : p ∈ e.support) (hx : Incident x e)
    (hy : Incident y e) (hn : ¬ e.Far f) (hi : Incident y f) :
    f.support ⊆ Sweep.square p (budget A x.val p ^ 2) := by
  have he : e ∈ cluster x p 1 := mem_cluster.mpr ⟨hx,p,hp,by simp [Sweep.mem_square]⟩
  have hf := next_cluster he hA (by decide) hn hi
  rw [mul_one] at hf
  have hb : 0 < budget A x.val p := lt_of_lt_of_le (by decide) (budget_lower hA _ _)
  have hh := (hx.close hy).cluster_length hA hb hf
  rw [sq]
  exact fun _ hq => square_le hh (cluster_region hf hq).mem

private theorem positive_read (R : Rank (Board S W)) (F : Board S W → ℝ)
    (he : R.graph.d F e = 0) (ha : ∀ g, 0 ≤ R.graph.d F g)
    (hf : 0 < R.graph.d F f) (hl : 0 < R.graph.link R.z R.coeff e f) :
    R.graph.jump (R.graph.lap F) e ≠ 0 := by
  have hs : (∑ g, R.graph.link R.z R.coeff e g * (R.graph.d F e - R.graph.d F g)) < 0 := by
    rw [he]
    apply sum_neg' (fun g _ =>
      mul_nonpos_of_nonneg_of_nonpos (R.link_nonneg _ _) (sub_nonpos.mpr (ha g)))
    exact ⟨f,mem_univ _,mul_neg_of_pos_of_neg hl (sub_neg.mpr hf)⟩
  intro hn
  have hm := R.graph.Mmul_d R.z R.coeff R.curl F e
  have hd : R.graph.d (R.graph.lap F) e = 0 := by
    unfold Network.jump at hn
    rw [Network.d,hn,zero_div]
  rw [R.graph.Mmul_link,hd,mul_zero,he,mul_zero,zero_add] at hm
  rw [he] at hs
  exact hs.ne hm

private def probe (q z : Lattice) : ℝ := if z = q then 1 else 0

private theorem probe_eq (h : LocalRule R) (q : Lattice) (e : Mark) :
    R.graph.d (Board.linear (probe q)) e =
      (if q ∈ e.support then (1:ℝ) else 0) / #e.support := by
  rw [h.avg_eq]
  simp [probe]

theorem LocalRule.link_range_side (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support)
    (hx : Incident x e) (hl : 0 < R.graph.link R.z R.coeff e f) :
    f.support ⊆ Sweep.square p (budget A x.val p ^ 2) := by
  intro q hq
  by_contra hn
  let F : Board S W → ℝ := Board.linear (probe q)
  have hz (g : Mark) (hu : q ∉ g.support) : R.graph.d F g = 0 := by
    unfold F
    rw [probe_eq h,ite_eq_right hu,zero_div]
  have he := hz e fun ha =>
    hn (near_extent hA hp hx hx (fun h => h.disjoint hp hp) hx ha)
  have ha (g : Mark) : 0 ≤ R.graph.d F g := by
    unfold F
    rw [probe_eq h]
    split <;> positivity
  have hf : 0 < R.graph.d F f := by
    unfold F
    rw [probe_eq h,ite_eq_left hq]
    exact div_pos one_pos (Nat.cast_pos.mpr f.support_pos)
  apply positive_read R F he ha hf hl
  rw [Network.lap,(far_separation.linear_cancel R (probe q)).jump_div,he,mul_zero,zero_add]
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : q ∈ g.support
  · have hi (y) (hy : Incident y e) : R.graph.nearInc Far y e g = 0 := by
      by_contra h₀
      obtain ⟨h₁,h₂⟩ := near_incident h₀
      exact hn (near_extent hA hp hx hy h₁ h₂ hg)
    rw [hi (R.graph.dst e) (Or.inr rfl),hi (R.graph.src e) (Or.inl rfl),sub_self,zero_mul]
  rw [hz _ hg,sub_self,mul_zero]

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Bounds on the localized forcing. Even when the anchor is far outside
the liquid, a mark with nonzero reading must visit the spatial support. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

/-- A spatial collar. K supplies moments. The field is constant wherever
the new cutoff is positive, with a buffer against changes in its value. -/
structure SpatialCollar (K : Set Plane) (φ ψ χ : Plane → ℝ) (a L : ℝ) : Prop where
  pos : 0 < L
  bound : ∀ x, |φ x| + |a| ≤ L
  old : ∀ x, |ψ x| ≤ 1
  new : ∀ x, |χ x| ≤ 1
  lip : ∀ x y, |χ x - χ y| ≤ L * dist x y
  cover : ∀ x y, χ x ≠ χ y → x ∈ K ∨ (y ∈ K ∧ 1 ≤ L * dist x y)
  leak : ∀ x y, χ x ≠ χ y → ψ x ≠ 1 → 1 ≤ L * dist x y
  force : ∀ x y, χ x ≠ 0 → φ y ≠ a → 1 ≤ L * dist x y ∧ (x ∈ K ∨ y ∈ K)
  interior : ∀ x, χ x ≠ 0 → a ≠ 0 → x ∈ K

namespace Edge
open Moves

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {R : Rank (Board S W)}
    {K : Set Plane} {φ ψ χ : Plane → ℝ} {a L C c : ℝ} {e : Edge (Board S W)}
local notation "Mark" => Edge (Board S W)

def sampleMark (χ : Plane → ℝ) (e : Mark) := χ e.sitePoint

def sampled (R : Rank (Board S W)) (φ : Plane → ℝ) :=
  R.graph.d (Board.linear (φ ∘ meshPoint n))

def normalizer (S : Finset Lattice) (W : ASM n) : ℝ := (Fintype.card (Board S W):ℝ)⁻¹

theorem normalizer_pos (S : Finset Lattice) (W : ASM n) : 0 < normalizer S W := by
  unfold normalizer
  positivity

theorem LocalRule.sample_bound (h : LocalRule R) (hb : ∀ x, |φ x| + |a| ≤ L) (e : Mark) :
    |sampled R φ e| + |a| ≤ L := by
  apply le_sub_iff_add_le.mp
  simpa [sampled] using h.avg_bound (w := φ ∘ meshPoint n) e (a := 0) (b := L-|a|)
    (fun q _ => by simpa using le_sub_iff_add_le.mpr (hb (meshPoint n q)))

private theorem forcing_long (hn : 0 < n) (h : LocalRule R) (hc : SpatialCollar K φ ψ χ a L)
    (he : sampleMark χ e ≠ 0) (hf : sampled R φ e ≠ a) :
    (n:ℝ) ≤ L * #e.support ∧ ∃ p ∈ e.support, meshPoint n p ∈ K := by
  obtain ⟨q,hq,hφ⟩ : ∃ q ∈ e.support, φ (meshPoint n q) ≠ a := by
    by_contra! heq
    exact hf (sub_eq_zero.mp (abs_nonpos_iff.mp (h.avg_bound e (b := 0)
      (w := φ ∘ meshPoint n) (a := a) (fun p hp => by simp [heq p hp]))))
  obtain ⟨hd,hk⟩ := hc.force _ _ he hφ
  constructor
  · have hg := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)
    rw [one_mul,mul_assoc] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (mesh_range hn (small_diam e.anchor_mem hq).mem)
      hc.pos.le)
  exact hk.elim (fun hp => ⟨_,e.anchor_mem,hp⟩) (fun hp => ⟨_,hq,hp⟩)

private theorem border_long (hA : 0 < A) (h : LocalRule R)
    (hs : Sweep.square e.anchor (n/A) ⊆ sites n) (he : R.graph.unitJump e ≠ 0) :
    (n:ℝ) ≤ (A:ℝ) * #e.support := by
  have hd : n/A < #e.support := by
    by_contra! hn
    apply he
    apply h.vanish
    intro q hq
    have hi := small_diam e.anchor_mem hq
    have hx := Moves.interior.mp (hs (square_le hn (hi.step (d := ex) (Or.inl rfl))))
    have hy := Moves.interior.mp (hs (square_le hn (hi.step (d := ey) (Or.inr (Or.inl rfl)))))
    have hl := Moves.interior.mp (hs (square_le hn (hi.step (d := -ex)
      (Or.inr (Or.inr (Or.inl rfl))))))
    have hr := Moves.interior.mp (hs (square_le hn (hi.step (d := -ey)
      (Or.inr (Or.inr (Or.inr rfl))))))
    simp only [Border,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,ex,ey] at *
    omega
  rw [mul_comm]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hA |>.mp hd).le

private def forcing (R : Rank (Board S W)) (φ χ : Plane → ℝ) (a : ℝ) (e : Mark) :=
  (n:ℝ) * (sampleMark χ e ^ 2 * (R.graph.mass e * |sampled R φ e-a| +
    (n:ℝ)^2 * R.graph.kappa R.z R.coeff e * |a|))

private theorem kappa_bound (h : LocalRule R) (e : Mark) :
    R.graph.kappa R.z R.coeff e ≤ 32 * #e.support := by
  rw [R.kappa_val _ _ R.curl,← Rank.unitJump_eq]
  exact (mul_le_mul (h.mult e) (h.wall e) (abs_nonneg _) (by norm_num)).trans'
    (mul_le_mul_of_nonneg_left (le_abs_self _) (R.graph.mult_pos e).le) |>.trans_eq (by ring)

private theorem forcing_bound (hn : 0 < n) (h : LocalRule R) (hc : SpatialCollar K φ ψ χ a L)
    (e : Mark) : forcing R φ χ a e ≤ 36*L*(n:ℝ)^3*#e.support := by
  have hL := hc.pos
  have hm : R.graph.mass e ≤ 4 * #e.support := by
    rw [Network.mass,h.len]
    exact mul_le_mul_of_nonneg_right (h.mult e) (by positivity)
  have hu := ((abs_sub _ _).trans (h.sample_bound hc.bound e))
  have ha : |a| ≤ L := (le_add_of_nonneg_left (abs_nonneg _)).trans (hc.bound 0)
  have hx := mul_le_mul hm hu (abs_nonneg _) (by positivity)
  have hy := mul_le_mul (mul_le_mul_of_nonneg_left (kappa_bound h e)
    (sq_nonneg (n:ℝ))) ha (abs_nonneg _) (by positivity)
  have hz : sampleMark χ e ^ 2 ≤ 1 := by
    simpa [sampleMark] using sq_le_sq.mpr ((hc.new e.sitePoint).trans (le_abs_self _))
  have hi : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  unfold forcing
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) hz) (Nat.cast_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ (n:ℝ)*#e.support*L by positivity)]

theorem defect_estimate (hn : 0 < n) (h : LocalRule R) (hc : SpatialCollar K φ ψ χ a L)
    (hA : 0 < A) (hC : 0 ≤ C)
    (ht : ∀ p, meshPoint n p ∈ K → Sweep.square p (n/A) ⊆ sites n ∧ RunTail S W p A C c) :
    (n:ℝ) * defect (R.graph.markWeight ((n:ℝ)^2) (normalizer S W))
      (normalizer S W • R.graph.kappa R.z R.coeff) (sampled R φ) (sampleMark χ) a ≤
      8 * (36*L*((A:ℝ)+L)^3) * budgetCost A (4+2) C c := by
  have hL := hc.pos
  refine le_trans (b := (normalizer S W / (n:ℝ)^2) * ∑ e, forcing R φ χ a e) ?_
    (charge_bound hn hA hC (by positivity) (fun p hp => (ht p hp).2) 4 _ ?_)
  · rw [defect,mul_sum,mul_sum]
    refine sum_le_sum fun e _ => le_of_eq ?_
    simp only [Network.markWeight,Pi.smul_apply,smul_eq_mul,forcing]
    field_simp
  intro e he
  have hu : sampleMark χ e ≠ 0 := fun hz => he (by simp [forcing,hz])
  have hl : (n:ℝ) ≤ ((A:ℝ)+L) * #e.support ∧ ∃ p ∈ e.support, meshPoint n p ∈ K := by
    by_cases hf : sampled R φ e = a
    · have ha : a ≠ 0 := fun hz => he (by simp [forcing,hf,hz])
      have hk := hc.interior _ hu ha
      have hj : R.graph.unitJump e ≠ 0 := by
        intro hz
        apply he
        simp [forcing,hf,R.kappa_val _ _ R.curl,← Rank.unitJump_eq,hz]
      exact ⟨(border_long hA h (ht _ hk).1 hj).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hL.le) (by positivity)),_,e.anchor_mem,hk⟩
    obtain ⟨h₁,h₂⟩ := forcing_long hn h hc hu hf
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)),h₂⟩
  obtain ⟨h₀,p,hp,hk⟩ := hl
  refine ⟨p,hp,hk,(forcing_bound hn h hc e).trans ?_⟩
  calc
    _ ≤ 36*L*(((A:ℝ)+L)*#e.support)^3*#e.support := by gcongr
    _ = 36*L*((A:ℝ)+L)^3*(#e.support:ℝ)^4 := by ring
    _ ≤ _ := by have := length_budget hA hp; gcongr

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! Spatially weighted readings of the finite truncations. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

structure Rule.Realizes (L : Rule) (R : Rank (Board S W)) : Prop where
  len : ∀ e, R.graph.len e = #e.support
  mult : ∀ e, R.graph.mult e = L.val e

def Rule.sum (L : Rule) (k : ℕ) (W : ASM n) (g : Plane → ℝ) :=
  (∑ p ∈ sites n, g (meshPoint n p) * 𝔼 x : Board (sites n) W, L.read k x p) / (n:ℝ)^2

theorem realizes_four (S : Finset Lattice) (W : ASM n) : four.Realizes (Board.rank S W) where
  len e := by
    obtain ⟨a,d,l,h⟩ := e.chain.straight
    rw [Edge.support_eq h,h.dir.card_segment]
    exact h.dist
  mult e := by
    change (Board.rank S W).copies e.lo e.hi = 1 * (Board.rank S W).copies e.lo e.hi +
      if Board.Admits (fun _ => False) e.lo e.hi then (0:ℝ) else 0
    simp

theorem realizes_mix (S : Finset Lattice) (W : ASM n) (ρ : Lattice → Prop)
    {ε : ℝ} (h : 0 < ε) : (mix ρ ε h.le).Realizes (Board.mixRank S W ρ h) where
  len := (realizes_four S W).len
  mult _ := rfl

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.MassLaw
open Moves Edge

section
/-! Index the pairing of two marked fields by sites. Each rising
edge is counted once per site of its support at its lower board. -/

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {L : Rule} {R : Rank (Board S W)}
local notation "Mark" => Edge (Board S W)

theorem Rule.Realizes.sample (h : L.Realizes R) (f : Plane → ℝ) (e : Mark) :
    sampled R f e = (∑ p ∈ e.support, f (meshPoint n p)) / #e.support := by
  obtain ⟨a,d,l,g⟩ := e.chain.straight
  rw [sampled,Network.d,h.len]
  change (Board.linear _ e.hi - Board.linear _ e.lo) / _ = _
  rw [g.linear_sub,Edge.support_eq g]
  rfl

theorem Rule.Realizes.sample_near (h : L.Realizes R) (f : Plane → ℝ) (e : Mark) {a b : ℝ}
    (hf : ∀ p ∈ e.support, |f (meshPoint n p) - a| ≤ b) : |sampled R f e - a| ≤ b := by
  have hc : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
  rw [h.sample,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  have hs := (abs_sum_le_sum_abs (fun p => f (meshPoint n p)-a) e.support).trans (sum_le_sum hf)
  simpa [sum_sub_distrib,mul_comm] using hs

theorem by_site (F : Mark → Lattice → ℝ) :
    (∑ e, ∑ p ∈ e.support, F e p) =
    ∑ p ∈ sites n, ∑ x : Board S W, ∑ e ∈ through x p, if e.lo = x then F e p else 0 := by
  have ht (e : Mark) (p : Lattice) :
      (∑ x : Board S W, if (e.lo = x ∨ e.hi = x) ∧ p ∈ e.support then
        if e.lo = x then F e p else 0 else 0) = if p ∈ e.support then F e p else 0 := by
    rw [sum_eq_single e.lo]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  simp only [through,sum_filter]
  conv_rhs =>
    arg 2
    ext p
    rw [sum_comm]
  simp_rw [ht]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr e.support_site]

def Rule.markRead (L : Rule) (q : Mark → ℝ) (x : Board S W) (p : Lattice) :=
  ∑ e ∈ through x p, if e.lo = x then L.val e * q e else 0

theorem Rule.Realizes.pair_sum (h : L.Realizes R) (q : Mark → ℝ) (g : Plane → ℝ) :
    pair (R.graph.markWeight ((n:ℝ)^2) (normalizer S W)) q (sampled R g) =
    (∑ p ∈ sites n, g (meshPoint n p) * 𝔼 x : Board S W, L.markRead q x p) / (n:ℝ)^2 := by
  let F (e : Mark) (p : Lattice) := g (meshPoint n p) * (L.val e * q e)
  calc
    _ = normalizer S W / (n:ℝ)^2 * ∑ e, ∑ p ∈ e.support, F e p := by
      rw [pair,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have hc : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
      simp only [Network.markWeight,Pi.smul_apply,smul_eq_mul,Network.mass,h.len,h.mult,
        h.sample,F,← sum_mul]
      field_simp
    _ = _ := by
      rw [by_site,div_mul_eq_mul_div,mul_sum]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_left_comm]
      simp only [normalizer,F,Rule.markRead,mul_sum,mul_ite,mul_zero]
end

section
/-! Errors from averaging a Lipschitz field along a mark and from
omitting long marks are both controlled by the first length moment. -/

variable {n k a : ℕ} {S : Finset Lattice} {W : ASM n} {L : Rule} {R : Rank (Board S W)}
    {p : Lattice} {f : Plane → ℝ} {A C c : ℝ}
local notation "Mark" => Edge (Board S W)

theorem Rule.Realizes.error (h : L.Realizes R) (hn : 0 < n) (hk : 0 < k) (ha : 0 ≤ A)
    (hf : ∀ x, |f x| ≤ A) (hl : ∀ x y, |f x - f y| ≤ A * dist x y)
    (x : Board S W) (p : Lattice) :
    |L.markRead (sampled R f) x p - f (meshPoint n p) * L.read k x p| ≤
      L.top * A * (1/(n:ℝ) + 1/(k:ℝ)) * ∑ e ∈ through x p, (#e.support:ℝ)^1 := by
  rw [Rule.markRead,Rule.read,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  have ht := L.top_pos
  rw [pow_one]
  by_cases hx : e.lo = x
  · simp only [hx,ite_true,true_and]
    rw [mul_assoc (L.top * A),add_mul, mul_add]
    by_cases hh : #e.support ≤ k
    · rw [ite_eq_left hh,mul_comm (f _),← mul_sub,abs_mul,abs_of_nonneg (L.nonneg e)]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_assoc]
      apply mul_le_mul (L.le_top e) _ (abs_nonneg _) ht.le
      apply h.sample_near
      intro q hq
      refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ ha)
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      exact mesh_range hn (small_diam hq (mem_through.mp he).2).mem
    rw [ite_eq_right hh,mul_zero,sub_zero,abs_mul,abs_of_nonneg (L.nonneg e)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hb : |sampled R f e| ≤ A := by
      simpa using h.sample_near f e (a := 0) (b := A) (fun q _ => by simpa using hf (meshPoint n q))
    refine (mul_le_mul (L.le_top e) hb (abs_nonneg _) ht.le).trans ?_
    apply le_mul_of_one_le_right (by positivity)
    rw [one_div,← div_eq_inv_mul,one_le_div (by positivity)]
    exact Nat.cast_le.mpr (le_of_not_ge hh)
  simp only [hx,ite_false,false_and,mul_zero,sub_zero,abs_zero]
  positivity

theorem Rule.Realizes.mean_error (h : L.Realizes R) (hn : 0 < n) (hk : 0 < k) (ha : 0 ≤ A)
    (hf : ∀ x, |f x| ≤ A) (hl : ∀ x y, |f x - f y| ≤ A * dist x y)
    (hr : RunTail S W p a C c) :
    |(𝔼 x : Board S W, L.markRead (sampled R f) x p) -
      f (meshPoint n p) * 𝔼 x : Board S W, L.read k x p| ≤
      L.top * A * (1/(n:ℝ) + 1/(k:ℝ)) * (8 * budgetCost a 3 C c) := by
  have ht := L.top_pos
  rw [mul_expect,← expect_sub_distrib]
  refine (abs_expect_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_bound hr 1) (by positivity))
  rw [mul_expect]
  exact expect_le_expect fun x _ => h.error hn hk ha hf hl x p
end

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! A compact run estimate controls replacement of the spatial
pairing by a weighted average of truncated site activities. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Edge

theorem Rule.compare (L : Rule) {U : Set Plane} (hr : HasRuns U) {f g : Plane → ℝ}
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ x, |f x| ≤ A)
    (hl : ∀ x y, |f x - f y| ≤ A * dist x y) (hg : ∀ x, |g x| ≤ B)
    (hs : tsupport g ⊆ U) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ R : Rank (Board (sites n) W),
      L.Realizes R → ∀ k : ℕ, 0 < k →
      |pair (R.graph.markWeight ((n:ℝ)^2) (normalizer (sites n) W)) (sampled R f) (sampled R g)
        - L.sum k W (f*g)| ≤ D * (1/(n:ℝ) + 1/(k:ℝ)) := by
  obtain ⟨a,C,c,_,hC,_,he⟩ := hr
  let D := B * (L.top * A) * (8 * budgetCost a 3 C c)
  have hd : 0 ≤ D := by
    have := L.top_pos
    have := budgetCost_nonneg a 3 hC.le c
    unfold D
    positivity
  refine ⟨D,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro W R h k hk
  rw [h.pair_sum, Rule.sum,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) (by positivity))
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [Pi.mul_apply,mul_comm (f _),mul_assoc,← mul_sub,abs_mul]
  by_cases hx : meshPoint n p ∈ U
  · refine (mul_le_mul (hg _) (h.mean_error hn' hk ha hf hl (hn p hx W))
      (abs_nonneg _) hb).trans_eq ?_
    unfold D
    ring
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs _) hx),abs_zero,zero_mul]
  positivity

end AlternatingHeight.Heat.MassLaw
