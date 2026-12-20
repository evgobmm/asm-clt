module

public import ASMCLT.Heat.BoardMoment
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
/-! Successive nearby incidences have polynomial counting bounds, even
when a later incidence is read at the other endpoint of an earlier one. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Sweep

variable {n A D i j : ℕ} {S : Finset Lattice} {W : ASM n}
  {x y : Board S W} {p q : Lattice} {e f : Edge (Board S W)} {c C : ℝ}

def cluster (x : Board S W) (p : Lattice) (D : ℕ) :=
  (Sweep.square p D).biUnion (through x)

theorem mem_cluster : e ∈ cluster x p D ↔
    Incident x e ∧ ∃ q ∈ e.support, q ∈ Sweep.square p D := by
  simp only [cluster,mem_biUnion,mem_through,Incident]
  exact ⟨fun ⟨z,hz,he,ht⟩ => ⟨he,z,ht,hz⟩,fun ⟨he,z,ht,hz⟩ => ⟨z,hz,he,ht⟩⟩

theorem Close.cluster_count (hy : Close x y) (hA : 0 < A) (hD : 0 < D) :
    #(cluster y p D) ≤ (2*D+1)^2 * (8*(budget A x.val p*D)^2) := by
  have hs (q) (hq : q ∈ Sweep.square p D) : #(through y q) ≤ 8*(budget A x.val p*D)^2 :=
    through_card (fun e he => Nat.le_of_add_left_le (hy.reach_length hA he hq hD))
  exact card_biUnion_le.trans ((sum_le_sum hs).trans_eq
    (by rw [sum_const,smul_eq_mul,Triangle.card_square]))

theorem Close.cluster_length (hy : Close x y) (hA : 0 < A) (hD : 0 < D)
    (he : e ∈ cluster y p D) : D + #e.support ≤ budget A x.val p*D := by
  obtain ⟨h,q,hq,hd⟩ := mem_cluster.mp he
  exact hy.reach_length hA (mem_through.mpr ⟨h,hq⟩) hd hD

theorem cluster_region (he : e ∈ cluster x p D) (hq : q ∈ e.support) :
    Inside p (D + #e.support) q := by
  obtain ⟨_,z,hz,hd⟩ := mem_cluster.mp he
  have h := small_diam hz hq
  simp only [Inside,mem_square,abs_lt,abs_le] at h hd ⊢
  omega

theorem nearby_region (he : e ∈ cluster x p D) (hf : ¬ e.Far f) :
    ∃ q ∈ f.support, q ∈ Sweep.square p (D + #e.support) := by
  unfold Far at hf
  push Not at hf
  obtain ⟨a,ha,b,hb,hd⟩ := hf
  have ht := cluster_region he ha
  have h₁ : |a.1-b.1| ≤ 1 := by have := abs_nonneg (a.2-b.2); omega
  have h₂ : |a.2-b.2| ≤ 1 := by have := abs_nonneg (a.1-b.1); omega
  refine ⟨b,hb,?_⟩
  simp only [Inside,mem_square,abs_lt,abs_le] at ht h₁ h₂ ⊢
  omega

theorem next_cluster (he : e ∈ cluster x p D) (hA : 0 < A) (hD : 0 < D)
    (hf : ¬ e.Far f) (hi : Incident y f) :
    f ∈ cluster y p (budget A x.val p*D) := by
  obtain ⟨q,hq,hd⟩ := nearby_region he hf
  exact mem_cluster.mpr ⟨hi,q,hq,square_le ((Close.refl x).cluster_length hA hD he) hd⟩

def load (A : ℕ) (M : ASM n) (p : Lattice) := (budget A M p:ℝ)^12

theorem load_lower (hA : 0 < A) (M : ASM n) (p : Lattice) :
    128 ≤ load A M p := by
  have h : (128:ℝ) ≤ budget A M p := by exact_mod_cast budget_lower hA M p
  exact h.trans (le_self_pow₀ (by linarith) (by decide : 12 ≠ 0))

private theorem card_poly {b : ℕ} (hb : 128 ≤ b) (hD : D ≤ b^2) :
    (2*D+1)^2 * (8*(b*D)^2) ≤ b^12 := by
  have h₁ : 2*D+1 ≤ 3*b^2 := by nlinarith
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2)
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.mul_le_mul_left b hD) 2))) ?_
  calc
    _ = 72*b^10 := by ring
    _ ≤ b^2*b^10 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

theorem Close.card_load (hy : Close x y) (hA : 0 < A)
    (hD : 0 < D) (hd : D ≤ budget A x.val p ^ 2) :
    (#(cluster y p D):ℝ) ≤ load A x.val p := by
  unfold load
  exact_mod_cast (hy.cluster_count (p := p) hA hD).trans (card_poly (budget_lower hA _ _) hd)

theorem Close.radius_load (hy : Close x y) (hA : 0 < A)
    (hD : 0 < D) (hd : D ≤ budget A x.val p ^ 2) (he : e ∈ cluster y p D) :
    ((D + #e.support : ℕ):ℝ) ≤ load A x.val p := by
  have hb : 1 ≤ budget A x.val p := le_trans (by decide) (budget_lower hA _ _)
  have hu := (hy.cluster_length hA hD he).trans (Nat.mul_le_mul_left _ hd)
  rw [← pow_succ'] at hu
  unfold load
  exact_mod_cast hu.trans (Nat.pow_le_pow_right hb (show 3 ≤ 12 by decide))

theorem RunTail.load_moment (h : RunTail S W p A C c) (j : ℕ) :
    (𝔼 x : Board S W, load A x.val p^j) ≤ budgetCost A (12*j) C c := by
  simp only [load,← pow_mul]
  exact h.moment _

theorem through_poly (hA : 0 < A) (x : Board S W) (p : Lattice) (i : ℕ) :
    (∑ e ∈ through x p, (#e.support:ℝ)^i) ≤ 8*(budget A x.val p:ℝ)^(2+i) := by
  have hs := through_card (x := x) (p := p) (fun _ he => length_le_budget hA he)
  refine (sum_le_sum (s := through x p) (fun e he =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (length_le_budget hA he)) i)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hs

theorem RunTail.through_moment (h : RunTail S W p A C c) (i j : ℕ) :
    (𝔼 x : Board S W, (∑ e ∈ through x p, (#e.support:ℝ)^i)^j) ≤
      (8:ℝ)^j * budgetCost A ((2+i)*j) C c := by
  refine (expect_le_expect (fun x _ => pow_le_pow_left₀
    (sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    (through_poly h.margin x p i) j)).trans ?_
  simp only [mul_pow,← pow_mul,← mul_expect]
  exact mul_le_mul_of_nonneg_left (h.moment _) (by positivity)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! The multiplicities and the boundary part of the jump bound,
for both the four-direction rank and its directional perturbations. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Contour Sweep

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {e : Edge (Board S W)} {p : Lattice}
local notation "Mark" => Edge (Board S W)

def Border (n : ℕ) (p : Lattice) : Prop :=
  p.1 = 1 ∨ p.2 = 1 ∨ p.1 = n-1 ∨ p.2 = n-1

def Away (e : Mark) := ∀ p ∈ e.support, ¬ Border n p

structure LocalRule (R : Rank (Board S W)) : Prop where
  len : ∀ e : Mark, R.graph.len e = #e.support
  mult : ∀ e : Mark, R.graph.mult e ≤ 4
  wall : ∀ e : Mark, |R.graph.unitJump e| ≤ 8 * #e.support
  vanish : ∀ e : Mark, Away e → R.graph.unitJump e = 0

private theorem flat_local (hS : sites n ⊆ S) (e : Mark) (hp : p ∈ sites n) :
    flatCharge e.lo e.hi p ≤ (if p ∈ e.support then (2:ℝ) else 0) ∧
    (Away e → flatCharge e.lo e.hi p = 0) := by
  have hu : ¬ barredUp S e.hi.val p :=
    fun h => h.2 ((reach_inside h.1).trans hS)
  have hd : ¬ barredDown S e.lo.val p :=
    fun h => h.2 ((past_inside h.1).trans hS)
  unfold flatCharge
  simp only [hu,hd,false_and,ite_false,add_zero]
  by_cases he : p ∈ e.support
  · have hh : deltaAt e.lo.val e.hi.val p = 1 := by
      simp [deltaAt,e.change (Moves.subset hp),he]
    rw [ite_eq_left he,hh]
    refine ⟨by split_ifs <;> norm_num,fun h => ?_⟩
    have h₁ : p.1 ≠ 1 := fun a => h p he (Or.inl a)
    have h₂ : p.2 ≠ 1 := fun a => h p he (Or.inr (Or.inl a))
    simp [h₁,h₂]
  simp [deltaAt,e.outside (Moves.subset hp) he,he]

private theorem flat_bound (hS : sites n ⊆ S) (e : Mark) :
    flatDrift e.lo e.hi ≤ 2 * #e.support ∧ (Away e → flatDrift e.lo e.hi = 0) := by
  refine ⟨(sum_le_sum (fun p hp => (flat_local hS e hp).1)).trans_eq ?_,
    fun h => sum_eq_zero (fun p hp => (flat_local hS e hp).2 h)⟩
  have hs : (sites n).filter (· ∈ e.support) = e.support := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨e.support_site h,h⟩⟩
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul,mul_comm]

private theorem reflected_bound (hS : sites n ⊆ S) (e : Mark) (R : Reflection) :
    flatDrift (R.lower e.lo e.hi) (R.upper e.lo e.hi) ≤ 2 * #e.support ∧
    (Away e → flatDrift (R.lower e.lo e.hi) (R.upper e.lo e.hi) = 0) := by
  have hs : sites n ⊆ R.free n S := by
    intro p hp
    have h := (R.site_free (n := n)).mpr (hS (R.site_sites.mpr hp))
    rwa [R.site_site] at h
  have hv : (R.edge S W e).support = R.free n e.support := by
    obtain ⟨a,d,l,h⟩ := e.chain.straight
    rw [support_eq (R.edge_straight h),support_eq h,R.segment_eq]
  obtain ⟨hb,hz⟩ := flat_bound hs (R.edge S W e)
  have hc : #(R.free n e.support) = #e.support := card_image_of_injective _ (R.site_inj n)
  rw [hv,hc] at hb
  refine ⟨hb,fun h => hz ?_⟩
  intro p hp
  rw [hv] at hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have := h q hq
  cases R <;> simp only [Reflection.site,rev,Border,Prod.fst_swap,Prod.snd_swap] at * <;> omega

private theorem jump_four (hS : sites n ⊆ S) (e : Mark) :
    (Board.rank S W).graph.unitJump e ≤ 4 * #e.support ∧
    (Away e → (Board.rank S W).graph.unitJump e = 0) := by
  rw [Board.unitJump_drift]
  constructor
  · rw [Reflection.rules_sum]
    linarith only [(reflected_bound hS e .id).1,(reflected_bound hS e .row).1,
      (reflected_bound hS e .col).1,(reflected_bound hS e .half).1]
  intro h
  exact (congrArg (· / (2:ℝ)) (sum_eq_zero fun R _ => (reflected_bound hS e R).2 h)).trans
    (zero_div _)

theorem four_rule (hS : sites n ⊆ S) : LocalRule (Board.rank S W) := by
  constructor
  · intro e
    obtain ⟨a,d,l,h⟩ := e.chain.straight
    rw [support_eq h,h.dir.card_segment]
    exact h.dist
  · intro e
    change (if Board.area e.hi - Board.area e.lo ≤ 1 then (2:ℝ) else 1) ≤ 4
    split <;> norm_num
  · intro e
    have h : 0 ≤ (Board.rank S W).graph.unitJump e := by
      rw [Rank.unitJump_eq]
      exact Board.drift_nonneg e.lt.le
    rw [abs_of_nonneg h]
    exact (jump_four hS e).1.trans (by gcongr; norm_num)
  exact fun e => (jump_four hS e).2

theorem mix_rule (hS : sites n ⊆ S) (T : Reflection) {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) :
    LocalRule (Board.mixRank S W T.allowed hε) := by
  constructor
  · exact (four_rule hS).len
  · intro e
    obtain ⟨a,d,l,h⟩ := e.chain.straight
    change (Board.mixRank S W T.allowed hε).copies e.lo e.hi ≤ 4
    rw [h.mix_copies]
    split_ifs <;> linarith
  · intro e
    have h : 0 ≤ (Board.rank S W).graph.unitJump e := by
      rw [Rank.unitJump_eq]
      exact Board.drift_nonneg e.lt.le
    rw [Board.mix_unitJump T hε,abs_of_nonneg (add_nonneg (mul_nonneg hε.le h)
      (flatDrift_nonneg (T.lower_le_upper.mpr e.lt.le)))]
    linarith only [mul_le_of_le_one_left h h₁,(jump_four hS e).1,(reflected_bound hS e T).1,
      Nat.cast_nonneg (α := ℝ) (#e.support)]
  intro e he
  rw [Board.mix_unitJump T hε,(jump_four hS e).2 he,(reflected_bound hS e T).2 he,mul_zero,
    add_zero]

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Bounds on a test field in the neighborhoods of a fixed root. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Sweep

variable {n A D : ℕ} {S T : Finset Lattice} {W : ASM n} {x y : Board S W}
    {e f : Edge (Board S W)} {p q : Lattice} {L : ℝ} {w : Lattice → ℝ}
    {R : Rank (Board S W)}

local notation "Mark" => Edge (Board S W)

theorem LocalRule.avg_eq (h : LocalRule R) (w : Lattice → ℝ) (e : Mark) :
    R.graph.d (Board.linear w) e = (∑ p ∈ e.support, w p) / #e.support := by
  obtain ⟨a,d,l,g⟩ := e.chain.straight
  rw [Network.d,h.len]
  change (Board.linear w e.hi - Board.linear w e.lo) / _ = _
  rw [g.linear_sub,support_eq g]

theorem LocalRule.avg_bound (h : LocalRule R) (e : Mark) {a b : ℝ}
    (hw : ∀ q ∈ e.support, |w q - a| ≤ b) : |R.graph.d (Board.linear w) e - a| ≤ b := by
  have hc : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
  rw [h.avg_eq,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  have hs := (abs_sum_le_sum_abs (fun q => w q - a) e.support).trans (sum_le_sum hw)
  simpa [sum_sub_distrib,mul_comm] using hs

theorem LocalRule.avg_nonzero (h : LocalRule R) (hs : ∀ p ∉ T, w p = 0)
    (he : R.graph.d (Board.linear w) e ≠ 0) :
    ∃ p ∈ T, p ∈ e.support := by
  by_contra! hn
  apply he
  rw [h.avg_eq,sum_eq_zero (fun p hp => hs p (fun ht => hn p ht hp)),zero_div]

def patch (x : Board S W) (p : Lattice) (A : ℕ) :=
  cluster x p (budget A x.val p)

def larger (x y : Board S W) (p : Lattice) (A : ℕ) :=
  cluster y p (budget A x.val p ^ 2)

structure Root (R : Rank (Board S W)) (p : Lattice) (A : ℕ) (L : ℝ)
    (b : Mark → ℝ) : Prop where
  rule : LocalRule R
  pos : 0 < A
  interior : Sweep.square p (n/A) ⊆ sites n
  lower : (A:ℝ) ≤ L*n
  upper : L ≤ 1
  norm : ∀ e, |b e| ≤ 1
  diff : ∀ (x : Board S W) e f, e.support ⊆ Sweep.square p (budget A x.val p^3) →
    f.support ⊆ Sweep.square p (budget A x.val p^3) →
    |b e-b f| ≤ L * (4 * load A x.val p)

private theorem slope_nonneg (hA : 0 < A) (hl : (A:ℝ) ≤ L*n) : 0 ≤ L := by
  by_contra! hn
  exact (Nat.cast_pos.mpr hA).not_ge (hl.trans (mul_nonpos_of_nonpos_of_nonneg hn.le
    (Nat.cast_nonneg _)))

theorem LocalRule.root (h : LocalRule R) (hA : 0 < A)
    (hs : Sweep.square p (n/A) ⊆ sites n) (hl : (A:ℝ) ≤ L*n) (hu : L ≤ 1)
    (hb : ∀ p, |w p| ≤ 1) (hw : ∀ p q, |w p-w q| ≤ L * (tax p q : ℝ)) :
    Root R p A L (R.graph.d (Board.linear w)) := by
  refine ⟨h,hA,hs,hl,hu,fun e => ?_,?_⟩
  · simpa using h.avg_bound (w := w) (a := 0) (b := 1) e (by simpa using fun q _ => hb q)
  intro x e f he hf
  apply h.avg_bound
  intro a ha
  rw [abs_sub_comm]
  apply h.avg_bound
  intro b hb
  refine (hw b a).trans (mul_le_mul_of_nonneg_left ?_ (slope_nonneg hA hl))
  have ht := diam (hf hb) (he ha)
  have hk := Nat.pow_le_pow_right
    (show 0 < budget A x.val p from lt_of_lt_of_le (by decide) (budget_lower hA _ _))
    (show 3 ≤ 12 by decide)
  unfold load
  exact_mod_cast ht.trans (by exact_mod_cast Nat.mul_le_mul_left 4 hk)

namespace Root
variable {b : Edge (Board S W) → ℝ}
variable (h : Root R p A L b)
include b h

theorem scale : 0 ≤ L := slope_nonneg h.pos h.lower
theorem large (x : Board S W) : 128 ≤ load A x.val p := load_lower h.pos _ _
theorem one (x : Board S W) : 1 ≤ budget A x.val p := le_trans (by decide) (budget_lower h.pos _ _)

theorem patch_card (x : Board S W) : (#(patch x p A):ℝ) ≤ load A x.val p :=
  (Close.refl x).card_load h.pos (h.one x) (le_self_pow₀ (h.one x) (by decide))

theorem larger_card (hy : Close x y) : (#(larger x y p A):ℝ) ≤ load A x.val p :=
  hy.card_load h.pos (pow_pos (h.one x) 2) le_rfl

theorem subset_larger (x : Board S W) : patch x p A ⊆ larger x x p A := by
  intro e he
  obtain ⟨hi,q,hq,hd⟩ := mem_cluster.mp he
  exact mem_cluster.mpr ⟨hi,q,hq,square_le (le_self_pow₀ (h.one x) (by decide)) hd⟩

theorem fill (hy : Close x y) (he : e ∈ larger x y p A) :
    e.support ⊆ Sweep.square p (budget A x.val p^3) := by
  intro q hq
  have hu := hy.cluster_length h.pos (pow_pos (h.one x) 2) he
  rw [← pow_succ'] at hu
  exact square_le hu (cluster_region he hq).mem

theorem diff_bound (hy : Close x y) (he : e ∈ patch x p A) (hf : f ∈ larger x y p A) :
    |b e-b f| ≤ L * (4 * load A x.val p) :=
  h.diff x e f (h.fill (Close.refl _) (h.subset_larger x he)) (h.fill hy hf)

theorem near (he : e ∈ patch x p A) (hf : ¬ e.Far f) (hi : Incident y f) :
    f ∈ larger x y p A := by
  unfold larger
  rw [sq]
  exact next_cluster he h.pos (h.one x) hf hi

theorem length_bound (he : e ∈ patch x p A) : (#e.support:ℝ) ≤ load A x.val p := by
  have h' := (Close.refl x).radius_load h.pos (h.one x)
    (le_self_pow₀ (h.one x) (by decide)) he
  exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans h'

private theorem inside_no_contact (hq : Inside p (n/A) q) : ¬ Border n q := by
  have h₁ := Moves.interior.mp (h.interior (hq.step (d := ex) (Or.inl rfl)))
  have h₂ := Moves.interior.mp (h.interior (hq.step (d := ey) (Or.inr (Or.inl rfl))))
  have h₃ := Moves.interior.mp (h.interior (hq.step (d := -ex) (Or.inr (Or.inr (Or.inl rfl)))))
  have h₄ := Moves.interior.mp (h.interior (hq.step (d := -ey) (Or.inr (Or.inr (Or.inr rfl)))))
  simp only [Border,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,ex,ey] at *
  omega

theorem wall_big (he : e ∈ patch x p A) (hw : R.graph.unitJump e ≠ 0) :
    1 ≤ L * load A x.val p := by
  let d := budget A x.val p + #e.support
  have hd : n/A < d := by
    by_contra! ha
    refine hw (h.rule.vanish e (fun q hq => h.inside_no_contact ?_))
    have ht : Inside p d q := cluster_region he hq
    unfold Inside at ht ⊢
    omega
  have h' : (d:ℝ) ≤ load A x.val p :=
    (Close.refl x).radius_load h.pos (h.one x) (le_self_pow₀ (h.one x) (by decide)) he
  have hn : (n:ℝ) ≤ load A x.val p * A :=
    (Nat.cast_le.mpr (Nat.div_lt_iff_lt_mul h.pos |>.mp hd).le).trans
      (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right h' (by positivity))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr h.pos : (0:ℝ) < A)
  rw [one_mul,mul_assoc]
  exact h.lower.trans (mul_le_mul_of_nonneg_left hn h.scale)

end Root
end AlternatingHeight.Heat.Edge

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Edge

section
/-! A jump of the divergence can see one more layer of neighboring
marks, on either of the two endpoint boards. -/

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {x y : Board S W}
    {e f : Edge (Board S W)} {p : Lattice} {L : ℝ}
    {R : Rank (Board S W)} {b : Edge (Board S W) → ℝ}

theorem inc_incident (h : R.graph.inc x e ≠ 0) : Incident x e := by
  by_contra hn
  unfold Incident at hn
  push Not at hn
  exact h (by simp [Network.inc,Rank.graph,hn.1,hn.2])

theorem near_incident (h : R.graph.nearInc Far x e f ≠ 0) :
    ¬ e.Far f ∧ Incident x f := by
  by_cases hf : e.Far f
  · exact False.elim (h (by simp [Network.nearInc,hf]))
  exact ⟨hf,inc_incident (by simpa [Network.nearInc,hf] using h)⟩

theorem LocalRule.inc (h : LocalRule R) (x : Board S W) (e : Edge (Board S W)) :
    |R.graph.inc x e| ≤ 4 := by
  have hi := R.graph.mult_pos e
  have ht := h.mult e
  unfold Network.inc
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem LocalRule.near_inc (h : LocalRule R) (x : Board S W) (e f : Edge (Board S W)) :
    |R.graph.nearInc Far x e f| ≤ 4 := by
  unfold Network.nearInc
  split
  · norm_num
  exact h.inc x f

theorem LocalRule.touch (h : LocalRule R) (x : Board S W) (e : Edge (Board S W)) :
    R.graph.touch x e ≤ 8 := by
  have := h.mult e
  unfold Network.touch
  split_ifs <;> linarith

namespace Root
variable (h : Root R p A L b)
include b h

theorem wall_power (he : e ∈ patch x p A) (i : ℕ) :
    |R.graph.unitJump e| ≤ (L*load A x.val p)^i * (8*load A x.val p) := by
  have hl := h.scale
  have hz : 0 ≤ load A x.val p := by linarith only [h.large x]
  by_cases hw : R.graph.unitJump e = 0
  · rw [hw,abs_zero]
    positivity
  exact ((h.rule.wall e).trans (mul_le_mul_of_nonneg_left (h.length_bound he) (by norm_num))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (h.wall_big he hw)))

theorem side_sum (hy : Close x y) (he : e ∈ patch x p A) :
    ∑ f, |R.graph.nearInc Far y e f * (b f - b e)| ≤ 16*L*load A x.val p^2 := by
  have hz : 0 ≤ load A x.val p := by linarith only [h.large x]
  have hL := h.scale
  rw [← sum_subset (subset_univ (larger x y p A))]
  · refine (sum_le_sum (fun f hf => ?_ :
      ∀ f ∈ larger x y p A, |R.graph.nearInc Far y e f * (b f - b e)| ≤
        4*(L*(4*load A x.val p)))).trans ?_
    · rw [abs_mul,abs_sub_comm]
      exact mul_le_mul (h.rule.near_inc y e f) (h.diff_bound hy he hf) (abs_nonneg _) (by norm_num)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (h.larger_card hy) (by positivity)).trans_eq (by ring)
  intro f _ hf
  have hc : R.graph.nearInc Far y e f = 0 := by
    by_contra hn
    exact hf (h.near he (near_incident hn).1 (near_incident hn).2)
  rw [hc,zero_mul,abs_zero]

theorem jump (he : e ∈ patch x p A) :
    R.graph.jumpBound Far b e ≤ 40*L*load A x.val p^2 := by
  have hi : Incident x e := (mem_cluster.mp he).1
  have h₁ := h.side_sum (hi.close (Or.inr (rfl : e.hi = e.hi))) he
  have h₂ := h.side_sum (hi.close (Or.inl (rfl : e.lo = e.lo))) he
  have hc := mul_le_mul (h.wall_power he 1) (h.norm e) (abs_nonneg _)
    (le_trans (abs_nonneg _) (h.wall_power he 1))
  rw [Network.jumpBound,abs_mul]
  simp_rw [sub_mul]
  apply (add_le_add hc (sum_le_sum fun f _ => abs_sub _ _)).trans
  rw [sum_add_distrib]
  change _ + ((∑ f, |R.graph.nearInc Far e.hi e f * (b f - b e)|) +
    ∑ f, |R.graph.nearInc Far e.lo e f * (b f - b e)|) ≤ _
  linarith only [h₁,h₂]

omit b h in
private theorem cubic {z a t : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (hu : a ≤ 1)
    (ht : 0 ≤ t) (hh : t ≤ 40*a*z^2) :
    3*t+t^2 ≤ 1720*a*z^4 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (show 2 ≤ 4 by decide)) ha
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_of_le_one ha hu (show 2 ≠ 0 by decide))
    (show 0 ≤ z^4 from by positivity)
  linarith only [h₁,h₂,hh,pow_le_pow_left₀ ht hh 2]

theorem cube (he : e ∈ patch x p A) :
    R.graph.cubeError Far b e ≤ 1720*L*load A x.val p^4 := by
  have ht : 0 ≤ R.graph.jumpBound Far b e := by
    unfold Network.jumpBound
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  unfold Network.cubeError
  exact (mul_le_of_le_one_left (by positivity) (h.norm e)).trans
    (cubic (by linarith only [h.large x]) h.scale h.upper ht (h.jump he))

end Root
end

section
/-! Count the summands in the second and fourth divergence bounds
by a root on the support of a nonzero reading. -/

variable {n A : ℕ} {S T : Finset Lattice} {W : ASM n} {x : Board S W}
    {e f : Edge (Board S W)} {p : Lattice} {L : ℝ}
    {R : Rank (Board S W)} {b : Edge (Board S W) → ℝ}

local notation "Mark" => Edge (Board S W)

def wallTerm (R : Rank (Board S W)) (b : Mark → ℝ) (x : Board S W) (e : Mark) :=
  R.graph.touch x e * (2 * |R.graph.unitJump e| * b e ^ 2)

theorem touch_nonneg (R : Rank (Board S W)) (x : Board S W) (e : Mark) :
    0 ≤ R.graph.touch x e := by
  have := R.graph.mult_pos e
  unfold Network.touch
  split_ifs <;> positivity

theorem wall_nonneg (R : Rank (Board S W)) (b : Mark → ℝ) (x : Board S W) (e : Mark) :
    0 ≤ wallTerm R b x e :=
  mul_nonneg (touch_nonneg _ _ _) (by positivity)

theorem cube_nonneg (R : Rank (Board S W)) (b : Mark → ℝ) (e : Mark) :
    0 ≤ R.graph.cubeError Far b e := by
  unfold Network.cubeError Network.jumpBound
  positivity

theorem pair_nonneg (R : Rank (Board S W)) (b : Mark → ℝ) (x : Board S W) (e f : Mark) :
    0 ≤ R.graph.pairWeight Far b x e f := by
  have := cube_nonneg R b e
  have := cube_nonneg R b f
  unfold Network.pairWeight
  positivity

theorem LocalRule.near_weight (h : LocalRule R) (x : Board S W) (e f : Mark) :
    |R.graph.nearWeight Far x e f| ≤ 16 := by
  rw [Network.nearWeight,abs_mul]
  exact (mul_le_mul (h.inc x e) (h.near_inc x e f) (abs_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

private theorem pair_scalar {z u a g d : ℝ} (hz : 1 ≤ z) (hl : 0 ≤ L)
    (hu : u ≤ 16) (ha : 0 ≤ a) (ha' : a ≤ L*(4*z)) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hg' : g ≤ 1720*L*z^4) (hd' : d ≤ 1720*L*z^4) :
    u*a*(3*a+g+d) ≤ 250000*L^2*z^5 := by
  have h₁ : 3*a+g+d ≤ 3452*L*z^4 := by
    linarith only [ha',hg',hd',mul_le_mul_of_nonneg_left
      (le_self_pow₀ hz (by decide : 4 ≠ 0)) hl]
  refine (mul_le_mul (mul_le_mul hu ha' ha (by norm_num)) h₁ (by positivity) (by positivity)).trans ?_
  linarith only [show 0 ≤ L^2*z^5 by positivity]

namespace Root
variable (h : Root R p A L b)
include b h

theorem pair_bound (he : e ∈ patch x p A) (hf : f ∈ patch x p A) :
    R.graph.pairWeight Far b x e f ≤ 250000*L^2*load A x.val p^5 :=
  pair_scalar (by linarith only [h.large x]) h.scale (h.rule.near_weight x e f)
    (abs_nonneg _) (h.diff_bound (Close.refl x) he (h.subset_larger x hf))
    (cube_nonneg R b e) (cube_nonneg R b f) (h.cube he) (h.cube hf)

theorem wall_bound (he : e ∈ patch x p A) :
    wallTerm R b x e ≤ 128*L^2*load A x.val p^3 := by
  have hh : b e^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using h.norm e)
  unfold wallTerm
  have hw := mul_le_mul_of_nonneg_left (h.wall_power he 2) (show (0:ℝ) ≤ 2 by norm_num)
  have hb := mul_le_mul hw hh (sq_nonneg _) (by have := h.large x; positivity)
  exact (mul_le_mul (h.rule.touch x e) hb (by positivity) (by norm_num)).trans_eq (by ring)

theorem sum_walls (x : Board S W) :
    ∑ e ∈ patch x p A, wallTerm R b x e ≤ 128*L^2*load A x.val p^7 := by
  have hz : 1 ≤ load A x.val p := by linarith only [h.large x]
  refine (sum_le_sum (fun e he => h.wall_bound he)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h.patch_card x) (by positivity)).trans ?_
  rw [show ∀ z : ℝ, z*(128*L^2*z^3) = 128*L^2*z^4 by intro z; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) (by positivity)

theorem sum_pairs (x : Board S W) :
    ∑ a ∈ patch x p A ×ˢ patch x p A, R.graph.pairWeight Far b x a.1 a.2 ≤
      250000*L^2*load A x.val p^7 := by
  have hz : 1 ≤ load A x.val p := by linarith only [h.large x]
  refine (sum_le_sum (fun a ha => h.pair_bound (mem_product.mp ha).1
    (mem_product.mp ha).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_product,← sq,Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (h.patch_card x) 2) (by positivity)).trans_eq (by ring)

end Root

private theorem sum_cover {I : Type} [Fintype I] (F : I → ℝ)
    (shell : Lattice → Finset I) (h : ∀ i, 0 ≤ F i)
    (cov : ∀ i, F i ≠ 0 → ∃ j ∈ T, i ∈ shell j) :
    ∑ i, F i ≤ ∑ j ∈ T, ∑ i ∈ shell j, F i := by
  have split (j) : ∑ i ∈ shell j, F i = ∑ i, if i ∈ shell j then F i else 0 := by
    rw [← sum_filter]
    simp
  simp only [split]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have hn (j) (_ : j ∈ T) : 0 ≤ if i ∈ shell j then F i else 0 := by
    split
    · exact h i
    exact le_rfl
  by_cases he : F i = 0
  · rw [he]
    simp
  obtain ⟨j,hj,hi⟩ := cov i he
  exact (ite_eq_left hi).symm.le.trans (single_le_sum hn hj)

theorem in_patch (_hA : 0 < A) (he : e ∈ through x p) : e ∈ patch x p A :=
  mem_cluster.mpr ⟨(mem_through.mp he).1,p,(mem_through.mp he).2,by simp [Sweep.mem_square]⟩

theorem both_patch (hA : 0 < A) (he : e ∈ through x p) (hf : Incident x f) (hn : ¬ e.Far f) :
    f ∈ patch x p A := by
  have h₁ : e ∈ cluster x p 1 := mem_cluster.mpr
    ⟨(mem_through.mp he).1,p,(mem_through.mp he).2,by simp [Sweep.mem_square]⟩
  simpa [patch] using next_cluster h₁ hA (by decide) hn hf

structure ReadTest (R : Rank (Board S W)) (T : Finset Lattice) (A : ℕ) (L : ℝ)
    (b : Mark → ℝ) : Prop where
  localize : ∀ e, b e ≠ 0 → ∃ p ∈ T, p ∈ e.support
  root : ∀ p ∈ T, Root R p A L b

namespace ReadTest
variable (h : ReadTest R T A L b)
include h

theorem walls (x : Board S W) :
    ∑ e, wallTerm R b x e ≤ ∑ p ∈ T, 128*L^2*load A x.val p^7 := by
  refine (sum_cover (wallTerm R b x) (fun p => patch x p A) (wall_nonneg _ _ _) ?_).trans
    (sum_le_sum (fun p hp => (h.root p hp).sum_walls x))
  intro e he
  obtain ⟨p,hp,hu⟩ := h.localize e (fun hb => he (by simp [wallTerm,hb]))
  refine ⟨p,hp,in_patch (h.root p hp).pos (mem_through.mpr ⟨?_,hu⟩)⟩
  by_contra! hn
  exact he (by simp [wallTerm,Network.touch,Rank.graph,hn.1,hn.2])

theorem pairs (x : Board S W) :
    ∑ e, ∑ f, R.graph.pairWeight Far b x e f ≤ ∑ p ∈ T, 250000*L^2*load A x.val p^7 := by
  rw [← Fintype.sum_prod_type']
  refine (sum_cover (fun a : Mark × Mark => R.graph.pairWeight Far b x a.1 a.2)
    (fun p => patch x p A ×ˢ patch x p A) (fun _ => pair_nonneg _ _ _ _ _) ?_).trans
    (sum_le_sum (fun p hp => (h.root p hp).sum_pairs x))
  rintro ⟨e,f⟩ hw
  have he : Incident x e :=
    inc_incident (show R.graph.inc x e ≠ 0 from fun h₀ =>
      hw (by simp [Network.pairWeight,Network.nearWeight,h₀]))
  obtain ⟨hn,hf⟩ := near_incident (show R.graph.nearInc Far x e f ≠ 0 from
    fun h₀ => hw (by simp [Network.pairWeight,Network.nearWeight,h₀]))
  by_cases hb : b e = 0
  · obtain ⟨p,hp,hq⟩ := h.localize f (fun h₀ => hw (by simp [Network.pairWeight,hb,h₀]))
    have hi := mem_through.mpr ⟨hf,hq⟩
    have ha := (h.root p hp).pos
    exact ⟨p,hp,mem_product.mpr ⟨both_patch ha hi he (fun h => hn h.symm),in_patch ha hi⟩⟩
  obtain ⟨p,hp,hq⟩ := h.localize e hb
  have hi := mem_through.mpr ⟨he,hq⟩
  have ha := (h.root p hp).pos
  exact ⟨p,hp,mem_product.mpr ⟨in_patch ha hi,both_patch ha hi hf hn⟩⟩

end ReadTest
end

section
/-! Second and fourth moment inequalities averaged over uniform boards. -/

variable {n A : ℕ} {S T : Finset Lattice} {W : ASM n} {x : Board S W}
    {L c C : ℝ} {R : Rank (Board S W)} {b : Edge (Board S W) → ℝ}
local notation "Mark" => Edge (Board S W)

theorem second_le_fourth (R : Rank (Board S W)) (b : Mark → ℝ) (x : Board S W) :
    R.graph.secondWeight Far b x ≤ R.graph.fourthWeight Far b x := by
  unfold Network.secondWeight Network.fourthWeight
  apply add_le_add
  · rw [Finset.sum_div]
    apply sum_le_sum
    intro e _
    have ht := touch_nonneg R x e
    linarith only [mul_nonneg ht (mul_nonneg (abs_nonneg (R.graph.unitJump e)) (sq_nonneg (b e)))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
  rw [Network.pairWeight,← sq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [abs_nonneg (b e-b f),cube_nonneg R b e,cube_nonneg R b f]

theorem fourth_nonneg (R : Rank (Board S W)) (b : Mark → ℝ) (x : Board S W) :
    0 ≤ R.graph.fourthWeight Far b x :=
  add_nonneg (sum_nonneg fun _ _ => wall_nonneg _ _ _ _)
    (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nonneg _ _ _ _ _) (by norm_num))

namespace ReadTest
variable (h : ReadTest R T A L b)
include h

theorem weight (x : Board S W) : R.graph.fourthWeight Far b x ≤
    (125128 * L^2) * ∑ p ∈ T, load A x.val p^7 := by
  refine (add_le_add (h.walls x) (div_le_div_of_nonneg_right (h.pairs x)
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [← mul_sum,← mul_sum]
  ring

theorem second (ht : ∀ p ∈ T, RunTail S W p A C c) :
    (𝔼 x : Board S W, R.graph.secondWeight Far b x) ≤
      125128 * budgetCost A (12*7) C c * (#T * L^2) := by
  refine (expect_le_expect fun x _ => (second_le_fourth R b x).trans (h.weight x)).trans ?_
  rw [← mul_expect,expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
    (ht p hp).load_moment 7) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem fourth (ht : ∀ p ∈ T, RunTail S W p A C c) :
    (𝔼 x : Board S W, R.graph.fourthWeight Far b x ^ 2) ≤
      125128^2 * budgetCost A (12*14) C c * (#T * L^2)^2 := by
  have hs (x : Board S W) : R.graph.fourthWeight Far b x ^ 2 ≤
      ((125128*L^2)^2 * #T) * ∑ p ∈ T, load A x.val p^14 := by
    refine (pow_le_pow_left₀ (fourth_nonneg R b x) (h.weight x) 2).trans ?_
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (sq_sum_le_card_mul_sum_sq (s := T)
      (f := fun p => load A x.val p ^ 7)).trans_eq (congrArg (_ * ·) ?_)
    exact sum_congr rfl fun p _ => (pow_mul (load A x.val p) 7 2).symm
  refine (expect_le_expect fun x _ => hs x).trans ?_
  rw [← mul_expect,expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
    (ht p hp).load_moment 14) (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end ReadTest

theorem ReadTest.div_moments (h : ReadTest R T A L b)
    (ht : ∀ p ∈ T, RunTail S W p A C c) (hf : R.graph.FarCancel Far b) :
    (𝔼 x : Board S W, R.graph.div b x ^ 2) ≤
        125128 * budgetCost A (12*7) C c * (#T * L^2) ∧
    (𝔼 x : Board S W, R.graph.div b x ^ 4) ≤
        1 + (2*125128^2 * budgetCost A (12*14) C c) * (#T * L^2)^2 := by
  constructor
  · refine le_trans ?_ (h.second ht)
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hf.second_le (by positivity)
  have h₁ := h.fourth ht
  rw [expect_eq_sum_div_card,card_univ] at h₁ ⊢
  have h₂ : (0:ℝ) < Fintype.card (Board S W) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ h₂] at h₁ ⊢
  linarith only [h₁,hf.fourth_le]

theorem LocalRule.linear_moments {w : Lattice → ℝ} (h : LocalRule R)
    (ht : ∀ p ∈ T, RunTail S W p A C c)
    (hs : ∀ p ∈ T, Sweep.square p (n/A) ⊆ Moves.sites n)
    (hl : (A:ℝ) ≤ L*n) (hu : L ≤ 1) (hof : ∀ p ∉ T, w p = 0)
    (hb : ∀ p, |w p| ≤ 1) (hw : ∀ p q, |w p-w q| ≤ L * (Sweep.tax p q : ℝ)) :
    (𝔼 x : Board S W, R.graph.lap (Board.linear w) x ^ 2) ≤
        125128 * budgetCost A (12*7) C c * (#T * L^2) ∧
    (𝔼 x : Board S W, R.graph.lap (Board.linear w) x ^ 4) ≤
        1 + (2*125128^2 * budgetCost A (12*14) C c) * (#T * L^2)^2 := by
  apply ReadTest.div_moments _ ht (far_separation.linear_cancel R w)
  exact ⟨fun _ => h.avg_nonzero hof,fun p hp => h.root (ht p hp).margin (hs p hp) hl hu hb hw⟩
end

end AlternatingHeight.Heat.Edge
