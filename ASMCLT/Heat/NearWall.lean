module

public import ASMCLT.Heat.BoardMoment

@[expose] public section

noncomputable section
/-! The one-rule graph. Its signed unit drift changes only by the contact
and suppression counts of the pinned cell identity. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ}

abbrev FlatEdge (S : Finset Lattice) (W : ASM n) := {e : Edge (Board S W) // FlatRule e}

namespace FlatEdge

def graph (S : Finset Lattice) (W : ASM n) : Network (Board S W) (FlatEdge S W) where
  src e := e.val.lo
  dst e := e.val.hi
  len e := (Board.rank S W).dist e.val.lo e.val.hi
  mult _ := 1
  len_pos e := (Board.rank S W).dist_pos e.val.lt
  mult_pos _ := one_pos

variable {S : Finset Lattice} {W : ASM n}

def far (e f : FlatEdge S W) : Prop := e.val.Far f.val

def avg (w : Lattice → ℝ) := (graph S W).d (Board.linear w)

def Z (w : Lattice → ℝ) := (graph S W).div (avg w)

theorem len_eq (e : FlatEdge S W) : (graph S W).len e = e.val.support.card := by
  obtain ⟨p,d,l,h⟩ := e.val.chain.straight
  rw [Edge.support_eq h,h.dir.card_segment]
  exact h.dist

theorem avg_eq (w : Lattice → ℝ) (e : FlatEdge S W) :
    avg w e = (∑ p ∈ e.val.support, w p) / e.val.support.card := by
  obtain ⟨p,d,l,h⟩ := e.val.chain.straight
  unfold avg Network.d
  rw [len_eq, Edge.support_eq h, ← h.linear_sub]
  rfl

local notation "Mark" => Edge (Board S W)

theorem sum_flat (F : Mark → ℝ) :
    (∑ f : FlatEdge S W, F f.val) = ∑ f : Mark, if FlatRule f then F f else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun f _ => f.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun f _ => mem_filter.mpr ⟨mem_univ _,f.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun f hf => ⟨⟨f,(mem_filter.mp hf).2⟩,mem_univ _,rfl⟩

theorem unit_jump (e : FlatEdge S W) :
    (graph S W).unitJump e = flatDrift e.val.lo e.val.hi := by
  rw [← flat_flux_sub e.val.lt.le, ← sum_flat, ← sum_flat]
  simp only [Network.unitJump,Network.jump,Network.div,Network.inc,graph,mul_one]
  rfl

open Edge in
private theorem split_inc (e : FlatEdge S W) (i : Bool) (b : Mark → ℝ) :
    (∑ f : FlatEdge S W,
       if far e f then (graph S W).inc (e.val.side i) f * (b f.val - b e.val) else 0) =
    (sideSet Far e.val i true).sum (fun f => if FlatRule f then b f - b e.val else 0) -
    (sideSet Far e.val i false).sum (fun f => if FlatRule f then b f - b e.val else 0) := by
  let x := e.val.side i
  let F (f : Mark) := if e.val.Far f then
    ((if f.hi = x then (1:ℝ) else 0) - (if f.lo = x then 1 else 0)) * (b f - b e.val)
    else 0
  refine (sum_flat F).trans ?_
  simp only [sideSet,sum_filter,← sum_sub_distrib]
  simp only [side_true,side_false]
  apply sum_congr rfl
  intro f _
  have c : (x = f.hi) ↔ (f.hi = x) := eq_comm
  have d : (x = f.lo) ↔ (f.lo = x) := eq_comm
  change _ = (if e.val.Far f ∧ x = f.hi then _ else _) -
    (if e.val.Far f ∧ x = f.lo then _ else _)
  simp only [F,c,d]
  split_ifs <;> first | ring1 | grind

theorem cancel (w : Lattice → ℝ) : (graph S W).FarCancel far (avg w) := by
  refine ⟨fun _ _ h => Edge.Far.symm h,?_⟩
  intro e
  let b := (Board.rank S W).graph.d (Board.linear w)
  let F (f : Mark) := if FlatRule f then b f - b e.val else 0
  have hF : Edge.Transported Edge.Far F := by
    apply Edge.transported_of_same
    intro f g h
    obtain ⟨p,d,l,hf⟩ := f.chain.straight
    have he : FlatRule f ↔ FlatRule g := by
      rw [hf.flat_iff,((h p d l).mp hf).flat_iff]
    simp only [F,b,he,h.linear w]
  have h1 := Edge.far_separation.sum_sides e.val true _ hF
  have h2 := Edge.far_separation.sum_sides e.val false _ hF
  exact (split_inc e true b).trans
    ((congrArg₂ (· - ·) h1 h2).trans (split_inc e false b).symm)

/-- Unit charge vanishes when neither boundary meets the interval and no
rise or fall is newly suppressed by a pin. -/
theorem drift_zero (e : FlatEdge S W)
    (hin : ∀ p ∈ e.val.support, p.1 ≠ 1 ∧ p.2 ≠ 1)
    (hu : ∀ p ∈ sites n, barredUp S e.val.hi.val p → barredUp S e.val.lo.val p)
    (hd : ∀ p ∈ sites n, barredDown S e.val.lo.val p → barredDown S e.val.hi.val p) :
    flatDrift e.val.lo e.val.hi = 0 := by
  apply sum_eq_zero
  intro p hp
  have a : ¬(barredUp S e.val.hi.val p ∧ ¬barredUp S e.val.lo.val p) :=
    fun h => h.2 (hu p hp h.1)
  have b : ¬(barredDown S e.val.lo.val p ∧ ¬barredDown S e.val.hi.val p) :=
    fun h => h.2 (hd p hp h.1)
  by_cases h : p ∈ e.val.support
  · simp [flatCharge,a,b,(hin p h).1,(hin p h).2]
  · simp [flatCharge,a,b,deltaAt,e.val.outside (Moves.subset hp) h]

theorem free_drift_zero (hS : sites n ⊆ S) (e : FlatEdge S W)
    (hin : ∀ p ∈ e.val.support, p.1 ≠ 1 ∧ p.2 ≠ 1) :
    flatDrift e.val.lo e.val.hi = 0 :=
  drift_zero e hin (fun _ _ h => (h.2 ((reach_inside h.1).trans hS)).elim)
    (fun _ _ h => (h.2 ((past_inside h.1).trans hS)).elim)

def Incident (x : Board S W) (e : FlatEdge S W) := e.val.hi = x ∨ e.val.lo = x

def correction (w : Lattice → ℝ) (x : Board S W) :=
  ∑ e : FlatEdge S W, if Incident x e then flatDrift e.val.lo e.val.hi * (avg w e)^2 else 0

def differences (w : Lattice → ℝ) (x : Board S W) :=
  ∑ e : FlatEdge S W, ∑ f : FlatEdge S W,
    if Incident x e ∧ Incident x f ∧ ¬far e f then (avg w e - avg w f)^2 else 0

theorem touch_eq (x : Board S W) (e : FlatEdge S W) :
    (graph S W).touch x e = if Incident x e then 1 else 0 := by
  have h := e.val.lt.ne
  by_cases a : e.val.hi = x
  · subst x
    simp [Network.touch,graph,Incident,h]
  by_cases b : e.val.lo = x <;> simp [Network.touch,graph,Incident,a,b]

theorem abs_inc_eq (x : Board S W) (e : FlatEdge S W) :
    |(graph S W).inc x e| = if Incident x e then 1 else 0 := by
  have h := e.val.lt.ne
  by_cases a : e.val.hi = x
  · subst x
    simp [Network.inc,graph,Incident,h]
  by_cases b : e.val.lo = x <;> simp [Network.inc,graph,Incident,a,b]

theorem abs_nearWeight_eq (x : Board S W) (e f : FlatEdge S W) :
    |(graph S W).nearWeight far x e f| =
      if Incident x e ∧ Incident x f ∧ ¬far e f then 1 else 0 := by
  by_cases h : far e f
  · simp [Network.nearWeight,Network.nearInc,h]
  simp only [Network.nearWeight,Network.nearInc,h,ite_false,abs_mul,abs_inc_eq]
  split_ifs <;> first | norm_num; done | grind

theorem sum_correction (w : Lattice → ℝ) :
    (∑ x : Board S W, correction w x) =
      2 * ∑ e : FlatEdge S W, flatDrift e.val.lo e.val.hi * (avg w e)^2 := by
  unfold correction
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  let c := flatDrift e.val.lo e.val.hi * (avg w e)^2
  have h := (graph S W).sum_touch (fun _ => c) e
  simp only [touch_eq,ite_mul,one_mul,zero_mul] at h
  exact h.trans (show (1:ℝ)*(c+c) = 2*c by ring)

theorem second_eq (w : Lattice → ℝ) :
    (∑ x : Board S W, Z w x ^ 2) =
      (∑ e : FlatEdge S W, flatDrift e.val.lo e.val.hi * (avg w e)^2) -
      (∑ x, ∑ e, ∑ f, (graph S W).nearWeight far x e f * (avg w e - avg w f)^2)/2 := by
  have h := (cancel (S := S) (W := W) w).second_moment
  have h1 (e : FlatEdge S W) : (graph S W).mult e = 1 := rfl
  simp only [unit_jump,h1,one_mul] at h
  exact h

private theorem pair_le (w : Lattice → ℝ) (x : Board S W) :
    -(∑ e, ∑ f, (graph S W).nearWeight far x e f * (avg w e - avg w f)^2)
      ≤ differences w x := by
  simp only [← sum_neg_distrib,differences]
  refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
  apply (neg_le_abs _).trans_eq
  rw [abs_mul,abs_nearWeight_eq,abs_of_nonneg (sq_nonneg _)]
  split <;> ring

/-- Finite pinned form of the variance bound, with both boundary contacts
and newly suppressed chains included in the local correction. -/
theorem second_le (w : Lattice → ℝ) :
    (∑ x : Board S W, Z w x ^ 2) ≤
      (∑ x : Board S W, (correction w x + differences w x))/2 := by
  have h := sum_le_sum (s := univ) (fun x _ => pair_le (S := S) (W := W) w x)
  rw [sum_neg_distrib] at h
  rw [second_eq,sum_add_distrib,sum_correction]
  linarith only [h]

end FlatEdge
end AlternatingHeight.Heat

end

noncomputable section
/-! Threshold clocks implement the reciprocal-length drift on flat moves. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.FlatEdge

open Law Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p q : Lattice}

theorem support_of_linked (e : FlatEdge S W) (h : Linked e.val.lo.val p e.val.hi.val q) :
    e.val.support = reach e.val.lo.val p := by
  ext z
  constructor
  · intro hz
    have hb := Moves.subset (e.val.support_site hz)
    by_contra hn
    have he := e.val.change hb
    rw [h.change z hb,ite_eq_left hz,ite_eq_right hn] at he
    omega
  intro hz
  have hb := (mem_filter.mp hz).1
  by_contra hn
  have he := e.val.outside hb hn
  rw [h.change z hb,ite_eq_left hz] at he
  omega

theorem ready_up (e : FlatEdge S W) (j : ℕ) :
    UpReady S e.property.rise j e.val.lo.val ↔ e.val.support.card ≤ j := by
  rw [support_of_linked e e.property.linked]
  exact ⟨fun h => h.2.2,fun h => ⟨e.property.linked.up,linked_free e.property.linked,h⟩⟩

theorem ready_down (e : FlatEdge S W) (j : ℕ) :
    DownReady S e.property.fall j e.val.hi.val ↔ e.val.support.card ≤ j :=
  e.property.linked.ready.symm.trans (ready_up e j)

theorem up_edge (x : Board S W) (j : ℕ) (h : UpReady S p j x.val) :
    ∃ e : FlatEdge S W, e.val.lo = x ∧ e.property.rise = p := by
  obtain ⟨q,hq⟩ := h.link
  let e : FlatEdge S W := ⟨Edge.mk (linked_chain (x := x) (y := Board.upClock p j x) hq),
    p,q,hq⟩
  have he : e.property.rise = p := (linked_endpoints e.property.linked hq).1
  exact ⟨e,rfl,he⟩

private theorem candidate_sum {E P : Type} [Fintype E] (A : Finset P)
    (point : E → P) (select : E → Prop) [DecidablePred select]
    (ready : P → Prop) (F : E → ℝ) (G : P → ℝ)
    (off : ∀ p ∈ A, ¬ready p → G p = 0)
    (good : ∀ e, select e → point e ∈ A ∧ ready (point e))
    (inj : ∀ e, select e → ∀ f, select f → point e = point f → e = f)
    (surj : ∀ p, ready p → ∃ e, select e ∧ point e = p)
    (eq : ∀ e, select e → F e = G (point e)) :
    (∑ p ∈ A, G p) = ∑ e, if select e then F e else 0 := by
  have cut : ∑ p ∈ A, G p = ∑ p ∈ A.filter ready, G p :=
    (sum_subset (filter_subset _ _) (fun p hp hn =>
      off p hp (fun h => hn (mem_filter.mpr ⟨hp,h⟩)))).symm
  rw [cut,← sum_filter]
  symm
  refine sum_bij (fun e _ => point e) ?_ ?_ ?_ ?_
  · exact fun e h => mem_filter.mpr (good e (mem_filter.mp h).2)
  · exact fun e h f g => inj e (mem_filter.mp h).2 f (mem_filter.mp g).2
  · intro p hp
    obtain ⟨e,he,h⟩ := surj p (mem_filter.mp hp).2
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,h⟩
  · exact fun e h => eq e (mem_filter.mp h).2

theorem up_sum (x : Board S W) (j : ℕ) (F : Board S W → ℝ) :
    (∑ p ∈ S, (F (Board.upClock p j x) - F x)) =
      ∑ e : FlatEdge S W, if e.val.lo = x ∧ e.val.support.card ≤ j then
        F e.val.hi - F e.val.lo else 0 := by
  refine candidate_sum S (fun e : FlatEdge S W => e.property.rise)
    (fun e => e.val.lo = x ∧ e.val.support.card ≤ j)
    (fun p => UpReady S p j x.val) (fun e => F e.val.hi - F e.val.lo)
    (fun p => F (Board.upClock p j x) - F x) ?_ ?_ ?_ ?_ ?_
  · intro p _ hn
    have he : Board.upClock p j x = x := Board.ext (upClock_eq_self hn)
    rw [he,sub_self]
  · rintro e ⟨rfl,h⟩
    exact ⟨((e.ready_up j).mpr h).free,(e.ready_up j).mpr h⟩
  · intro e he f hf h
    have hd := he.1.trans hf.1.symm
    have a := e.property.linked
    rw [h,hd] at a
    exact Subtype.ext (Edge.ext hd (Board.ext (a.unique f.property.linked).1))
  · intro p h
    obtain ⟨e,hd,he⟩ := up_edge x j h
    refine ⟨e,⟨hd,(e.ready_up j).mp ?_⟩,he⟩
    rw [he,hd]
    exact h
  rintro e ⟨rfl,h⟩
  have ht : Board.upClock e.property.rise j e.val.lo = e.val.hi :=
    Board.ext (e.property.linked.upClock_eq ((e.ready_up j).mpr h))
  rw [ht]

theorem down_edge (x : Board S W) (j : ℕ) (h : DownReady S p j x.val) :
    ∃ e : FlatEdge S W, e.val.hi = x ∧ e.property.fall = p := by
  obtain ⟨q,hq⟩ := h.link
  let e : FlatEdge S W := ⟨Edge.mk (linked_chain (y := x) (x := Board.downClock p j x) hq),
    q,p,hq⟩
  have he : e.property.fall = p := (linked_endpoints e.property.linked hq).2
  exact ⟨e,rfl,he⟩

theorem down_sum (x : Board S W) (j : ℕ) (F : Board S W → ℝ) :
    (∑ p ∈ S, (F (Board.downClock p j x) - F x)) =
      ∑ e : FlatEdge S W, if e.val.hi = x ∧ e.val.support.card ≤ j then
        F e.val.lo - F e.val.hi else 0 := by
  refine candidate_sum S (fun e : FlatEdge S W => e.property.fall)
    (fun e => e.val.hi = x ∧ e.val.support.card ≤ j)
    (fun p => DownReady S p j x.val) (fun e => F e.val.lo - F e.val.hi)
    (fun p => F (Board.downClock p j x) - F x) ?_ ?_ ?_ ?_ ?_
  · intro p _ hn
    have he : Board.downClock p j x = x := Board.ext (downClock_eq_self hn)
    rw [he,sub_self]
  · rintro e ⟨rfl,h⟩
    exact ⟨((e.ready_down j).mpr h).free,(e.ready_down j).mpr h⟩
  · intro e he f hf h
    have hd := he.1.trans hf.1.symm
    have a := e.property.linked
    rw [h,hd] at a
    exact Subtype.ext (Edge.ext (Board.ext (a.inj f.property.linked).1) hd)
  · intro p h
    obtain ⟨e,hd,he⟩ := down_edge x j h
    refine ⟨e,⟨hd,(e.ready_down j).mp ?_⟩,he⟩
    rw [he,hd]
    exact h
  rintro e ⟨rfl,h⟩
  have ht : Board.downClock e.property.fall j e.val.hi = e.val.lo :=
    Board.ext (e.property.linked.downClock_eq ((e.ready_down j).mpr h))
  rw [ht]

theorem clock_sum (x : Board S W) (j : ℕ) (F : Board S W → ℝ) :
    (∑ p ∈ S, (F (Board.upClock p j x) - F x + (F (Board.downClock p j x) - F x))) =
      ∑ e : FlatEdge S W, if e.val.support.card ≤ j then
        -((graph S W).inc x e * (F e.val.hi - F e.val.lo)) else 0 := by
  rw [sum_add_distrib,up_sum,down_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : e.val.support.card ≤ j
  · by_cases a : e.val.hi = x <;> by_cases b : e.val.lo = x <;>
      simp only [Network.inc,graph,h,a,b] <;> simp
  simp [h]

theorem support_pos (e : FlatEdge S W) : 0 < e.val.support.card := by
  have h := (graph S W).len_pos e
  rw [len_eq] at h
  exact_mod_cast h

theorem sum_rate {L : ℕ} (e : FlatEdge S W) (hL : e.val.support.card ≤ L) :
    (∑ j ∈ range L, if e.val.support.card ≤ j+1 then Law.rate L j else 0) =
      ((graph S W).len e)⁻¹ := by
  have hp := e.support_pos
  rw [len_eq,show (e.val.support.card : ℝ) = ((e.val.support.card-1:ℕ) : ℝ) + 1 by
    rw [← Nat.cast_succ,show (e.val.support.card-1).succ = e.val.support.card by omega]]
  rw [← Law.rate_sum L (e.val.support.card-1) (by omega)]
  exact sum_congr rfl fun j _ => if_congr (by omega) rfl rfl

variable {L : ℕ}

theorem drift_eq (hL : ∀ e : FlatEdge S W, e.val.support.card ≤ L)
    (F : Board S W → ℝ) (x : Board S W) :
    drift weight (Board.tick : Bell S L → Board S W → _) F x =
      -(graph S W).lap F x := by
  unfold Board.tick
  rw [drift_formula]
  simp only [clock_sum,mul_sum,Network.lap,Network.div,← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Network.d,div_eq_mul_inv,← sum_rate e (hL e)]
  simp only [mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  change _ = -((graph S W).inc x e *
    ((F e.val.hi - F e.val.lo) * (if e.val.support.card ≤ j+1 then Law.rate L j else 0)))
  split <;> ring

theorem drift_linear (hL : S.card ≤ L) (w : Lattice → ℝ) (x : Board S W) :
    drift weight (Board.tick : Bell S L → Board S W → _) (Board.linear w) x = -Z w x :=
  drift_eq (fun e => (card_le_card e.val.support_free).trans hL) _ _

theorem avg_second (w : Lattice → ℝ) :
    2 * (Law.uniform (Board S W)).avg (fun x => Z w x ^ 2) ≤
      (Law.uniform (Board S W)).avg (fun x => correction w x + differences w x) := by
  change 2 * (𝔼 x : Board S W, Z w x ^ 2) ≤ 𝔼 x : Board S W, (correction w x + differences w x)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [second_le (S := S) (W := W) w]

variable {V : ASM n}

end AlternatingHeight.Heat.FlatEdge

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.FlatEdge

section
/-! Local placement of incident marks and a run certificate for a near pair. -/

open Moves Contour Sweep

variable {n l : ℕ} {S : Finset Lattice} {W : ASM n} {x : Board S W}
    {e f : FlatEdge S W} {p q : Lattice}

def nearby (x : Board S W) (p : Lattice) (l : ℕ) :=
  univ.filter fun e : FlatEdge S W => Incident x e ∧ e.val.support ⊆ Sweep.square p (2*l)

def FlatRun (M : ASM n) (p : Lattice) (l : ℕ) : Prop :=
  ∃ q ∈ Sweep.square p (2*l), ∃ d, (d = -ex ∨ d = -ey) ∧
    ∀ i < l, table M (q + i • d) = table M q

theorem mem_nearby :
    e ∈ nearby x p l ↔ Incident x e ∧ e.val.support ⊆ Sweep.square p (2*l) := by
  simp [nearby]

theorem rise_mem (e : FlatEdge S W) : e.property.rise ∈ e.val.support := by
  rw [e.support_of_linked e.property.linked]
  exact mem_filter.mpr ⟨Moves.subset e.property.linked.up.1,le_rfl,rfl⟩

theorem fall_mem (e : FlatEdge S W) : e.property.fall ∈ e.val.support := by
  rw [e.support_of_linked e.property.linked,e.property.linked.same]
  exact mem_filter.mpr ⟨Moves.subset e.property.linked.down.1,le_rfl,rfl⟩

def anchor (x : Board S W) (e : FlatEdge S W) : Bool × Lattice :=
  if e.val.hi = x then (true,e.property.fall) else (false,e.property.rise)

theorem anchor_mem (x : Board S W) (e : FlatEdge S W) : (anchor x e).2 ∈ e.val.support := by
  unfold anchor
  split
  · exact e.fall_mem
  exact e.rise_mem

theorem anchor_inj (he : Incident x e) (hf : Incident x f) (h : anchor x e = anchor x f) :
    e = f := by
  have a := e.property.linked
  by_cases u : e.val.hi = x <;> by_cases v : f.val.hi = x <;> simp [anchor,u,v] at h
  · have hd := u.trans v.symm
    rw [h,hd] at a
    exact Subtype.ext (Edge.ext (Board.ext (a.inj f.property.linked).1) hd)
  have hd := (Or.resolve_left he u).trans (Or.resolve_left hf v).symm
  rw [h,hd] at a
  exact Subtype.ext (Edge.ext hd (Board.ext (a.unique f.property.linked).1))

theorem nearby_card (x : Board S W) (p : Lattice) (hl : 1 ≤ l) :
    #(nearby x p l) ≤ 50*l^2 := by
  have ha : #(nearby x p l) ≤ #((univ : Finset Bool) ×ˢ Sweep.square p (2*l)) := by
    refine card_le_card_of_injOn (anchor x) ?_ ?_
    · intro e he
      exact mem_product.mpr ⟨mem_univ _,(mem_nearby.mp he).2 (anchor_mem x e)⟩
    intro e he f hf h
    exact anchor_inj (mem_nearby.mp he).1 (mem_nearby.mp hf).1 h
  apply ha.trans
  rw [card_product,card_univ,Fintype.card_bool,Sweep.square,card_Icc_prod,Int.card_Icc,Int.card_Icc]
  change 2 * (((p.1 + ↑(2*l) + 1 - (p.1 - ↑(2*l))) : ℤ).toNat *
    ((p.2 + ↑(2*l) + 1 - (p.2 - ↑(2*l))) : ℤ).toNat) ≤ _
  apply le_trans (b := 2 * ((5*l)*(5*l)))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  exact le_of_eq (by ring)

theorem small_diam (hp : p ∈ e.val.support) (hq : q ∈ e.val.support) :
    Inside p e.val.support.card q := by
  obtain ⟨a,d,k,h⟩ := e.val.chain.straight
  rw [Edge.support_eq h] at hp hq ⊢
  rw [h.dir.card_segment]
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_segment.mp hq
  rcases h.dir with rfl|rfl|rfl|rfl <;> simp [Inside,ex,ey,abs_lt] <;> omega

theorem near_by (h : ¬ far e f) (he : e.val.support.card ≤ l) (hf : f.val.support.card ≤ l)
    (hp : p ∈ e.val.support) (hq : q ∈ f.val.support) : q ∈ Sweep.square p (2*l) := by
  unfold far Edge.Far at h
  push Not at h
  obtain ⟨a,ha,b,hb,ht⟩ := h
  have u := small_diam hp ha
  have v := small_diam hb hq
  rw [mem_square]
  simp only [Inside,abs_lt] at u v
  have h1 : |a.1-b.1| ≤ 1 := by have := abs_nonneg (a.2-b.2); omega
  have h2 : |a.2-b.2| ≤ 1 := by have := abs_nonneg (a.1-b.1); omega
  simp only [abs_le] at h1 h2 ⊢
  omega

theorem near_cover (he : Incident x e) (hf : Incident x f) (h : ¬ far e f)
    (hle : e.val.support.card ≤ l) (hlf : f.val.support.card ≤ l)
    (hp : p ∈ e.val.support) : e ∈ nearby x p l ∧ f ∈ nearby x p l := by
  refine ⟨mem_nearby.mpr ⟨he,?_⟩,mem_nearby.mpr ⟨hf,fun _ hq => near_by h hle hlf hp hq⟩⟩
  intro q hq
  have hd := small_diam hp hq
  rw [mem_square]
  unfold Inside at hd
  omega

theorem run_of_nearby (he : e ∈ nearby x p l) (hk : e.val.support.card = l) :
    FlatRun x.val p l := by
  obtain ⟨hx,hs⟩ := mem_nearby.mp he
  let q := e.property.fall
  have hl := e.property.linked
  obtain ⟨d,k,m,hd,_⟩ := straight_of_linked hl
  have hkl : k = l := by rw [Edge.support_eq m,m.dir.card_segment] at hk; exact hk
  subst k
  refine ⟨q,hs e.fall_mem,d,hd,?_⟩
  intro i hi
  have hq := e.fall_mem
  have hm : q + i • d ∈ e.val.support := by
    rw [Edge.support_eq m]
    exact mem_segment.mpr ⟨i,hi,rfl⟩
  rcases hx with h|h
  · rw [e.support_of_linked hl,hl.same] at hm hq
    rw [← h]
    exact (mem_filter.mp hm).2.2.trans (mem_filter.mp hq).2.2.symm
  rw [e.support_of_linked hl] at hm hq
  rw [← h]
  exact (mem_filter.mp hm).2.2.trans (mem_filter.mp hq).2.2.symm
end

section
/-! Flat cell defects are local to the moved interval. A board with short
flat runs has no such defects on intervals hitting the inner square. -/

open Moves Contour Sweep

variable {n K R : ℕ} {M : ASM n} {c p q z : Lattice}

def Short (c : Lattice) (K : ℕ) (M : ASM n) : Prop :=
  ∀ p ∈ Sweep.square c K, ∀ q ∈ Sweep.square c K, p ≤ q →
    (p.1 = q.1 ∨ p.2 = q.2) → table M p = table M q →
      10 * (q.1 - p.1) ≤ K ∧ 10 * (q.2 - p.2) ≤ K

theorem Short.flat (h : Short c K M) (hp : p ∈ Sweep.square c K)
    (hq : q ∈ Sweep.square c K) (hpq : p ≤ q) (he : table M p = table M q) :
    10 * (q.1 - p.1) ≤ K ∧ 10 * (q.2 - p.2) ≤ K := by
  let z : Lattice := (q.1,p.2)
  have hz : z ∈ Sweep.square c K := mem_square.mpr ⟨(mem_square.mp hq).1,(mem_square.mp hp).2⟩
  have ha : p ≤ z := ⟨hpq.1,le_rfl⟩
  have hb : z ≤ q := ⟨le_rfl,hpq.2⟩
  have ht := le_antisymm (ordered M hb) (he.ge.trans (ordered M ha))
  exact ⟨(h p hp z hz ha (Or.inr rfl) (he.trans ht.symm)).1,
    (h z hz q hq hb (Or.inl rfl) ht).2⟩

theorem Short.one (h : Short c K M) (hp : p ∈ Sweep.square c K)
    (hq : q ∈ Sweep.square c K) (hpq : p ≤ q) (he : table M q ≤ table M p + 1) :
    5 * (q.1 - p.1) ≤ K+5 ∧ 5 * (q.2 - p.2) ≤ K+5 := by
  let z : Lattice := ((p.1+q.1)/2,(p.2+q.2)/2)
  have ha : p ≤ z := by simp only [Prod.le_def,z] at hpq ⊢; omega
  have hb : z ≤ q := by simp only [Prod.le_def,z] at hpq ⊢; omega
  have hz : z ∈ Sweep.square c K :=
    mem_Icc.mpr ⟨(mem_Icc.mp hp).1.trans ha,hb.trans (mem_Icc.mp hq).2⟩
  by_cases ht : table M p = table M z
  · have hs := h.flat hp hz ha ht
    dsimp only [z] at hs
    omega
  have ht' : table M z = table M q := by
    have := ordered M ha
    have := ordered M hb
    omega
  have hs := h.flat hz hq hb ht'
  dsimp only [z] at hs
  omega

def Core (c : Lattice) (K : ℕ) (p : Lattice) :=
  10 * |p.1 - c.1| ≤ 6*K ∧ 10 * |p.2 - c.2| ≤ 6*K

variable {S : Finset Lattice} {W : ASM n}

theorem support_eq_table {x : Board S W} {e : FlatEdge S W} (h : Incident x e)
    (hp : p ∈ e.val.support) (hq : q ∈ e.val.support) : table x.val p = table x.val q := by
  rw [support_of_linked e e.property.linked] at hp hq
  rcases h with rfl|rfl
  · rw [e.property.linked.same] at hp hq
    exact (mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm
  exact (mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm

theorem support_core {x : Board S W} {e : FlatEdge S W}
    (hS : S ⊆ Sweep.square c K) (hK : 2*R + 10 ≤ K)
    (hs : Short c K x.val) (h : Incident x e)
    (hp : p ∈ e.val.support) (hin : p ∈ Sweep.square c R) (hz : z ∈ e.val.support)
    (hq : q ∈ Sweep.square z 1) : Core c K q := by
  have hle (a) (ha : a ∈ e.val.support) :
      e.property.rise ≤ a ∧ a ≤ e.property.fall := by
    rw [support_of_linked e e.property.linked] at ha
    have hu := (mem_filter.mp ha).2.1
    rw [e.property.linked.same] at ha
    exact ⟨hu,(mem_filter.mp ha).2.1⟩
  have hu := hs.flat (hS (e.val.support_free e.rise_mem)) (hS (e.val.support_free e.fall_mem))
    (hle _ e.fall_mem).1 (support_eq_table h e.rise_mem e.fall_mem)
  have h1 := hle p hp
  have h2 := hle z hz
  simp only [Core,mem_square,abs_le,Prod.le_def] at h1 h2 hq hin ⊢
  simp only [abs_eq_max_neg]
  omega

theorem Core.mem (h : Core c K p) : p ∈ Sweep.square c K := by
  unfold Core at h
  rw [mem_square]
  omega

theorem Core.up_mem (h : Core c K p) (hK : 10 ≤ K) (hs : Short c K M)
    (hpq : p ≤ q) (he : table M q ≤ table M p + 1) : q ∈ Sweep.square c K := by
  let z : Lattice := (min q.1 (c.1+K),min q.2 (c.2+K))
  have hp := h.mem
  have hz : z ∈ Sweep.square c K := by
    simp only [mem_square,abs_le,z,Prod.le_def] at hp hpq ⊢
    omega
  have ha : p ≤ z := by
    simp only [mem_square,abs_le,z,Prod.le_def] at hp hpq ⊢
    omega
  have hb : z ≤ q := ⟨min_le_left _ _,min_le_left _ _⟩
  have hm := hs.one hp hz ha ((ordered M hb).trans he)
  simp only [mem_square,Core,z,abs_eq_max_neg,Prod.le_def] at h hm hpq ⊢
  omega

theorem Core.down_mem (h : Core c K q) (hK : 10 ≤ K) (hs : Short c K M)
    (hpq : p ≤ q) (he : table M q ≤ table M p + 1) : p ∈ Sweep.square c K := by
  let z : Lattice := (max p.1 (c.1-K),max p.2 (c.2-K))
  have hq := h.mem
  have hz : z ∈ Sweep.square c K := by
    simp only [mem_square,abs_le,z,Prod.le_def] at hq hpq ⊢
    omega
  have ha : z ≤ q := by
    simp only [mem_square,abs_le,z,Prod.le_def] at hq hpq ⊢
    omega
  have hb : p ≤ z := ⟨le_max_left _ _,le_max_left _ _⟩
  have hm := hs.one hz hq ha (he.trans (by have := ordered M hb; omega))
  simp only [mem_square,Core,z,abs_eq_max_neg,Prod.le_def] at h hm hpq ⊢
  omega

variable {x : Board S W} {e : FlatEdge S W}

theorem charge_near (hp : p ∈ sites n) (hh : flatCharge e.val.lo e.val.hi p ≠ 0) :
    ∃ q ∈ e.val.support, p ∈ Sweep.square q 1 := by
  by_contra! hs
  have eq (q) (hq : q ∈ Moves.box n) (ha : p ∈ Sweep.square q 1) :
      table e.val.hi.val q = table e.val.lo.val q :=
    e.val.outside hq (fun h => hs q h ha)
  have he := eq p (Moves.subset hp) (by simp [mem_square])
  obtain ⟨ha,hb,hc,hd⟩ := neighbors hp
  have hb' : backFlat e.val.hi.val p ↔ backFlat e.val.lo.val p := by
    rw [backFlat,backFlat,he,eq _ ha (by simp [mem_square,ex]),eq _ hb (by simp [mem_square,ey])]
  have hf' : frontFlat e.val.hi.val p ↔ frontFlat e.val.lo.val p := by
    rw [frontFlat,frontFlat,he,eq _ hc (by simp [mem_square,ex]),eq _ hd (by simp [mem_square,ey])]
  have hq (q) (hq : q ∈ Moves.box n) (hn : q ∉ S) :
      table e.val.hi.val q = table e.val.lo.val q :=
    e.val.outside hq (fun h => hn (e.val.support_free h))
  have hu : barredUp S e.val.hi.val p → barredUp S e.val.lo.val p := by
    rintro ⟨h,h'⟩
    rw [Rise,hb',hf'] at h
    obtain ⟨q,hq',hn⟩ := not_subset.mp h'
    obtain ⟨hc',hpq,ht⟩ := mem_filter.mp hq'
    rw [he,hq q hc' hn] at ht
    exact ⟨h,fun H => hn (H (mem_filter.mpr ⟨hc',hpq,ht⟩))⟩
  have hd' : barredDown S e.val.lo.val p → barredDown S e.val.hi.val p := by
    rintro ⟨h,h'⟩
    rw [Fall,← hb',← hf'] at h
    obtain ⟨q,hq',hn⟩ := not_subset.mp h'
    obtain ⟨hc',hpq,ht⟩ := mem_filter.mp hq'
    rw [← he,← hq q hc' hn] at ht
    exact ⟨h,fun H => hn (H (mem_filter.mpr ⟨hc',hpq,ht⟩))⟩
  have a : ¬(barredUp S e.val.hi.val p ∧ ¬barredUp S e.val.lo.val p) :=
    fun h => h.2 (hu h.1)
  have b : ¬(barredDown S e.val.lo.val p ∧ ¬barredDown S e.val.hi.val p) :=
    fun h => h.2 (hd' h.1)
  exact hh (by simp [flatCharge,a,b,deltaAt,he])

theorem incident_one (h : Incident x e) (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (he : table e.val.hi.val p = table e.val.hi.val q ∨
      table e.val.lo.val p = table e.val.lo.val q) :
    table x.val q ≤ table x.val p + 1 := by
  have ha := e.val.change hp
  have hb := e.val.change hq
  rcases h with rfl|rfl <;> omega

theorem Core.no_boundary (h : Core c K p) (hK : 10 ≤ K) (hi : Sweep.square c K ⊆ sites n) :
    p.1 ≠ 1 ∧ p.2 ≠ 1 := by
  have hm : (p.1 - 1,p.2 - 1) ∈ Sweep.square c K := by
    simp only [mem_square,Core,abs_eq_max_neg] at h ⊢
    omega
  have ht := interior.mp (hi hm)
  dsimp only at ht
  omega

theorem core_charge_zero (hS : S = Sweep.square c K) (hi : S ⊆ sites n)
    (hK : 10 ≤ K) (hs : Short c K x.val) (h : Incident x e) (hp : p ∈ sites n)
    (hc : Core c K p) : flatCharge e.val.lo e.val.hi p = 0 := by
  have hb := Moves.subset hp
  have hu : ¬barredUp S e.val.hi.val p := by
    intro hu
    apply hu.2
    intro q hq
    obtain ⟨hq,hpq,ht⟩ := mem_filter.mp hq
    rw [hS]
    exact hc.up_mem hK hs hpq (incident_one h hb hq (Or.inl ht.symm))
  have hd : ¬barredDown S e.val.lo.val p := by
    intro hd
    apply hd.2
    intro q hq
    obtain ⟨hq,hpq,ht⟩ := mem_filter.mp hq
    rw [hS]
    exact hc.down_mem hK hs hpq (incident_one h hq hb (Or.inr ht))
  obtain ⟨a,b⟩ := hc.no_boundary hK (hS ▸ hi)
  simp [flatCharge,hu,hd,a,b]

theorem inner_drift_zero (hS : S = Sweep.square c K) (hi : S ⊆ sites n)
    (hK : 2*R+10 ≤ K) (hs : Short c K x.val) (h : Incident x e)
    (hp : p ∈ e.val.support) (hin : p ∈ Sweep.square c R) :
    flatDrift e.val.lo e.val.hi = 0 := by
  apply sum_eq_zero
  intro q hq
  by_contra hn
  obtain ⟨z,hz,he⟩ := charge_near (e := e) hq hn
  exact hn (core_charge_zero hS hi (by omega) hs h hq
    (support_core hS.subset hK hs h hp hin hz he))
end

end AlternatingHeight.Heat.FlatEdge
