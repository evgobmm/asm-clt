module

public import ASMCLT.Heat.Drift
public import ASMCLT.Heat.Contact

@[expose] public section

noncomputable section
/-! Integer labels counting visits to a set along increasing paths. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

structure ThinLabel (n : ℕ) (B : Finset Lattice) (D : ℤ) (G : Lattice → ℤ) : Prop where
  lower : ∀ p ∈ Moves.box n, (if p ∈ B then 1 else 0) ≤ G p
  upper : ∀ p ∈ Moves.box n, G p ≤ D
  step : ∀ p ∈ Moves.box n, ∀ q ∈ Moves.box n, p < q →
    G p + (if q ∈ B then 1 else 0) ≤ G q

namespace ThinLabel

variable {n : ℕ} {T : Finset Lattice} {D : ℤ} {G : Lattice → ℤ} {p q : Lattice}
    (h : ThinLabel n T D G)

include h

theorem nonneg (hp : p ∈ Moves.box n) : 0 ≤ G p :=
  le_trans (by split <;> norm_num) (h.lower p hp)

theorem mono (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n) (ha : p ≤ q) : G p ≤ G q := by
  rcases ha.eq_or_lt with rfl|ha
  · exact le_rfl
  have := h.step p hp q hq ha
  split at this <;> omega

/-- Reverse a path, counting its current site in both readings. -/
theorem flip : ThinLabel n (Reflection.half.free n T) D
    (fun p => D - G (rev n p) + if p ∈ Reflection.half.free n T then 1 else 0) := by
  have hr (p : Lattice) : p ∈ Reflection.half.free n T ↔ rev n p ∈ T := by
    simpa [Reflection.site] using Reflection.half.site_free (p := rev n p) (S := T) (n := n)
  constructor
  · intro p hp
    have := h.upper _ (rev_box.mpr hp)
    omega
  · intro p hp
    simp only [hr]
    have := h.lower _ (rev_box.mpr hp)
    omega
  · intro p hp q hq ha
    have hb : rev n q < rev n p := by
      simp only [lt_iff_le_not_ge,Prod.le_def,rev] at ha ⊢
      omega
    have := h.step _ (rev_box.mpr hq) _ (rev_box.mpr hp) hb
    simp only [hr]
    omega

theorem interval {M N : ASM n} (k : Linked M p N q) :
    (#((reach M p).filter (· ∈ T)) : ℤ) ≤ G q - (G p - if p ∈ T then 1 else 0) := by
  have hp := Moves.subset k.up.1
  have hq := Moves.subset k.down.1
  have hm : q ∈ reach M p := k.same.symm ▸ mem_filter.mpr ⟨hq,le_rfl,rfl⟩
  have ha := (mem_filter.mp hm).2.1
  have hx : p.1 = q.1 ∨ p.2 = q.2 :=
    (straight ha (mem_filter.mp hm).2.2).imp_right (fun a => a.resolve_right
      (fun b => k.up.2.2 b.1))
  have between {r} (hr : r ∈ reach M p) : p ≤ r ∧ r ≤ q :=
    ⟨(mem_filter.mp hr).2.1,(mem_filter.mp (k.same ▸ hr : r ∈ past N q)).2.1⟩
  have hl : G p - (if p ∈ T then 1 else 0) ≤ G q :=
    le_trans (sub_le_self _ (by split <;> norm_num)) (h.mono hp hq ha)
  rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hl),← Int.card_Ioc,Nat.cast_le]
  refine card_le_card_of_injOn G ?_ ?_
  · intro r hr
    obtain ⟨hr,ht⟩ := mem_filter.mp hr
    obtain ⟨a,b⟩ := between hr
    have hb := (mem_filter.mp hr).1
    refine mem_Ioc.mpr ⟨?_,h.mono hb hq b⟩
    rcases a.eq_or_lt with rfl|a
    · simp [ht]
    have := h.step p hp r hb a
    rw [ite_eq_left ht] at this
    split <;> omega
  · intro r hr s hs he
    obtain ⟨hr,ht⟩ := mem_filter.mp hr
    obtain ⟨hs,hu⟩ := mem_filter.mp hs
    have le {a b : Lattice} (ha : a ∈ reach M p) (hb : b ∈ reach M p)
        (ht : b ∈ T) (he : G a = G b) : ¬a < b := by
      intro hc
      have := h.step a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hc
      rw [ite_eq_left ht,he] at this
      omega
    have := le hr hs hu he
    have := le hs hr ht he.symm
    have := between hr
    have := between hs
    simp only [lt_iff_le_not_ge,Prod.le_def,Prod.ext_iff] at *
    omega

end ThinLabel
end AlternatingHeight.Heat

end

noncomputable section
/-! Weighted current in one orientation. Charging the start at the label
before the visit lets the northwest cell label also pay for the endpoint. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.ThinLabel

open Moves Contour

variable {n : ℕ} {T : Finset Lattice} {D : ℤ} {G : Lattice → ℤ} (h : ThinLabel n T D G)
include h

private theorem strip (M : ASM n) (i : ℕ) (hi : i ∈ range n) :
    ∑ j ∈ range n, G (i,j) * (B M (Moves.node 0 (i,j)) - A M (Moves.node 1 (i,j))) ≤ D := by
  let d (j : ℕ) := H M (i+1) j - H M i j
  have hd (j : ℕ) : 0 ≤ d j ∧ d j ≤ 1 := by
    have hh := steps M (i,j)
    simp only [ex,Prod.mk_add_mk,add_zero] at hh
    simp only [d,H,Nat.cast_add,Nat.cast_one]
    omega
  have hb (j : ℕ) (hj : j ≤ n) : ((i:ℤ),(j:ℤ)) ∈ Moves.box n :=
    in_box.mpr (by have := mem_range.mp hi; dsimp; omega)
  let F (j : ℕ) := G (i,j) * d j
  apply le_trans (b := ∑ j ∈ range n, (F (j+1) - F j))
  · apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hm := h.mono (hb j hj'.le) (hb (j+1) hj') (by simp [Prod.le_def])
    have he : B M (Moves.node 0 (i,j)) - A M (Moves.node 1 (i,j)) = d (j+1) - d j :=
      (cell M i j).trans (by unfold d; ring)
    rw [he,mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hm (hd (j+1)).1) le_rfl
  rw [sum_range_sub]
  have hlo : 0 ≤ F 0 := mul_nonneg (h.nonneg (hb _ (Nat.zero_le _))) (hd _).1
  have hhi : F n ≤ G (i,n) := mul_le_of_le_one_right (h.nonneg (hb _ le_rfl)) (hd _).2
  exact (sub_le_self _ hlo).trans (hhi.trans (h.upper _ (hb _ le_rfl)))

private theorem current (M : ASM n) :
    (∑ p ∈ sites n, if Fall M p then G p else 0) -
      (∑ p ∈ sites n, if Rise M p then G p - (if p ∈ T then 1 else 0) else 0) ≤ n * D := by
  let L (p : Lattice) := G p - (if p ∈ T then 1 else 0)
  have hA : ∑ p ∈ sites n, L p * A M p = ∑ p ∈ grid n 1, L p * A M p := by
    apply sum_subset
    · exact fun p hp => grid_mem.mpr (by have := interior.mp hp; omega)
    intro p hp hq
    rw [outer_A hp hq,mul_zero]
  have hB : ∑ p ∈ sites n, G p * B M p ≤ ∑ p ∈ grid n 0, G p * B M p := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => grid_mem.mpr (by have := interior.mp hp; omega)
    intro p hp _
    have hb : p ∈ Moves.box n := in_box.mpr (by have := grid_mem.mp hp; omega)
    exact mul_nonneg (h.nonneg hb) (by unfold B; split <;> norm_num)
  apply le_trans _ ((sub_le_sub hB (ge_of_eq hA)).trans ?_)
  · rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    by_cases hf : frontFlat M p <;> by_cases hb : backFlat M p <;>
      simp [A,B,L,Rise,Fall,hf,hb,hp]
    split <;> omega
  have inj (d : ℕ) : Function.Injective (Moves.node d) := by
    intro u v e
    simpa [Moves.node,Prod.ext_iff] using e
  unfold grid
  rw [sum_image (inj 0).injOn,sum_image (inj 1).injOn,← sum_sub_distrib,sum_product]
  apply le_trans (b := ∑ _i ∈ range n, D) _ (by simp)
  apply sum_le_sum
  intro i hi
  apply le_trans _ (h.strip M i hi)
  apply sum_le_sum
  intro j hj
  have hm : G (Moves.node 0 (i,j)) ≤ L (Moves.node 1 (i,j)) := by
    unfold L
    apply le_sub_iff_add_le.mpr
    apply h.step
    all_goals
      have := mem_range.mp hi
      have := mem_range.mp hj
      simp only [Moves.node,in_box,lt_iff_le_not_ge,Prod.le_def]; omega
  rw [mul_sub]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hm (by unfold A; split <;> norm_num)) _

theorem starts_le :
    ∑ m ∈ starts n, (#((reach m.1 m.2).filter (· ∈ T)) : ℝ) ≤
      (n:ℝ) * D * Fintype.card (ASM n) := by
  have hu : ∑ m ∈ starts n, (#((reach m.1 m.2).filter (· ∈ T)) : ℤ) ≤
      (n:ℤ) * D * Fintype.card (ASM n) := by
    apply (sum_le_sum (fun m hm => h.interval (Moves.paired hm))).trans
    rw [sum_sub_distrib, Moves.sum_pair (fun m : Mark n => G m.2)]
    simp only [ends,starts,sum_filter,sum_product]
    rw [← sum_sub_distrib]
    apply (sum_le_sum (s := univ) (fun M _ => h.current M)).trans
    simp [mul_comm]
  exact_mod_cast hu

end AlternatingHeight.Heat.ThinLabel

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! Slots of ambient plateau moves. Coordinates here are after a half-turn. -/

open Moves Contour

structure FlatSlot (n : ℕ) where
  lo : ASM n
  hi : ASM n
  start : Lattice
  finish : Lattice
  pos : Lattice
  link : Linked lo start hi finish
  mem : pos ∈ reach lo start

namespace FlatSlot

variable {n : ℕ} {r : Lattice} (u : FlatSlot n) {v : FlatSlot n}

theorem past_mem : u.pos ∈ past u.hi u.finish := u.link.same ▸ u.mem

theorem site : u.pos ∈ sites n := reach_inside u.link.up u.mem

theorem start_le : u.start ≤ u.pos := (mem_filter.mp u.mem).2.1

theorem le_finish : u.pos ≤ u.finish := (mem_filter.mp u.past_mem).2.1

theorem eq_start : table u.lo u.pos = table u.lo u.start := (mem_filter.mp u.mem).2.2

theorem eq_finish : table u.hi u.pos = table u.hi u.finish := (mem_filter.mp u.past_mem).2.2

theorem raised : table u.hi u.pos = table u.lo u.pos + 1 := by
  rw [u.link.change _ (Moves.subset u.site),ite_eq_left u.mem]

theorem finish_mem : u.finish ∈ reach u.lo u.start := by
  rw [u.link.same]
  exact mem_filter.mpr ⟨Moves.subset u.link.down.1,le_rfl,rfl⟩

theorem start_mem : u.start ∈ past u.hi u.finish := by
  rw [← u.link.same]
  exact mem_filter.mpr ⟨Moves.subset u.link.up.1,le_rfl,rfl⟩

theorem axis : u.start.1 = u.finish.1 ∨ u.start.2 = u.finish.2 := by
  obtain ⟨_,h,he⟩ := mem_filter.mp u.finish_mem
  rcases Moves.straight h he with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact (u.link.up.2.2 h.1).elim

theorem back_of_mem (hr : r ∈ reach u.lo u.start) : backFlat u.lo r := by
  obtain ⟨_,h,he⟩ := mem_filter.mp hr
  have g (d : Lattice) (hd : 0 ≤ d) (ht : table u.lo (u.start-d) = table u.lo u.start) :
      table u.lo (r-d) = table u.lo r := by
    refine le_antisymm (ordered _ ⟨sub_le_self _ hd.1,sub_le_self _ hd.2⟩) ?_
    rw [he,← ht]
    exact ordered _ (by simp only [Prod.le_def,Prod.fst_sub,Prod.snd_sub] at h ⊢; omega)
  exact ⟨g ex (by decide) u.link.up.2.1.1,g ey (by decide) u.link.up.2.1.2⟩

theorem front_of_mem (hr : r ∈ past u.hi u.finish) : frontFlat u.hi r := by
  obtain ⟨_,h,he⟩ := mem_filter.mp hr
  have g (d : Lattice) (hd : 0 ≤ d) (ht : table u.hi (u.finish+d) = table u.hi u.finish) :
      table u.hi (r+d) = table u.hi r := by
    refine le_antisymm ?_ (ordered _ ⟨le_add_of_nonneg_right hd.1,le_add_of_nonneg_right hd.2⟩)
    rw [he,← ht]
    exact ordered _ (by simp only [Prod.le_def,Prod.fst_add,Prod.snd_add] at h ⊢; omega)
  exact ⟨g ex (by decide) u.link.down.2.1.1,g ey (by decide) u.link.down.2.1.2⟩

theorem back : backFlat u.lo u.pos := u.back_of_mem u.mem

theorem front : frontFlat u.hi u.pos := u.front_of_mem u.past_mem

theorem eq_of_start (hlo : u.lo = v.lo) (hx : u.start = v.start) (hp : u.pos = v.pos) :
    u = v := by
  have h := u.link
  rw [hlo,hx] at h
  obtain ⟨hhi,hy⟩ := h.unique v.link
  cases u; cases v; congr

theorem eq_of_finish (hhi : u.hi = v.hi) (hy : u.finish = v.finish) (hp : u.pos = v.pos) :
    u = v := by
  have h := u.link
  rw [hhi,hy] at h
  obtain ⟨hlo,hx⟩ := h.inj v.link
  cases u; cases v; congr

instance : Fintype (FlatSlot n) :=
  Fintype.ofInjective (fun u : FlatSlot n =>
    (u.lo, (⟨u.start,u.link.up.1⟩ : ↥(sites n)), (⟨u.pos,u.site⟩ : ↥(sites n)))) (by
      intro u v h
      simp only [Prod.mk.injEq,Subtype.mk.injEq] at h
      exact u.eq_of_start h.1 h.2.1 h.2.2)

theorem between {p : Lattice} (hp : p ∈ reach u.lo u.start) :
    u.start ≤ p ∧ p ≤ u.finish := by
  exact ⟨(mem_filter.mp hp).2.1, (mem_filter.mp (show p ∈ past u.hi u.finish from
    u.link.same ▸ hp)).2.1⟩

private theorem diagonal {d e : Lattice} (hde : d = ex ∧ e = ey ∨ d = ey ∧ e = ex)
    (hb : table u.lo (u.pos-d) = table u.lo u.pos)
    (hf : table u.hi (u.pos+e) = table u.hi u.pos) :
    table u.lo (u.pos-d+e) = table u.lo (u.pos-d) ↔
      table u.hi (u.pos+e-d) ≠ table u.hi (u.pos+e) := by
  have hbox : u.pos-d+e ∈ Moves.box n := by
    have := interior.mp u.site
    rcases hde with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [in_box,ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega
  have hne : u.pos-d+e ∉ reach u.lo u.start := by
    intro hc
    have := u.between hc
    have := u.start_le
    have := u.le_finish
    have := u.axis
    rcases hde with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [Prod.le_def,ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at * <;>
      omega
  have h := steps u.lo (u.pos-d)
  have hlim : table u.lo (u.pos-d) ≤ table u.lo (u.pos-d+e) ∧
      table u.lo (u.pos-d+e) ≤ table u.lo (u.pos-d) + 1 := by
    rcases hde with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact h.2.2
    · exact ⟨h.1,h.2.1⟩
  rw [← sub_add_eq_add_sub,u.link.change _ hbox,ite_eq_right hne,hf,u.raised]
  omega

theorem source_test : frontFlat u.lo (u.pos-ex) ↔ ¬backFlat u.hi (u.pos+ey) := by
  simp only [frontFlat,backFlat,sub_add_cancel,add_sub_cancel_right,u.front.2,u.back.1,
    true_and,and_true,eq_self]
  simpa only [u.front.2,u.back.1] using
    u.diagonal (Or.inl ⟨rfl,rfl⟩) u.back.1 u.front.2

theorem target_test : frontFlat u.lo (u.pos-ey) ↔ ¬backFlat u.hi (u.pos+ex) := by
  simp only [frontFlat,backFlat,sub_add_cancel,add_sub_cancel_right,u.front.1,u.back.2,
    true_and,and_true,eq_self]
  simpa only [u.front.1,u.back.2] using
    u.diagonal (Or.inr ⟨rfl,rfl⟩) u.back.2 u.front.1

end FlatSlot
end

section
/-! Two nontrivial parallel arms meeting across a unit bond retain
their whole successive link, for every choice of pinned sites. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {e f : Edge (Board S W)}
    {p q r : Lattice}

/-- Besides the two contact sites, each arm has a site off both axes
through the opposite contact. This description is invariant under the
square symmetries and exchanging the arms. -/
structure ParallelArms (e f : Edge (Board S W)) (p q : Lattice) : Prop where
  bond : UnitDir (q - p)
  left : p ∈ changed e.lo e.hi
  right : q ∈ changed f.lo f.hi
  left_off : ∃ r ∈ changed e.lo e.hi, r.1 ≠ q.1 ∧ r.2 ≠ q.2
  right_off : ∃ r ∈ changed f.lo f.hi, r.1 ≠ p.1 ∧ r.2 ≠ p.2

namespace ParallelArms

variable (h : ParallelArms e f p q)
include h

theorem symm : ParallelArms f e q p :=
  ⟨by simpa only [neg_sub] using h.bond.neg, h.right, h.left, h.right_off, h.left_off⟩

theorem fixed_right : table e.hi.val q = table e.lo.val q := by
  have hq := (mem_filter.mp h.right).1
  apply le_antisymm _ (e.lt.le q hq)
  by_contra! hlt
  obtain ⟨r, hr, h₁, h₂⟩ := h.left_off
  exact (e.chain.axis hr (mem_filter.mpr ⟨hq,hlt⟩)).elim h₁ h₂

/-- Before the first raise the bond has the unique sign allowing p to
rise alone. On every legal board any gain at q forces at least that
much gain at p. -/
theorem gain (w : Board S W) :
    table w.val q - table e.lo.val q ≤ table w.val p - table e.lo.val p := by
  have A (z : Board S W) : |signed z.val q - signed z.val p| = 1 := by
    simpa only [add_sub_cancel] using signed_step z.val p h.bond
  have h₀ := A e.lo
  have h₁ := A e.hi
  have hw := A w
  have hp := (mem_filter.mp h.left).2
  have hq := h.fixed_right
  simp only [signed, abs_eq_max_neg] at h₀ h₁ hw
  omega

theorem no_partner (he : e.hi = f.lo) (w : Board S W) :
    ¬ ChainPartner e.lo e.hi f.hi w := by
  have hp := (mem_filter.mp h.left).1
  have hq := (mem_filter.mp h.right).1
  obtain ⟨r,hr,hr₁,hr₂⟩ := h.left_off
  obtain ⟨s,hs,hs₁,hs₂⟩ := h.right_off
  have left {u : Lattice} (hu : u ∈ changed e.lo e.hi) : u ∈ changed e.lo f.hi := by
    obtain ⟨hb, hu⟩ := mem_filter.mp hu
    rw [he] at hu
    exact mem_filter.mpr ⟨hb, hu.trans_le (f.lt.le u hb)⟩
  have right {u : Lattice} (hu : u ∈ changed f.lo f.hi) : u ∈ changed e.lo f.hi := by
    obtain ⟨hb, hu⟩ := mem_filter.mp hu
    rw [← he] at hu
    exact mem_filter.mpr ⟨hb, (e.lt.le u hb).trans_lt hu⟩
  rintro (⟨_, hd, _⟩ | ⟨_, hw, _, hj | hm⟩)
  · exact (hd.axis (right hs) (left h.left)).elim hs₁ hs₂
  · have take {u : Lattice} (hu : u ∈ changed f.lo f.hi) : u ∈ changed e.lo w := by
      obtain ⟨hb, hu⟩ := mem_filter.mp hu
      have hxy := e.lt.le u hb
      have ha := Board.table_sup e.hi w hb
      rw [hj] at ha
      rw [← he] at hu
      exact mem_filter.mpr ⟨hb, by omega⟩
    have hwp : p ∈ changed e.lo w := by
      have := (mem_filter.mp (take h.right)).2
      have := h.gain w
      exact mem_filter.mpr ⟨hp, by omega⟩
    exact (hw.1.axis (take hs) hwp).elim hs₁ hs₂
  · have keep {u : Lattice} (hu : u ∈ changed e.lo e.hi) :
        table w.val u = table e.lo.val u := by
      obtain ⟨hb,hu⟩ := mem_filter.mp hu
      have ha := Board.table_inf e.hi w hb
      rw [hm] at ha
      omega
    have hwr : r ∈ changed w f.hi := by
      obtain ⟨hb,hl⟩ := mem_filter.mp (left hr)
      exact mem_filter.mpr ⟨hb, (keep hr).trans_lt hl⟩
    have hwq : q ∈ changed w f.hi := by
      have := (mem_filter.mp (right h.right)).2
      have := h.gain w
      have := keep h.left
      exact mem_filter.mpr ⟨hq, by omega⟩
    exact (hw.2.axis hwr hwq).elim hr₁ hr₂

theorem no_step (i : Diagram (Board S W)) : ¬ i.Step e f := by
  rintro ⟨he, hx, hy, hv | hw⟩
  · have hi := i.valid
    rw [hx, hy, hv] at hi
    exact h.no_partner he i.w hi
  have hi := i.reverse (by rw [hw,hx]; exact e.lt.ne.symm)
  rw [hx, hy, hw] at hi
  exact h.no_partner he i.v hi

theorem link (R : Rank (Board S W)) (he : e.hi = f.lo) :
    R.graph.mult e * R.graph.mult f ≤ R.graph.link R.z R.coeff e f :=
  R.no_step he h.no_step

theorem link_either (R : Rank (Board S W)) (he : e.hi = f.lo ∨ f.hi = e.lo) :
    R.graph.mult e * R.graph.mult f ≤ R.graph.link R.z R.coeff e f := by
  rcases he with he|he
  · exact h.link R he
  rw [R.graph.link_symm, mul_comm]
  exact h.symm.link R he

theorem unit_link (he : e.hi = f.lo ∨ f.hi = e.lo) :
    let R := Board.rank S W
    1 ≤ R.graph.link R.z R.coeff e f := by
  have H (g : Edge (Board S W)) : (1 : ℝ) ≤ (Board.rank S W).graph.mult g := by
    change (1 : ℝ) ≤ (Board.rank S W).copies g.lo g.hi
    simp only [Board.rank]
    split <;> norm_num
  exact (one_le_mul_of_one_le_of_one_le (H e) (H f)).trans (h.link_either _ he)

omit h in
private theorem off {a b : Lattice} (hp : p ∈ changed e.lo e.hi)
    (ha : a ∈ changed e.lo e.hi) (hb : b ∈ changed e.lo e.hi)
    (hd : (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ a.2 ≠ b.2) ∨
      (p.2 ≠ q.2 ∧ p.1 = q.1 ∧ a.1 ≠ b.1)) :
    ∃ r ∈ changed e.lo e.hi, r.1 ≠ q.1 ∧ r.2 ≠ q.2 := by
  have := e.chain.axis hp ha
  have := e.chain.axis hp hb
  by_cases hn : a.1 ≠ q.1 ∧ a.2 ≠ q.2
  · exact ⟨a,ha,hn⟩
  exact ⟨b,hb,by omega⟩

omit h in
private theorem flat_changed {u : FlatSlot n}
    (hlo : e.lo.val = u.lo) (hhi : e.hi.val = u.hi) :
    u.pos ∈ changed e.lo e.hi ∧ u.start ∈ changed e.lo e.hi ∧
      u.finish ∈ changed e.lo e.hi := by
  have all (r) (hr : r ∈ reach u.lo u.start) : r ∈ changed e.lo e.hi := by
    have hb := (mem_filter.mp hr).1
    refine mem_filter.mpr ⟨hb, ?_⟩
    rw [hlo, hhi, u.link.change r hb, ite_eq_left hr]
    omega
  exact ⟨all _ u.mem, all _ (u.link.same.symm ▸ u.start_mem), all _ u.finish_mem⟩

omit h in
theorem south {u v : FlatSlot n} (he : e.lo.val = u.lo) (he' : e.hi.val = u.hi)
    (hf : f.lo.val = v.lo) (hf' : f.hi.val = v.hi)
    (hu : u.start.2 < u.finish.2) (hv : v.start.2 < v.finish.2)
    (hx : v.start = u.pos - ex) :
    ParallelArms e f u.pos v.start := by
  obtain ⟨hp,ha,hb⟩ := flat_changed he he'
  obtain ⟨_,hq,hc⟩ := flat_changed hf hf'
  refine ⟨?_, hp, hq, off hp ha hb (Or.inl ?_), off hq hq hc (Or.inl ?_)⟩
  · exact Or.inr (Or.inr (Or.inl (by rw [hx]; abel)))
  · exact ⟨by simp [hx,ex]; omega, by simp [hx,ex], hu.ne⟩
  · exact ⟨by simp [hx,ex], by simp [hx,ex], hv.ne⟩

omit h in
theorem west {u v : FlatSlot n} (he : e.lo.val = u.lo) (he' : e.hi.val = u.hi)
    (hf : f.lo.val = v.lo) (hf' : f.hi.val = v.hi)
    (hu : u.start.1 < u.finish.1) (hv : v.start.1 < v.finish.1)
    (hx : v.finish = u.pos + ey) :
    ParallelArms e f u.pos v.finish := by
  obtain ⟨hp,ha,hb⟩ := flat_changed he he'
  obtain ⟨_,hc,hq⟩ := flat_changed hf hf'
  refine ⟨?_, hp, hq, off hp ha hb (Or.inr ?_), off hq hc hq (Or.inr ?_)⟩
  · exact Or.inr (Or.inl (by rw [hx,add_sub_cancel_left]))
  · exact ⟨by simp [hx,ey], by simp [hx,ey], hu.ne⟩
  · exact ⟨by simp [hx,ey], by simp [hx,ey], hv.ne⟩

end ParallelArms

namespace Reflection

variable (P : Reflection)

theorem parallel_arms
    (h : ParallelArms (P.edge S W e) (P.edge S W f) p q) :
    ParallelArms e f (P.site n p) (P.site n q) := by
  have pull {g : Edge (Board S W)} {z : Lattice}
      (hz : z ∈ changed (P.edge S W g).lo (P.edge S W g).hi) :
      P.site n z ∈ changed g.lo g.hi := by
    obtain ⟨hb, ht⟩ := mem_filter.mp hz
    have hp := P.site_box.mpr hb
    have he := P.delta g.lo g.hi hp
    rw [P.site_site] at he
    rw [P.edge_lo, P.edge_hi] at ht
    exact mem_filter.mpr ⟨hp,by omega⟩
  have off {u v : Lattice} (ha : u.1 ≠ v.1) (hb : u.2 ≠ v.2) :
      (P.site n u).1 ≠ (P.site n v).1 ∧ (P.site n u).2 ≠ (P.site n v).2 := by
    cases P <;> simp only [site, rev, Prod.fst_swap, Prod.snd_swap] <;> omega
  obtain ⟨r,hr,hr₁,hr₂⟩ := h.left_off
  obtain ⟨s,hs,hs₁,hs₂⟩ := h.right_off
  refine ⟨?_, pull h.left, pull h.right, ⟨_,pull hr,off hr₁ hr₂⟩, ⟨_,pull hs,off hs₁ hs₂⟩⟩
  have he := P.site_add n p (q-p)
  rw [add_sub_cancel] at he
  rw [he, add_sub_cancel_left]
  exact P.vec_unit h.bond

theorem consecutive (he : (P.edge S W e).hi.val = (P.edge S W f).lo.val) :
    e.hi = f.lo ∨ f.hi = e.lo := by
  have hb : P.upper e.lo e.hi = P.lower f.lo f.hi := Board.ext he
  unfold upper lower at hb
  have ht := (P.board S W).injective hb
  split at ht
  · exact Or.inr ht.symm
  · exact Or.inl ht

theorem south_pair_link {u v : FlatSlot n}
    (he : (P.edge S W e).lo.val = u.lo) (he' : (P.edge S W e).hi.val = u.hi)
    (hf : (P.edge S W f).lo.val = v.lo) (hf' : (P.edge S W f).hi.val = v.hi)
    (hu : u.start.2 < u.finish.2) (hv : v.start.2 < v.finish.2)
    (hx : v.start = u.pos - ex) (hb : v.lo = u.hi) :
    let R := Board.rank S W
    1 ≤ R.graph.link R.z R.coeff e f := by
  have h := P.parallel_arms (ParallelArms.south he he' hf hf' hu hv hx)
  exact h.unit_link (P.consecutive (he'.trans (hb.symm.trans hf.symm)))

theorem west_pair_link {u v : FlatSlot n}
    (he : (P.edge S W e).lo.val = u.lo) (he' : (P.edge S W e).hi.val = u.hi)
    (hf : (P.edge S W f).lo.val = v.lo) (hf' : (P.edge S W f).hi.val = v.hi)
    (hu : u.start.1 < u.finish.1) (hv : v.start.1 < v.finish.1)
    (hx : v.finish = u.pos + ey) (hb : v.hi = u.lo) :
    let R := Board.rank S W
    1 ≤ R.graph.link R.z R.coeff e f := by
  have h := P.parallel_arms (ParallelArms.west he he' hf hf' hu hv hx)
  exact h.unit_link (P.consecutive (hf'.trans (hb.trans he.symm))).symm

end Reflection
end

end AlternatingHeight.Heat
