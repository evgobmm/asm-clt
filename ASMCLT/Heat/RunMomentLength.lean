module

public import ASMCLT.Heat.BoardRank
public import ASMCLT.Heat.NearMoment
public import ASMCLT.Heat.SyncMass
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Edge

section
/-! Edge supports and oriented copies of the same straight interval. -/

open Moves Contour

def side {V : Type} [DistribLattice V] (e : Edge V) (i : Bool) : V :=
  if i then e.hi else e.lo

@[simp] theorem side_false {V : Type} [DistribLattice V] (e : Edge V) :
    e.side false = e.lo := rfl

@[simp] theorem side_true {V : Type} [DistribLattice V] (e : Edge V) :
    e.side true = e.hi := rfl

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {e f g : Edge (Board S W)} {i j : Bool} {p q d : Lattice} {l : ℕ}

def support (e : Edge (Board S W)) := changed e.lo e.hi

def Far (e f : Edge (Board S W)) : Prop :=
  ∀ p ∈ e.support, ∀ q ∈ f.support, 2 ≤ |p.1-q.1| + |p.2-q.2|

def SameMark (e f : Edge (Board S W)) : Prop :=
  ∀ p d l, StraightMark e.lo e.hi p d l ↔ StraightMark f.lo f.hi p d l

theorem support_eq (h : StraightMark e.lo e.hi p d l) : e.support = segment p d l := by
  ext q
  exact ⟨fun hq => (h.mem_iff (mem_filter.mp hq).1).mpr (mem_filter.mp hq).2,
    fun hq => mem_filter.mpr ⟨Moves.subset (h.segment_subset hq),
      (h.mem_iff (Moves.subset (h.segment_subset hq))).mp hq⟩⟩

theorem support_site (e : Edge (Board S W)) : e.support ⊆ sites n := fun _ hp => changed_site hp

theorem support_free (e : Edge (Board S W)) : e.support ⊆ S := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  rw [support_eq h]
  exact h.segment_free

theorem change (e : Edge (Board S W)) (hp : p ∈ Moves.box n) :
    table e.hi.val p = table e.lo.val p + if p ∈ e.support then 1 else 0 := by
  obtain ⟨q,d,l,h⟩ := e.chain.straight
  rw [support_eq h]
  exact h.change _ hp

theorem outside (e : Edge (Board S W)) (hp : p ∈ Moves.box n) (hn : p ∉ e.support) :
    table e.hi.val p = table e.lo.val p := by
  rw [e.change hp,ite_eq_right hn,add_zero]

theorem side_outside (e : Edge (Board S W)) (i j : Bool) (hp : p ∈ Moves.box n)
    (hn : p ∉ e.support) : table (e.side i).val p = table (e.side j).val p := by
  cases i <;> cases j <;> simp [e.outside hp hn]

theorem eq_of_support (he : f.side j = g.side j) (hs : f.support = g.support) : f = g := by
  cases j
  · change f.lo = g.lo at he
    refine Edge.ext he (Board.eq_of_table fun p hp => ?_)
    rw [f.change hp,g.change hp,hs,he]
  · change f.hi = g.hi at he
    refine Edge.ext (Board.eq_of_table fun p hp => ?_) he
    have ht := f.change hp
    rw [hs,he,g.change hp] at ht
    exact (add_right_cancel ht).symm

theorem Far.symm (h : e.Far f) : f.Far e := by
  intro p hp q hq
  rw [abs_sub_comm,abs_sub_comm p.2]
  exact h q hq p hp

theorem Far.disjoint (h : e.Far f) (hp : p ∈ e.support) : p ∉ f.support := by
  intro hf
  simpa using h p hp p hf

theorem SameMark.symm (h : e.SameMark f) : f.SameMark e := fun p d l => (h p d l).symm

theorem SameMark.trans (h : e.SameMark f) (k : f.SameMark g) : e.SameMark g :=
  fun p d l => (h p d l).trans (k p d l)

theorem SameMark.support (h : e.SameMark f) : e.support = f.support := by
  obtain ⟨p,d,l,m⟩ := e.chain.straight
  rw [support_eq m,support_eq ((h p d l).mp m)]

private def taxi (p q : Lattice) := |p.1-q.1| + |p.2-q.2|

private theorem next_point (p q : Lattice) (h : 1 < taxi p q) :
    ∃ r, taxi p r ≤ 1 ∧ (taxi r q).toNat < (taxi p q).toNat ∧
      distanceCost p q = distanceCost p r + distanceCost r q := by
  rcases lt_trichotomy p.1 q.1 with a|a|a
  · exact ⟨p+ex, by simp [taxi,ex], by simp [taxi,ex,abs_eq_max_neg]; omega, by simp [distanceCost,ex]; omega⟩
  · rcases lt_or_ge p.2 q.2 with b|b
    · exact ⟨p+ey, by simp [taxi,ey], by simp [taxi,ey,abs_eq_max_neg]; omega, by simp [distanceCost,ey]; omega⟩
    · simp only [taxi,abs_eq_max_neg] at h
      exact ⟨p-ey, by simp [taxi,ey], by simp [taxi,ey,abs_eq_max_neg]; omega, by simp [distanceCost,ey]; omega⟩
  · exact ⟨p-ex, by simp [taxi,ex], by simp [taxi,ex,abs_eq_max_neg]; omega, by simp [distanceCost,ex]; omega⟩

private theorem local_compatible (a : Lattice → ℤ)
    (h : ∀ p q, taxi p q ≤ 1 → a p ≤ a q + distanceCost p q) :
    compatible Set.univ a := by
  intro p _ q _
  generalize he : (taxi p q).toNat = k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    rcases le_or_gt (taxi p q) 1 with hl|hl
    · have := h p q hl
      omega
    obtain ⟨r,hr,hk,hc⟩ := next_point p q hl
    have := h p r hr
    have := ih _ (hk.trans_eq he) r (Set.mem_univ _) rfl
    omega

private theorem splice (x y : Board S W) (T : Finset Lattice)
    (ha : ∀ p ∈ T, ∀ q ∉ T, taxi p q ≤ 1 → table x.val q = table y.val q) :
    ∃ z : Board S W, ∀ p ∈ Moves.box n,
      table z.val p = if p ∈ T then table y.val p else table x.val p := by
  let a p := if p ∈ T then table y.val p else table x.val p
  have hc : compatible Set.univ a := by
    apply local_compatible
    intro p q h
    have := valid_table x.val p (Set.mem_univ _) q (Set.mem_univ _)
    have := valid_table y.val p (Set.mem_univ _) q (Set.mem_univ _)
    unfold a
    split <;> split
    · omega
    · next hp hq => rw [ha p hp q hq h]; omega
    · next hp hq =>
      rw [ha q hq p hp (by simp only [taxi,abs_eq_max_neg] at h ⊢; omega)]
      omega
    · omega
  obtain ⟨M,hM⟩ := realize n a hc
  have hm (p : Lattice) (hp : p ∈ Moves.box n) : table M p = a p := by
    obtain ⟨b,c,d,e⟩ := in_box.mp hp
    have he := hM p.1.toNat (by omega) p.2.toNat (by omega)
    simp only [H,Int.toNat_of_nonneg b,Int.toNat_of_nonneg c,Prod.mk.eta] at he
    rw [he]
    have := limits x.val hp
    have := limits y.val hp
    unfold Contour.trim a
    split <;> omega
  have hf : Fixed S W M := by
    intro p hp hn
    rw [hm p hp]
    unfold a
    split
    · exact y.fixed p hp hn
    · exact x.fixed p hp hn
  exact ⟨⟨M,hf⟩,hm⟩

private theorem mark_of_agree (h : StraightMark e.lo e.hi p d l) {x y : Board S W}
    (hin : ∀ p ∈ e.support, table x.val p = table e.lo.val p ∧ table y.val p = table e.hi.val p)
    (hout : ∀ p ∈ Moves.box n, p ∉ e.support → table y.val p = table x.val p) :
    StraightMark x y p d l := by
  refine ⟨h.pos,h.dir,h.inside,?_,?_⟩
  · intro q hq
    rw [← support_eq h]
    split
    next hm => rw [(hin q hm).1,(hin q hm).2,e.change hq,ite_eq_left hm]
    next hn => rw [hout q hq hn,add_zero]
  intro k hk
  rw [support_eq h] at hin
  have hs (q : Lattice) (hq : q ∈ segment p d l) : signed x.val q = signed e.lo.val q := by
    rw [signed,signed,(hin q hq).1]
  rw [hs _ (mem_segment.mpr ⟨k,hk,rfl⟩),hs _ (segment_start h.pos),h.slope _ hk]

private theorem rebuild (e : Edge (Board S W)) (x y : Board S W)
    (hin : ∀ p ∈ e.support, table x.val p = table e.lo.val p ∧ table y.val p = table e.hi.val p)
    (hout : ∀ p ∈ Moves.box n, p ∉ e.support → table y.val p = table x.val p) :
    ∃ g : Edge (Board S W), g.lo = x ∧ g.hi = y ∧ e.SameMark g := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  let g := Edge.mk (mark_of_agree h hin hout).chain
  have he : e.support = g.support :=
    (support_eq h).trans (support_eq (e := g) (mark_of_agree h hin hout)).symm
  refine ⟨g,rfl,rfl,fun a b c => ⟨fun hm => mark_of_agree hm hin hout,?_⟩⟩
  intro hm
  apply mark_of_agree hm
  · rw [← he]
    exact fun q hq => ⟨(hin q hq).1.symm,(hin q hq).2.symm⟩
  rw [← he]
  exact fun _ hq hn => e.outside hq hn

/-- Copy a mark to the other side of a disjoint move in either orientation. -/
theorem Far.copy (h : e.Far f) (he : e.side i = f.side j) :
    ∃ g, e.side (!i) = g.side j ∧ f.SameMark g := by
  have agree (p) (hp : p ∈ f.support) (q) (hq : q ∉ f.support) (ht : taxi p q ≤ 1) :
      table (e.side (!i)).val q = table (f.side (!j)).val q := by
    have hq' : q ∈ Moves.box n := by
      have := interior.mp (f.support_site hp)
      simp only [taxi,abs_eq_max_neg] at ht
      exact in_box.mpr (by omega)
    have hn : q ∉ e.support := by
      intro hc
      have := h.symm p hp q hc
      unfold taxi at ht
      omega
    rw [e.side_outside (!i) i hq' hn,he,f.side_outside j (!j) hq' hq]
  obtain ⟨z,hz⟩ := splice (e.side (!i)) (f.side (!j)) f.support agree
  have same (p) (hp : p ∈ f.support) :
      table (e.side (!i)).val p = table (f.side j).val p ∧
      table z.val p = table (f.side (!j)).val p := by
    have hb := Moves.subset (f.support_site hp)
    rw [e.side_outside (!i) i hb (h.symm.disjoint hp),he,hz p hb,ite_eq_left hp]
    exact ⟨rfl,rfl⟩
  have off (p) (hp : p ∈ Moves.box n) (hn : p ∉ f.support) :
      table z.val p = table (e.side (!i)).val p := by
    rw [hz p hp,ite_eq_right hn]
  cases j
  · obtain ⟨g,hg,_,k⟩ := f.rebuild (e.side (!i)) z same off
    exact ⟨g,hg.symm,k⟩
  · obtain ⟨g,_,hg,k⟩ := f.rebuild z (e.side (!i)) (fun p hp => (same p hp).symm)
      (fun p hp hn => (off p hp hn).symm)
    exact ⟨g,hg.symm,k⟩
end

section
/-! The square of two distant moves, based at any one of its four corners. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {e f g k a b : Edge (Board S W)} {i j : Bool}

/-- The two rows are e and g. The two columns are f and k.
The flags i,j select the shared corner of e and f. -/
structure Square (e f g k : Edge (Board S W)) (i j : Bool) : Prop where
  far : e.Far f
  common : e.side i = f.side j
  row : e.side (!i) = k.side j
  col : f.side (!j) = g.side i
  endpt : g.side (!i) = k.side (!j)
  horiz : e.SameMark g
  vert : f.SameMark k

theorem SameMark.far_left (h : e.SameMark g) : e.Far f ↔ g.Far f := by
  unfold Far
  rw [h.support]

theorem SameMark.delta (h : e.SameMark g) (i : Bool) (p : Lattice) (hp : p ∈ Moves.box n) :
    table (e.side (!i)).val p - table (e.side i).val p =
      table (g.side (!i)).val p - table (g.side i).val p := by
  cases i <;> simp only [Bool.not_false,Bool.not_true,side_true,side_false,
    e.change hp,g.change hp,h.support] <;> omega

theorem square_end (hc : e.side i = f.side j)
    (hr : e.side (!i) = k.side j) (ht : f.side (!j) = g.side i)
    (he : e.SameMark g) (hf : f.SameMark k) :
    g.side (!i) = k.side (!j) := by
  apply Board.eq_of_table
  intro p hp
  have a := he.delta i p hp
  have b := hf.delta j p hp
  rw [hr,hc,← ht] at a
  omega

theorem Far.square (h : e.Far f) (he : e.side i = f.side j) :
    ∃ g k, Square e f g k i j := by
  obtain ⟨k,hr,hf⟩ := h.copy he
  obtain ⟨g,ht,hg⟩ := h.symm.copy he.symm
  exact ⟨g,k,h,he,hr,ht,square_end he hr ht hg hf,hg,hf⟩

theorem Square.unique (h : Square e f g k i j) (u : Square e f a b i j) : g = a ∧ k = b :=
  ⟨eq_of_support (h.col.symm.trans u.col) (h.horiz.symm.trans u.horiz).support,
   eq_of_support (h.row.symm.trans u.row) (h.vert.symm.trans u.vert).support⟩

theorem Square.transpose (h : Square e f g k i j) : Square f e k g j i :=
  ⟨h.far.symm,h.common.symm,h.col,h.row,h.endpt.symm,h.vert,h.horiz⟩

theorem Square.swap_row (h : Square e f g k i j) : Square g f e k i (!j) := by
  refine ⟨h.horiz.far_left.mp h.far,h.col.symm,h.endpt,?_,?_,h.horiz.symm,h.vert⟩
  · rw [Bool.not_not,h.common]
  · rw [Bool.not_not,h.row]

theorem Square.swap_col (h : Square e f g k i j) : Square e k g f (!i) j :=
  h.transpose.swap_row.transpose

theorem Square.swap_both (h : Square e f g k i j) : Square g k e f (!i) (!j) :=
  h.swap_row.swap_col

theorem Far.meet (h : e.Far f) (he : e.lo = f.lo) : e.hi ⊓ f.hi = e.lo := by
  apply Board.eq_of_table
  intro p hp
  rw [Board.table_inf _ _ hp]
  have ha := e.lt.le p hp
  have hb := f.lt.le p hp
  rw [← he] at hb
  by_cases ht : p ∈ e.support
  · rw [f.outside hp (h.disjoint ht),← he,min_eq_right ha]
  rw [e.outside hp ht,min_eq_left hb]

theorem Far.join (h : e.Far f) (he : e.hi = f.hi) : e.lo ⊔ f.lo = e.hi := by
  apply Board.eq_of_table
  intro p hp
  rw [Board.table_sup _ _ hp]
  have ha := e.lt.le p hp
  have hb := f.lt.le p hp
  rw [← he] at hb
  by_cases ht : p ∈ e.support
  · rw [← f.outside hp (h.disjoint ht),← he,max_eq_right ha]
  rw [← e.outside hp ht,max_eq_left hb]

variable (h : Square e f g k false false)
include h

theorem Square.meet : e.hi ⊓ g.lo = e.lo := by
  have ht : f.hi = g.lo := h.col
  rw [← ht]
  exact h.far.meet h.common

theorem Square.join : e.hi ⊔ g.lo = g.hi := by
  have hr : e.hi = k.lo := h.row
  rw [hr,sup_comm]
  exact h.swap_both.far.join h.endpt

theorem Square.diamond : ChainDiamond e.lo e.hi g.hi g.lo := by
  have hr : e.hi = k.lo := h.row
  have ht : f.hi = g.lo := h.col
  have he : g.hi = k.hi := h.endpt
  have hx : e.lo = f.lo := h.common
  have a : ChainPath e.lo e.hi g.hi := ⟨e.chain,by rw [hr,he]; exact k.chain⟩
  have b : ChainPath e.lo g.lo g.hi := ⟨by rw [hx,← ht]; exact f.chain,g.chain⟩
  refine ⟨a,b,?_,Or.inl h.join⟩
  intro hc
  rcases hc.2 a.1.1.le a.2.1.le b.1.1.le b.2.1.le with l|l
  · exact b.2.1.ne ((sup_eq_right.mpr l).symm.trans h.join)
  exact a.2.1.ne ((sup_eq_left.mpr l).symm.trans h.join)
end

section
/-! The number of incident four-rule intervals containing a fixed site
is bounded by the square of the longest monotone run through that site. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x : Board S W}
    {e : Edge (Board S W)} {p : Lattice} {k : ℕ}

local notation "Mark" => Edge (Board S W)

def RawRun (M : ASM n) (p : Lattice) (k : ℕ) : Prop :=
  ∃ q d, UnitDir d ∧ p ∈ segment q d k ∧
    ∀ i < k, signed M (q + i • d) = signed M q + i

def through (x : Board S W) (p : Lattice) : Finset Mark :=
  univ.filter fun e => (e.lo = x ∨ e.hi = x) ∧ p ∈ e.support

theorem mem_through :
    e ∈ through x p ↔ (e.lo = x ∨ e.hi = x) ∧ p ∈ e.support := by
  simp [through]

theorem raw_of_through (h : e ∈ through x p) : RawRun x.val p e.support.card := by
  obtain ⟨q,d,l,g⟩ := e.chain.straight
  obtain ⟨hx,hp⟩ := mem_through.mp h
  rw [support_eq g] at hp ⊢
  rw [g.dir.card_segment]
  refine ⟨q,d,g.dir,hp,?_⟩
  rcases hx with rfl|rfl
  · exact g.slope
  intro i hi
  have hq := g.at_site (segment_start g.pos)
  have hu := g.at_site (mem_segment.mpr ⟨i,hi,rfl⟩)
  have hv := g.slope i hi
  unfold signed at hv ⊢
  omega

private def dirs : Finset Lattice := {ex,ey,-ex,-ey}

private def choices (p : Lattice) (k : ℕ) :=
  (dirs ×ˢ range k ×ˢ Icc 1 k).image (fun a => segment (p - a.2.1 • a.1) a.1 a.2.2)

private theorem choices_card (p : Lattice) (k : ℕ) : #(choices p k) ≤ 4*k^2 := by
  have hd : #dirs ≤ 4 := by decide
  apply card_image_le.trans
  rw [card_product,card_product,card_range,Nat.card_Icc,sq]
  exact Nat.mul_le_mul hd (Nat.mul_le_mul_left _ (by omega))

private theorem mem_choices (h : e ∈ through x p) (hl : e.support.card ≤ k) :
    e.support ∈ choices p k := by
  obtain ⟨q,d,l,g⟩ := e.chain.straight
  have hp := (mem_through.mp h).2
  rw [support_eq g] at hl hp ⊢
  rw [g.dir.card_segment] at hl
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hp
  have hd : d ∈ dirs := by simpa [dirs,UnitDir] using g.dir
  exact mem_image.mpr ⟨(d,i,l),mem_product.mpr ⟨hd,mem_product.mpr
    ⟨mem_range.mpr (hi.trans_le hl),mem_Icc.mpr ⟨g.pos,hl⟩⟩⟩,by simp⟩

theorem through_card (h : ∀ e ∈ through x p, e.support.card ≤ k) :
    #(through x p) ≤ 8*k^2 := by
  let label (e : Mark) := (decide (e.hi = x), e.support)
  have side (e) (he : e ∈ through x p) : e.side (label e).1 = x := by
    by_cases ht : e.hi = x
    · simp [label,ht]
    simp [label,ht,(mem_through.mp he).1.resolve_right ht]
  have ha : #(through x p) ≤ #((univ : Finset Bool) ×ˢ choices p k) := by
    refine card_le_card_of_injOn label ?_ ?_
    · exact fun e he => mem_product.mpr ⟨mem_univ _,mem_choices he (h e he)⟩
    intro e he f hf eq
    have hs := side e he
    rw [eq] at hs
    exact eq_of_support (hs.trans (side f hf).symm) (congrArg Prod.snd eq)
  rw [card_product,card_univ,Fintype.card_bool] at ha
  exact ha.trans ((Nat.mul_le_mul_left _ (choices_card p k)).trans_eq (by ring))

def runMoment (S : Finset Lattice) (M : ASM n) (p : Lattice) :=
  ∑ k ∈ Icc 1 S.card, if RawRun M p k then (k:ℝ)^4 else 0

theorem runMoment_nonneg (S : Finset Lattice) (M : ASM n) (p : Lattice) :
    0 ≤ runMoment S M p :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem through_sq (x : Board S W) (p : Lattice) :
    (#(through x p):ℝ)^2 ≤ 64 * runMoment S x.val p := by
  rcases (through x p).eq_empty_or_nonempty with he|h
  · rw [he,card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (runMoment_nonneg _ _ _)
  obtain ⟨e,he,hm⟩ := exists_max_image (through x p) (fun e => e.support.card) h
  have hc : (#(through x p):ℝ) ≤ 8 * (e.support.card:ℝ)^2 := by exact_mod_cast through_card hm
  have hk : e.support.card ∈ Icc 1 S.card :=
    mem_Icc.mpr ⟨card_pos.mpr ⟨p,(mem_through.mp he).2⟩,card_le_card e.support_free⟩
  have hr : (e.support.card:ℝ)^4 ≤ runMoment S x.val p := by
    apply le_trans _ (single_le_sum (s := Icc 1 S.card)
      (f := fun k => if RawRun x.val p k then (k:ℝ)^4 else 0)
      (fun k _ => by split <;> positivity) hk)
    rw [ite_eq_left (raw_of_through he)]
  calc
    _ ≤ (8 * (e.support.card:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) hc _
    _ = 64 * (e.support.card:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)
end

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Distant terms cancel on pinned boards by copying each directed mark
across the other edge. Both endpoints and every directional weight are covered. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {e f g : Edge (Board S W)} {i j : Bool}

local notation "Mark" => Edge (Board S W)

namespace Edge

/-- A cutoff may depend on the location and orientation of the two intervals. -/
structure Separation (far : Mark → Mark → Prop) : Prop where
  symm : ∀ e f, far e f → far f e
  safe : ∀ {e f}, far e f → e.Far f
  stable : ∀ {e f g}, f.SameMark g → far e f → far e g

theorem far_separation : Separation (S := S) (W := W) Far := by
  refine ⟨fun _ _ h => h.symm,fun h => h,?_⟩
  intro e f g h
  unfold Far
  rw [h.support]
  exact id

def sideSet (far : Mark → Mark → Prop) (e : Mark) (i j : Bool) : Finset Mark :=
  univ.filter fun f => far e f ∧ e.side i = f.side j

theorem sideSet_iff {far : Mark → Mark → Prop} :
    f ∈ sideSet far e i j ↔ far e f ∧ e.side i = f.side j := by
  simp [sideSet]

variable {far : Edge (Board S W) → Edge (Board S W) → Prop}

/-- A local coefficient can read the board, provided transport across a
distant move leaves the reading unchanged. -/
def Transported (far : Mark → Mark → Prop) (b : Mark → ℝ) : Prop :=
  ∀ ⦃e f g : Mark⦄ ⦃j : Bool⦄, far e f → e.side true = f.side j → e.side false = g.side j →
    f.SameMark g → b f = b g

theorem transported_of_same (b : Mark → ℝ) (hb : ∀ {f g}, SameMark f g → b f = b g) :
    Transported far b := fun _ _ _ _ _ _ _ h => hb h

end Edge
end AlternatingHeight.Heat

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Edge
open Moves Sweep

section
/-! A single random length dominating all the local counts. A probe
of length k may be taken anywhere within 6k of the root, as long as
it stays in the region with a tail estimate. -/

variable {n k j A : ℕ} {S : Finset Lattice} {W : ASM n} {M : ASM n}
  {p q : Lattice} {C c : ℝ}

structure RunTail (S : Finset Lattice) (W : ASM n) (p : Lattice) (A : ℕ) (C c : ℝ) : Prop where
  margin : 0 < A
  const_pos : 0 < C
  rate_pos : 0 < c
  tail : ∀ q ∈ Sweep.square p (n/A), ∀ k : ℕ, k ≤ 2*n →
    (𝔼 x : Board S W, if RawRun x.val q k then (1:ℝ) else 0) ≤ C * Real.exp (-c*k)

def probes (n A : ℕ) (p : Lattice) (k : ℕ) :=
  Sweep.square p (n/A) ∩ Sweep.square p (6*k)

def runs (A : ℕ) (M : ASM n) (p : Lattice) :=
  (Icc 1 (2*n)).filter fun k => ∃ q ∈ probes n A p k, RawRun M q k

def spanAt (A : ℕ) (M : ASM n) (p : Lattice) : ℕ := (runs A M p).sup id

def budget (A : ℕ) (M : ASM n) (p : Lattice) := 128*A*(spanAt A M p + 1)

theorem span_le (A : ℕ) (M : ASM n) (p : Lattice) : spanAt A M p ≤ 2*n :=
  Finset.sup_le fun _ hk => (mem_Icc.mp (mem_filter.mp hk).1).2

theorem le_span (hq : q ∈ Sweep.square p (n/A)) (hd : q ∈ Sweep.square p (6*k))
    (hk : k ≤ 2*n) (hr : RawRun M q k) : k ≤ spanAt A M p := by
  by_cases h : 0 < k
  · exact le_sup (f := id) (show k ∈ runs A M p from mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h,hk⟩,q,mem_inter.mpr ⟨hq,hd⟩,hr⟩)
  omega

private def probeWeight (A j : ℕ) (M : ASM n) (p : Lattice) (k : ℕ) :=
  ∑ q ∈ probes n A p k, if RawRun M q k then (k:ℝ)^j else 0

private theorem weight_nonneg (k : ℕ) : 0 ≤ probeWeight A j M p k :=
  sum_nonneg fun _ _ => by split <;> positivity

private theorem max_sum {T U : Finset ℕ} (j : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hs : ∀ k ∈ T, k ∈ U ∧ 1 ≤ k ∧ (k:ℝ)^j ≤ f k) :
    ((↑(T.sup id):ℝ) + 1)^j ≤ 1 + 2^j * ∑ k ∈ U, f k := by
  rcases T.eq_empty_or_nonempty with he|hn
  · simp only [he,sup_empty,Nat.bot_eq_zero,Nat.cast_zero,zero_add,one_pow]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun k _ => hf k))
  obtain ⟨k,hk,hm⟩ := exists_mem_eq_sup T hn id
  obtain ⟨hi,hl,ht⟩ := hs k hk
  rw [hm,id_eq]
  have hx : (k:ℝ)+1 ≤ 2*k := by exact_mod_cast (show k+1 ≤ 2*k by omega)
  refine (pow_le_pow_left₀ (by positivity) hx j).trans ?_
  rw [mul_pow]
  exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left
    (ht.trans (single_le_sum (f := f) (fun k _ => hf k) hi)) (by positivity))

private theorem span_sum (A j : ℕ) (M : ASM n) (p : Lattice) :
    ((spanAt A M p:ℝ) + 1)^j ≤
      1 + 2^j * ∑ k ∈ Icc 1 (2*n), probeWeight A j M p k := by
  apply max_sum (T := runs A M p) j _ weight_nonneg
  intro k hk
  obtain ⟨hi,q,hq,hr⟩ := mem_filter.mp hk
  refine ⟨hi,(mem_Icc.mp hi).1,?_⟩
  unfold probeWeight
  exact le_trans (by rw [ite_eq_left hr]) (single_le_sum (s := probes n A p k)
    (f := fun q => if RawRun M q k then (k:ℝ)^j else 0)
    (fun _ _ => by split <;> positivity) hq)

private theorem mean_probe (h : RunTail S W p A C c) (j : ℕ)
    (hk : k ∈ Icc 1 (2*n)) :
    (𝔼 x : Board S W, probeWeight A j x.val p k) ≤
      169*C*((k:ℝ)^(j+2) * Real.exp (-c)^k) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  have hc : (#(probes n A p k):ℝ) ≤ (13*(k:ℝ))^2 := by
    have ha : #(probes n A p k) ≤ #(Sweep.square p (6*k)) := card_le_card inter_subset_right
    rw [Triangle.card_square] at ha
    exact_mod_cast ha.trans (Nat.pow_le_pow_left (show 2*(6*k)+1 ≤ 13*k by omega) 2)
  have hd (q) (hq : q ∈ probes n A p k) :
      (𝔼 x : Board S W, if RawRun x.val q k then (k:ℝ)^j else 0) ≤
        (k:ℝ)^j * (C * Real.exp (-c*k)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.tail q (mem_inter.mp hq).1 k h₂)
      (by positivity))
    rw [mul_expect]
    exact expect_le_expect fun _ _ => by split <;> simp
  unfold probeWeight
  rw [expect_sum_comm]
  refine (sum_le_sum hd).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hC := h.const_pos
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [mul_comm (-c),Real.exp_nat_mul,pow_add]
  ring

def budgetCost (A j : ℕ) (C c : ℝ) :=
  (128*(A:ℝ))^j *
    (1 + 2^j * ∑' k : ℕ, 169*C*((k:ℝ)^(j+2) * Real.exp (-c)^k))

theorem budgetCost_nonneg (A j : ℕ) (hC : 0 ≤ C) (c : ℝ) : 0 ≤ budgetCost A j C c :=
  mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg (by positivity)
    (tsum_nonneg fun _ => by positivity)))

theorem RunTail.moment (h : RunTail S W p A C c) (j : ℕ) :
    (𝔼 x : Board S W, (budget A x.val p:ℝ)^j) ≤ budgetCost A j C c := by
  have hc := h.rate_pos
  have hC := h.const_pos
  have hs : Summable (fun k : ℕ => (k:ℝ)^(j+2) * Real.exp (-c)^k) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos hc
  simp only [budget,budgetCost,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    mul_pow,← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (expect_le_expect (fun x _ => span_sum A j x.val p)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_sum_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((sum_le_sum (fun k hk =>
    mean_probe h j hk)).trans ?_) (by positivity))
  exact (hs.mul_left (169*C)).sum_le_tsum _ (fun _ _ => by positivity)

theorem budget_lower (h : 0 < A) (M : ASM n) (p : Lattice) :
    128 ≤ budget A M p := by
  unfold budget
  exact le_trans (by omega : 128 ≤ 128*A)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
end

section
/-! A long mark after a move forces a long run before the move.
The old signed height loses at most four units along the new mark.
Among five consecutive stretches one must therefore still rise
at every step, even when the two marks are perpendicular. -/

variable {n A D i j k l B : ℕ} {S : Finset Lattice} {W : ASM n}
  {x y : Board S W} {a d p q : Lattice} {e f : Edge (Board S W)}

def Incident (x : Board S W) (e : Edge (Board S W)) := e.lo = x ∨ e.hi = x

def Close (x y : Board S W) : Prop :=
  ∀ z ∈ Moves.box n, |signed x.val z-signed y.val z| ≤ 2

theorem Close.refl (x : Board S W) : Close x x := by
  intro z _
  simp

theorem Incident.close (he : Incident x e) (hf : Incident y e) : Close x y := by
  have h : Close e.lo e.hi := by
    intro z hz
    have hh := e.change hz
    simp only [signed,abs_le]
    split at hh <;> omega
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact Close.refl _
  · exact h
  · exact fun z hz => by rw [abs_sub_comm]; exact h z hz
  exact Close.refl _

theorem support_pos (e : Edge (Board S W)) : 0 < #e.support := by
  obtain ⟨a,d,l,h⟩ := e.chain.straight
  rw [support_eq h,h.dir.card_segment]
  exact h.pos

theorem support_bound (e : Edge (Board S W)) : #e.support ≤ n := by
  obtain ⟨a,d,l,h⟩ := e.chain.straight
  rw [support_eq h,h.dir.card_segment]
  have h₀ := h.pos
  have hi := interior.mp (h.inside 0 h₀)
  have hj := interior.mp (h.inside (l-1) (by omega))
  rcases h.dir with rfl|rfl|rfl|rfl <;> simp [ex,ey] at hi hj <;> omega

theorem small_diam (hp : p ∈ e.support) (hq : q ∈ e.support) : Inside p (#e.support) q := by
  obtain ⟨a,d,l,h⟩ := e.chain.straight
  rw [support_eq h] at hp hq ⊢
  rw [h.dir.card_segment]
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_segment.mp hq
  rcases h.dir with rfl|rfl|rfl|rfl <;> simp [Inside,ex,ey,abs_lt] <;> omega

private theorem rise_at (he : Incident x e) (h : StraightMark e.lo e.hi a d l) (hi : i < l) :
    signed x.val (a+i • d) = signed x.val a + i := by
  have hq := h.at_site (segment_start h.pos)
  have hu := h.at_site (mem_segment.mpr ⟨i,hi,rfl⟩)
  have hv := h.slope i hi
  rcases he with rfl|rfl
  · exact hv
  unfold signed at hv ⊢
  omega

private theorem forced_drop (hd : UnitDir d) (h : ¬ RawRun x.val a (B+1)) :
    signed x.val (a+B • d) ≤ signed x.val a + B - 1 := by
  by_contra hh
  refine h ⟨a,d,hd,segment_start (by omega),fun i hi => ?_⟩
  have hn := signed_walk_le x.val (a+i • d) hd (B-i)
  rw [add_assoc,← add_nsmul,Nat.add_sub_of_le (by omega)] at hn
  exact le_antisymm (signed_walk_le x.val a hd i) (by omega)

private theorem many_drops (hd : UnitDir d)
    (h : ∀ j < k, ¬ RawRun x.val (a+(j*B) • d) (B+1)) :
    signed x.val (a+(k*B) • d) ≤ signed x.val a + (k*B : ℕ) - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := ih (fun j hj => h j (by omega))
    have h₁ := forced_drop hd (h k (by omega))
    rw [Nat.succ_mul,add_nsmul,← add_assoc,Nat.cast_add]
    omega

private theorem move_run (hy : Close x y) (he : Incident y e)
    (h : StraightMark e.lo e.hi a d l) (hB : 0 < B) (hi : i + 5*B < l) :
    ∃ j, i ≤ j ∧ j < i+5*B ∧ RawRun x.val (a+j • d) (B+1) := by
  by_contra! hn
  have hb (k : ℕ) (hk : k < 5) : ¬ RawRun x.val (a+i • d+(k*B) • d) (B+1) := by
    rw [add_assoc,← add_nsmul]
    exact hn _ (by omega) (by have := Nat.mul_lt_mul_of_pos_right hk hB; omega)
  have hh := many_drops h.dir hb
  rw [add_assoc,← add_nsmul] at hh
  have h₀ : i < l := by omega
  have h₁ := abs_le.mp (hy _ (Moves.subset (h.inside i h₀)))
  have h₂ := abs_le.mp (hy _ (Moves.subset (h.inside _ hi)))
  rw [rise_at he h h₀] at h₁
  rw [rise_at he h hi] at h₂
  rw [Nat.cast_add] at h₂
  omega

private theorem within (hp : a+i • d ∈ Sweep.square p D)
    (hd : UnitDir d) (h₁ : i ≤ j+5*B) (h₂ : j ≤ i+5*B) :
    a+j • d ∈ Sweep.square p (D+5*B) := by
  simp only [mem_square,abs_le] at hp ⊢
  rcases hd with rfl|rfl|rfl|rfl <;> simp [ex,ey] at hp ⊢ <;> omega

theorem square_le {r t : ℕ} (h : r ≤ t) : Sweep.square p r ⊆ Sweep.square p t := by
  intro q hq
  have := mem_square.mp hq
  rw [mem_square]
  omega

theorem Close.length (hy : Close x y) (hA : 0 < A)
    (he : e ∈ through y q) (hq : q ∈ Sweep.square p D) :
    #e.support ≤ 6*A*(spanAt A x.val p + 1 + D) := by
  let B := spanAt A x.val p + 1 + D
  have hB : 0 < B := by unfold B; omega
  have hD : D ≤ B := by unfold B; omega
  by_contra! hn
  change 6*A*B < #e.support at hn
  have hA' := Nat.mul_le_mul_right B (show 6 ≤ 6*A by omega)
  have ht : 6*B ≤ n/A := by
    rw [Nat.le_div_iff_mul_le hA,mul_right_comm]
    exact hn.le.trans e.support_bound
  obtain ⟨a,d,l,h⟩ := e.chain.straight
  obtain ⟨hx,hp⟩ := mem_through.mp he
  rw [support_eq h] at hp hn
  rw [h.dir.card_segment] at hn
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hp
  obtain ⟨j,h₁,h₂,hr⟩ := move_run hy hx h hB
    (show min i (l-1-5*B) + 5*B < l by omega)
  have hj := within hq h.dir (show i ≤ j+5*B by omega) (show j ≤ i+5*B by omega)
  have hle : B+1 ≤ spanAt A x.val p :=
    le_span (square_le (by omega) hj) (square_le (by omega) hj)
      (by rw [Nat.le_div_iff_mul_le hA] at ht; nlinarith) hr
  unfold B at hle
  omega

private theorem growth {P : ℕ} (ha : 1 ≤ A) (hp : 1 ≤ P) (hd : 1 ≤ D) :
    D + 6*A*(P+D) ≤ 128*A*P*D := by
  have h₁ := Nat.le_mul_of_pos_right P hd
  have h₂ := Nat.le_mul_of_pos_left D hp
  have h₃ := Nat.mul_le_mul_left (6*A) (show P+D ≤ 2*(P*D) by omega)
  have h₄ := Nat.le_mul_of_pos_left (P*D) ha
  nlinarith only [h₂,h₃,h₄]

theorem Close.reach_length (hy : Close x y) (hA : 0 < A) (he : e ∈ through y q)
    (hq : q ∈ Sweep.square p D) (hD : 0 < D) :
    D + #e.support ≤ budget A x.val p * D :=
  (Nat.add_le_add_left (hy.length hA he hq) D).trans
    (growth hA (Nat.succ_pos _) hD)

theorem length_le_budget (hA : 0 < A) (he : e ∈ through x p) :
    #e.support ≤ budget A x.val p := by
  have h := (Close.refl x).reach_length hA he
    (show p ∈ Sweep.square p 1 by simp [mem_square]) (by decide)
  omega
end

end AlternatingHeight.Heat.Edge
