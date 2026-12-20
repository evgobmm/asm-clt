module

public import ASMCLT.PinnedFKG
public import Mathlib.Order.Cover
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

noncomputable section
/-! The lattice of completions and its singleton covers. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}

/-- Sites outside S agree with W. -/
structure Board (S : Finset Lattice) (W : ASM n) where
  val : ASM n
  fixed : Fixed S W val

namespace Board

variable {x y : Board S W}

@[ext] theorem ext (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

def equiv (S : Finset Lattice) (W : ASM n) : Board S W ≃ ↥(completions S W) where
  toFun x := ⟨x.val, completes.mpr x.fixed⟩
  invFun M := ⟨M.val, completes.mp M.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Board S W) := Fintype.ofEquiv _ (equiv S W).symm
instance : Inhabited (Board S W) := ⟨⟨W, Fixed.refl S W⟩⟩

theorem eq_of_table (h : ∀ p ∈ Moves.box n, table x.val p = table y.val p) : x = y := by
  apply ext
  apply Contour.ext
  exact fun i hi j hj => h (i,j) (in_box.mpr (by simp [hi,hj]))

theorem combine (op : ℤ → ℤ → ℤ)
    (hm : ∀ {a b c d}, a ≤ c → b ≤ d → op a b ≤ op c d)
    (hs : ∀ a b t, op (a+t) (b+t) = op a b + t) (hz : ∀ a, op a a = a)
    (x y : Board S W) :
    ∃ z : Board S W, ∀ p ∈ Moves.box n, table z.val p = op (table x.val p) (table y.val p) := by
  by_cases hn : 0 < n
  · obtain ⟨M,hM⟩ := closed_pins hn S W op hm hs hz (equiv S W x) (equiv S W y)
    refine ⟨(equiv S W).symm M, fun p hp => ?_⟩
    obtain ⟨i,hi⟩ := anchor_at hp
    rw [← hi,← hi,← hi]
    exact congrFun hM i
  · refine ⟨x, fun p hp => ?_⟩
    simp [table,hn,hz]

def view (x : Board S W) (p : ↥(Moves.box n)) := table x.val p.val

instance : LE (Board S W) := ⟨fun x y => Below x.val y.val⟩
instance : LT (Board S W) := ⟨fun x y => x ≤ y ∧ ¬ y ≤ x⟩
instance : Max (Board S W) :=
  ⟨fun x y => (combine max (fun h k => max_le_max h k) max_add_add_right max_self x y).choose⟩
instance : Min (Board S W) :=
  ⟨fun x y => (combine min (fun h k => min_le_min h k) min_add_add_right min_self x y).choose⟩

theorem table_sup (x y : Board S W) (hp : p ∈ Moves.box n) :
    table (x ⊔ y).val p = max (table x.val p) (table y.val p) :=
  (combine max (fun h k => max_le_max h k) max_add_add_right max_self x y).choose_spec p hp

theorem table_inf (x y : Board S W) (hp : p ∈ Moves.box n) :
    table (x ⊓ y).val p = min (table x.val p) (table y.val p) :=
  (combine min (fun h k => min_le_min h k) min_add_add_right min_self x y).choose_spec p hp

theorem view_le : view x ≤ view y ↔ x ≤ y :=
  ⟨fun h p hp => h ⟨p,hp⟩, fun h p => h p.val p.property⟩

instance : DistribLattice (Board S W) :=
  Function.Injective.distribLattice view
    (fun _ _ h => eq_of_table fun p hp => congrFun h ⟨p,hp⟩) view_le
    (by intros; rw [lt_iff_le_not_ge,view_le,view_le]; rfl)
    (fun a b => funext fun p => table_sup a b p.property)
    (fun a b => funext fun p => table_inf a b p.property)

theorem le_iff : x ≤ y ↔ ∀ p ∈ Moves.box n, table x.val p ≤ table y.val p := Iff.rfl

theorem raise (h : x ≤ y) : Raise S x.val y.val := ⟨x.fixed.symm.trans y.fixed,h⟩

end Board

variable {x y z : Board S W}

/-- One height increases by one. -/
structure Single (x y : Board S W) (p : Lattice) : Prop where
  site : p ∈ sites n
  change : ∀ q ∈ Moves.box n, table y.val q = table x.val q + if q = p then 1 else 0

theorem Single.at_site (h : Single x y p) : table y.val p = table x.val p + 1 := by
  simpa using h.change p (Moves.subset h.site)

theorem Single.lt (h : Single x y p) : x < y := by
  apply lt_of_le_not_ge
  · intro q hq
    rw [h.change q hq]
    split <;> omega
  · intro hle
    have := hle p (Moves.subset h.site)
    have := h.at_site
    omega

theorem Single.covBy (h : Single x y p) : x ⋖ y := by
  refine ⟨h.lt, fun {z} hx hy => ?_⟩
  have hp := Moves.subset h.site
  have hz := hx.le p hp
  rcases hz.eq_or_lt with e|e
  · apply hx.ne
    apply Board.eq_of_table
    intro q hq
    by_cases hq' : q = p
    · exact hq' ▸ e
    have := hy.le q hq
    rw [h.change q hq, ite_eq_right hq', add_zero] at this
    exact le_antisymm (hx.le q hq) this
  · apply hy.ne
    apply Board.eq_of_table
    intro q hq
    have := hx.le q hq
    apply le_antisymm (hy.le q hq)
    rw [h.change q hq]
    split <;> subst_vars <;> omega

theorem pit_reach {M : ASM n} (hp : p ∈ pits M) : reach M p = {p} := by
  obtain ⟨hi,_,ha,hb⟩ := mem_filter.mp hp
  ext q
  rw [mem_singleton,reach,mem_filter]
  constructor
  · rintro ⟨_,hl,he⟩
    have hn : ¬ p + ex ≤ q := fun h => ha.not_ge ((ordered M h).trans_eq he)
    have hm : ¬ p + ey ≤ q := fun h => hb.not_ge ((ordered M h).trans_eq he)
    simp only [Prod.le_def,ex,ey,Prod.fst_add,Prod.snd_add] at hl hn hm
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    exact ⟨Moves.subset hi,le_rfl,rfl⟩

theorem exists_single_of_lt (h : x < y) : ∃ z p, Single x z p ∧ z ≤ y := by
  obtain ⟨p,hp,ht⟩ : ∃ p ∈ pits x.val, table x.val p < table y.val p := by
    by_contra! hn
    exact h.not_ge fun _ hq => Moves.compare hn hq
  obtain ⟨M,hM⟩ := forced_raise (pit_rise hp)
  simp only [pit_reach hp,mem_singleton] at hM
  have hf : Fixed S W M := by
    intro q hq hs
    have hu : q ≠ p := by
      rintro rfl
      exact ht.ne ((x.fixed q hq hs).symm.trans (y.fixed q hq hs))
    rw [hM q hq,ite_eq_right hu,add_zero,x.fixed q hq hs]
  refine ⟨⟨M,hf⟩,p,⟨(pit_rise hp).1,hM⟩,?_⟩
  intro q hq
  change table M q ≤ _
  rw [hM q hq]
  have := h.le q hq
  split <;> subst_vars <;> omega

theorem covBy_iff_single : x ⋖ y ↔ ∃ p, Single x y p := by
  constructor
  · intro h
    obtain ⟨z,p,hp,hz⟩ := exists_single_of_lt h.lt
    exact ⟨p, hz.eq_or_lt.resolve_right (h.2 hp.lt) ▸ hp⟩
  · rintro ⟨p,hp⟩
    exact hp.covBy

theorem single_connected (h : x ≤ y) :
    Relation.ReflTransGen (fun a b : Board S W => ∃ p, Single a b p) x y := by
  revert h
  refine wellFounded_gt.induction (C := fun a : Board S W => a ≤ y →
    Relation.ReflTransGen (fun c d => ∃ p, Single c d p) a y) x ?_
  intro a ih h
  rcases h.eq_or_lt with he|hlt
  · rw [he]
  obtain ⟨z,p,hp,hz⟩ := exists_single_of_lt hlt
  exact Relation.ReflTransGen.head ⟨p,hp⟩ (ih z hp.lt hz)

end AlternatingHeight.Heat

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Moves

section
/-! A threshold clock updates the entire flat interval or does nothing. -/

open Contour

variable {n : ℕ} {S : Finset Lattice} {p q : Lattice} {j : ℕ} {M N : ASM n}

def UpReady (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) : Prop :=
  Rise M p ∧ reach M p ⊆ S ∧ #(reach M p) ≤ j

def DownReady (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) : Prop :=
  Fall M p ∧ past M p ⊆ S ∧ #(past M p) ≤ j

def upClock (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) : ASM n :=
  if h : UpReady S p j M then (forward h.1).choose else M

def downClock (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) : ASM n :=
  if h : DownReady S p j M then (backward h.1).choose else M

theorem UpReady.mem (h : UpReady S p j M) : p ∈ reach M p :=
  mem_filter.mpr ⟨subset h.1.1,le_rfl,rfl⟩

theorem DownReady.mem (h : DownReady S p j M) : p ∈ past M p :=
  mem_filter.mpr ⟨subset h.1.1,le_rfl,rfl⟩

theorem UpReady.free (h : UpReady S p j M) : p ∈ S := h.2.1 h.mem
theorem DownReady.free (h : DownReady S p j M) : p ∈ S := h.2.1 h.mem

theorem UpReady.link (h : UpReady S p j M) : ∃ q, Linked M p (upClock S p j M) q := by
  rw [upClock,dite_eq_left h]
  exact (forward h.1).choose_spec

theorem DownReady.link (h : DownReady S p j M) : ∃ q, Linked (downClock S p j M) q M p := by
  rw [downClock,dite_eq_left h]
  exact (backward h.1).choose_spec

theorem Linked.ready (h : Linked M p N q) : UpReady S p j M ↔ DownReady S q j N := by
  simp only [UpReady,DownReady,h.up,h.down,h.same,true_and]

theorem Linked.upClock_eq (h : Linked M p N q) (hu : UpReady S p j M) :
    upClock S p j M = N := by
  obtain ⟨_,g⟩ := hu.link
  exact (g.unique h).1

theorem Linked.downClock_eq (h : Linked M p N q) (hd : DownReady S q j N) :
    downClock S q j N = M := by
  obtain ⟨_,g⟩ := hd.link
  exact (g.inj h).1

theorem upClock_eq_self (h : ¬ UpReady S p j M) : upClock S p j M = M := by
  rw [upClock,dite_eq_right h]

theorem downClock_eq_self (h : ¬ DownReady S p j M) : downClock S p j M = M := by
  rw [downClock,dite_eq_right h]

theorem upClock_table (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) (hq : q ∈ box n) :
    table (upClock S p j M) q = table M q +
      if UpReady S p j M ∧ q ∈ reach M p then 1 else 0 := by
  by_cases h : UpReady S p j M
  · obtain ⟨_,g⟩ := h.link
    simp only [g.change q hq,h,true_and]
  simp [upClock_eq_self h,h]

theorem downClock_table (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n)
    (hq : q ∈ box n) :
    table (downClock S p j M) q = table M q -
      if DownReady S p j M ∧ q ∈ past M p then 1 else 0 := by
  by_cases h : DownReady S p j M
  · obtain ⟨_,g⟩ := h.link
    simp only [g.change q hq,g.same,h,true_and,add_sub_cancel_right]
  simp [downClock_eq_self h,h]

theorem upClock_fixed (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) :
    Fixed S M (upClock S p j M) := by
  intro r hr hs
  rw [upClock_table S p j M hr,ite_eq_right (fun h => hs (h.1.2.1 h.2)),add_zero]

theorem downClock_fixed (S : Finset Lattice) (p : Lattice) (j : ℕ) (M : ASM n) :
    Fixed S M (downClock S p j M) := by
  intro r hr hs
  rw [downClock_table S p j M hr,ite_eq_right (fun h => hs (h.1.2.1 h.2)),sub_zero]

theorem upReady_one : UpReady S p 1 M ↔ p ∈ S ∧ p ∈ pits M := by
  constructor
  · intro h
    refine ⟨h.free,mem_filter.mpr ⟨h.1.1,h.1.2.1,?_,?_⟩⟩
    · apply lt_of_le_of_ne (steps M p).1
      intro he
      have ha : p+ex ∈ reach M p := mem_filter.mpr
        ⟨(neighbors h.1.1).2.2.1,by simp [Prod.le_def,ex],he.symm⟩
      have := card_le_one.mp h.2.2 _ ha _ h.mem
      simp [ex,Prod.ext_iff] at this
    · apply lt_of_le_of_ne (steps M p).2.2.1
      intro he
      have ha : p+ey ∈ reach M p := mem_filter.mpr
        ⟨(neighbors h.1.1).2.2.2,by simp [Prod.le_def,ey],he.symm⟩
      have := card_le_one.mp h.2.2 _ ha _ h.mem
      simp [ey,Prod.ext_iff] at this
  rintro ⟨hs,hp⟩
  exact ⟨pit_rise hp,by simp [Heat.pit_reach hp,hs]⟩

theorem upClock_one (S : Finset Lattice) (p : Lattice) (M : ASM n) (hq : q ∈ box n) :
    table (upClock S p 1 M) q = table M q +
      if p ∈ S ∧ p ∈ pits M ∧ q = p then 1 else 0 := by
  rw [upClock_table S p 1 M hq]
  by_cases hp : p ∈ pits M <;> simp [upReady_one,hp,Heat.pit_reach]
end

section
/-! Common clocks preserve order up to a height shift. Only comparisons on the
free set and its boundary are needed, even when the set has holes. -/

open Contour

variable {n : ℕ} {S : Finset Lattice} {p q : Lattice} {j : ℕ} {M N : ASM n} {k : ℤ}

def ClockNear (S : Finset Lattice) (p : Lattice) : Prop :=
  p ∈ S ∨ p-ex ∈ S ∨ p-ey ∈ S ∨ p+ex ∈ S ∨ p+ey ∈ S

def ClockLe (S : Finset Lattice) (k : ℤ) (M N : ASM n) : Prop :=
  ∀ r ∈ box n, ClockNear S r → table M r ≤ table N r + k

private theorem corridor (hpq : p ≤ q)
    (hc : ∀ r, p ≤ r → r ≤ q → ClockNear S r → r ∈ S) : p ∈ S ↔ q ∈ S := by
  induction he : (q.1-p.1+(q.2-p.2)).toNat using Nat.strong_induction_on generalizing q with
  | h j ih =>
    rcases hpq.eq_or_lt with rfl|ha
    · rfl
    obtain ⟨d,hd,hle⟩ : ∃ d : Lattice, (d = ex ∨ d = ey) ∧ p ≤ q-d := by
      simp only [lt_iff_le_not_ge,Prod.le_def] at ha
      by_cases hb : p.1 < q.1
      · exact ⟨ex,.inl rfl,by simp [ex,Prod.le_def]; omega⟩
      · exact ⟨ey,.inr rfl,by simp [ey,Prod.le_def]; omega⟩
    have hs : q-d ≤ q := by rcases hd with rfl|rfl <;> simp [Prod.le_def,ex,ey]
    have hk : ((q-d).1-p.1+((q-d).2-p.2)).toNat < j := by
      simp only [lt_iff_le_not_ge,Prod.le_def] at ha
      rcases hd with rfl|rfl <;> simp [ex,ey] <;> omega
    apply Iff.trans (ih _ hk hle (fun r a b => hc r a (b.trans hs)) rfl)
    constructor
    · intro hm
      apply hc q hpq le_rfl
      rcases hd with rfl|rfl <;> simp [ClockNear,hm]
    · intro hm
      apply hc _ hle hs
      rcases hd with rfl|rfl <;> simp [ClockNear,hm]

private theorem ClockLe.around (h : ClockLe S k M N) (hp : p ∈ sites n) (hs : p ∈ S) :
    table M (p-ex) ≤ table N (p-ex) + k ∧ table M (p-ey) ≤ table N (p-ey) + k ∧
    table M (p+ex) ≤ table N (p+ex) + k ∧ table M (p+ey) ≤ table N (p+ey) + k := by
  obtain ⟨a,b,c,d⟩ := neighbors hp
  exact ⟨h _ a (by simp [ClockNear,hs]),h _ b (by simp [ClockNear,hs]),
    h _ c (by simp [ClockNear,hs]),h _ d (by simp [ClockNear,hs])⟩

theorem UpReady.transfer (h : UpReady S p j M) (hl : ClockLe S k M N)
    (he : table M p = table N p + k) : UpReady S p j N ∧ reach N p ⊆ reach M p := by
  have hr : Rise N p := by
    have := hl.around h.1.1 h.free
    have := h.1.2.1
    have := h.1.2.2
    have := ordered N (show p-ex ≤ p by simp [Prod.le_def,ex])
    have := ordered N (show p-ey ≤ p by simp [Prod.le_def,ey])
    have := steps M p
    refine ⟨h.1.1,?_,?_⟩ <;> simp only [backFlat,frontFlat] at * <;> omega
  have ha (r : Lattice) (hm : r ∈ reach N p) (hn : ClockNear S r) : r ∈ reach M p := by
    obtain ⟨hb,hle,ht⟩ := mem_filter.mp hm
    have := hl r hb hn
    have := ordered M hle
    exact mem_filter.mpr ⟨hb,hle,by omega⟩
  have sub : reach N p ⊆ reach M p := by
    intro z hz
    obtain ⟨hb,hle,ht⟩ := mem_filter.mp hz
    have hs : z ∈ S := by
      refine (corridor hle ?_).mp h.free
      intro r a b hn
      have hh := Icc_subset_Icc (mem_Icc.mp (subset h.1.1)).1 (mem_Icc.mp hb).2
      exact h.2.1 (ha r (mem_filter.mpr ⟨hh (mem_Icc.mpr ⟨a,b⟩),a,
        le_antisymm ((ordered N b).trans_eq ht) (ordered N a)⟩) hn)
    exact ha z hz (.inl hs)
  exact ⟨⟨hr,Subset.trans sub h.2.1,(card_le_card sub).trans h.2.2⟩,sub⟩

theorem DownReady.transfer (h : DownReady S p j N) (hl : ClockLe S k M N)
    (he : table M p = table N p + k) : DownReady S p j M ∧ past M p ⊆ past N p := by
  have hr : Fall M p := by
    have := hl.around h.1.1 h.free
    have := h.1.2.1
    have := h.1.2.2
    have := ordered N (show p-ex ≤ p by simp [Prod.le_def,ex])
    have := ordered N (show p-ey ≤ p by simp [Prod.le_def,ey])
    have := steps M p
    refine ⟨h.1.1,?_,?_⟩ <;> simp only [backFlat,frontFlat] at * <;> omega
  have ha (r : Lattice) (hm : r ∈ past M p) (hn : ClockNear S r) : r ∈ past N p := by
    obtain ⟨hb,hle,ht⟩ := mem_filter.mp hm
    have := hl r hb hn
    have := ordered N hle
    exact mem_filter.mpr ⟨hb,hle,by omega⟩
  have sub : past M p ⊆ past N p := by
    intro z hz
    obtain ⟨hb,hle,ht⟩ := mem_filter.mp hz
    have hs : z ∈ S := by
      refine (corridor hle ?_).mpr h.free
      intro r a b hn
      have hh := Icc_subset_Icc (mem_Icc.mp hb).1 (mem_Icc.mp (subset h.1.1)).2
      exact h.2.1 (ha r (mem_filter.mpr ⟨hh (mem_Icc.mpr ⟨a,b⟩),b,
        le_antisymm (ordered M b) (ht.symm.trans_le (ordered M a))⟩) hn)
    exact ha z hz (.inl hs)
  exact ⟨⟨hr,Subset.trans sub h.2.1,(card_le_card sub).trans h.2.2⟩,sub⟩

theorem upClock_mono_at (p : Lattice) (j : ℕ) (hl : ClockLe S k M N) (hq : q ∈ box n)
    (he : table M q ≤ table N q + k) :
    table (upClock S p j M) q ≤ table (upClock S p j N) q + k := by
  rw [upClock_table _ _ _ _ hq,upClock_table _ _ _ _ hq]
  by_cases ht : table M q = table N q + k
  · by_cases hm : UpReady S p j M ∧ q ∈ reach M p
    · obtain ⟨h,hq'⟩ := hm
      obtain ⟨_,hle,ha⟩ := mem_filter.mp hq'
      have := hl p (subset h.1.1) (.inl h.free)
      have := ordered N hle
      have hp : table M p = table N p + k := by omega
      have hn : UpReady S p j N ∧ q ∈ reach N p :=
        ⟨(h.transfer hl hp).1,mem_filter.mpr ⟨hq,hle,by omega⟩⟩
      rw [ite_eq_left ⟨h,hq'⟩,ite_eq_left hn]
      omega
    rw [ite_eq_right hm]
    split <;> omega
  split_ifs <;> omega

theorem downClock_mono_at (p : Lattice) (j : ℕ) (hl : ClockLe S k M N) (hq : q ∈ box n)
    (he : table M q ≤ table N q + k) :
    table (downClock S p j M) q ≤ table (downClock S p j N) q + k := by
  rw [downClock_table _ _ _ _ hq,downClock_table _ _ _ _ hq]
  by_cases ht : table M q = table N q + k
  · by_cases hm : DownReady S p j N ∧ q ∈ past N p
    · obtain ⟨h,hq'⟩ := hm
      obtain ⟨_,hle,ha⟩ := mem_filter.mp hq'
      have := hl p (subset h.1.1) (.inl h.free)
      have := ordered M hle
      have hp : table M p = table N p + k := by omega
      have hn : DownReady S p j M ∧ q ∈ past M p :=
        ⟨(h.transfer hl hp).1,mem_filter.mpr ⟨hq,hle,by omega⟩⟩
      rw [ite_eq_left hn,ite_eq_left ⟨h,hq'⟩]
      omega
    rw [ite_eq_right hm]
    split <;> omega
  split_ifs <;> omega

theorem ClockLe.up (hl : ClockLe S k M N) (p : Lattice) (j : ℕ) :
    ClockLe S k (upClock S p j M) (upClock S p j N) :=
  fun q hq hn => upClock_mono_at p j hl hq (hl q hq hn)

theorem ClockLe.down (hl : ClockLe S k M N) (p : Lattice) (j : ℕ) :
    ClockLe S k (downClock S p j M) (downClock S p j N) :=
  fun q hq hn => downClock_mono_at p j hl hq (hl q hq hn)
end

end AlternatingHeight.Moves

end

noncomputable section
/-! At each threshold a retained rise pairs with exactly one retained
lowering, possibly rooted at a different site of the same interval. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Board

open Moves

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

def upClock (p : Lattice) (j : ℕ) (x : Board S W) : Board S W :=
  ⟨Moves.upClock S p j x.val,x.fixed.trans (upClock_fixed S p j x.val)⟩

def downClock (p : Lattice) (j : ℕ) (x : Board S W) : Board S W :=
  ⟨Moves.downClock S p j x.val,x.fixed.trans (downClock_fixed S p j x.val)⟩

@[simp] theorem upClock_val (p : Lattice) (j : ℕ) (x : Board S W) :
    (upClock p j x).val = Moves.upClock S p j x.val := rfl

theorem clock_exchange (j : ℕ) (A : Board S W → Board S W → ℝ) (ha : ∀ x, A x x = 0) :
    (∑ x, ∑ p ∈ S, A x (upClock p j x)) = ∑ y, ∑ q ∈ S, A (downClock q j y) y := by
  let P := (univ : Finset (Board S W)) ×ˢ S
  let U := P.filter fun a => UpReady S a.2 j a.1.val
  let D := P.filter fun b => DownReady S b.2 j b.1.val
  have u (a) (h : a ∈ U) : UpReady S a.2 j a.1.val := (mem_filter.mp h).2
  let f (a) (h : a ∈ U) := (upClock a.2 j a.1,(u a h).link.choose)
  have link (a) (h : a ∈ U) :
      Linked a.1.val a.2 (f a h).1.val (f a h).2 := (u a h).link.choose_spec
  have hx : (∑ a ∈ U, A a.1 (upClock a.2 j a.1)) =
      ∑ b ∈ D, A (downClock b.2 j b.1) b.1 := by
    apply sum_bij f
    · intro a h
      have hd := (link a h).ready.mp (u a h)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hd.free⟩,hd⟩
    · intro a h b k he
      have hl := link a h
      rw [he] at hl
      obtain ⟨h₁,h₂⟩ := hl.inj (link b k)
      exact Prod.ext (Board.ext h₁) h₂
    · rintro ⟨y,q⟩ hb
      have hd : DownReady S q j y.val := (mem_filter.mp hb).2
      obtain ⟨p,hp⟩ := hd.link
      have hu := hp.ready.mpr hd
      have hm : (downClock q j y,p) ∈ U :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hu.free⟩,hu⟩
      obtain ⟨h₁,h₂⟩ := (link _ hm).unique hp
      exact ⟨_,hm,Prod.ext (Board.ext h₁) h₂⟩
    · intro a h
      have hd := (link a h).ready.mp (u a h)
      have he : downClock (f a h).2 j (f a h).1 = a.1 :=
        Board.ext ((link a h).downClock_eq hd)
      rw [he]
  have hu (x : Board S W) (p : Lattice) :
      (if UpReady S p j x.val then A x (upClock p j x) else 0) = A x (upClock p j x) := by
    split
    · rfl
    · next h => rw [show upClock p j x = x from Board.ext (Moves.upClock_eq_self h),ha]
  have hd (y : Board S W) (q : Lattice) :
      (if DownReady S q j y.val then A (downClock q j y) y else 0) = A (downClock q j y) y := by
    split
    · rfl
    · next h => rw [show downClock q j y = y from Board.ext (Moves.downClock_eq_self h),ha]
  simpa only [U,D,P,sum_filter,sum_product,hu,hd] using hx

theorem clock_balance (j : ℕ) (F : Board S W → ℝ) :
    (∑ x, ∑ p ∈ S, (F (upClock p j x) - F x + (F (downClock p j x) - F x))) = 0 := by
  have h := clock_exchange j (fun x y => F y - F x) (fun _ => sub_self _)
  simp only [sum_add_distrib,sum_sub_distrib] at h ⊢
  linarith

end AlternatingHeight.Heat.Board

end

noncomputable section
/-! Heights on a periodic square with fixed windings, anchored at the origin. -/

open ASM.Paper.Surface Finset
open scoped BigOperators Classical

namespace AlternatingHeight.Heat

def dotZ (k p : Lattice) := k.1 * p.1 + k.2 * p.2

structure Period (N : ℕ) (k : Lattice) where
  H : Lattice → ℤ
  zero : H 0 = 0
  valid : compatible Set.univ H
  wind : ∀ p q, H (p + N • q) = H p + dotZ k q

namespace Period

variable {N : ℕ} {k : Lattice}

@[ext] theorem ext {u v : Period N k} (h : u.H = v.H) : u = v := by
  cases u; cases v; congr

def square (u : Period N k) : ASM.Paper.Surface.Patch N N :=
  toPatch u.H (compatible_restrict u.valid (Set.subset_univ _))

theorem square_read (u : Period N k) (p : Lattice) (h : p ∈ latticeBox N N) :
    u.square.valAt p = u.H p := by
  have e : u.H (0,0) = 0 := u.zero
  rw [square,toPatch_read _ h,e,sub_zero]

theorem square_injective (hn : 0 < N) : Function.Injective (square (N := N) (k := k)) := by
  intro u v h
  apply ext
  funext p
  let a : Lattice := (p.1 % N, p.2 % N)
  let q : Lattice := (p.1 / N, p.2 / N)
  have hn' : (0:ℤ) < N := by exact_mod_cast hn
  have ha : a ∈ latticeBox N N := box_membership.mpr
    ⟨Int.emod_nonneg _ hn'.ne', (Int.emod_lt_of_pos _ hn').le,
      Int.emod_nonneg _ hn'.ne', (Int.emod_lt_of_pos _ hn').le⟩
  have he : a + N • q = p := Prod.ext
    (by simp [a,q,Int.emod_add_mul_ediv])
    (by simp [a,q,Int.emod_add_mul_ediv])
  rw [← he, u.wind, v.wind, ← u.square_read a ha, ← v.square_read a ha,h]

instance [NeZero N] : Fintype (Period N k) :=
  Fintype.ofInjective _ (square_injective (Nat.pos_of_ne_zero (NeZero.ne N)))

def shift (p : Lattice) (u : Period N k) : Period N k where
  H q := u.H (p+q) - u.H p
  zero := by simp
  valid a _ b _ := by
    have h := u.valid (p+a) (Set.mem_univ _) (p+b) (Set.mem_univ _)
    rw [cost_translate] at h
    dsimp
    omega
  wind a q := by rw [← add_assoc,u.wind]; ring

@[simp] theorem shift_H (p : Lattice) (u : Period N k) (q : Lattice) :
    (shift p u).H q = u.H (p+q) - u.H p := rfl

theorem unshift (p : Lattice) (u : Period N k) : shift (-p) (shift p u) = u := by
  ext q
  simp [← add_assoc,u.zero]

def translate (p : Lattice) : Equiv.Perm (Period N k) :=
  ⟨shift p,shift (-p),unshift p,fun u => by simpa using unshift (-p) u⟩

def Valid (N : ℕ) (k : Lattice) : Prop :=
  0 ≤ k.1 ∧ k.1 ≤ N ∧ 0 ≤ k.2 ∧ k.2 ≤ N

def seed (hn : 0 < N) (hk : Valid N k) : Period N k where
  H p := dotZ k p / N
  zero := by simp [dotZ]
  valid p _ q _ := by
    dsimp only
    have hN : (0 : ℤ) < N := by exact_mod_cast hn
    have bound (a x y : ℤ) (ha : 0 ≤ a) (hb : a ≤ N) :
        a * x ≤ a * y + (N:ℤ) * max (x-y) 0 := by
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ha |>.trans
        (mul_le_mul_of_nonneg_right hb (le_max_right _ _))
    have h : dotZ k p ≤ dotZ k q + (N:ℤ) * distanceCost p q := by
      unfold dotZ distanceCost
      linarith [bound k.1 p.1 q.1 hk.1 hk.2.1, bound k.2 p.2 q.2 hk.2.2.1 hk.2.2.2]
    rw [← Int.add_mul_ediv_left _ _ hN.ne']
    exact Int.ediv_le_ediv hN h
  wind p q := by
    have h : dotZ k (p + N • q) = dotZ k p + (N:ℤ) * dotZ k q := by
      simp [dotZ]
      ring
    rw [h,Int.add_mul_ediv_left _ _ (by omega : (N:ℤ) ≠ 0)]

section Uniform

variable [NeZero N]

theorem stationary (p : Lattice) (f : Period N k → ℝ) :
    𝔼 u, f (shift p u) = 𝔼 u, f u :=
  Fintype.expect_equiv (translate p) _ _ (fun _ => rfl)

def mean (N : ℕ) [NeZero N] (k p : Lattice) := 𝔼 u : Period N k, (u.H p : ℝ)

theorem mean_add (N : ℕ) [NeZero N] (k p q : Lattice) :
    mean N k (p+q) = mean N k p + mean N k q := by
  have h := stationary p (fun u : Period N k => (u.H q : ℝ))
  simp only [shift_H,Int.cast_sub,expect_sub_distrib] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem mean_mul (N : ℕ) [NeZero N] (k p : Lattice) (m : ℕ) :
    mean N k (m • p) = m * mean N k p := by
  induction m with
  | zero => simp [mean,zero]
  | succ m ih =>
    rw [succ_nsmul,mean_add,ih,Nat.cast_succ]
    ring

theorem mean_eq [Nonempty (Period N k)] (p : Lattice) : mean N k p = dotZ k p / (N:ℝ) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [eq_div_iff (by positivity : (N:ℝ) ≠ 0),mul_comm,← mean_mul,mean]
  have h (u : Period N k) : u.H (N • p) = dotZ k p := by simpa [u.zero] using u.wind 0 p
  simp only [h,Fintype.expect_const]

end Uniform
end Period
end AlternatingHeight.Heat
