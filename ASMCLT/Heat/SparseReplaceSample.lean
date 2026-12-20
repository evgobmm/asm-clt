module

public import ASMCLT.Heat.SparseGood

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Sparse
open Moves Contour

section
/-! At the paired vertex the extended arms are still plateau moves.
Both orders produce the raise of the entire forward plateau, or the
lowering of the entire backward plateau. -/

variable {n : ℕ} {W : ASM n} {S : Finset Lattice} {x v w z : Board S W}
    {s p a b : Lattice}

private theorem extend_rise (h : Linked x.val p v.val a)
    (hi : s ∈ sites n) (hb : backFlat x.val s)
    (hf : table x.val p = table x.val s) (hp : p = s+ex ∨ p = s+ey)
    (hs : sites n ⊆ S) :
    ∃ z : Board S W, (∃ c, Linked v.val s z.val c) ∧
      ∀ q ∈ Moves.box n, table z.val q = table x.val q + if q ∈ reach x.val s then 1 else 0 := by
  have hl : ¬p ≤ s := by rcases hp with rfl|rfl <;> simp [Prod.le_def,ex,ey]
  have he : table v.val s = table x.val s := by
    rw [h.change _ (Moves.subset hi),ite_eq_right (fun h => hl (mem_filter.mp h).2.1),add_zero]
  have hu : Rise v.val s := by
    obtain ⟨ha,hc,_⟩ := neighbors hi
    refine ⟨hi,⟨?_,?_⟩,?_⟩
    · rw [h.change _ ha,ite_eq_right,add_zero,he,hb.1]
      exact fun h => hl ((mem_filter.mp h).2.1.trans (by simp [Prod.le_def,ex]))
    · rw [h.change _ hc,ite_eq_right,add_zero,he,hb.2]
      exact fun h => hl ((mem_filter.mp h).2.1.trans (by simp [Prod.le_def,ey]))
    intro ht
    have hh : table v.val p = table v.val s := by rcases hp with rfl|rfl; exact ht.1; exact ht.2
    have ht' := Moves.subset h.up.1
    rw [h.change _ ht',ite_eq_left (show p ∈ reach x.val p from mem_filter.mpr ⟨ht',le_rfl,rfl⟩),he,hf] at hh
    omega
  obtain ⟨z,c,g⟩ := free_rise (x := v) hu ((reach_inside hu).trans hs)
  refine ⟨z,⟨c,g⟩,fun q hq => ?_⟩
  have hle : p ≤ q → s ≤ q := fun ht =>
    le_trans (by rcases hp with rfl|rfl <;> simp [Prod.le_def,ex,ey]) ht
  rw [g.change _ hq]
  simp only [reach,mem_filter,hq,true_and,he,h.change q hq,hf]
  split_ifs <;> grind

private theorem extend_fall (h : Linked v.val a x.val p)
    (hi : s ∈ sites n) (hb : frontFlat x.val s)
    (hf : table x.val p = table x.val s) (hp : p = s-ex ∨ p = s-ey)
    (hs : sites n ⊆ S) :
    ∃ z : Board S W, (∃ c, Linked z.val c v.val s) ∧
      ∀ q ∈ Moves.box n, table x.val q = table z.val q + if q ∈ past x.val s then 1 else 0 := by
  have hl : ¬s ≤ p := by rcases hp with rfl|rfl <;> simp [Prod.le_def,ex,ey]
  have he : table v.val s = table x.val s := by
    symm
    rw [h.change _ (Moves.subset hi),h.same,ite_eq_right (fun h => hl (mem_filter.mp h).2.1),add_zero]
  have hu : Fall v.val s := by
    obtain ⟨_,_,ha,hc⟩ := neighbors hi
    refine ⟨hi,⟨?_,?_⟩,?_⟩
    · rw [he,← hb.1]
      symm
      rw [h.change _ ha,h.same,ite_eq_right,add_zero]
      exact fun h => hl (le_trans (by simp [Prod.le_def,ex]) (mem_filter.mp h).2.1)
    · rw [he,← hb.2]
      symm
      rw [h.change _ hc,h.same,ite_eq_right,add_zero]
      exact fun h => hl (le_trans (by simp [Prod.le_def,ey]) (mem_filter.mp h).2.1)
    intro ht
    have hh : table v.val p = table v.val s := by rcases hp with rfl|rfl; exact ht.1; exact ht.2
    have ht' := Moves.subset h.down.1
    have hj := h.change _ ht'
    rw [h.same,ite_eq_left (show p ∈ past x.val p from mem_filter.mpr ⟨ht',le_rfl,rfl⟩),hf] at hj
    omega
  obtain ⟨z,c,g⟩ := free_fall (y := v) hu ((past_inside hu).trans hs)
  refine ⟨z,⟨c,g⟩,fun q hq => ?_⟩
  have hle : q ≤ p → q ≤ s := fun ht =>
    le_trans ht (by rcases hp with rfl|rfl <;> simp [Prod.le_def,ex,ey])
  have h₁ := h.change _ hq
  have h₂ := g.change _ hq
  rw [h.same] at h₁
  rw [g.same] at h₂
  simp only [past,mem_filter,hq,true_and,he,hf] at h₁ h₂ ⊢
  split_ifs at * <;> grind

theorem rise_extra (h : Linked x.val (s+ex) v.val a)
    (k : Linked x.val (s+ey) w.val b) (ha : a.2 = (s+ex).2)
    (hb : backFlat x.val s) (hf : frontFlat x.val s) (hs : sites n ⊆ S) :
    v ⊓ w = x ∧ ∃ z : Board S W, Single (v ⊔ w) z s ∧
      (∃ c, Linked v.val s z.val c) ∧ (∃ c, Linked w.val s z.val c) := by
  have hi : s ∈ sites n := by
    have := interior.mp h.up.1
    have := interior.mp k.up.1
    simp only [interior,ex,ey,Prod.fst_add,Prod.snd_add] at *
    omega
  obtain ⟨z,hl,he⟩ := extend_rise h hi hb hf.1 (.inl rfl) hs
  obtain ⟨y,hr,hu⟩ := extend_rise k hi hb hf.2 (.inr rfl) hs
  have hy : y = z := Board.eq_of_table fun q hq => (hu q hq).trans (he q hq).symm
  subst y
  refine ⟨(rise_corner h k ha hb hf (hs hi)).meet_eq,z,⟨hi,?_⟩,hl,hr⟩
  intro q hq
  rw [he q hq,Board.table_sup _ _ hq,h.change q hq,k.change q hq]
  simp only [reach,mem_filter,hq,true_and,hf.1,hf.2]
  by_cases hqs : q = s
  · subst q; simp [ex,ey,Prod.le_def]
  rw [ite_eq_right hqs]
  simp only [Prod.le_def,ex,ey,Prod.fst_add,Prod.snd_add,max_def]
  rw [Prod.ext_iff] at hqs
  split_ifs <;> omega

theorem fall_extra (h : Linked v.val a x.val (s-ey))
    (k : Linked w.val b x.val (s-ex)) (ha : a.1 = (s-ey).1)
    (hb : backFlat x.val s) (hf : frontFlat x.val s) (hs : sites n ⊆ S) :
    v ⊔ w = x ∧ ∃ z : Board S W, Single z (v ⊓ w) s ∧
      (∃ c, Linked z.val c v.val s) ∧ (∃ c, Linked z.val c w.val s) := by
  have hi : s ∈ sites n := by
    have := interior.mp h.down.1
    have := interior.mp k.down.1
    simp only [interior,ex,ey,Prod.fst_sub,Prod.snd_sub] at *
    omega
  obtain ⟨z,hl,he⟩ := extend_fall h hi hf hb.2 (.inr rfl) hs
  obtain ⟨y,hr,hu⟩ := extend_fall k hi hf hb.1 (.inl rfl) hs
  have hy : y = z := Board.eq_of_table fun q hq =>
    add_right_cancel ((hu q hq).symm.trans (he q hq))
  subst y
  refine ⟨(fall_corner h k ha hb hf (hs hi)).meet_eq,z,⟨hi,?_⟩,hl,hr⟩
  intro q hq
  have h₁ := h.change q hq
  have h₂ := k.change q hq
  have h₃ := he q hq
  rw [h.same] at h₁
  rw [k.same] at h₂
  rw [Board.table_inf _ _ hq]
  simp only [past,mem_filter,hq,true_and,hb.1,hb.2] at h₁ h₂ h₃
  by_cases hqs : q = s
  · subst q; simp [ex,ey,Prod.le_def] at h₁ h₂ h₃ ⊢; omega
  rw [ite_eq_right hqs,min_def]
  simp only [Prod.le_def,ex,ey,Prod.fst_sub,Prod.snd_sub] at h₁ h₂ h₃
  rw [Prod.ext_iff] at hqs
  split_ifs at * <;> omega
end

section
/-! Every internal id step uses one link, with no intermediate mark. -/

variable {n : ℕ} {W : ASM n} {S : Finset Lattice} {s t : Slot S W}
    {x y : Board S W} {p q : Lattice}

theorem mult_linked (he : Linked x.val p y.val q) : mult x y = 1 := by
  let e := Edge.mk (linked_chain he)
  exact (mult_flat e).trans (ite_eq_left (show FlatRule e from ⟨_,_,he⟩))

private theorem rise_link {e f : Edge (Board S W)} {u v : FlatSlot n}
    (he : e.lo.val = u.lo) (he' : e.hi.val = u.hi)
    (hf : f.lo.val = v.lo) (hf' : f.hi.val = v.hi)
    (ht : frontFlat u.lo (u.pos-ex)) (hb : backFlat u.lo (u.pos-ex))
    (ha : u.start.2 = u.finish.2) (hu : u.start = u.pos) (hx : v.lo = u.lo)
    (hv : v.start = v.pos) (hp : v.pos = u.pos-ex+ey) (hs : sites n ⊆ S) :
    1/2 ≤ link e f := by
  have h : e.lo = f.lo := Board.ext (he.trans (hx.symm.trans hf.symm))
  have h₁ : Linked e.lo.val (u.pos-ex+ex) e.hi.val u.finish := by
    rw [he,he',sub_add_cancel,← hu]
    exact u.link
  have h₂ : Linked e.lo.val (u.pos-ex+ey) f.hi.val v.finish := by
    rw [h,hf,hf',← hp,← hv]
    exact v.link
  rw [← he] at ht hb
  obtain ⟨hm,z,hz,⟨_,a⟩,⟨_,b⟩⟩ := rise_extra h₁ h₂ (by rw [sub_add_cancel,← hu,ha]) hb ht hs
  exact low_link h hm hz.covBy (linked_chain a) (linked_chain b)
    (mult_linked h₁) (h ▸ mult_linked h₂) (mult_linked a) (mult_linked b)

private theorem fall_link {e f : Edge (Board S W)} {u v : FlatSlot n}
    (he : e.lo.val = u.lo) (he' : e.hi.val = u.hi)
    (hf : f.lo.val = v.lo) (hf' : f.hi.val = v.hi)
    (hb : backFlat u.hi (u.pos+ey)) (ht : frontFlat u.hi (u.pos+ey))
    (ha : u.start.1 = u.finish.1) (hu : u.finish = u.pos) (hx : v.hi = u.hi)
    (hv : v.finish = v.pos) (hp : v.pos = u.pos+ey-ex) (hs : sites n ⊆ S) :
    1/2 ≤ link e f := by
  have h : e.hi = f.hi := Board.ext (he'.trans (hx.symm.trans hf'.symm))
  have h₁ : Linked e.lo.val u.start e.hi.val (u.pos+ey-ey) := by
    rw [he,he',add_sub_cancel_right,← hu]
    exact u.link
  have h₂ : Linked f.lo.val v.start e.hi.val (u.pos+ey-ex) := by
    rw [h,hf,hf',← hp,← hv]
    exact v.link
  rw [← he'] at ht hb
  obtain ⟨hm,z,hz,⟨_,a⟩,⟨_,b⟩⟩ := fall_extra h₁ h₂ (by rw [add_sub_cancel_right,← hu,ha]) hb ht hs
  exact high_link h hm hz.covBy (linked_chain a) (linked_chain b)
    (mult_linked h₁) (h ▸ mult_linked h₂) (mult_linked a) (mult_linked b)

theorem pair_target (hp : (s,t) ∈ pairs S W) : t.R = Reflection.id :=
  (Slot.step_eq.mp (mem_pairs.mp hp).2).1.symm.trans (mem_pairs.mp hp).1

theorem pair_link (hp : (s,t) ∈ pairs S W) (hs : sites n ⊆ S) :
    1/2 ≤ link s.e t.e := by
  have hr := (mem_pairs.mp hp).1
  have ht := pair_target hp
  have h₁ : (Reflection.id.edge S W s.e).lo.val = s.u.lo := by rw [← hr]; exact s.lo.symm
  have h₂ : (Reflection.id.edge S W s.e).hi.val = s.u.hi := by rw [← hr]; exact s.hi.symm
  have h₃ : (Reflection.id.edge S W t.e).lo.val = t.u.lo := by rw [← ht]; exact t.lo.symm
  have h₄ : (Reflection.id.edge S W t.e).hi.val = t.u.hi := by rw [← ht]; exact t.hi.symm
  have ea := Reflection.id.slot_admits h₁ h₂
  have eb := Reflection.id.slot_admits h₃ h₄
  have half : (1:ℝ)/2 ≤ 1 := by norm_num
  rcases (Slot.step_eq.mp (mem_pairs.mp hp).2).2.1 with h|h
  · cases h with
    | contact _ _ a b =>
      exact half.trans (contact_either (Reflection.id.south_contact h₁ h₂ h₃ h₄ a b))
    | pair _ _ a b c _ _ _ d =>
      have h := Reflection.id.parallel_arms (ParallelArms.south h₁ h₂ h₃ h₄ a d c)
      exact half.trans (parallel_link h (Reflection.id.consecutive
        (h₂.trans (b.symm.trans h₃.symm))) ea eb)
    | corner a b c d k l p =>
      exact rise_link (slot_lo hr).symm (slot_hi hr).symm (slot_lo ht).symm (slot_hi ht).symm
        a b c d k l p hs
  cases h with
  | contact _ _ a b =>
    exact half.trans (contact_either (Reflection.id.west_contact h₁ h₂ h₃ h₄ a b))
  | pair _ _ a b c _ _ _ d =>
    have h := Reflection.id.parallel_arms (ParallelArms.west h₁ h₂ h₃ h₄ a d c)
    exact half.trans (parallel_link h (Reflection.id.consecutive
      (h₄.trans (b.trans h₁.symm))).symm ea eb)
  | corner a b c d k l p =>
    exact fall_link (slot_lo hr).symm (slot_hi hr).symm (slot_lo ht).symm (slot_hi ht).symm
      a b c d k l p hs
end

section
/-! The sharp good-step energy bound and a uniform load bound on all steps. -/

variable {n : ℕ} {W : ASM n} {S : Finset Lattice}
local notation "M" => Edge (Board S W)

private theorem sq_sub_comm (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring

def bill (q : M → ℝ) (p : M × M) : ℝ := link p.1 p.2 * (q p.1 - q p.2)^2

def both (st : Slot S W × Slot S W) : M × M := (st.1.e,st.2.e)

theorem bill_nonneg (q : M → ℝ) (p : M × M) : 0 ≤ bill q p :=
  mul_nonneg (link_nonneg ..) (sq_nonneg _)

theorem bill_total (q : M → ℝ) : (∑ p, bill q p) ≤ 2 * form q := by
  have h := sum_nonneg (s := univ) (fun e (_ : e ∈ (univ : Finset M)) =>
    mul_nonneg (loss_nonneg e) (sq_nonneg (q e)))
  rw [Fintype.sum_prod_type,form]
  simp only [bill]
  linarith only [h]

theorem good_cost (q : M → ℝ) :
    (∑ st ∈ pairs S W with Good st.1, (q st.2.e - q st.1.e)^2) ≤ form q := by
  let A := (pairs S W).filter (fun st => Good st.1)
  have hi : Set.InjOn both (↑A : Set (Slot S W × Slot S W)) := by
    rintro ⟨s,t⟩ hp ⟨a,b⟩ hq he
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact Prod.ext_iff.mpr (h.unique hp (mem_filter.mp hq).1 (congrArg Prod.fst he))
  have hd : Disjoint (A.image both) (A.image (Prod.swap ∘ both)) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨⟨s,t⟩,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨a,b⟩,hb,he⟩ := mem_image.mp hq
    obtain ⟨hp,h⟩ := mem_filter.mp ha
    obtain ⟨hq,g⟩ := mem_filter.mp hb
    exact h.no_reverse g hp hq (congrArg Prod.fst he.symm) (congrArg Prod.snd he.symm)
  have hs := sum_le_sum_of_subset_of_nonneg
    (subset_univ (A.image both ∪ A.image (Prod.swap ∘ both)))
      (fun p _ _ => bill_nonneg q p)
  have ht : Set.InjOn (Prod.swap ∘ both) (↑A : Set (Slot S W × Slot S W)) :=
    fun _ hp _ hq he => hi hp hq (Prod.swap_injective he)
  rw [sum_union hd,sum_image hi,sum_image ht] at hs
  have he (p : M × M) : bill q p.swap = bill q p := by
    simp only [bill,Prod.fst_swap,Prod.snd_swap]
    rw [link_symm,sq_sub_comm]
  simp only [Function.comp_apply,he] at hs
  have hb := hs.trans (bill_total q)
  refine le_trans (b := ∑ st ∈ A, bill q (both st)) ?_ (by linarith only [hb])
  apply sum_le_sum
  rintro ⟨s,t⟩ h
  obtain ⟨hp,ha⟩ := mem_filter.mp h
  simp only [bill,both]
  rw [sq_sub_comm]
  exact le_mul_of_one_le_left (sq_nonneg _) (ha.contact hp).1

theorem all_bills (q : M → ℝ) : (∑ st ∈ pairs S W, bill q (both st)) ≤ 288 * form q := by
  let P : SlotRoute (Slot S W) M := Slot.route Slot.e
  have hz (e : M) : bill q (e,e) = 0 := by simp [bill]
  have hu (s : Slot S W) : 0 ≤ (P.first s).elim 0 (bill q) + (P.second s).elim 0 (bill q) := by
    cases h : s.step with
    | none => simp [P,Slot.route,SlotRoute.first,SlotRoute.second,h]
    | some t =>
      simp only [P,Slot.route,SlotRoute.first,SlotRoute.second,h,Option.map_some,Option.elim_some]
      exact add_nonneg (bill_nonneg ..) (bill_nonneg ..)
  calc
    _ ≤ ∑ s, ((P.first s).elim 0 (bill q) + (P.second s).elim 0 (bill q)) := by
      apply sum_le_sum_of_injOn Prod.fst
      · rintro ⟨s,t⟩ hp ⟨a,b⟩ hq he
        change s = a at he
        subst a
        exact Prod.ext rfl (Option.some.inj ((mem_pairs.mp hp).2.symm.trans (mem_pairs.mp hq).2))
      · exact subset_univ _
      · rintro ⟨s,t⟩ hp
        simp [P,Slot.route,SlotRoute.first,SlotRoute.second,(mem_pairs.mp hp).2,hz,both]
      exact fun s _ _ => hu s
    _ ≤ 144 * (∑ p, bill q p) := by
      rw [SlotRoute.sum_load,Fintype.sum_prod_type]
      simp only [mul_sum]
      apply sum_le_sum
      intro e _
      apply sum_le_sum
      intro f _
      by_cases he : e = f
      · simp [he,hz]
      exact mul_le_mul_of_nonneg_right
        (Slot.load_le Slot.e (fun _ _ _ => .inl rfl) _ _ he) (bill_nonneg ..)
    _ ≤ _ := by linarith only [bill_total q]

theorem all_cost (q : M → ℝ) (hs : sites n ⊆ S) :
    (∑ st ∈ pairs S W, (q st.2.e - q st.1.e)^2) ≤ 576 * form q := by
  refine le_trans (b := 2 * ∑ st ∈ pairs S W, bill q (both st)) ?_
    (by linarith only [all_bills q])
  rw [mul_sum]
  apply sum_le_sum
  rintro ⟨s,t⟩ hp
  simp only [bill,both]
  rw [sq_sub_comm,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [pair_link hp hs])
end

end AlternatingHeight.Heat.Sparse

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Heat.Sparse
open Moves

section
/-! The omitted ends of a plateau path lie on the two first
coordinate lines. Transposition exchanges the two sets of endpoints. -/

namespace Replacement

variable {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W

local notation "T" => Reflection.transpose

private theorem exchange {s : Slots} (hs : s.R = Reflection.id) :
    ∃ t : Slots, t.R = Reflection.id ∧ t.e.lo.val = (T).asm s.e.lo.val ∧
      t.e.hi.val = (T).asm s.e.hi.val ∧ t.u.pos = s.u.pos.swap := by
  obtain ⟨d,k,m,hd,_⟩ := straight_of_linked (slot_linked hs)
  have u := (T).straight m
  let x := (Board.full W).symm ((T).asm s.e.lo.val)
  let y := (Board.full W).symm ((T).asm s.e.hi.val)
  have v : StraightMark x y ((T).start n s.u.finish d k) ((T).dir d) k :=
    ⟨u.pos,u.dir,u.inside,u.change,u.slope⟩
  let e : Marks := Edge.mk v.chain
  have hf : FlatRule e := by
    rw [v.flat_iff (e := e)]
    rcases hd with rfl|rfl
    · exact Or.inr (Or.inr rfl)
    exact Or.inr (Or.inl rfl)
  have hp := slot_mem hs
  rw [Edge.support_eq m] at hp
  have hx : s.u.pos.swap ∈ e.support := by
    rw [Edge.support_eq (e := e) v]
    exact (T).mem_segment_iff.mpr hp
  obtain ⟨t,hr,he,ht⟩ := exists_slot hf hx
  exact ⟨t,hr,by rw [he]; rfl,by rw [he]; rfl,ht⟩

def domain (n : ℕ) (W : ASM n) := univ.filter fun s : Slot (sites n) W =>
  s.R = Reflection.id ∧ s.u.pos.1 ≠ 1

def target (n : ℕ) (W : ASM n) := univ.filter fun s : Slot (sites n) W =>
  s.R = Reflection.id ∧ s.u.pos.2 ≠ 1

private def flipSlot (s : Slots) : Slots :=
  if hs : s.R = Reflection.id then (exchange hs).choose else s

private theorem flip_spec {s : Slots} (hs : s.R = Reflection.id) :
    (flipSlot s).R = Reflection.id ∧ (flipSlot s).e.lo.val = (T).asm s.e.lo.val ∧
      (flipSlot s).e.hi.val = (T).asm s.e.hi.val ∧ (flipSlot s).u.pos = s.u.pos.swap := by
  rw [flipSlot,dite_eq_left hs]
  exact (exchange hs).choose_spec

private theorem card_le (n : ℕ) (W : ASM n) : #(target n W) ≤ #(domain n W) := by
  refine card_le_card_of_injOn flipSlot ?_ ?_
  · intro s hs
    obtain ⟨hr,hp⟩ := (mem_filter.mp hs).2
    obtain ⟨ht,_,_,he⟩ := flip_spec hr
    exact mem_filter.mpr ⟨mem_univ _,ht,by rw [he]; exact hp⟩
  intro s hs t ht he
  have hr := (mem_filter.mp hs).2.1
  have hu := (mem_filter.mp ht).2.1
  obtain ⟨_,h₁,h₂,h₃⟩ := flip_spec hr
  obtain ⟨_,g₁,g₂,g₃⟩ := flip_spec hu
  rw [he] at h₁ h₂ h₃
  have hin : Function.Injective ((T).asm (n := n)) := ((T).matrices n).injective
  refine Slot.ext_pos (Edge.ext ?_ ?_) (hr.trans hu.symm) ?_
  · exact Board.ext (hin (h₁.symm.trans g₁))
  · exact Board.ext (hin (h₂.symm.trans g₂))
  simpa using congrArg Prod.swap (h₃.symm.trans g₃)

theorem fst_inj : Set.InjOn Prod.fst (P : Set (Slots × Slots)) := by
  rintro ⟨s,t⟩ hs ⟨u,v⟩ hu rfl'
  change s = u at rfl'
  subst u
  have h := Option.some.inj ((mem_pairs.mp hs).2.symm.trans (mem_pairs.mp hu).2)
  rw [h]

theorem snd_inj : Set.InjOn Prod.snd (P : Set (Slots × Slots)) := by
  rintro ⟨s,t⟩ hs ⟨u,v⟩ hu rfl'
  change t = v at rfl'
  subst v
  rw [Slot.step_inj s u t (mem_pairs.mp hs).2 (mem_pairs.mp hu).2]

theorem fst_image : (P).image Prod.fst = domain n W := by
  ext s
  constructor
  · intro h
    obtain ⟨⟨t,u⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hr,he⟩ := mem_pairs.mp hp
    exact mem_filter.mpr ⟨mem_univ _,hr,(Slot.step_eq.mp he).2.1.not_last⟩
  intro h
  obtain ⟨hr,ha⟩ := (mem_filter.mp h).2
  obtain ⟨t,ht⟩ := pair_domain hr ha
  exact mem_image.mpr ⟨(s,t),ht,rfl⟩

theorem snd_image : (P).image Prod.snd = target n W := by
  refine eq_of_subset_of_card_le ?_ ((card_le n W).trans ?_)
  · intro s hs
    obtain ⟨⟨t,u⟩,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨hr,he⟩ := mem_pairs.mp hp
    obtain ⟨ha,hs',_⟩ := Slot.step_eq.mp he
    exact mem_filter.mpr ⟨mem_univ _,ha.symm.trans hr,hs'.not_first⟩
  rw [← fst_image, card_image_of_injOn fst_inj,card_image_of_injOn snd_inj]

end Replacement
end

section
/-! Uniformly bounded second length moment per slot, restricted to
marks with at least one site in a compact liquid set. -/

namespace Replacement

variable {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W

def unit (W : ASM n) := Edge.normalizer (sites n) W / (n:ℝ)^2

theorem unit_nonneg (W : ASM n) : 0 ≤ unit W :=
  div_nonneg (Edge.normalizer_pos _ _).le (sq_nonneg _)

def active (n : ℕ) (W : ASM n) := univ.filter fun s : Slot (sites n) W => s.R = Reflection.id

theorem active_le {g : Marks → ℝ} (hg : ∀ e, 0 ≤ g e) :
    ∑ s ∈ active n W, g s.e ≤ ∑ e : Marks, (#e.support:ℝ) * g e := by
  rw [active,sum_filter,slot_sum (fun e _ => g e)]
  refine sum_le_sum fun e _ => ?_
  rw [sum_const,nsmul_eq_mul]
  split
  · exact le_rfl
  exact mul_nonneg (Nat.cast_nonneg _) (hg _)

def charge (K : Set Plane) (e : Marks) :=
  if ∃ p ∈ e.support, meshPoint n p ∈ K then (#e.support:ℝ)^2 else 0

theorem charge_nonneg (K : Set Plane) (e : Marks) : 0 ≤ charge K e := by
  unfold charge
  split <;> positivity

private def atSite (K : Set Plane) (e : Marks) (p : Lattice) :=
  if meshPoint n p ∈ K then (#e.support:ℝ)^3 else 0

private theorem charge_bound (K : Set Plane) (e : Marks) :
    (#e.support:ℝ) * charge K e ≤ ∑ p ∈ e.support, atSite K e p := by
  have hn (p : Lattice) (_ : p ∈ e.support) : 0 ≤ atSite K e p := by
    unfold atSite
    split <;> positivity
  unfold charge
  split
  · next h =>
    obtain ⟨p,hp,hk⟩ := h
    refine le_trans ?_ (single_le_sum hn hp)
    rw [atSite,ite_eq_left hk]
    exact le_of_eq (by ring)
  rw [mul_zero]
  exact sum_nonneg hn

theorem moment {K : Set Plane} (hk : IsCompact K) (hd : K ⊆ liquid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ W : ASM n,
      unit W * ∑ s ∈ active n W, charge K s.e ≤ C := by
  obtain ⟨A,D,c,_,hD,_,ht⟩ := (IsCompact_runs hk
    (fun _ hz => SmoothGrid.liquid_regular (hd hz))).interior hk (fun _ hz => (hd hz).1)
  let C := 8 * Edge.budgetCost A (2+3) D c
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Edge.budgetCost_nonneg _ _ hD.le _)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with n hn hn'
  intro W
  refine (mul_le_mul_of_nonneg_left ((active_le (charge_nonneg K)).trans
    (sum_le_sum fun e _ => charge_bound K e)) (unit_nonneg W)).trans ?_
  rw [MassLaw.by_site,unit,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_sum]
  have ha : (∑ _p ∈ sites n, C) ≤ C * (n:ℝ)^2 := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Outer.card_sites_le _) hC
  apply le_trans _ ha
  refine sum_le_sum fun p _ => ?_
  rw [Edge.normalizer,← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card]
  by_cases hp : meshPoint n p ∈ K
  · refine le_trans ?_ (MassLaw.moment_bound ((hn p hp).2 W) 3)
    refine expect_le_expect fun x _ => sum_le_sum fun e _ => ?_
    rw [atSite,ite_eq_left hp]
    split <;> simp [show (0:ℝ) ≤ (#e.support:ℝ)^3 by positivity]
  simp [atSite,hp,hC]

end Replacement
end

section
/-! Summation by parts along the partial injection of slots. The spatial
test eliminates both endpoint sets before Cauchy–Schwarz. -/

namespace Replacement

variable {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W

variable {f h : Plane → ℝ}

def Away (n : ℕ) (h : Plane → ℝ) :=
  ∀ p : Lattice, h (meshPoint n p) ≠ 0 → p.1 ≠ 1 ∧ p.2 ≠ 1

theorem away_eventually (hh : Effective.Test liquid h) :
    ∀ᶠ n : ℕ in atTop, Away n h := by
  obtain ⟨a,ha,hk⟩ := Tension.compact_margin hh.2.1 (fun _ hx => (hh.2.2 hx).1)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat 1).eventually_lt_const ha] with n hn
  intro p hp
  have hm := hk _ (subset_tsupport h hp)
  have h₁ : a ≤ (p.1:ℝ)/n := hm.trans (min_le_of_left_le (min_le_left ..))
  have h₂ : a ≤ (p.2:ℝ)/n := hm.trans (min_le_of_right_le (min_le_left ..))
  constructor
  · intro he
    rw [he,Int.cast_one] at h₁
    exact hn.not_ge h₁
  intro he
  rw [he,Int.cast_one] at h₂
  exact hn.not_ge h₂

theorem balance (hh : Away n h) (b : Slots → ℝ) :
    ∑ st ∈ P, atSlot h st.1 * b st.1 = ∑ st ∈ P, atSlot h st.2 * b st.2 := by
  let g (s : Slots) := atSlot h s * b s
  have h₁ : ∑ s ∈ domain n W, g s = ∑ s ∈ active n W, g s := by
    apply sum_subset (fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩)
    intro s hs ht
    by_cases h0 : atSlot h s = 0
    · exact mul_eq_zero_of_left h0 _
    exact (ht (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,(hh _ h0).1⟩)).elim
  have h₂ : ∑ s ∈ target n W, g s = ∑ s ∈ active n W, g s := by
    apply sum_subset (fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩)
    intro s hs ht
    by_cases h0 : atSlot h s = 0
    · exact mul_eq_zero_of_left h0 _
    exact (ht (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,(hh _ h0).2⟩)).elim
  rw [← fst_image,sum_image fst_inj] at h₁
  rw [← snd_image,sum_image snd_inj] at h₂
  exact h₁.trans h₂.symm

def delta (h : Plane → ℝ) (st : Slots × Slots) :=
  (n:ℝ) * (atSlot h st.1 - atSlot h st.2)

def movement (W : ASM n) (h : Plane → ℝ) :=
  unit W * ∑ st ∈ pairs (sites n) W, (delta h st)^2

def discrepancy (f : Plane → ℝ) (q : Slots → ℝ) :=
  unit W * ∑ s ∈ active n W, (q s - atSlot f s)^2

theorem flow_eq (hn : 0 < n) (hh : Away n h) (f : Plane → ℝ) (q : Slots → ℝ) :
    flow h q - flow h (atSlot f : Slots → ℝ) =
      unit W * ∑ st ∈ P, delta h st * (q st.2 - atSlot f st.2) := by
  let b (s : Slots) := q s - atSlot f s
  have he : ∑ st ∈ P, atSlot h st.1 * (b st.2 - b st.1) =
      ∑ st ∈ P, (atSlot h st.1 - atSlot h st.2) * b st.2 := by
    simp only [mul_sub,sub_mul,sum_sub_distrib,balance hh b]
  trans Edge.normalizer (sites n) W / n * ∑ st ∈ P, atSlot h st.1 * (b st.2 - b st.1)
  · rw [flow,flow,← mul_sub,← sum_sub_distrib,mul_sum,mul_sum]
    refine sum_congr rfl fun st _ => ?_
    dsimp [b]
    ring
  rw [he,mul_sum,mul_sum]
  refine sum_congr rfl fun st _ => ?_
  dsimp only [unit,delta,b]
  field_simp

theorem discrepancy_nonneg (f : Plane → ℝ) (q : Slots → ℝ) : 0 ≤ discrepancy f q :=
  mul_nonneg (unit_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem flow_sq (hn : 0 < n) (hh : Away n h) (f : Plane → ℝ) (q : Slots → ℝ) :
    (flow h q - flow h (atSlot f : Slots → ℝ))^2 ≤ movement W h * discrepancy f q := by
  rw [flow_eq hn hh,mul_pow,movement,discrepancy,mul_mul_mul_comm (unit W),← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (sum_mul_sq_le_sq_mul_sq P (delta h)
    (fun st => q st.2 - atSlot f st.2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hs : target n W ⊆ active n W := fun s h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have ha := sum_le_sum_of_subset_of_nonneg (f := fun s => (q s - atSlot f s)^2)
    hs (fun _ _ _ => sq_nonneg _)
  rw [← snd_image,sum_image snd_inj] at ha
  exact ha

end Replacement
end

section
/-! The position of the successor is at unit distance from a point
of the source mark. This bounds the change of a smooth test. -/

namespace Replacement

variable {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W

open Metric

variable {f h : Plane → ℝ} {ρ L : ℝ}

theorem delta_bound (hn : 0 < n) (hρ : 1/(n:ℝ) ≤ ρ)
    (hh : Effective.Regular h L) {s t : Slots} (hp : (s,t) ∈ P) :
    (delta h (s,t))^2 ≤ (2*L)^2 * charge (cthickening ρ (tsupport h)) s.e := by
  obtain ⟨p,hm,ht⟩ := pair_near hp
  have h₁ := slot_mem (mem_pairs.mp hp).1
  have hx := Edge.mesh_range hn (Edge.small_diam h₁ hm).mem
  have hy := Edge.mesh_range hn ht
  rw [Nat.cast_one] at hy
  have hz : dist (meshPoint n s.u.pos) (meshPoint n t.u.pos) * n ≤ 2*(#s.e.support:ℝ) := by
    have h₀ : 1 ≤ (#s.e.support:ℝ) := by exact_mod_cast s.e.support_pos
    refine (mul_le_mul_of_nonneg_right (dist_triangle _ (meshPoint n p) _) (Nat.cast_nonneg n)).trans ?_
    rw [add_mul]
    linarith only [hx,hy,h₀]
  unfold charge
  split
  · rw [← mul_pow,sq_le_sq,abs_of_nonneg (by have := hh.pos; positivity : 0 ≤ 2*L*(#s.e.support:ℝ))]
    dsimp only [delta,atSlot]
    rw [abs_mul,Nat.abs_cast]
    apply (mul_le_mul_of_nonneg_left (hh.lip _ _) (Nat.cast_nonneg n)).trans
    rw [← dist_eq_norm]
    exact (show (n:ℝ) * (L * dist (meshPoint n s.u.pos) (meshPoint n t.u.pos)) =
      L * (dist (meshPoint n s.u.pos) (meshPoint n t.u.pos) * n) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hz hh.pos).trans_eq (by ring))
  next he =>
    have hs : h (meshPoint n s.u.pos) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun a => he ⟨_,h₁,self_subset_cthickening _ a⟩)
    have hu : h (meshPoint n t.u.pos) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro a
      exact he ⟨p,hm,mem_cthickening_of_dist_le _ _ _ _ a
        (((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr hy).trans hρ)⟩
    simp [delta,atSlot,hs,hu]

theorem movement_bound (hh : Effective.Test liquid h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, movement W h ≤ D := by
  obtain ⟨L,hL⟩ := hh.regular
  have hk : IsCompact (tsupport h) := hh.2.1
  obtain ⟨ρ,hρ,hK⟩ := hk.exists_cthickening_subset_open open_liquid hh.2.2
  let K := cthickening ρ (tsupport h)
  obtain ⟨C,hC,hc⟩ := moment hk.cthickening hK
  refine ⟨(2*L)^2*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually_lt_const hρ,hc] with n hn hd ht
  intro W
  have hs : domain n W ⊆ active n W := fun s h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun s => charge K s.e)
    hs (fun _ _ _ => charge_nonneg ..)
  rw [← fst_image,sum_image fst_inj] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht W) (sq_nonneg _))
  rw [movement,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    (unit_nonneg W)
  rw [mul_sum]
  exact sum_le_sum fun _ hp => delta_bound hn hd.le hL hp

end Replacement
end

section
/-! A sampled label differs from its value at the slot by a
vanishing length error. Remaining mass is controlled by the minimum
multiplicity of the actual rank. -/

namespace Replacement

variable {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W

variable {R : Rank (Board (sites n) W)} {δ L : ℝ} {f : Plane → ℝ}

theorem sample_error (hn : 0 < n) (hr : Edge.LocalRule R) (hf : Effective.Test liquid f)
    (hL : Effective.Regular f L) {s : Slots} (hs : s ∈ active n W) :
    (Edge.sampled R f s.e - atSlot f s)^2 ≤ (L/(n:ℝ))^2 * charge (tsupport f) s.e := by
  have hp := slot_mem (mem_filter.mp hs).2
  unfold charge
  split
  · rw [← mul_pow]
    exact sq_le_sq.mpr ((hr.sample_diff hn hL hp).trans
      ((show L * (#s.e.support / (n:ℝ)) = L / n * #s.e.support by ring).trans_le
        (le_abs_self _)))
  next he =>
    have h₁ : Edge.sampled R f s.e = 0 :=
      Classical.byContradiction fun h => he (hr.sample_support ⟨hf.1,hf.2.1,Set.Subset.rfl⟩ h)
    have h₂ : atSlot f s = 0 := image_eq_zero_of_notMem_tsupport (f := f) fun h => he ⟨_,hp,h⟩
    simp [h₁,h₂]

theorem slot_mass (hd : 0 < δ) (hr : Edge.Bulk R δ) (q : Marks → ℝ) :
    unit W * (∑ s ∈ active n W, (q s.e)^2) ≤ (1/δ) * pair (Edge.scaledMass R) q q := by
  apply (mul_le_mul_of_nonneg_left
    (active_le (g := fun e => (q e)^2) (fun _ => sq_nonneg _)) (unit_nonneg W)).trans
  rw [pair,mul_sum,mul_sum]
  refine sum_le_sum fun e _ => ?_
  have he : 1 ≤ 1 / δ * R.graph.mult e := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hd,one_mul]
    exact hr.lower e
  change _ ≤ (1 / δ) * (unit W * (R.graph.mult e * R.graph.len e) * (q e * q e))
  rw [hr.len]
  exact (le_mul_of_one_le_left (mul_nonneg (unit_nonneg W)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) he).trans_eq (by ring)

theorem discrepancy_bound (hn : 0 < n) (hd : 0 < δ) (hr : Edge.Bulk R δ)
    (hf : Effective.Test liquid f) (hL : Effective.Regular f L) (q : Marks → ℝ)
    {C : ℝ} (hc : unit W * ∑ s ∈ active n W, charge (tsupport f) s.e ≤ C) :
    discrepancy f (fun s : Slots => q s.e) ≤
      2 * (1/δ * pair (Edge.scaledMass R) (q-Edge.sampled R f) (q-Edge.sampled R f) +
      (L/(n:ℝ))^2 * C) := by
  have hx (s : Slots) (hs : s ∈ active n W) :
      (q s.e-atSlot f s)^2 ≤ 2 * (((q-Edge.sampled R f) s.e)^2 +
        (L/(n:ℝ))^2 * charge (tsupport f) s.e) := by
    rw [Pi.sub_apply]
    have hb := sample_error hn hr.toLocalRule hf hL hs
    nlinarith only [hb,sq_nonneg (q s.e + atSlot f s - 2 * Edge.sampled R f s.e)]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hx) (unit_nonneg W)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,mul_left_comm,mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add (slot_mass hd hr _) ?_) (by norm_num)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

end Replacement
end

end AlternatingHeight.Heat.Sparse
