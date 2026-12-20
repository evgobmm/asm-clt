module

public import ASMCLT.Heat.ParallelArms
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! At a paired site the two disjoint plateau moves admit a second diamond:
one can append the paired site to either arm after the other arm moves. -/

section

variable {V : Type} [DistribLattice V] {x v w y z : V}

structure Corner (x v w : V) : Prop where
  meet_eq : v ⊓ w = x
  extra : ∃ z, v ⊔ w ⋖ z ∧ ChainBetween v z ∧ ChainBetween w z

private theorem chain_append (h : ChainBetween v y) (hs : y ⋖ z)
    (hc : ∀ t, v ≤ t → t ≤ z → t ≤ y ∨ y ≤ t) : ChainBetween v z := by
  have alt (t : V) (hv : v ≤ t) (hz : t ≤ z) : t ≤ y ∨ t = z := by
    rcases hc t hv hz with ht|ht
    · exact Or.inl ht
    rcases ht.eq_or_lt with rfl|ht
    · exact Or.inl le_rfl
    exact Or.inr (hz.eq_or_lt.resolve_right (hs.2 ht))
  refine ⟨h.1.trans hs.lt,?_⟩
  intro a b ha ha' hb hb'
  rcases alt a ha ha' with h₁|rfl
  · rcases alt b hb hb' with h₂|rfl
    · exact h.2 ha h₁ hb h₂
    exact Or.inl ha'
  exact Or.inr hb'

theorem Corner.of_cover (hv : ChainBetween x v) (hw : ChainBetween x w)
    (hm : v ⊓ w = x) (hs : v ⊔ w ⋖ z)
    (hc : ∀ t, x ≤ t → t ≤ z → t ≤ v ⊔ w ∨ v ⊔ w ≤ t) : Corner x v w := by
  have hl : ¬v ≤ w := fun h => hv.1.ne (hm.symm.trans (inf_eq_left.mpr h))
  have hr : ¬w ≤ v := fun h => hw.1.ne (hm.symm.trans (inf_eq_right.mpr h))
  have a := hw.join hv.1.le hr
  rw [sup_comm] at a
  exact ⟨hm,z,hs,chain_append a hs (fun t ht => hc t (hv.1.le.trans ht)),
    chain_append (hv.join hw.1.le hl) hs (fun t ht => hc t (hw.1.le.trans ht))⟩

theorem Corner.of_cover_dual (hv : ChainBetween v x) (hw : ChainBetween w x)
    (hm : v ⊔ w = x) (hs : z ⋖ v ⊓ w)
    (hc : ∀ t, t ≤ x → z ≤ t → v ⊓ w ≤ t ∨ t ≤ v ⊓ w) : Corner (V := Vᵒᵈ) x v w :=
  Corner.of_cover (V := Vᵒᵈ) (z := z) hv.dual hw.dual hm
    ⟨hs.lt,fun {_} h g => hs.2 g h⟩ hc

theorem Corner.diamond (hv : ChainBetween x v) (hw : ChainBetween x w)
    (hm : v ⊓ w = x) (a : ChainBetween v z) (b : ChainBetween w z) :
    ChainDiamond x v z w := by
  refine ⟨⟨hv,a⟩,⟨hw,b⟩,?_,Or.inr hm⟩
  intro h
  rcases h.2 hv.1.le a.1.le hw.1.le b.1.le with hl|hr
  · exact hv.1.ne (hm.symm.trans (inf_eq_left.mpr hl))
  exact hw.1.ne (hm.symm.trans (inf_eq_right.mpr hr))

end

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x v w z : Board S W}
    {s a b p : Lattice}

private theorem force_up (h : Linked x.val p v.val a) (hle : x ≤ z)
    (hp : table x.val p < table z.val p) : v ≤ z := by
  intro q hq
  rw [h.change q hq]
  split
  · next hm =>
    obtain ⟨_,ha,he⟩ := mem_filter.mp hm
    have := ordered z.val ha
    omega
  simpa using hle q hq

private theorem force_down (h : Linked v.val a x.val p) (hle : z ≤ x)
    (hp : table z.val p < table x.val p) : z ≤ v := by
  intro q hq
  have ht := h.change q hq
  rw [h.same] at ht
  split at ht
  · next hm =>
    obtain ⟨_,ha,he⟩ := mem_filter.mp hm
    have := ordered z.val ha
    omega
  have := hle q hq
  omega

private theorem up_jump (h : Linked x.val p v.val a) :
    table v.val p = table x.val p + 1 := by
  have hp := Moves.subset h.up.1
  rw [h.change _ hp,ite_eq_left (show p ∈ reach x.val p from mem_filter.mpr ⟨hp,le_rfl,rfl⟩)]

private theorem down_jump (h : Linked v.val a x.val p) :
    table x.val p = table v.val p + 1 := by
  have hp := Moves.subset h.down.1
  rw [h.change _ hp,h.same,ite_eq_left (show p ∈ past x.val p from mem_filter.mpr ⟨hp,le_rfl,rfl⟩)]

theorem rise_corner (h : Linked x.val (s+ex) v.val a)
    (k : Linked x.val (s+ey) w.val b) (ha : a.2 = (s+ex).2)
    (hb : backFlat x.val s) (hf : frontFlat x.val s) (hs : s ∈ S) :
    Corner x v w := by
  have hi : s ∈ sites n := by
    have := interior.mp h.up.1
    have := interior.mp k.up.1
    simp only [interior,ex,ey,Prod.fst_add,Prod.snd_add] at *
    omega
  have hm : v ⊓ w = x := by
    apply Board.eq_of_table
    intro q hq
    rw [Board.table_inf v w hq,h.change q hq,k.change q hq]
    split_ifs with hu ht
    · rw [h.same] at hu
      have := (mem_filter.mp hu).2.1
      have := (mem_filter.mp ht).2.1
      simp only [Prod.le_def,ex,ey,Prod.snd_add] at *
      omega
    all_goals omega
  have hq := Moves.subset hi
  have he : table (v ⊔ w).val s = table x.val s := by
    have hn : s ∉ reach x.val (s+ex) := by simp [reach,Prod.le_def,ex]
    have hn' : s ∉ reach x.val (s+ey) := by simp [reach,Prod.le_def,ey]
    rw [Board.table_sup v w hq,h.change _ hq,k.change _ hq,
      ite_eq_right hn,ite_eq_right hn',max_self,add_zero]
  have hv := linked_chain h
  have hw := linked_chain k
  have hx : x ≤ v ⊔ w := hv.1.le.trans le_sup_left
  have hp : s ∈ pits (v ⊔ w).val := by
    obtain ⟨hr,ht,hu,hz⟩ := neighbors hi
    refine mem_filter.mpr ⟨hi,⟨?_,?_⟩,?_,?_⟩
    · have := hx _ hr
      have := hb.1
      have := (steps (v ⊔ w).val (s-ex)).1
      rw [sub_add_cancel] at this
      omega
    · have := hx _ ht
      have := hb.2
      have := (steps (v ⊔ w).val (s-ey)).2.2.1
      rw [sub_add_cancel] at this
      omega
    · rw [he,Board.table_sup _ _ hu,up_jump h,hf.1]
      omega
    rw [he,Board.table_sup _ _ hz,up_jump k,hf.2]
    omega
  obtain ⟨z,c,g⟩ := free_rise (x := v ⊔ w) (pit_rise hp)
    (by rw [pit_reach hp]; exact singleton_subset_iff.mpr hs)
  have hz : Single (v ⊔ w) z s := by
    refine ⟨hi,fun q hq => ?_⟩
    rw [g.change q hq,pit_reach hp]
    simp
  apply Corner.of_cover hv hw hm hz.covBy
  intro t hxt htz
  by_cases ht : table t.val s ≤ table x.val s
  · left
    intro q hq
    by_cases hqs : q = s
    · subst q; exact ht.trans_eq he.symm
    have := htz q hq
    rw [hz.change q hq,ite_eq_right hqs,add_zero] at this
    exact this
  have := steps t.val s
  obtain ⟨h₁,h₂⟩ := hf
  exact Or.inr (sup_le (force_up h hxt (by omega)) (force_up k hxt (by omega)))

private theorem exists_drop (hp : Fall x.val s) (hs : s ∈ S)
    (h₁ : table x.val (s-ex) < table x.val s)
    (h₂ : table x.val (s-ey) < table x.val s) : ∃ z, Single z x s := by
  have hi := hp.1
  have hq := Moves.subset hi
  have heq : past x.val s = {s} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨_,hle,hv⟩ := mem_filter.mp h
      have hn : ¬ p ≤ s-ex := fun ht => h₁.not_ge (hv.ge.trans (ordered _ ht))
      have hn' : ¬ p ≤ s-ey := fun ht => h₂.not_ge (hv.ge.trans (ordered _ ht))
      simp only [Prod.le_def,ex,ey,Prod.fst_sub,Prod.snd_sub] at hle hn hn'
      exact Prod.ext (by omega) (by omega)
    rintro rfl
    exact mem_filter.mpr ⟨hq,le_rfl,rfl⟩
  obtain ⟨z,c,g⟩ := free_fall (y := x) hp
    (by rw [heq]; exact singleton_subset_iff.mpr hs)
  refine ⟨z,hi,fun q hq => ?_⟩
  rw [g.change q hq,g.same,heq]
  simp

theorem fall_corner (h : Linked v.val a x.val (s-ey))
    (k : Linked w.val b x.val (s-ex)) (ha : a.1 = (s-ey).1)
    (hb : backFlat x.val s) (hf : frontFlat x.val s) (hs : s ∈ S) :
    Corner (V := (Board S W)ᵒᵈ) x v w := by
  have hi : s ∈ sites n := by
    have := interior.mp h.down.1
    have := interior.mp k.down.1
    simp only [interior,ex,ey,Prod.fst_sub,Prod.snd_sub] at *
    omega
  have hm : v ⊔ w = x := by
    apply Board.eq_of_table
    intro q hq
    have hu := h.change q hq
    have ht := k.change q hq
    rw [k.same] at ht
    rw [Board.table_sup v w hq]
    split at hu <;> split at ht
    · next hp hq =>
      have := (mem_filter.mp hp).2.1
      have := (mem_filter.mp hq).2.1
      simp only [Prod.le_def,ex,ey,Prod.fst_sub] at *
      omega
    all_goals omega
  have hq := Moves.subset hi
  have he : table (v ⊓ w).val s = table x.val s := by
    have hn : s ∉ past x.val (s-ey) := by simp [past,Prod.le_def,ey]
    have hn' : s ∉ past x.val (s-ex) := by simp [past,Prod.le_def,ex]
    have hu := h.change _ hq
    have ht := k.change _ hq
    rw [h.same,ite_eq_right hn,add_zero] at hu
    rw [k.same,ite_eq_right hn',add_zero] at ht
    rw [Board.table_inf v w hq,← hu,← ht,min_self]
  have hv := linked_chain h
  have hw := linked_chain k
  have hx : v ⊓ w ≤ x := inf_le_left.trans hv.1.le
  obtain ⟨hr,ht,hu,hz⟩ := neighbors hi
  have h₁ : table (v ⊓ w).val (s-ex) < table (v ⊓ w).val s := by
    rw [Board.table_inf _ _ hr,he]
    have := down_jump k
    have := hb.1
    omega
  have h₂ : table (v ⊓ w).val (s-ey) < table (v ⊓ w).val s := by
    rw [Board.table_inf _ _ ht,he]
    have := down_jump h
    have := hb.2
    omega
  have hp : Fall (v ⊓ w).val s := by
    refine ⟨hi,⟨?_,?_⟩,fun h => h₁.ne h.1⟩
    · have := hx _ hu
      have := hf.1
      have := (steps (v ⊓ w).val s).1
      omega
    have := hx _ hz
    have := hf.2
    have := (steps (v ⊓ w).val s).2.2.1
    omega
  obtain ⟨z,hu⟩ := exists_drop hp hs h₁ h₂
  refine Corner.of_cover_dual hv hw hm hu.covBy ?_
  intro t hxt htz
  by_cases hg : table x.val s ≤ table t.val s
  · left
    intro q hq
    by_cases hqs : q = s
    · subst q; exact he.trans_le hg
    rw [hu.change q hq,ite_eq_right hqs,add_zero]
    exact htz q hq
  have := (steps t.val (s-ey)).2.2.1
  rw [sub_add_cancel] at this
  have hle := (steps t.val (s-ex)).1
  rw [sub_add_cancel] at hle
  obtain ⟨he₁,he₂⟩ := hb
  exact Or.inr (le_inf (force_down h hxt (by omega)) (force_down k hxt (by omega)))
end

section
/-! Quantitative links at the third slot step, in every physical orientation. -/

section

variable {V U : Type} [DistribLattice V] [DistribLattice U]
    {x v w : V} {e f : Edge V}

private theorem Corner.pull (E : V ≃o U) (h : Corner (E x) (E v) (E w)) : Corner x v w := by
  have chain {a b : V} (g : ChainBetween (E a) (E b)) : ChainBetween a b := by
    refine ⟨E.lt_iff_lt.mp g.1,?_⟩
    intro c d ha hb hc hd
    exact (g.2 (E.monotone ha) (E.monotone hb) (E.monotone hc)
      (E.monotone hd)).imp E.le_iff_le.mp E.le_iff_le.mp
  obtain ⟨z,hz,a,b⟩ := h.extra
  obtain ⟨z,rfl⟩ := E.surjective z
  rw [← E.map_sup,apply_covBy_apply_iff] at hz
  exact ⟨E.injective ((E.map_inf v w).trans h.meet_eq),z,hz,chain a,chain b⟩

def CornerEdges (e f : Edge V) : Prop :=
  (e.lo = f.lo ∧ Corner e.lo e.hi f.hi) ∨
  (e.hi = f.hi ∧ Corner (V := Vᵒᵈ) e.hi e.lo f.lo)

variable [Fintype V] (R : Rank V) {i : Diagram V}

omit [Fintype V] in
private theorem corner_product (hr : ∀ a b, 1 ≤ R.copies a b)
    {z : V} {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hv : R.dist x v = a) (hw : R.dist w z = b + 1) :
    R.r x v * R.r w z ≤ 2 * (a * b) := by
  have hx : 0 < R.dist x v := by linarith
  have hz : 0 < R.dist w z := by linarith
  have h₁ : R.r x v ≤ R.dist x v := div_le_self hx.le (hr x v)
  have h₂ : R.r w z ≤ R.dist w z := div_le_self hz.le (hr w z)
  apply (mul_le_mul h₁ h₂ (div_pos hz (R.copies_pos w z)).le hx.le).trans
  rw [hv,hw,mul_add,mul_one]
  nlinarith

private theorem corner_length (h : x < v) : 1 ≤ R.dist x v := by
  obtain ⟨z,hz,hv⟩ := exists_covBy_le_of_lt h
  rw [Rank.dist,← R.step hz]
  exact sub_le_sub (R.mono.monotone hv) le_rfl

private theorem half_link {i j : Diagram V} (hne : e ≠ f)
    (h : e.lo = f.lo ∨ e.hi = f.hi) (c : R.Cancels e f j) (hij : i ≠ j)
    (a : Rank.Opposed e f i)
    (hd : R.denom i ≤ 2 * (R.dist e.lo e.hi * R.dist f.lo f.hi)) :
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  apply le_trans _ (R.extra_link hne h c hij a)
  rw [le_div_iff₀ (R.denom_pos i)]
  change _ ≤ R.dist e.lo e.hi * R.dist f.lo f.hi
  linarith

private theorem low_link (hr : ∀ a b, 1 ≤ R.copies a b)
    (h : e.lo = f.lo) (hk : Corner e.lo e.hi f.hi) :
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  obtain ⟨hm,z,hz,a,b⟩ := hk
  have hf := f.chain
  rw [← h] at hf
  have d := Corner.diamond e.chain hf hm a b
  have hne : e ≠ f := fun t => d.ne (congrArg Edge.hi t)
  obtain ⟨j,c,hj⟩ := R.fork hne h
  obtain ⟨i,k,_,hi,hd⟩ := R.diamond_pair d (e := e) (f := f)
    (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨h.symm,rfl⟩)
  have hij : i ≠ j := by
    rintro rfl
    exact hz.lt.ne (hj.symm.trans hi)
  apply half_link R hne (Or.inl h) c hij k
  have he := corner_length R e.lt
  have ht := corner_length R hf.1
  have hu := R.modular e.hi f.hi
  rw [hm] at hu
  have hs := R.step hz
  rw [hd,← h]
  apply max_le
  · exact corner_product R hr he ht rfl (by unfold Rank.dist; linarith)
  rw [mul_comm (R.dist e.lo e.hi)]
  exact corner_product R hr ht he rfl (by unfold Rank.dist; linarith)

private theorem high_link (hr : ∀ a b, 1 ≤ R.copies a b)
    (h : e.hi = f.hi) (hk : Corner (V := Vᵒᵈ) e.hi e.lo f.lo) :
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  obtain ⟨hm,z,hz,a,b⟩ := hk
  have hf := f.chain
  rw [← h] at hf
  have d : ChainDiamond (V := V) z e.lo e.hi f.lo :=
    (Corner.diamond e.chain.dual hf.dual hm a b).dual
  have hne : e ≠ f := fun t => d.ne (congrArg Edge.lo t)
  obtain ⟨j,c,hj⟩ := R.cofork hne h
  obtain ⟨i,k,hi,_,hd⟩ := R.diamond_pair d (e := e) (f := f)
    (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,h.symm⟩)
  have hij : i ≠ j := by
    rintro rfl
    exact hz.lt.ne (hj.symm.trans hi)
  apply half_link R hne (Or.inr h) c hij k
  have he := corner_length R e.lt
  have ht := corner_length R hf.1
  have hu := R.modular e.lo f.lo
  change e.lo ⊔ f.lo = e.hi at hm
  rw [hm] at hu
  have hs := R.step (show OrderDual.ofDual z ⋖ e.lo ⊓ f.lo from ⟨hz.lt,fun {_} g k => hz.2 k g⟩)
  change R.val (e.lo ⊓ f.lo) - R.val z = 1 at hs
  rw [hd,← h]
  apply max_le
  · rw [mul_comm (R.r z e.lo)]
    exact corner_product R hr he ht rfl (by unfold Rank.dist; linarith)
  rw [mul_comm (R.r z f.lo),mul_comm (R.dist e.lo e.hi)]
  exact corner_product R hr ht he rfl (by unfold Rank.dist; linarith)

theorem CornerEdges.link (h : CornerEdges e f) (hr : ∀ a b, 1 ≤ R.copies a b) :
    1/2 ≤ R.graph.link R.z R.coeff e f :=
  h.elim (fun h => low_link R hr h.1 h.2) (fun h => high_link R hr h.1 h.2)

end

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {e f : Edge (Board S W)}
    {u v : FlatSlot n} {s a b : Lattice}

theorem CornerEdges.unit_link (h : CornerEdges e f) :
    let R := Board.rank S W
    1/2 ≤ R.graph.link R.z R.coeff e f :=
  h.link (Board.rank S W) (by
    intro x y
    change 1 ≤ if Board.area y - Board.area x ≤ 1 then (2 : ℝ) else 1
    split <;> norm_num)

namespace Reflection

variable (P : Reflection)

theorem corner_edges (h : CornerEdges (P.edge S W e) (P.edge S W f)) :
    CornerEdges e f := by
  have ht (x y : Board S W) := P.lower_le_upper (x := x) (y := y)
  cases hn : P.neg
  · simp only [CornerEdges,edge_lo,edge_hi,lower,upper,hn,Bool.false_eq_true,ite_false] at h ht
    let E : Board S W ≃o Board (P.free n S) (P.asm W) :=
      ⟨P.board S W,fun {x y} => ht x y⟩
    rcases h with ⟨h,c⟩|⟨h,c⟩
    · exact .inl ⟨E.injective h,Corner.pull E c⟩
    exact .inr ⟨E.injective h,Corner.pull E.dual c⟩
  simp only [CornerEdges,edge_lo,edge_hi,lower,upper,hn,ite_true] at h ht
  let E : (Board S W)ᵒᵈ ≃o Board (P.free n S) (P.asm W) :=
    ⟨P.board S W,fun {x y} => ht y x⟩
  rcases h with ⟨h,c⟩|⟨h,c⟩
  · exact .inr ⟨E.injective h,Corner.pull E c⟩
  exact .inl ⟨E.injective h,Corner.pull E.dual c⟩

theorem rise_corner_link (he : Linked (P.edge S W e).lo.val (s+ex) (P.edge S W e).hi.val a)
    (hf : Linked (P.edge S W f).lo.val (s+ey) (P.edge S W f).hi.val b)
    (hx : (P.edge S W e).lo.val = (P.edge S W f).lo.val)
    (ha : a.2 = (s+ex).2) (hb : backFlat (P.edge S W e).lo.val s)
    (ht : frontFlat (P.edge S W e).lo.val s) (hs : s ∈ P.free n S) :
    let R := Board.rank S W
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  rw [← hx] at hf
  exact (P.corner_edges (e := e) (f := f)
    (.inl ⟨Board.ext hx,rise_corner he hf ha hb ht hs⟩)).unit_link

theorem fall_corner_link (he : Linked (P.edge S W e).lo.val a (P.edge S W e).hi.val (s-ey))
    (hf : Linked (P.edge S W f).lo.val b (P.edge S W f).hi.val (s-ex))
    (hx : (P.edge S W e).hi.val = (P.edge S W f).hi.val)
    (ha : a.1 = (s-ey).1) (hb : backFlat (P.edge S W e).hi.val s)
    (ht : frontFlat (P.edge S W e).hi.val s) (hs : s ∈ P.free n S) :
    let R := Board.rank S W
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  rw [← hx] at hf
  exact (P.corner_edges (e := e) (f := f)
    (.inr ⟨Board.ext hx,fall_corner he hf ha hb ht hs⟩)).unit_link

theorem south_corner_link
    (he : (P.edge S W e).lo.val = u.lo) (he' : (P.edge S W e).hi.val = u.hi)
    (hf : (P.edge S W f).lo.val = v.lo) (hf' : (P.edge S W f).hi.val = v.hi)
    (ht : frontFlat u.lo (u.pos-ex)) (hb : backFlat u.lo (u.pos-ex))
    (ha : u.start.2 = u.finish.2) (hu : u.start = u.pos) (hx : v.lo = u.lo)
    (hv : v.start = v.pos) (hp : v.pos = u.pos-ex+ey) (hs : u.pos-ex ∈ P.free n S) :
    let R := Board.rank S W
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  apply P.rise_corner_link (s := u.pos-ex) (a := u.finish) (b := v.finish)
  · rw [he,he',sub_add_cancel,← hu]
    exact u.link
  · rw [hf,hf',← hp,← hv]
    exact v.link
  · exact he.trans (hx.symm.trans hf.symm)
  · rw [sub_add_cancel,← hu,ha]
  · rw [he]
    exact hb
  · rw [he]
    exact ht
  exact hs

theorem west_corner_link
    (he : (P.edge S W e).lo.val = u.lo) (he' : (P.edge S W e).hi.val = u.hi)
    (hf : (P.edge S W f).lo.val = v.lo) (hf' : (P.edge S W f).hi.val = v.hi)
    (hb : backFlat u.hi (u.pos+ey)) (ht : frontFlat u.hi (u.pos+ey))
    (ha : u.start.1 = u.finish.1) (hu : u.finish = u.pos) (hx : v.hi = u.hi)
    (hv : v.finish = v.pos) (hp : v.pos = u.pos+ey-ex) (hs : u.pos+ey ∈ P.free n S) :
    let R := Board.rank S W
    1/2 ≤ R.graph.link R.z R.coeff e f := by
  apply P.fall_corner_link (s := u.pos+ey) (a := u.start) (b := v.start)
  · rw [he,he',add_sub_cancel_right,← hu]
    exact u.link
  · rw [hf,hf',← hp,← hv]
    exact v.link
  · exact he'.trans (hx.symm.trans hf'.symm)
  · rw [add_sub_cancel_right,← hu,ha]
  · rw [he']
    exact hb
  · rw [he']
    exact ht
  exact hs

end Reflection
end

section
/-! A retained slot consists of a physical edge, a choice of plateau rule
for that edge, and a distinguished site in the interval. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

namespace FlatSlot

variable (s : FlatSlot n) (v : Bool)
    (ha : if v then s.start.2 = s.finish.2 else s.start.1 = s.finish.1)

def toggle (s : FlatSlot n) (v : Bool)
    (ha : if v then s.start.2 = s.finish.2 else s.start.1 = s.finish.1) :
    FlatSlot n where
  lo := (Reflection.axis v).asm s.hi
  hi := (Reflection.axis v).asm s.lo
  start := (Reflection.axis v).site n s.finish
  finish := (Reflection.axis v).site n s.start
  pos := (Reflection.axis v).site n s.pos
  link := Reflection.reflect_linked v s.link ha
  mem := (Reflection.reflect_reach v s.link ha).mpr s.mem

@[simp] theorem toggle_lo : (s.toggle v ha).lo = (Reflection.axis v).asm s.hi := rfl
@[simp] theorem toggle_hi : (s.toggle v ha).hi = (Reflection.axis v).asm s.lo := rfl
@[simp] theorem toggle_start :
    (s.toggle v ha).start = (Reflection.axis v).site n s.finish := rfl
@[simp] theorem toggle_finish :
    (s.toggle v ha).finish = (Reflection.axis v).site n s.start := rfl
@[simp] theorem toggle_pos : (s.toggle v ha).pos = (Reflection.axis v).site n s.pos := rfl

theorem toggle_axis :
    if v then (s.toggle v ha).start.2 = (s.toggle v ha).finish.2
    else (s.toggle v ha).start.1 = (s.toggle v ha).finish.1 := by
  cases v <;> simp [Reflection.axis, Reflection.site] at ha ⊢ <;> exact ha.symm

@[simp] theorem toggle_toggle (hb) : (s.toggle v ha).toggle v hb = s := by
  apply eq_of_start <;> simp

end FlatSlot

structure Slot (S : Finset Lattice) (W : ASM n) where
  e : Edge (Board S W)
  R : Reflection
  rule : R ∈ Reflection.rules
  u : FlatSlot n
  lo : u.lo = (R.edge S W e).lo.val
  hi : u.hi = (R.edge S W e).hi.val

namespace Slot

variable {s t : Slot S W}

theorem ext (hR : s.R = t.R) (hu : s.u = t.u) : s = t := by
  obtain ⟨e,R,r,u,h,k⟩ := s
  obtain ⟨f,T,d,v,i,j⟩ := t
  change R = T at hR
  change u = v at hu
  subst T v
  have he : e = f := (R.edge S W).injective
    (Edge.ext (Board.ext (h.symm.trans i)) (Board.ext (k.symm.trans j)))
  subst f
  rfl

instance : Fintype (Slot S W) :=
  Fintype.ofInjective (fun s : Slot S W => ((⟨s.R,s.rule⟩ : ↥Reflection.rules),s.u))
    fun _ _ h => ext (congrArg Subtype.val (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem endpoints (he : s.e = t.e) (hR : s.R = t.R) :
    s.u.start = t.u.start ∧ s.u.finish = t.u.finish := by
  have hlo : s.u.lo = t.u.lo := by rw [s.lo, t.lo, hR, he]
  have hhi : s.u.hi = t.u.hi := by rw [s.hi, t.hi, hR, he]
  have h := s.u.link
  rw [hlo, hhi] at h
  exact linked_endpoints h t.u.link

theorem ext_pos (he : s.e = t.e) (hR : s.R = t.R) (hp : s.u.pos = t.u.pos) : s = t := by
  have hlo : s.u.lo = t.u.lo := by rw [s.lo, t.lo, hR, he]
  exact ext hR (s.u.eq_of_start hlo (endpoints he hR).1 hp)

variable (s : Slot S W)

theorem linked :
    Linked (s.R.edge S W s.e).lo.val s.u.start (s.R.edge S W s.e).hi.val s.u.finish := by
  rw [← s.lo, ← s.hi]
  exact s.u.link

theorem flat : FlatRule (s.R.edge S W s.e) := ⟨_,_,s.linked⟩

theorem free : reach s.u.lo s.u.start ⊆ s.R.free n S := by
  rw [s.lo]
  exact linked_free s.linked

def toggle (v : Bool)
    (ha : if v then s.u.start.2 = s.u.finish.2 else s.u.start.1 = s.u.finish.1) :
    Slot S W where
  e := s.e
  R := s.R.toggle v
  rule := (s.R.toggle_mem v).mpr s.rule
  u := s.u.toggle v ha
  lo := by rw [FlatSlot.toggle_lo, s.hi, s.R.toggle_lo v s.rule]
  hi := by rw [FlatSlot.toggle_hi, s.lo, s.R.toggle_hi v s.rule]

variable (v : Bool)
    (ha : if v then s.u.start.2 = s.u.finish.2 else s.u.start.1 = s.u.finish.1)

@[simp] theorem toggle_e : (s.toggle v ha).e = s.e := rfl
@[simp] theorem toggle_R : (s.toggle v ha).R = s.R.toggle v := rfl
@[simp] theorem toggle_u : (s.toggle v ha).u = s.u.toggle v ha := rfl

@[simp] theorem toggle_toggle (hb) : (s.toggle v ha).toggle v hb = s := by
  apply ext <;> simp

private def ruleOf (e : Edge (Board S W)) (s : {s : Slot S W // s.e = e}) :
    ↥Reflection.rules := ⟨s.val.R,s.val.rule⟩

private theorem count_rule (e : Edge (Board S W)) (T : ↥Reflection.rules) :
    (Fintype.card {s : {s : Slot S W // s.e = e} // ruleOf e s = T} : ℝ) =
      (if FlatRule (T.val.edge S W e) then (1:ℝ) else 0) * (Board.rank S W).dist e.lo e.hi := by
  by_cases h : FlatRule (T.val.edge S W e)
  · let f := T.val.edge S W e
    let z (p : ↥(reach f.lo.val h.rise)) : Slot S W :=
      ⟨e,T.val,T.property,⟨f.lo.val,f.hi.val,h.rise,h.fall,p.val,h.linked,p.property⟩,rfl,rfl⟩
    let F (p : ↥(reach f.lo.val h.rise)) :
        {s : {s : Slot S W // s.e = e} // ruleOf e s = T} := ⟨⟨z p,rfl⟩,rfl⟩
    have hi : Function.Injective F := fun p q he =>
      Subtype.ext (congrArg (fun x => x.val.val.u.pos) he)
    have hs : Function.Surjective F := by
      intro s
      have he := s.val.property
      have hr : s.val.val.R = T.val := congrArg Subtype.val s.property
      have hrise : s.val.val.u.start = h.rise := by
        have hh := s.val.val.linked
        rw [hr,he] at hh
        exact (linked_endpoints hh h.linked).1
      have hm := s.val.val.u.mem
      rw [s.val.val.lo,hr,he,hrise] at hm
      exact ⟨⟨_,hm⟩, Subtype.ext (Subtype.ext (ext_pos he.symm hr.symm rfl))⟩
    rw [← Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩), Fintype.card_coe,
      ite_eq_left h, one_mul, ← T.val.edge_dist e]
    change _ = Board.area f.hi - Board.area f.lo
    rw [Board.area_sub]
    exact h.linked.area.symm
  · have : IsEmpty {s : {s : Slot S W // s.e = e} // ruleOf e s = T} := by
      constructor
      intro s
      have hr : s.val.val.R = T.val := congrArg Subtype.val s.property
      have hf := s.val.val.flat
      rw [hr,s.val.property] at hf
      exact h hf
    simp [h]

/-- Two copies of each unit of mark mass. -/
theorem count (e : Edge (Board S W)) :
    (Fintype.card {s : Slot S W // s.e = e} : ℝ) = 2 * (Board.rank S W).graph.mass e := by
  have hs := Fintype.sum_fiberwise (ruleOf e) (fun _ => (1:ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, count_rule] at hs
  rw [← hs, ← sum_mul, sum_coe_sort Reflection.rules
    (fun R => if FlatRule (R.edge S W e) then (1:ℝ) else 0), Reflection.sum_flat, mul_assoc]
  rfl

end Slot
end

end AlternatingHeight.Heat

end

noncomputable section
/-! Summation of the rank drift over partial injective slot steps. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

variable {S M : Type*}

/-- A terminal step goes to a dummy of value zero. -/
def slotNext (step : S → Option S) (q : S → ℝ) (s : S) : ℝ :=
  (step s).elim 0 q

variable [Fintype S]

private theorem slot_receive (step : S → Option S) (q r p : S → ℝ)
    (inj : ∀ s u t, step s = some t → step u = some t → s = u)
    (link : ∀ s t, step s = some t → p s = r t)
    (hr : ∀ s, 0 ≤ r s) :
    ∑ s, p s * slotNext step q s ^ 2 ≤ ∑ t, r t * q t ^ 2 := by
  have row (s : S) : p s * slotNext step q s ^ 2 =
      ∑ t, if step s = some t then r t * q t ^ 2 else 0 := by
    cases h : step s with
    | none => simp [slotNext, h]
    | some t => simp [slotNext, h, link s t h]
  simp_rw [row]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  by_cases h : ∃ s, step s = some t
  · obtain ⟨s, hs⟩ := h
    rw [sum_eq_single s]
    · simp [hs]
    · exact fun u _ hu => ite_eq_right fun he => hu (inj u s t he hs)
    · simp
  · have hn (s : S) : step s ≠ some t := fun hs => h ⟨s, hs⟩
    simp only [ite_eq_right (hn _), sum_const_zero]
    exact mul_nonneg (hr t) (sq_nonneg _)

private theorem slot_young (x y r p N : ℝ) (hp : |p| ≤ N) :
    4 * ((p-r) * x^2) ≤ (4*(p+N)+1) * y^2 - (4*(r+N)+1) * x^2 +
      2*x^2 + 8*(2*N)^2 * (x-y)^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  have h : (p+N)^2 ≤ (2*N)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (x-y)),
    sq_nonneg (4*(p+N)*(x-y) - (x+y)), sq_nonneg (x-y)]

/-- Shifting the ranks by N makes the missing incoming terms favorable.
The cost includes q² for every missing outgoing step. -/
theorem slotBound (step : S → Option S) (q rank post : S → ℝ) (N : ℝ)
    (inj : ∀ s u t, step s = some t → step u = some t → s = u)
    (link : ∀ s t, step s = some t → post s = rank t)
    (low : ∀ s, -N ≤ rank s) (high : ∀ s, |post s| ≤ N)
    (drift : ∑ s, q s ^ 2 ≤ ∑ s, (post s - rank s) * q s ^ 2) :
    ∑ s, q s ^ 2 ≤ 16 * N^2 * ∑ s, (q s - slotNext step q s) ^ 2 := by
  have h := slot_receive step q (fun s => 4*(rank s+N)+1) (fun s => 4*(post s+N)+1)
    inj (fun s t hs => by rw [link s t hs]) (fun s => by linarith [low s])
  have hy := sum_le_sum (s := univ) fun s _ =>
    slot_young (q s) (slotNext step q s) (rank s) (post s) N (high s)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hy
  linarith only [hy, h, drift]

/-- It suffices that the steps of each mark advance by at least one
on average. Copies in different orientations may share a mark. -/
theorem slotBound_by_mark [Fintype M] (step : S → Option S) (mark : S → M)
    (q : M → ℝ) (rank post : S → ℝ) (N : ℝ)
    (inj : ∀ s u t, step s = some t → step u = some t → s = u)
    (link : ∀ s t, step s = some t → post s = rank t)
    (low : ∀ s, -N ≤ rank s) (high : ∀ s, |post s| ≤ N)
    (drift : ∀ m, (Fintype.card {s // mark s = m} : ℝ) ≤
      ∑ s : {s // mark s = m}, (post s - rank s)) :
    ∑ s, q (mark s) ^ 2 ≤
      16 * N^2 * ∑ s, (q (mark s) - slotNext step (q ∘ mark) s) ^ 2 := by
  refine slotBound step (q ∘ mark) rank post N inj link low high ?_
  rw [← Fintype.sum_fiberwise mark, ← Fintype.sum_fiberwise mark
    (fun s => (post s - rank s) * (q ∘ mark) s ^ 2)]
  refine sum_le_sum fun m _ => ?_
  have he (s : {s // mark s = m}) : mark s.val = m := s.property
  simp only [Function.comp_apply, he, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (drift m) (sq_nonneg _)

/-- Convert the sum over oriented slots into twice the edge energy
when the number of slots per mark is twice its mass. -/
theorem slotMass [Fintype M] (mark : S → M) (q mass : M → ℝ)
    (count : ∀ m, (Fintype.card {s // mark s = m} : ℝ) = 2 * mass m) :
    ∑ s, q (mark s) ^ 2 = 2 * ∑ m, mass m * q m ^ 2 := by
  rw [← Fintype.sum_fiberwise' mark (fun m => q m ^ 2)]
  simp only [sum_const, card_univ, nsmul_eq_mul, count, mul_assoc, mul_sum]

end AlternatingHeight.Heat
