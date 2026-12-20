module

public import Mathlib.Order.ModularLattice
public import ASMCLT.Heat.ResolventLocalBudget

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.MarkComponent

section
/-! A two-colouring of covers constant across diamonds and unbranched two-step paths.
A positive increment can be reached from below along a monochromatic path. -/

open Moves Contour

variable {V : Type} [DistribLattice V] {a b c d x y : V} {P : V → V → Prop}

theorem chain (h : a ⋖ b) : ChainBetween a b := by
  refine ⟨h.lt, fun u v hu hu' hv hv' => ?_⟩
  rcases h.eq_or_eq hu hu' with rfl|rfl
  · exact .inl hv
  · exact .inr hv'

theorem distinct (h : a ⋖ b) (k : a ⋖ d) (hn : b ≠ d) : ¬b ≤ d := by
  intro hl
  exact hn ((k.eq_or_eq h.le hl).resolve_left h.lt.ne.symm)

theorem diamond (h : a ⋖ b) (k : a ⋖ d) (hn : b ≠ d) :
    b ⊓ d = a ∧ d ⋖ b ⊔ d ∧ b ⋖ b ⊔ d := by
  have hi : b ⊓ d = a :=
    (h.eq_or_eq (le_inf h.le k.le) inf_le_left).resolve_right
      (fun he => distinct h k hn (he.ge.trans inf_le_right))
  refine ⟨hi, covBy_sup_of_inf_covBy_left ?_, covBy_sup_of_inf_covBy_right ?_⟩
  · rwa [hi]
  · rwa [hi]

theorem other (h : a ⋖ b) (k : b ⋖ c) (hn : ¬ ChainBetween a c) :
    ∃ d, a ⋖ d ∧ d ⋖ c ∧ b ≠ d ∧ b ⊓ d = a ∧ b ⊔ d = c := by
  obtain ⟨d,ha,hc,hl,hr⟩ : ∃ d, a ≤ d ∧ d ≤ c ∧ ¬d ≤ b ∧ ¬b ≤ d := by
    by_contra! H
    refine hn ⟨h.lt.trans k.lt, fun u v hu hu' hv hv' => ?_⟩
    by_cases hub : u ≤ b
    · rcases h.eq_or_eq hu hub with rfl|rfl
      · exact .inl hv
      · exact or_iff_not_imp_right.mpr (H _ hv hv')
    · rcases k.eq_or_eq (H _ hu hu' hub) hu' with rfl|rfl
      · exact or_iff_not_imp_right.mpr (H _ hv hv')
      · exact .inr hv'
  have hi : b ⊓ d = a := (h.eq_or_eq (le_inf h.le ha) inf_le_left).resolve_right
    (fun he => hr (he.ge.trans inf_le_right))
  have hs : b ⊔ d = c := (k.eq_or_eq le_sup_left (sup_le k.le hc)).resolve_left
    (fun he => hl (le_sup_right.trans he.le))
  refine ⟨d,?_,?_,fun he => hr he.le,hi,hs⟩
  · rw [← hi]
    apply inf_covBy_of_covBy_sup_left
    rwa [hs]
  · rw [← hs]
    apply covBy_sup_of_inf_covBy_left
    rwa [hi]

structure Colour (x y : V) (P : V → V → Prop) : Prop where
  cross : ∀ {a b c d}, x ≤ a → c ≤ y → a ⋖ b → b ⋖ c → a ⋖ d → d ⋖ c →
    b ≠ d → (P a b ↔ P d c)
  straight : ∀ {a b c}, x ≤ a → c ≤ y → a ⋖ b → b ⋖ c → ChainBetween a c →
    (P a b ↔ P b c)

theorem Colour.neg (h : Colour x y P) : Colour x y (fun a b => ¬ P a b) where
  cross ha hc i j k l hn := not_congr (h.cross ha hc i j k l hn)
  straight ha hc i j hg := not_congr (h.straight ha hc i j hg)

inductive Path (P : V → V → Prop) : V → V → Prop
  | nil (a : V) : Path P a a
  | cons {a b c : V} : a ⋖ b → P a b → Path P b c → Path P a c

theorem Path.le (h : Path P a b) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons i _ _ ih => exact i.le.trans ih

theorem Path.first (h : Path P a c) (col : Colour x y P)
    (ha : x ≤ a) (hc : c ≤ y) (i : a ⋖ b) (hb : b ≤ c) : P a b := by
  induction h generalizing b with
  | nil => exact (i.lt.not_ge hb).elim
  | @cons a d c j hj tail ih =>
    by_cases hn : b = d
    · exact hn.symm ▸ hj
    obtain ⟨_,k,l⟩ := diamond i j hn
    have hle := sup_le hb tail.le
    exact (col.cross ha (hle.trans hc) i l j k hn).mpr (ih (ha.trans j.le) hc k hle)

theorem Path.slide (h : Path P b c) (col : Colour x y P)
    (r : V → ℤ) (hm : ∀ u v, r (u ⊔ v) + r (u ⊓ v) = r u + r v)
    (ha : x ≤ a) (hc : c ≤ y) (i : a ⋖ b) (hi : ¬P a b) :
    ∃ w, Path P a w ∧ w ⋖ c ∧ r w - r a = r c - r b := by
  induction h generalizing a with
  | nil => exact ⟨a,.nil _,i,by omega⟩
  | @cons b d c j hj tail ih =>
    have hd := tail.le.trans hc
    have hn : ¬ChainBetween a d := fun hg => hi ((col.straight ha hd i j hg).mpr hj)
    obtain ⟨e,k,l,ne,he,hs⟩ := other i j hn
    have hk := (col.cross ha hd k l i j ne.symm).mpr hj
    have hl := (col.cross ha hd i j k l ne).not.mp hi
    obtain ⟨w,hw,hw',heq⟩ := ih (ha.trans k.le) hc l hl
    have hsum := hm b e
    rw [he,hs] at hsum
    exact ⟨w,.cons k hk hw,hw',by omega⟩
end

section
/-! Quantitative conductances for subintervals and for exchanges of covers. -/

open Relation

variable {V : Type} [DistribLattice V] [Fintype V] {x y a b c d : V}
    {R : Rank V} {B : ℝ} {e f g : Edge V}

theorem Hop.symm (h : Hop R B x y e f) : Hop R B x y f e :=
  ⟨h.2.1,h.1,by rw [Network.link_symm]; exact h.2.2⟩

theorem reverse (h : ReflTransGen (Hop R B x y) e f) : ReflTransGen (Hop R B x y) f e := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

variable (R) [Contact.Rates R]

omit [Fintype V] in
private theorem copies (a b : V) : 1 ≤ R.copies a b := by
  rw [Contact.Rates.count]
  split <;> norm_num

private theorem split_arith {u v s t l m : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 1 ≤ t)
    (hs : 1 ≤ s) (hl : 1 ≤ l) (hb : m ≤ B) (h₁ : u * s = l) (h₂ : v * t = m) :
    1 / B ≤ l * (l + m) / (u * v) - s * 1 := by
  have hm : v ≤ m := (le_mul_of_one_le_right hv.le ht).trans_eq h₂
  have hB := hm.trans hb
  have h := one_div_le_one_div_of_le hv hB
  apply h.trans
  rw [le_sub_iff_add_le,le_div_iff₀ (mul_pos hu hv),add_mul,one_div,
    mul_comm u v,← mul_assoc,inv_mul_cancel₀ hv.ne',one_mul,mul_one]
  have hul : u ≤ l := (le_mul_of_one_le_right hu.le hs).trans_eq h₁
  have hz : s * (v * u) = l * v := by rw [← h₁]; ring
  rw [hz,mul_add]
  exact add_le_add (hul.trans (le_mul_of_one_le_right (hu.le.trans hul) hl))
    (mul_le_mul_of_nonneg_left hm (hu.le.trans hul))

omit [Fintype V] in
private theorem split_bound (h : ChainBetween a b) (k : ChainBetween c d)
    (he : R.dist x y = R.dist a b + R.dist c d) (hb : R.dist c d ≤ B) :
    1 / B ≤ R.dist a b * R.dist x y / (R.r a b * R.r c d) - R.copies a b * R.copies x y := by
  have hh : 2 ≤ R.dist x y := by
    linarith only [he,Contact.one_le R h,Contact.one_le R k]
  rw [(Contact.long hh).1,he]
  exact split_arith (R.r_pos h.1) (R.r_pos k.1) (copies R c d) (copies R a b)
    (Contact.one_le R h) hb (R.r_mul a b) (R.r_mul c d)

theorem split_left (h : ChainBetween a b) (k : ChainBetween b c) (j : ChainBetween a c)
    (hb : R.dist b c ≤ B) :
    1 / B ≤ R.graph.link R.z R.coeff (Edge.mk h) (Edge.mk j) := by
  have path : ChainPath a b c := ⟨h,k⟩
  have ho := R.split_lo (e := Edge.mk h) (f := Edge.mk j) path j rfl rfl rfl rfl
  refine le_trans ?_ (R.link_opposed (fun he => k.1.ne (congrArg Edge.hi he)) (Or.inl rfl) ho.1)
  rw [Rank.direct_denom]
  exact split_bound R h k (by simp only [Rank.dist,Edge.hi_mk,Edge.lo_mk]; ring) hb

theorem split_right (h : ChainBetween a b) (k : ChainBetween b c) (j : ChainBetween a c)
    (hb : R.dist a b ≤ B) :
    1 / B ≤ R.graph.link R.z R.coeff (Edge.mk k) (Edge.mk j) := by
  have path : ChainPath a b c := ⟨h,k⟩
  have ho := R.split_hi (e := Edge.mk k) (f := Edge.mk j) path j rfl rfl rfl rfl
  refine le_trans ?_ (R.link_opposed (fun he => h.1.ne.symm (congrArg Edge.lo he)) (Or.inr rfl) ho.1)
  rw [Rank.direct_denom,mul_comm (R.r a b)]
  exact split_bound R k h (by simp only [Rank.dist,Edge.hi_mk,Edge.lo_mk]; ring) hb

theorem swap (hb : 1 ≤ B) (h : a ⋖ b) (k : b ⋖ c) (j : a ⋖ d) (l : d ⋖ c) (hne : b ≠ d) :
    1 / B ≤ R.graph.link R.z R.coeff (Edge.mk (chain h)) (Edge.mk (chain l)) := by
  have hd : ChainDiamond a b c d :=
    ⟨⟨chain h,chain k⟩,⟨chain j,chain l⟩,
      fun hc => (hc.2 h.le k.le j.le l.le).elim (distinct h j hne) (distinct j h hne.symm),
      .inr (diamond h j hne).1⟩
  rw [R.parallel_eq (e := Edge.mk (chain h)) (g := Edge.mk (chain l)) hd]
  change 1 / B ≤ R.dist a b * R.dist d c /
    max (R.r a b * R.r b c) (R.r a d * R.r d c)
  have step {u v} (i : u ⋖ v) : R.dist u v = 1 := R.step i
  have unit {u v} (i : u ⋖ v) : R.r u v = 1/2 := (Contact.unit (step i)).2
  rw [step h,step l,unit h,unit k,unit j,unit l]
  exact (one_div_le_one_div_of_le one_pos hb).trans (by norm_num)
end

section
/-! Adjacent varying sites have a common colour. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y a b : Board S W}
    {P : Board S W → Board S W → Prop} {p q : Lattice}

def Rise (P : Board S W → Board S W → Prop) (x y : Board S W) (p : Lattice) : Prop :=
  p ∈ Moves.box n ∧ ∃ a b, x ≤ a ∧ b ≤ y ∧ a ⋖ b ∧ P a b ∧ table a.val p < table b.val p

theorem Rise.pull (h : Rise P x y p) (col : Colour x y P) :
    ∃ w, Path P x w ∧ w ≤ y ∧ table x.val p < table w.val p := by
  obtain ⟨hp,a,b,ha,hb,i,hi,hr⟩ := h
  let r := fun u : Board S W => table u.val p
  have hm : ∀ u v, r (u ⊔ v) + r (u ⊓ v) = r u + r v := by
    intro u v
    simp only [r,Board.table_inf _ _ hp,Board.table_sup _ _ hp]
    omega
  suffices ∀ z, x ≤ z → z ≤ a → ∃ w, Path P z w ∧ w ≤ y ∧ r z < r w from this x le_rfl ha
  intro z
  refine wellFounded_gt.induction (C := fun z : Board S W => x ≤ z → z ≤ a →
    ∃ w, Path P z w ∧ w ≤ y ∧ r z < r w) z ?_
  intro u ih hx hu
  rcases hu.eq_or_lt with rfl|h
  · exact ⟨b,.cons i hi (.nil _),hb,hr⟩
  obtain ⟨v,_,j,hv⟩ := exists_single_of_lt h
  obtain ⟨w,hw,hw',hr'⟩ := ih v j.lt (hx.trans j.lt.le) hv
  by_cases hj : P u v
  · exact ⟨w,.cons j.covBy hj hw,hw',(j.lt.le p hp).trans_lt hr'⟩
  obtain ⟨t,ht,ht',he⟩ := hw.slide col r hm hx hw' j.covBy hj
  exact ⟨t,ht,ht'.le.trans hw',by omega⟩

theorem Rise.incompat (h : Rise P x y p) (k : Rise (fun a b => ¬P a b) x y q)
    (col : Colour x y P) (hn : p = q ∨ UnitDir (q-p)) : False := by
  obtain ⟨u,hu,hy,hp⟩ := h.pull col
  obtain ⟨v,hv,hz,hq⟩ := k.pull col.neg
  have e : x = u ⊓ v := by
    refine (le_inf hu.le hv.le).eq_or_lt.resolve_right ?_
    intro hl
    obtain ⟨b,_,i,hb⟩ := exists_single_of_lt hl
    exact hv.first col.neg le_rfl hz i.covBy (hb.trans inf_le_right)
      (hu.first col le_rfl hy i.covBy (hb.trans inf_le_left))
  have a := Board.table_inf u v h.1
  have b := Board.table_inf u v k.1
  rw [← e] at a b
  rcases hn with rfl | hd
  · omega
  have c := signed_step u.val p hd
  have d := signed_step v.val p hd
  rw [add_comm p,sub_add_cancel] at c d
  simp only [signed,abs_eq_max_neg] at c d
  omega

theorem cover_at (h : x ≤ y) (hp : table x.val p < table y.val p) :
    ∃ a b, x ≤ a ∧ b ≤ y ∧ a ⋖ b ∧ table a.val p < table b.val p := by
  revert h hp
  refine wellFounded_gt.induction (C := fun z : Board S W => z ≤ y →
    table z.val p < table y.val p →
    ∃ a b, z ≤ a ∧ b ≤ y ∧ a ⋖ b ∧ table a.val p < table b.val p) x ?_
  intro z ih hz hp
  have hl := hz.lt_of_ne (by rintro rfl; exact lt_irrefl _ hp)
  obtain ⟨u,_,i,hu⟩ := exists_single_of_lt hl
  rcases lt_or_ge (table z.val p) (table u.val p) with h|h
  · exact ⟨z,u,le_rfl,hu,i.covBy,h⟩
  obtain ⟨a,b,ha,hb,j,hj⟩ := ih u i.lt hu (h.trans_lt hp)
  exact ⟨a,b,i.lt.le.trans ha,hb,j,hj⟩

theorem Rise.spread (h : Rise P x y p) (col : Colour x y P)
    (path : Relation.ReflTransGen (Adjacent x y) p q) : Rise P x y q := by
  induction path with
  | refl => exact h
  | @tail s t _ last ih =>
    obtain ⟨hd,ht,htt⟩ := last
    obtain ⟨u,v,hu,hv,i,_⟩ := ih.2
    obtain ⟨a,b,ha,hb,j,hj⟩ := cover_at (hu.trans (i.le.trans hv)) htt
    refine ⟨ht,a,b,ha,hb,j,?_ ,hj⟩
    by_contra hn
    exact Rise.incompat (P := P) (p := s) (q := t) ih
      ⟨ht,a,b,ha,hb,j,hn,hj⟩ col (.inr hd)
end

section
/-! Connectivity of all marked increments supported on a connected set of varying sites. -/

open Relation Moves Contour

section

variable {V : Type} [DistribLattice V] [Fintype V] (R : Rank V)
    {B : ℝ} {x y a b c d : V} {e f : Edge V}

def Reaches (B : ℝ) (x y : V) (e : Edge V) (a b : V) : Prop :=
  ∃ h : ChainBetween a b, ReflTransGen (Hop R B x y) e (Edge.mk h)

theorem reaches_iff {i : ChainBetween a b} {j : ChainBetween c d}
    (h : ReflTransGen (Hop R B x y) (Edge.mk i) (Edge.mk j)) :
    Reaches R B x y e a b ↔ Reaches R B x y e c d :=
  ⟨fun ⟨_,h'⟩ => ⟨j,h'.trans h⟩, fun ⟨_,h'⟩ => ⟨i,h'.trans (reverse h)⟩⟩

variable [Contact.Rates R]

theorem colour (hb : 1 ≤ B) : Colour x y (Reaches R B x y e) where
  cross ha hc i j k l hn :=
    reaches_iff R (i := chain i) (j := chain l) (.single
      ⟨⟨ha,j.le.trans hc⟩,⟨ha.trans k.le,hc⟩,swap R hb i j k l hn⟩)
  straight ha hc i j h := by
    have hi : R.dist _ _ = 1 := R.step i
    have hj : R.dist _ _ = 1 := R.step j
    have g : Within x y (Edge.mk h) := ⟨ha,hc⟩
    have hl := split_left R (chain i) (chain j) h (hj.le.trans hb)
    have hr := split_right R (chain i) (chain j) h (hi.le.trans hb)
    apply reaches_iff R (i := chain i) (j := chain j)
    exact .head ⟨⟨ha,j.le.trans hc⟩,g,hl⟩ (.single (Hop.symm ⟨⟨ha.trans i.le,hc⟩,g,hr⟩))

theorem subinterval (he : Within x y e) (hB : R.graph.len e ≤ B)
    (ha : e.lo ≤ a) (hb : b ≤ e.hi) (i : ChainBetween a b) :
    ReflTransGen (Hop R B x y) e (Edge.mk i) := by
  change R.dist e.lo e.hi ≤ B at hB
  have j := e.chain.sub le_rfl hb (ha.trans_lt i.1)
  have hg : Within x y (Edge.mk j) := ⟨he.1,hb.trans he.2⟩
  have hf : Within x y (Edge.mk i) := ⟨he.1.trans ha,hb.trans he.2⟩
  refine ReflTransGen.trans (b := Edge.mk j) ?_ ?_
  · rcases hb.eq_or_lt with rfl|h
    · exact .refl
    have k := e.chain.sub j.1.le le_rfl h
    have ht := (sub_le_sub_left (R.mono.monotone j.1.le) (R.val e.hi)).trans hB
    exact .single (Hop.symm ⟨hg,he,split_left R j k e.chain ht⟩)
  · rcases ha.eq_or_lt with rfl|h
    · exact .refl
    have k := j.sub le_rfl i.1.le h
    have ht := (sub_le_sub_right (R.mono.monotone (i.1.le.trans hb)) (R.val e.lo)).trans hB
    exact .single (Hop.symm ⟨hf,hg,split_right R k i j ht⟩)

end

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} (R : Rank (Board S W))
    [Contact.Rates R] {B : ℝ} {x y : Board S W} {e f : Edge (Board S W)} {p q : Lattice}

theorem connect (hb : 1 ≤ B) (he : Within x y e) (hf : Within x y f)
    (hBe : R.graph.len e ≤ B) (hBf : R.graph.len f ≤ B) (hp : p ∈ e.support)
    (hq : q ∈ f.support) (hpath : ReflTransGen (Adjacent x y) p q) :
    ReflTransGen (Hop R B x y) e f := by
  obtain ⟨hp',hp⟩ := mem_filter.mp hp
  obtain ⟨hq',hq⟩ := mem_filter.mp hq
  obtain ⟨a,b,ha,hb',i,hi⟩ := cover_at e.lt.le hp
  obtain ⟨c,d,hc,hd,j,hj⟩ := cover_at f.lt.le hq
  let P := Reaches R B x y e
  have col : Colour x y P := colour R hb
  have h : Rise P x y p := ⟨hp',a,b,he.1.trans ha,hb'.trans he.2,i,
    ⟨chain i,subinterval R he hBe ha hb' (chain i)⟩,hi⟩
  have g : P c d := by
    by_contra hn
    exact (h.spread col hpath).incompat
      ⟨hq',c,d,hf.1.trans hc,hd.trans hf.2,j,hn,hj⟩ col (.inl rfl)
  obtain ⟨_,g⟩ := g
  exact g.trans (reverse (subinterval R hf hBf hc hd (chain j)))
end

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! Quantitative comparison along paths of positive links.
Removing the last departure from each visited mark charges it at most once. -/

open Finset Relation
open scoped Classical

namespace AlternatingHeight.Heat.MarkComponent

variable {E : Type} {P : E → E → Prop} {a b : E}

private theorem departure (h : ReflTransGen P a b) :
    a = b ∨ ∃ c, P a c ∧ ReflTransGen (fun u v => u ≠ a ∧ P u v) c b := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v _ huv ih =>
    right
    rcases ih with rfl | ⟨c,hc,h⟩
    · exact ⟨v,huv,.refl⟩
    by_cases hu : u = a
    · subst u
      exact ⟨v,huv,.refl⟩
    exact ⟨c,hc,h.tail ⟨hu,huv⟩⟩

theorem along (q w : E → ℝ) (hw : ∀ u, 0 ≤ w u) (s : Finset E)
    (hm : ∀ u v, P u v → u ∈ s ∧ |q u - q v| ≤ w u)
    (h : ReflTransGen P a b) : |q a - q b| ≤ ∑ u ∈ s, w u := by
  induction s using Finset.strongInductionOn generalizing P a with
  | _ s ih =>
    rcases departure h with rfl | ⟨c,hc,ht⟩
    · simpa using sum_nonneg (s := s) (fun u _ => hw u)
    obtain ⟨ha,hle⟩ := hm a c hc
    rw [← add_sum_erase s w ha]
    refine (abs_sub_le _ (q c) _).trans (add_le_add hle
      (ih (s.erase a) (erase_ssubset ha) ?_ ht))
    intro u v hu
    exact ⟨mem_erase.mpr ⟨hu.1,(hm u v hu.2).1⟩,(hm u v hu.2).2⟩

variable {V : Type} [DistribLattice V] [Fintype V]
    (R : Rank V) (q : Edge V → ℝ) {x y : V} {e f : Edge V} {B : ℝ}

def marks (x y : V) := univ.filter (Within x y)

@[simp] theorem mem_marks : e ∈ marks x y ↔ Within x y e := by simp [marks]

def cost (x y : V) :=
  ∑ g ∈ marks x y, ∑ h ∈ marks x y, R.graph.link R.z R.coeff g h * (q g-q h)^2

theorem cost_nonneg (x y : V) : 0 ≤ cost R q x y :=
  sum_nonneg fun g _ => sum_nonneg fun h _ => mul_nonneg (R.link_nonneg g h) (sq_nonneg _)

theorem path_bound (hb : 1 ≤ B) (hpath : ReflTransGen (Hop R B x y) e f) :
    (q e-q f)^2 ≤ (#(marks x y):ℝ) * B * cost R q x y := by
  let w (g : Edge V) :=
    ∑ h ∈ marks x y, R.graph.link R.z R.coeff g h * (q g-q h)^2
  have hw (g) : 0 ≤ w g :=
    sum_nonneg fun h _ => mul_nonneg (R.link_nonneg g h) (sq_nonneg _)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have hh (g h) (hm : Hop R B x y g h) :
      g ∈ marks x y ∧ |q g-q h| ≤ √(B*w g) := by
    refine ⟨mem_marks.mpr hm.1,?_⟩
    rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg hB.le (hw g)),sq_abs,← div_le_iff₀' hB]
    rw [div_eq_inv_mul,← one_div]
    refine (mul_le_mul_of_nonneg_right hm.2.2 (sq_nonneg _)).trans ?_
    exact single_le_sum (s := marks x y)
      (f := fun i => R.graph.link R.z R.coeff g i * (q g-q i)^2)
      (fun i _ => mul_nonneg (R.link_nonneg _ _) (sq_nonneg _)) (mem_marks.mpr hm.2.1)
  have ha := along q _ (fun _ => Real.sqrt_nonneg _) (marks x y) hh hpath
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans
    ((sq_sum_le_card_mul_sum_sq (s := marks x y) (f := fun g => √(B*w g))).trans_eq ?_)
  simp only [Real.sq_sqrt (mul_nonneg hB.le (hw _)),← mul_sum,← mul_assoc]
  rfl

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! Patches of marks with fixed exterior. Each link determines the
exterior data and can lie in only a bounded number of translated patches. -/

open ASM.Paper.Surface Finset Relation
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MarkComponent
open Embed Moves Contour

variable {n s : ℕ} {S : Finset Lattice} {W M : ASM n} {a : Lattice}
    {x y : Board S W} {e f : Edge (Board S W)} {B : ℝ}

def patch (S : Finset Lattice) (W : ASM n) (s : ℕ) (a : Lattice) (M : ASM n) :=
  univ.filter fun e : Edge (Board S W) =>
    Fixed (region s a) M e.lo.val ∧ Fixed (region s a) M e.hi.val

theorem mem_patch : e ∈ patch S W s a M ↔
    Fixed (region s a) M e.lo.val ∧ Fixed (region s a) M e.hi.val := by simp [patch]

theorem fillings_le (ha : Fits n s a) (M : ASM n) :
    Fintype.card (Board (region s a) M) ≤ 2^(s*s) := by
  rw [Fintype.card_congr (ha.equiv M)]
  exact class_diagram _

theorem patch_card (ha : Fits n s a) : #(patch S W s a M) ≤ (2^(s*s))^2 := by
  let pack (u : ↥(patch S W s a M)) : Board (region s a) M × Board (region s a) M :=
    (⟨u.val.lo.val,(mem_patch.mp u.property).1⟩,⟨u.val.hi.val,(mem_patch.mp u.property).2⟩)
  have hi : Function.Injective pack := by
    intro u v he
    exact Subtype.ext (Edge.ext (Board.ext (congrArg (fun z => z.1.val) he))
      (Board.ext (congrArg (fun z => z.2.val) he)))
  have h := Fintype.card_le_of_injective pack hi
  rw [Fintype.card_coe,Fintype.card_prod] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul (fillings_le ha M) (fillings_le ha M))

theorem marks_sub_patch (hx : Fixed (region s a) M x.val) (hy : Fixed (region s a) M y.val) :
    marks x y ⊆ patch S W s a M := by
  have hh (z : Board S W) (hl : x ≤ z) (hu : z ≤ y) : Fixed (region s a) M z.val := by
    intro p hp ho
    exact le_antisymm ((hx p hp ho).trans_le (hl p hp)) ((hu p hp).trans_eq (hy p hp ho).symm)
  intro e he
  obtain ⟨hl,hu⟩ := mem_marks.mp he
  exact mem_patch.mpr ⟨hh _ hl (e.lt.le.trans hu),hh _ (hl.trans e.lt.le) hu⟩

variable (R : Rank (Board S W)) (q : Edge (Board S W) → ℝ)

def patchCost (s : ℕ) (a : Lattice) (M : ASM n) :=
  ∑ g ∈ patch S W s a M, ∑ h ∈ patch S W s a M,
    R.graph.link R.z R.coeff g h * (q g-q h)^2

theorem patchCost_nonneg (s : ℕ) (a : Lattice) (M : ASM n) : 0 ≤ patchCost R q s a M :=
  sum_nonneg fun g _ => sum_nonneg fun h _ => mul_nonneg (R.link_nonneg g h) (sq_nonneg _)

theorem path_patch (ha : Fits n s a)
    (hx : Fixed (region s a) M x.val) (hy : Fixed (region s a) M y.val)
    (hb : 1 ≤ B) (hpath : ReflTransGen (Hop R B x y) e f) :
    (q e-q f)^2 ≤ ((2:ℝ)^(s*s))^2 * B * patchCost R q s a M := by
  have hi := marks_sub_patch hx hy
  have hc : (#(marks x y):ℝ) ≤ ((2:ℝ)^(s*s))^2 :=
    by exact_mod_cast (card_le_card hi).trans (patch_card ha)
  refine (path_bound R q hb hpath).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hb)) ?_
    (cost_nonneg ..) (mul_nonneg (sq_nonneg _) (zero_le_one.trans hb)))
  let u (g h : Edge (Board S W)) := R.graph.link R.z R.coeff g h * (q g-q h)^2
  have hu (g h) : 0 ≤ u g h := mul_nonneg (R.link_nonneg g h) (sq_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg hi
    (f := fun g => ∑ h ∈ marks x y, u g h) (fun g _ _ => sum_nonneg fun h _ => hu g h)).trans ?_
  exact sum_le_sum fun g _ => sum_le_sum_of_subset_of_nonneg hi (fun h _ _ => hu g h)

private theorem ex_change (e : Edge (Board S W)) :
    ∃ p ∈ Moves.box n, table e.lo.val p ≠ table e.hi.val p := by
  by_contra! hn
  exact e.lt.ne (Board.eq_of_table hn)

theorem patch_fiber_card (ha : Fits n s a) (e : Edge (Board S W)) :
    #{x : Board S W | e ∈ patch S W s a x.val} ≤ 2^(s*s) := by
  let D := univ.filter (fun x : Board S W => e ∈ patch S W s a x.val)
  let pack (x : ↥D) : Board (region s a) e.lo.val :=
    ⟨x.val.val,(mem_patch.mp (mem_filter.mp x.property).2).1.symm⟩
  have hi : Function.Injective pack :=
    fun _ _ he => Subtype.ext (Board.ext (congrArg (fun z : Board (region s a) e.lo.val => z.val) he))
  have h := Fintype.card_le_of_injective pack hi
  rw [Fintype.card_coe] at h
  exact h.trans (fillings_le ha _)

theorem patch_load (A : Finset Lattice) (ha : ∀ a ∈ A, Fits n s a)
    (e : Edge (Board S W)) :
    ∑ a ∈ A, (#{x : Board S W | e ∈ patch S W s a x.val} : ℝ) ≤
      (#(sites s):ℝ) * 2^(s*s) := by
  obtain ⟨p,hp,hn⟩ := ex_change e
  let D := A.filter (fun a => p-a ∈ sites s)
  have hD : #D ≤ #(sites s) :=
    card_le_card_of_injOn (fun a => p-a) (fun _ ha => (mem_filter.mp ha).2)
      (fun _ _ _ _ he => sub_right_inj.mp he)
  rw [← sum_subset (filter_subset (fun a => p-a ∈ sites s) A) ?_]
  · have h (a) (ha' : a ∈ D) : (#{x : Board S W | e ∈ patch S W s a x.val} : ℝ) ≤
        2^(s*s) := by exact_mod_cast patch_fiber_card (ha a (mem_filter.mp ha').1) e
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (by positivity)
  intro a ha' hD'
  have hz : p ∉ region s a := fun h => hD' (mem_filter.mpr ⟨ha',mem_region.mp h⟩)
  have hu (x : Board S W) : e ∉ patch S W s a x.val := by
    intro he
    obtain ⟨hl,hh⟩ := mem_patch.mp he
    exact hn ((hl.symm.trans hh) p hp hz)
  simp [hu]

theorem sum_patch_weight (A : Finset Lattice) (ha : ∀ a ∈ A, Fits n s a)
    (w : Edge (Board S W) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ a ∈ A, ∑ x : Board S W, ∑ e ∈ patch S W s a x.val, w e) ≤
      ((#(sites s):ℝ) * 2^(s*s)) * ∑ e, w e := by
  simp only [patch,sum_filter]
  rw [mul_sum]
  have he (a : Lattice) :
      (∑ x : Board S W, ∑ e ∈ patch S W s a x.val, w e) =
      ∑ e, (#{x : Board S W | e ∈ patch S W s a x.val} : ℝ) * w e := by
    simp only [patch,sum_filter]
    rw [sum_comm]
    simp only [mem_filter,mem_univ,true_and,← sum_filter,sum_const,nsmul_eq_mul]
  simp only [patch,sum_filter] at he
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (patch_load A ha e) (hw e)

theorem sum_patch_le (A : Finset Lattice) (ha : ∀ a ∈ A, Fits n s a)
    (hr : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e) :
    (∑ a ∈ A, ∑ x : Board S W, patchCost R q s a x.val) ≤
      2*(#(sites s):ℝ)*2^(s*s) * R.graph.form R.z R.coeff q := by
  let u (g h : Edge (Board S W)) := R.graph.link R.z R.coeff g h * (q g-q h)^2
  have hu (g h) : 0 ≤ u g h := mul_nonneg (R.link_nonneg g h) (sq_nonneg _)
  let w g := ∑ h, u g h
  have hw (g) : 0 ≤ w g := sum_nonneg fun h _ => hu g h
  have hl : ∑ g, w g ≤ 2*R.graph.form R.z R.coeff q := by
    rw [R.graph.form_dirichlet]
    have hh := sum_nonneg (s := univ) fun g _ => mul_nonneg (hr g) (sq_nonneg (q g))
    unfold w u
    linarith only [hh]
  refine le_trans ?_ ((sum_patch_weight A ha w hw).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)))
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun g _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun h _ _ => hu g h)

theorem sum_patch (S : Finset Lattice) (W : ASM n) (q : Edge (Board S W) → ℝ)
    (A : Finset Lattice) (ha : ∀ a ∈ A, Fits n s a) :
    (∑ a ∈ A, ∑ x : Board S W, patchCost (Board.rank S W) q s a x.val) ≤
      2*(#(sites s):ℝ)*2^(s*s) *
        (Board.rank S W).graph.form (Board.rank S W).z (Board.rank S W).coeff q :=
  sum_patch_le _ q A ha (Board.kappa_nonneg _ _ (Board.rank S W).curl)

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! Comparing a weighted incident mark with a singleton in a resampled window. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MarkComponent

open Moves Contour Embed SmoothGrid

variable {n s A j : ℕ} {S U : Finset Lattice} {W M : ASM n} {a c : Lattice}
    {x : Board S W} {e : Edge (Board S W)}

local notation "Mark" => Edge (Board S W)
local notation "R" => Board.rank S W

def lift (h : U ⊆ S) (x : Board S W) (y : Board U x.val) : Board S W :=
  ⟨y.val,x.fixed.trans fun p hp hs => y.fixed p hp (fun hu => hs (h hu))⟩

theorem resample (h : U ⊆ S) (f : Board S W → ℝ) :
    (𝔼 x : Board S W, 𝔼 y : Board U x.val, f (lift h x y)) = 𝔼 x : Board S W, f x := by
  have he : Equivalence (fun y x : Board S W => Fixed U x.val y.val) :=
    ⟨fun x => Fixed.refl U x.val, fun k => k.symm, fun k g => g.trans k⟩
  rw [← Embed.resample he f]
  refine expect_congr rfl fun x _ => ?_
  let e : Board U x.val ≃ {y : Board S W // Fixed U x.val y.val} :=
    ⟨fun y => ⟨lift h x y,y.fixed⟩,fun y => ⟨y.val.val,y.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

def atSite (q : Mark → ℝ) (x : Board S W) (c : Lattice) : ℝ :=
  ∑ e ∈ Edge.through x c, q e ^ 2

def weighted (q : Mark → ℝ) (A j : ℕ) (x : Board S W) (c : Lattice) : ℝ :=
  (Edge.budget A x.val c : ℝ)^j * atSite q x c

theorem atSite_nonneg (q : Mark → ℝ) (x : Board S W) (c : Lattice) : 0 ≤ atSite q x c :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem rank_len (e : Mark) : (R).graph.len e = #e.support := by
  obtain ⟨a,d,l,h⟩ := e.chain.straight
  rw [Edge.support_eq h,h.dir.card_segment]
  exact h.dist

theorem fix_pit (hp : c ∈ pits x.val) (hS : c ∈ S) :
    ∃ f ∈ Edge.through x c, #f.support = 1 := by
  obtain ⟨N,hN⟩ := forced_raise (pit_rise hp)
  simp only [pit_reach hp,mem_singleton] at hN
  have hf : Fixed S W N := by
    intro z hz hs
    rw [hN z hz,ite_eq_right (show z ≠ c by rintro rfl; exact hs hS),add_zero,x.fixed z hz hs]
  let y : Board S W := ⟨N,hf⟩
  have k : Single x y c := ⟨(pit_rise hp).1,hN⟩
  let f := Edge.mk (chain k.covBy)
  have he : c ∈ f.support := mem_filter.mpr ⟨Moves.subset k.site,
    show table x.val c < table y.val c by rw [k.at_site]; omega⟩
  refine ⟨f,Edge.mem_through.mpr ⟨.inl rfl,he⟩,?_⟩
  have ht : (#f.support:ℝ) = 1 := (rank_len f).symm.trans ((R).step k.covBy)
  exact_mod_cast ht

theorem mark_fixed (hy : Fixed (region s a) M x.val) (hc : CoreBox a s c)
    (he : e ∈ Edge.through x c) (hl : #e.support ≤ s/8) :
    Fixed (region s a) M e.lo.val ∧ Fixed (region s a) M e.hi.val := by
  obtain ⟨hi,hp⟩ := Edge.mem_through.mp he
  have hf : Fixed (region s a) e.lo.val e.hi.val := by
    intro z hz ho
    have hn : z ∉ e.support := by
      intro ht
      have ht' := Edge.small_diam hp ht
      refine ho (hc.subregion ?_)
      simp only [Sweep.Inside,mem_region,Moves.interior,lowerCorner,Prod.fst_sub,
        Prod.snd_sub,abs_lt] at ht' ⊢
      omega
    rw [e.change hz,ite_eq_right hn,add_zero]
  rcases hi with rfl | rfl
  · exact ⟨hy,hy.trans hf⟩
  · exact ⟨hy.trans hf.symm,hy⟩

def factor (s : ℕ) := ((2:ℝ)^(s*s))^2 * s

theorem factor_pos (hs : 0 < s) : 0 < factor s := by
  unfold factor
  positivity

theorem one_mark (q : Mark → ℝ) (hs : 8 ≤ s) (fit : Fits n s a) (hc : CoreBox a s c)
    {y z : Board S W} (hy : Fixed (region s a) M y.val) (hz : Fixed (region s a) M z.val)
    (he : e ∈ Edge.through y c) (hl : #e.support ≤ s/8) (hp : c ∈ pits z.val) :
    q e ^ 2 ≤ 2 * (atSite q z c + factor s * patchCost R q s a M) := by
  have hcs : c ∈ S := by
    by_contra hn
    obtain ⟨ha,hb⟩ := mem_filter.mp (Edge.mem_through.mp he).2
    exact hb.ne ((e.lo.fixed c ha hn).symm.trans (e.hi.fixed c ha hn))
  obtain ⟨f,hf,ht⟩ := fix_pit hp hcs
  obtain ⟨hl₁,hu₁⟩ := mark_fixed hy hc he hl
  obtain ⟨hl₂,hu₂⟩ := mark_fixed hz hc hf (by omega)
  have low : Fixed (region s a) M (e.lo ⊓ f.lo).val := by
    intro p h hn
    rw [Board.table_inf _ _ h,← hl₁ p h hn,← hl₂ p h hn,min_self]
  have high : Fixed (region s a) M (e.hi ⊔ f.hi).val := by
    intro p h hn
    rw [Board.table_sup _ _ h,← hu₁ p h hn,← hu₂ p h hn,max_self]
  have hb : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h₁ : (R).graph.len e ≤ s := by rw [rank_len]; exact_mod_cast (show #e.support ≤ s by omega)
  have h₂ : (R).graph.len f ≤ s := by rw [rank_len,ht,Nat.cast_one]; exact hb
  have path := connect R (x := e.lo ⊓ f.lo) (y := e.hi ⊔ f.hi) hb
    ⟨inf_le_left,le_sup_left⟩ ⟨inf_le_right,le_sup_right⟩ h₁ h₂
    (Edge.mem_through.mp he).2 (Edge.mem_through.mp hf).2 .refl
  have hd := path_patch R q fit low high hb path
  have hm : q f ^ 2 ≤ atSite q z c :=
    single_le_sum (f := fun e => q e ^ 2) (fun _ _ => sq_nonneg _) hf
  unfold factor
  linarith only [hd,hm,sq_nonneg (q e - 2*q f)]

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! Combining the local incident-mark estimates on overlapping regions.
The cost is normalized by the area and by the number of fillings. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MarkComponent
open Moves SmoothGrid Embed

variable {n A j : ℕ} {W : ASM n} {U V : Set Plane} {T : Finset Lattice}
  {L D B : ℝ}

local notation "Mark" => Edge (Board (sites n) W)
local notation "R" => Board.rank (sites n) W
local notation "c₀" => (Fintype.card (Board (sites n) W) : ℝ)⁻¹

def localCost (q : Mark → ℝ) :=
  pair ((R).graph.markWeight ((n:ℝ)^2) c₀) q q + c₀ * (R).graph.form (R).z (R).coeff q + 1

private theorem form_ge_zero (q : Mark → ℝ) : 0 ≤ (R).graph.form (R).z (R).coeff q :=
  (R).graph.form_nonneg _ _ (fun i => ((R).coeff_pos i).le) q

theorem localCost_pos (hn : 0 < n) (q : Mark → ℝ) : 0 < localCost q :=
  add_pos_of_nonneg_of_pos (add_nonneg
    (pair_nonneg (fun e => ((R).graph.markWeight_pos (by positivity) (by positivity) e).le) q)
    (mul_nonneg (by positivity) (form_ge_zero q))) one_pos

private theorem pair_scale (q : Mark → ℝ) :
    pair ((R).graph.markWeight ((n:ℝ)^2) c₀) q q = c₀ * pair (R).graph.mass q q / (n:ℝ)^2 := by
  simp only [pair,Network.markWeight,Pi.smul_apply,smul_eq_mul,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem normalize (hn : 0 < n) (hT : T ⊆ sites n) (hD : 0 < D) (hB : B ≤ (n:ℝ)^2)
    (hL : 0 < L) (q : Mark → ℝ)
    (h : (∑ z ∈ T, 𝔼 x : Board (sites n) W, weighted q A j x z) ≤
      D * c₀ * pair (R).graph.mass q q + B * c₀ * (R).graph.form (R).z (R).coeff q +
      (#T:ℝ)*L^2*(1/L^2)) :
    (∑ z ∈ T, 𝔼 x : Board (sites n) W, weighted q A j x z)/(n:ℝ)^2 ≤ (D+1) * localCost q := by
  have he : 0 ≤ c₀ * (R).graph.form (R).z (R).coeff q :=
    mul_nonneg (by positivity) (form_ge_zero q)
  have ht := (Nat.cast_le.mpr (card_le_card hT)).trans (Outer.card_sites_le n)
  have hm := mul_le_mul_of_nonneg_right hB he
  have hq : 0 ≤ c₀ * pair (R).graph.mass q q :=
    mul_nonneg (by positivity) (pair_nonneg (fun e => ((R).graph.mass_pos e).le) q)
  rw [show (#T:ℝ)*L^2*(1/L^2) = #T by field_simp] at h
  rw [localCost,pair_scale,div_le_iff₀ (by positivity)]
  rw [mul_assoc,add_mul _ _ ((n:ℝ)^2), add_mul _ _ ((n:ℝ)^2),div_mul_cancel₀ _ (by positivity)]
  linarith only [h,hm,ht,hq,mul_nonneg hD.le (mul_nonneg (sq_nonneg (n:ℝ)) he),
    mul_nonneg hD.le (sq_nonneg (n:ℝ))]

def WeightedOn (U : Set Plane) (A j : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ∀ W : ASM n,
    ∀ q : Edge (Board (sites n) W) → ℝ, (∀ e, |q e| ≤ L) →
    ∀ T ⊆ sites n, (∀ z ∈ T, meshPoint n z ∈ U) →
    (∑ z ∈ T, 𝔼 x : Board (sites n) W, weighted q A j x z)/(n:ℝ)^2 ≤ D * localCost q

theorem WeightedOn.subset (h : WeightedOn V A j) (hu : U ⊆ V) : WeightedOn U A j := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨D,hD,fun L hL => ?_⟩
  filter_upwards [h L hL] with n hn W q hq T hT hU
  exact hn W q hq T hT fun z hz => hu (hU z hz)

theorem WeightedOn.union (hu : WeightedOn U A j) (hv : WeightedOn V A j) :
    WeightedOn (U ∪ V) A j := by
  obtain ⟨D,hD,h⟩ := hu
  obtain ⟨E,hE,g⟩ := hv
  refine ⟨D+E,by positivity,fun L hL => ?_⟩
  filter_upwards [h L hL,g L hL] with n hn gn W q hq T hT hU
  let P (z : Lattice) := meshPoint n z ∈ U
  rw [← sum_filter_add_sum_filter_not T P, add_div, add_mul]
  refine add_le_add (hn W q hq _ ((filter_subset _ _).trans hT) ?_)
    (gn W q hq _ ((filter_subset _ _).trans hT) ?_)
  · exact fun _ hz => (mem_filter.mp hz).2
  · intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    exact (hU _ hz).resolve_left hn

theorem WeightedOn.empty (A j : ℕ) : WeightedOn ∅ A j := by
  refine ⟨1,one_pos,fun L hL => ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn W q hq T hT hU
  have ht : T = ∅ := eq_empty_of_forall_notMem fun z hz => hU z hz
  simpa [ht] using (localCost_pos hn q).le

end AlternatingHeight.Heat.MarkComponent
