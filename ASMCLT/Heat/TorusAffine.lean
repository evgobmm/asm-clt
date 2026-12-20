module

public import ASMCLT.Heat.Period
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Torus

section
/-! Representatives and summation of periodic functions on the lifted lattice. -/

def fund (N : ℕ) := Moves.grid N 0

def rep (N : ℕ) (p : Lattice) : Lattice := (p.1 % N,p.2 % N)

def Cycle {α : Type*} (N : ℕ) (G : Lattice → α) : Prop :=
  ∀ p i, G (p + N • i) = G p

variable {N : ℕ} {p q x y : Lattice}

theorem mem_fund : p ∈ fund N ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 < N ∧ p.2 < N := by
  simp [fund,Moves.grid_mem]

theorem card_fund (N : ℕ) : #(fund N) = N^2 := by
  have hi : Function.Injective (Moves.node 0) := fun _ _ h => by
    simpa [Moves.node,Prod.ext_iff] using h
  rw [fund,Moves.grid,card_image_of_injective _ hi,card_product,card_range,sq]

theorem rep_eq (h : p ∈ fund N) : rep N p = p := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_fund.mp h
  exact Prod.ext (Int.emod_eq_of_lt ha hc) (Int.emod_eq_of_lt hb hd)

theorem rep_mem (hn : 0 < N) (p : Lattice) : rep N p ∈ fund N := by
  have h : (0:ℤ) < N := by exact_mod_cast hn
  exact mem_fund.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_nonneg _ h.ne',
    Int.emod_lt_of_pos _ h,Int.emod_lt_of_pos _ h⟩

theorem rep_cycle (N : ℕ) : Cycle N (rep N) := by
  intro p i
  simp [rep]

theorem lift_rep (N : ℕ) (p : Lattice) : ∃ i : Lattice, p = rep N p + N • i :=
  ⟨(p.1/N,p.2/N),Prod.ext (by simp [rep,Int.emod_add_mul_ediv])
    (by simp [rep,Int.emod_add_mul_ediv])⟩

theorem same_rep : rep N p = rep N q ↔ ∃ i : Lattice, p = q + N • i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := lift_rep N p
    obtain ⟨j,hj⟩ := lift_rep N q
    refine ⟨i-j,?_⟩
    rw [smul_sub]
    rw [h] at hi
    exact hi.trans ((by abel : rep N q + N • i = rep N q + N • j + (N • i - N • j)).trans
      (congrArg (· + (N • i - N • j)) hj.symm))
  · rintro ⟨i,rfl⟩
    exact rep_cycle N q i

theorem Cycle.eval_rep {α : Type*} {G : Lattice → α} (h : Cycle N G) (p : Lattice) :
    G (rep N p) = G p := by
  obtain ⟨i,hi⟩ := lift_rep N p
  exact (h _ i).symm.trans (congrArg G hi.symm)

theorem rep_add (N : ℕ) (p q : Lattice) : rep N (rep N p + q) = rep N (p + q) := by
  obtain ⟨i,hi⟩ := lift_rep N p
  apply Eq.symm
  apply same_rep.mpr
  exact ⟨i,(congrArg (· + q) hi).trans (by abel)⟩

theorem Cycle.sum_shift {G : Lattice → ℝ} (h : Cycle N G) (hn : 0 < N) (d : Lattice) :
    ∑ p ∈ fund N, G (p+d) = ∑ p ∈ fund N, G p := by
  refine sum_bij (fun p _ => rep N (p+d)) (fun _ _ => rep_mem hn _) ?_ ?_
    (fun p _ => (h.eval_rep (p+d)).symm)
  · intro p hp q hq he
    have hh := congrArg (fun x => rep N (x + -d)) he
    simpa only [rep_add,add_neg_cancel_right,rep_eq hp,rep_eq hq] using hh
  intro p hp
  exact ⟨rep N (p-d),rep_mem hn _,by rw [rep_add,sub_add_cancel,rep_eq hp]⟩

def band (N : ℕ) (x y : Lattice) : Finset Lattice := (Icc x y).image (rep N)

def Hit (N : ℕ) (x y p : Lattice) : Prop := rep N p ∈ band N x y

theorem hit_iff : Hit N x y p ↔ ∃ i : Lattice, x + N • i ≤ p ∧ p ≤ y + N • i := by
  rw [Hit,band,mem_image]
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨i,rfl⟩ := same_rep.mp he.symm
    refine ⟨i,?_⟩
    simp only [Prod.le_def,mem_Icc,Prod.fst_add,Prod.snd_add] at hq ⊢
    omega
  rintro ⟨i,ha,hb⟩
  refine ⟨p-N • i,?_,(same_rep.mpr ⟨i,(sub_add_cancel ..).symm⟩).symm⟩
  simp only [Prod.le_def,mem_Icc,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢
  omega

theorem hit_of_mem (N : ℕ) (h : p ∈ Icc x y) : Hit N x y p := mem_image_of_mem _ h

theorem shift_hit (N : ℕ) (x y p i : Lattice) :
    Hit N (x + N • i) (y + N • i) p ↔ Hit N x y p := by
  rw [hit_iff,hit_iff]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨i+j,by rw [smul_add,← add_assoc,← add_assoc]; exact h⟩
  rintro ⟨j,h⟩
  exact ⟨j-i,by rw [smul_sub,add_assoc,add_assoc y,add_sub_cancel]; exact h⟩

theorem band_card (hs : y-x ∈ fund N) : #(band N x y) = #(Icc x y) := by
  have h (p : Lattice) (hp : p ∈ Icc x y) : p-x ∈ fund N := by
    simp only [mem_fund,mem_Icc,Prod.le_def,Prod.fst_sub,Prod.snd_sub] at hp hs ⊢
    omega
  apply card_image_of_injOn
  intro p hp q hq he
  have ht := congrArg (fun z => rep N (z + -x)) he
  simp only [rep_add] at ht
  rw [← sub_eq_add_neg,← sub_eq_add_neg,rep_eq (h p hp),rep_eq (h q hq)] at ht
  exact sub_left_injective ht

theorem hit_sum (hn : 0 < N) (x y : Lattice) :
    (∑ p ∈ fund N, if Hit N x y p then (1:ℝ) else 0) = #(band N x y) := by
  have ht : (fund N).filter (Hit N x y) = band N x y := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,he⟩
      rwa [Hit,rep_eq hp] at he
    intro he
    have hp : p ∈ fund N := by
      obtain ⟨q,_,rfl⟩ := mem_image.mp he
      exact rep_mem hn q
    exact ⟨hp,by rw [Hit,rep_eq hp]; exact he⟩
  rw [← sum_filter,ht,sum_const,nsmul_eq_mul,mul_one]
end

section
/-! Periodic summation by parts and the affine-profile current identity.
The flat convention uses back-flat rises and front-flat lowerings. -/

open Moves (ex ey)

variable {N : ℕ} {k : Lattice} {u : Period N k} {x y : Lattice}

theorem mono (u : Period N k) (h : x ≤ y) : u.H x ≤ u.H y := by
  have := u.valid x (Set.mem_univ _) y (Set.mem_univ _)
  simp only [Prod.le_def,distanceCost] at h this
  omega

theorem steps (u : Period N k) (x : Lattice) :
    u.H x ≤ u.H (x+ex) ∧ u.H (x+ex) ≤ u.H x + 1 ∧
    u.H x ≤ u.H (x+ey) ∧ u.H (x+ey) ≤ u.H x + 1 := by
  have ha := u.valid (x+ex) (Set.mem_univ _) x (Set.mem_univ _)
  have hb := u.valid (x+ey) (Set.mem_univ _) x (Set.mem_univ _)
  exact ⟨mono u (by simp [ex,Prod.le_def]),by simpa [distanceCost,ex] using ha,
    mono u (by simp [ey,Prod.le_def]),by simpa [distanceCost,ey] using hb⟩

def Back (u : Period N k) (x : Lattice) :=
  u.H (x-ex) = u.H x ∧ u.H (x-ey) = u.H x

def Front (u : Period N k) (x : Lattice) :=
  u.H (x+ex) = u.H x ∧ u.H (x+ey) = u.H x

def Rise (u : Period N k) (x : Lattice) := Back u x ∧ ¬Front u x

def Fall (u : Period N k) (x : Lattice) := Front u x ∧ ¬Back u x

def A (u : Period N k) (x : Lattice) : ℝ := if Back u x then 1 else 0

def B (u : Period N k) (x : Lattice) : ℝ := if Front u x then 1 else 0

def dy (u : Period N k) (x : Lattice) : ℝ := (u.H (x+ey) : ℝ) - u.H x

theorem root_eq (u : Period N k) (x : Lattice) (g : ℝ) :
    g * (B u x - A u x) = (if Fall u x then g else 0) - (if Rise u x then g else 0) := by
  by_cases h : Front u x <;> by_cases t : Back u x <;> simp [B,A,Fall,Rise,h,t]

theorem back_cycle (u : Period N k) (x i : Lattice) :
    Back u (x + N • i) ↔ Back u x := by
  simp only [Back,add_sub_right_comm x (N • i),u.wind,add_left_inj]

theorem front_cycle (u : Period N k) (x i : Lattice) :
    Front u (x + N • i) ↔ Front u x := by
  simp only [Front,add_right_comm x (N • i),u.wind,add_left_inj]

theorem dy_cycle (u : Period N k) : Cycle N (dy u) := by
  intro p i
  simp only [dy,add_right_comm p (N • i),u.wind,Int.cast_add,add_sub_add_right_eq_sub]

theorem cell (u : Period N k) (x : Lattice) :
    B u x - A u (x+ex+ey) = dy u (x+ex) - dy u x := by
  have ha := steps u x
  have hb := (steps u (x+ex)).2.2
  have hc := (steps u (x+ey)).1
  have hd := (steps u (x+ey)).2.1
  rw [add_right_comm] at hc hd
  have he : (if Front u x then (1:ℤ) else 0) - (if Back u (x+ex+ey) then 1 else 0) =
      (u.H (x+ex+ey) - u.H (x+ex)) - (u.H (x+ey) - u.H x) := by
    by_cases t : Front u x <;> by_cases s : Back u (x+ex+ey) <;>
      simp only [t,s,ite_false,ite_true] <;>
      simp only [Back,Front,show x+ex+ey-ex = x+ey by abel,add_sub_cancel_right] at t s <;> omega
  have he' := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at he'
  exact he'

def cellWork (G : Lattice → ℝ) (u : Period N k) (x : Lattice) :=
  B u x * (G x - G (x+ex+ey)) + (1-dy u x) * (G (x+ex+ey) - G (x+ey))

theorem current (hn : 0 < N) (u : Period N k) {G : Lattice → ℝ} (h : Cycle N G) :
    (∑ x ∈ fund N, G x * (B u x - A u x)) = ∑ x ∈ fund N, cellWork G u x := by
  have ha : Cycle N (fun x => G x * A u x) := by
    intro x i
    simp only [A,h x i,back_cycle]
  have hb : Cycle N (fun x => (dy u x - 1) * G (x+ey)) := by
    intro x i
    simp only [dy_cycle u x i,add_right_comm x (N • i),h _ i]
  have h₁ := ha.sum_shift hn (ex+ey)
  have h₂ := hb.sum_shift hn ex
  simp only [← add_assoc] at h₁
  simp only [mul_sub,sum_sub_distrib]
  rw [← h₁,← sum_sub_distrib]
  calc
    _ = ∑ x ∈ fund N, (cellWork G u x + ((dy u (x+ex)-1) * G (x+ex+ey) -
        (dy u x-1) * G (x+ey))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [show A u (x+ex+ey) = B u x - (dy u (x+ex) - dy u x) from
        by linarith only [cell u x],cellWork]
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,h₂,sub_self,add_zero]

theorem sum_flux (hn : 0 < N) (u : Period N k) :
    ∑ x ∈ fund N, (B u x - A u x) = 0 := by
  simpa [cellWork] using current hn u (G := fun _ => 1) (fun _ _ => rfl)
end

end AlternatingHeight.Heat.Torus

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Torus

section
/-! A rise selects a unique straight lifted interval, of length at most N-1.
Nonzero windings guarantee that the flat run stops before wrapping. -/

open Moves (ex ey)

variable {N : ℕ} {k x y z : Lattice} {u : Period N k}

def Positive (k : Lattice) := 0 < k.1 ∧ 0 < k.2

structure Span (u : Period N k) (x y : Lattice) : Prop where
  root : Rise u x
  le : x ≤ y
  flat : u.H y = u.H x
  stop : u.H (y+ex) = u.H y + 1 ∧ u.H (y+ey) = u.H y + 1
  width : y.1-x.1+2 ≤ N ∧ y.2-x.2+2 ≤ N

theorem Back.short (h : Back u x) (hk : Positive k) (hl : x ≤ y) (he : u.H y = u.H x) :
    y.1-x.1+2 ≤ N ∧ y.2-x.2+2 ≤ N := by
  have a : ¬x-ex + N • ex ≤ y := by
    intro ht
    have hu := mono u ht
    rw [u.wind,h.1,he] at hu
    simp [dotZ,ex] at hu
    exact hk.1.not_ge hu
  have b : ¬x-ey + N • ey ≤ y := by
    intro ht
    have hu := mono u ht
    rw [u.wind,h.2,he] at hu
    simp [dotZ,ey] at hu
    exact hk.2.not_ge hu
  simp [Prod.le_def,ex,ey] at a b hl
  omega

theorem Rise.line (h : Rise u x) (hl : x ≤ y) (he : u.H y = u.H x)
    (hm : x ≤ z) (hf : u.H z = u.H x) :
    (x.1 = y.1 ∧ x.1 = z.1) ∨ (x.2 = y.2 ∧ x.2 = z.2) := by
  have ht (d : Lattice) (hd : x ≤ x+d) (hh : u.H (x+d) ≠ u.H x) :
      ¬x+d ≤ y ∧ ¬x+d ≤ z :=
    ⟨fun h' => hh (le_antisymm ((mono u h').trans_eq he) (mono u hd)),
     fun h' => hh (le_antisymm ((mono u h').trans_eq hf) (mono u hd))⟩
  have hn := h.2
  unfold Front at hn
  by_cases hu : u.H (x+ex) = u.H x
  · have := ht ey (by simp [Prod.le_def,ey]) (fun hv => hn ⟨hu,hv⟩)
    simp [Prod.le_def,ey] at this hl hm
    omega
  have := ht ex (by simp [Prod.le_def,ex]) hu
  simp [Prod.le_def,ex] at this hl hm
  omega

theorem rise_span (hk : Positive k) (h : Rise u x) : ∃ y, Span u x y := by
  let S := (Icc x (x + ((N:ℤ),(N:ℤ)))).filter (fun y => u.H y = u.H x)
  have hm (q) (hl : x ≤ q) (he : u.H q = u.H x) : q ∈ S := by
    have hb := Back.short h.1 hk hl he
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,?_⟩,he⟩
    simp only [Prod.le_def,Prod.fst_add,Prod.snd_add]
    omega
  obtain ⟨y,hy,ht⟩ := exists_max_image S (fun y => y.1+y.2) ⟨x,hm x le_rfl rfl⟩
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have hl := (mem_Icc.mp hy).1
  refine ⟨y,h,hl,he,?_,Back.short h.1 hk hl he⟩
  have hu (q) (h1 : y ≤ q) (h2 : u.H q ≤ u.H y + 1) (h3 : y.1+y.2 < q.1+q.2) :
      u.H q = u.H y + 1 := by
    have := mono u h1
    by_contra hn
    exact h3.not_ge (ht q (hm q (hl.trans h1) (by omega)))
  have hq := steps u y
  exact ⟨hu _ (by simp [Prod.le_def,ex]) hq.2.1 (by simp [ex]),
    hu _ (by simp [Prod.le_def,ey]) hq.2.2.2 (by simp [ey])⟩

namespace Span

variable (h : Span u x y)
include h

theorem axis : x.1 = y.1 ∨ x.2 = y.2 :=
  (Rise.line h.root h.le h.flat h.le h.flat).imp And.left And.left

theorem last (hz : x ≤ z) (he : u.H z = u.H x) : z ≤ y := by
  have ha : ¬y+ex ≤ z := by
    intro ht
    have := mono u ht
    rw [h.stop.1,h.flat,he] at this
    omega
  have hb : ¬y+ey ≤ z := by
    intro ht
    have := mono u ht
    rw [h.stop.2,h.flat,he] at this
    omega
  have ht := Rise.line h.root h.le h.flat hz he
  simp only [ex,ey,Prod.le_def,Prod.fst_add,Prod.snd_add] at ha hb ⊢
  omega

theorem flat_on (hz : z ∈ Icc x y) : u.H z = u.H x :=
  le_antisymm ((mono u (mem_Icc.mp hz).2).trans_eq h.flat) (mono u (mem_Icc.mp hz).1)

theorem unique (hz : Span u x z) : y = z :=
  le_antisymm (hz.last h.le h.flat) (h.last hz.le hz.flat)

theorem shift (i : Lattice) : Span u (x + N • i) (y + N • i) := by
  refine ⟨⟨(back_cycle ..).mpr h.root.1,mt (front_cycle ..).mp h.root.2⟩,
    ?_,?_,?_,?_⟩
  · have := h.le
    simp only [Prod.le_def,Prod.fst_add,Prod.snd_add] at this ⊢
    omega
  · rw [u.wind,u.wind,h.flat]
  · simp only [add_right_comm y (N • i),u.wind,h.stop.1,h.stop.2]
    omega
  have hw := h.width
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem displacement : y-x ∈ fund N := by
  have hw := h.width
  have hl := h.le
  simp only [Prod.le_def,mem_fund,Prod.fst_sub,Prod.snd_sub] at hl ⊢
  omega

theorem length : #(band N x y) = (y.1-x.1 + (y.2-x.2) + 1).toNat := by
  rw [band_card h.displacement,card_Icc_prod,Int.card_Icc,Int.card_Icc]
  rcases h.axis with ha|hb
  · rw [ha]
    simp
    omega
  rw [hb]
  simp
  omega

theorem short : #(band N x y) < N := by
  rw [h.length]
  have hw := h.width
  have ha := h.axis
  have := h.le
  simp only [Prod.le_def] at this
  omega

omit h in
private theorem no_wrap {a b p i : ℤ} (hw : b-a+2 ≤ N)
    (ha : a + N*i ≤ p) (hb : p ≤ b + N*i)
    (hc : a-1 ≤ p) (hd : p ≤ b+1) : a ≤ p ∧ p ≤ b := by
  rcases lt_trichotomy i 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (Int.natCast_nonneg N)
    rw [mul_neg_one] at this
    omega
  · rw [h,mul_zero] at ha hb
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) (Int.natCast_nonneg N)
  rw [mul_one] at this
  omega

theorem local_hit (hz : Hit N x y z)
    (h₁ : x.1 - 1 ≤ z.1) (h₂ : x.2 - 1 ≤ z.2)
    (h₃ : z.1 ≤ y.1 + 1) (h₄ : z.2 ≤ y.2 + 1) : z ∈ Icc x y := by
  obtain ⟨i,ha,hb⟩ := hit_iff.mp hz
  simp [Prod.le_def] at ha hb
  have hx := no_wrap h.width.1 ha.1 hb.1 h₁ h₃
  have hy := no_wrap h.width.2 ha.2 hb.2 h₂ h₄
  exact mem_Icc.mpr ⟨⟨hx.1,hy.1⟩,hx.2,hy.2⟩

end Span
end

section
/-! The translated interval update preserves all inequalities and the two
windings. Heights are reanchored after the move. -/

open Moves (ex ey)

variable {N : ℕ} {k x y p q : Lattice} {u v : Period N k}

def inc (N : ℕ) (x y p : Lattice) : ℤ := if Hit N x y p then 1 else 0

theorem inc_cycle (N : ℕ) (x y : Lattice) : Cycle N (inc N x y) := by
  intro p i
  have he : Hit N x y (p+N • i) ↔ Hit N x y p := by rw [Hit,Hit,rep_cycle N p i]
  exact if_congr he rfl rfl

theorem inc_mem (N : ℕ) (h : p ∈ Icc x y) : inc N x y p = 1 :=
  ite_eq_left (hit_of_mem _ h)

theorem inc_off (h : ¬Hit N x y p) : inc N x y p = 0 := ite_eq_right h

namespace Span

variable (h : Span u x y)
include h

private theorem strict_local (hp : p ∈ Icc x y) (hq : q ∉ Icc x y) :
    u.H p < u.H q + distanceCost p q := by
  rw [h.flat_on hp]
  have hl := (mem_Icc.mp hp).1
  by_cases ha : x ≤ q
  · have he : u.H q ≠ u.H x := fun t => hq (mem_Icc.mpr ⟨ha,h.last ha t⟩)
    have := mono u ha
    unfold distanceCost
    omega
  have h₁ := u.valid (x-ex) (Set.mem_univ _) q (Set.mem_univ _)
  have h₂ := u.valid (x-ey) (Set.mem_univ _) q (Set.mem_univ _)
  rw [h.root.1.1] at h₁
  rw [h.root.1.2] at h₂
  simp only [ex,ey,Prod.le_def,Prod.fst_sub,Prod.snd_sub,distanceCost] at h₁ h₂ ha hl ⊢
  omega

theorem strict (hp : Hit N x y p) (hq : ¬Hit N x y q) :
    u.H p < u.H q + distanceCost p q := by
  obtain ⟨i,hp⟩ := hit_iff.mp hp
  exact (h.shift i).strict_local (mem_Icc.mpr hp)
    (fun t => hq (hit_iff.mpr ⟨i,mem_Icc.mp t⟩))

def raise (h : Span u x y) : Period N k where
  H z := u.H z + inc N x y z - inc N x y 0
  zero := by simp [u.zero]
  valid a _ b _ := by
    have := u.valid a (Set.mem_univ _) b (Set.mem_univ _)
    dsimp only
    by_cases ha : Hit N x y a <;> by_cases hb : Hit N x y b
    · simp only [inc,ha,hb,ite_true]; omega
    · have := h.strict ha hb
      simp only [inc,ha,hb,ite_true,ite_false]
      omega
    · simp only [inc,ha,hb,ite_true,ite_false]; omega
    · simp only [inc,ha,hb,ite_false]; omega
  wind a i := by rw [u.wind,inc_cycle N x y a i]; ring

theorem raise_H (p : Lattice) :
    h.raise.H p = u.H p + inc N x y p - inc N x y 0 := rfl

theorem raise_shift (i : Lattice) : (h.shift i).raise = h.raise := by
  apply Period.ext
  funext p
  simp only [raise_H,inc,shift_hit]

theorem raise_on (hp : p ∈ Icc x y) :
    h.raise.H p = u.H x + 1 - inc N x y 0 := by
  rw [h.raise_H,h.flat_on hp,inc_mem N hp]

theorem left : x ∈ Icc x y := mem_Icc.mpr ⟨le_rfl,h.le⟩
theorem right : y ∈ Icc x y := mem_Icc.mpr ⟨h.le,le_rfl⟩

private theorem off (hp : p ∈ Icc x y) (d : Lattice)
    (hd : d = ex ∨ d = ey ∨ d = -ex ∨ d = -ey) (hm : p+d ∉ Icc x y) :
    inc N x y (p+d) = 0 := by
  apply inc_off
  intro hu
  apply hm
  apply h.local_hit hu <;> rcases hd with rfl|rfl|rfl|rfl <;>
    simp [Prod.le_def,ey,ex] at hp ⊢ <;> omega

private theorem before :
    inc N x y (x-ex) = 0 ∧ inc N x y (x-ey) = 0 := by
  simp only [sub_eq_add_neg]
  exact ⟨h.off h.left (-ex) (by simp) (by simp [Prod.le_def,ex]),
    h.off h.left (-ey) (by simp) (by simp [Prod.le_def,ey])⟩

private theorem after :
    inc N x y (y+ex) = 0 ∧ inc N x y (y+ey) = 0 :=
  ⟨h.off h.right ex (by simp) (by simp [Prod.le_def,ex]),
   h.off h.right ey (by simp) (by simp [Prod.le_def,ey])⟩

theorem raised_front : Front h.raise y := by
  rw [Front,h.raise_on h.right,h.raise_H,h.raise_H,h.after.1,h.after.2,h.stop.1,h.stop.2,h.flat]
  simp

theorem raised_not_back : ¬Back h.raise y := by
  intro ha
  rcases h.axis with h1|h2
  · have hi := h.off h.right (-ex) (by simp) (by simp [Prod.le_def,ex,h1])
    have hu := ha.1
    rw [← sub_eq_add_neg] at hi
    rw [h.raise_on h.right,h.raise_H,hi] at hu
    have := mono u (show y-ex ≤ y by simp [Prod.le_def,ex])
    rw [h.flat] at this
    omega
  have hi := h.off h.right (-ey) (by simp) (by simp [Prod.le_def,ey,h2])
  have hu := ha.2
  rw [← sub_eq_add_neg] at hi
  rw [h.raise_on h.right,h.raise_H,hi] at hu
  have := mono u (show y-ey ≤ y by simp [Prod.le_def,ey])
  rw [h.flat] at this
  omega

theorem raised_fall : Fall h.raise y := ⟨h.raised_front,h.raised_not_back⟩

theorem raised_start :
    h.raise.H (x-ex) = h.raise.H x - 1 ∧ h.raise.H (x-ey) = h.raise.H x - 1 := by
  rw [h.raise_on h.left,h.raise_H,h.raise_H,h.before.1,h.before.2,h.root.1.1,h.root.1.2]
  omega

end Span

def dual (u : Period N k) : Period N k where
  H p := -u.H (-p)
  zero := by simp [u.zero]
  valid p _ q _ := by
    have := u.valid (-q) (Set.mem_univ _) (-p) (Set.mem_univ _)
    simp only [distanceCost,Prod.fst_neg,Prod.snd_neg] at this ⊢
    omega
  wind p i := by
    rw [show -(p + N • i) = -p + N • (-i) by rw [smul_neg]; abel,u.wind]
    simp [dotZ]
    ring

theorem dual_H (u : Period N k) (p : Lattice) : (dual u).H p = -u.H (-p) := rfl

theorem dual_dual (u : Period N k) : dual (dual u) = u := by
  ext p
  simp [dual_H]

theorem dual_rise : Rise (dual u) (-x) ↔ Fall u x := by
  simp [Rise,Fall,Front,Back,dual_H,sub_eq_add_neg,add_comm]

theorem dual_inc (N : ℕ) (x y p : Lattice) :
    inc N (-y) (-x) p = inc N x y (-p) := by
  have he : Hit N (-y) (-x) p ↔ Hit N x y (-p) := by
    rw [hit_iff,hit_iff]
    constructor <;> rintro ⟨i,hi⟩ <;> refine ⟨-i,?_⟩ <;>
      simp only [smul_neg,Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
        at hi ⊢ <;> omega
  exact if_congr he rfl rfl

namespace Span

variable (h : Span u x y)
include h

theorem reverse : Span (dual h.raise) (-y) (-x) := by
  refine ⟨dual_rise.mpr h.raised_fall,?_,?_,?_,?_⟩
  · have := h.le
    simp only [Prod.le_def,Prod.fst_neg,Prod.snd_neg] at this ⊢
    omega
  · rw [dual_H,dual_H,neg_neg,neg_neg,h.raise_on h.left,h.raise_on h.right]
  · simp only [dual_H,neg_neg,show -(-x+ex) = x-ex by abel,show -(-x+ey) = x-ey by abel,
      h.raised_start.1,h.raised_start.2]
    omega
  have := h.width
  simp only [Prod.fst_neg,Prod.snd_neg]
  omega

theorem reverse_raise : h.reverse.raise = dual u := by
  ext p
  rw [raise_H,dual_H,h.raise_H,dual_H,dual_inc,dual_inc,neg_zero]
  omega

end Span
end

section
/-! Lifted upward moves are in bijection with downward moves. The marked
endpoints on the upper board are evaluated at their natural lifts. -/

variable {N : ℕ} {k x y z t : Lattice} {u v : Period N k}

theorem Span.initial_eq (h : Span u x y) (g : Span v z t)
    (hu : h.raise = g.raise) (hy : y = t) : x = z ∧ u = v := by
  subst t
  have h' := h.reverse
  rw [hu] at h'
  have he : x = z := neg_injective (h'.unique g.reverse)
  subst z
  refine ⟨rfl,?_⟩
  ext p
  have hm := h.raise_H p
  rw [hu,g.raise_H] at hm
  omega

theorem fall_span (hk : Positive k) (h : Fall v y) :
    ∃ (u : Period N k) (x : Lattice) (g : Span u x y), g.raise = v := by
  obtain ⟨p,hp⟩ := rise_span hk (dual_rise.mpr h)
  have hh : ∃ (u : Period N k) (x : Lattice) (g : Span u x (- -y)), g.raise = v :=
    ⟨_,_,hp.reverse,by rw [hp.reverse_raise,dual_dual]⟩
  simpa only [neg_neg] using hh

abbrev Root (N : ℕ) (k : Lattice) := Period N k × Lattice

def tip (hk : Positive k) (a : Root N k) : Lattice :=
  if h : Rise a.1 a.2 then (rise_span hk h).choose else a.2

theorem tip_span (hk : Positive k) {a : Root N k} (ha : Rise a.1 a.2) :
    Span a.1 a.2 (tip hk a) := by
  rw [tip,dite_eq_left ha]
  exact (rise_span hk ha).choose_spec

def upper (hk : Positive k) (a : Root N k) : Period N k :=
  if h : Rise a.1 a.2 then (tip_span hk h).raise else a.1

theorem tip_eq (hk : Positive k) (h : Span u x y) :
    tip hk (u,x) = y := (tip_span (a := (u,x)) hk h.root).unique h

theorem upper_eq (hk : Positive k) (h : Span u x y) :
    upper hk (u,x) = h.raise := by
  have he : Rise (u,x).1 (u,x).2 := h.root
  rw [upper,dite_eq_left he]
  ext p
  rw [Span.raise_H,Span.raise_H,tip_eq hk h]

theorem fall_cycle : Cycle N (Fall u) := by
  intro p i
  exact propext (and_congr (front_cycle ..) (not_congr (back_cycle ..)))

variable [NeZero N]

def sources (N : ℕ) [NeZero N] (k : Lattice) :=
  (univ ×ˢ fund N).filter (fun a : Root N k => Rise a.1 a.2)

def targets (N : ℕ) [NeZero N] (k : Lattice) :=
  (univ ×ˢ fund N).filter (fun a : Root N k => Fall a.1 a.2)

theorem mem_sources {a : Root N k} : a ∈ sources N k ↔ a.2 ∈ fund N ∧ Rise a.1 a.2 := by
  simp [sources]

theorem mem_targets {a : Root N k} : a ∈ targets N k ↔ a.2 ∈ fund N ∧ Fall a.1 a.2 := by
  simp [targets]

variable (hk : Positive k)

def dest (hk : Positive k) (a : Root N k) : Root N k := (upper hk a,rep N (tip hk a))

theorem dest_mem (a : Root N k) (ha : a ∈ sources N k) : dest hk a ∈ targets N k := by
  have hr := (mem_sources.mp ha).2
  refine mem_targets.mpr ⟨rep_mem (Nat.pos_of_ne_zero (NeZero.ne N)) _,?_⟩
  change Fall (upper hk a) (rep N (tip hk a))
  rw [upper,dite_eq_left hr,fall_cycle.eval_rep]
  exact (tip_span hk hr).raised_fall

theorem dest_inj (a : Root N k) (ha : a ∈ sources N k)
    (b : Root N k) (hb : b ∈ sources N k) (he : dest hk a = dest hk b) : a = b := by
  obtain ⟨ha,hr⟩ := mem_sources.mp ha
  obtain ⟨hb,hs⟩ := mem_sources.mp hb
  have hu : upper hk a = upper hk b := congrArg Prod.fst he
  have ht : rep N (tip hk a) = rep N (tip hk b) := congrArg Prod.snd he
  rw [upper,upper,dite_eq_left hr,dite_eq_left hs] at hu
  obtain ⟨i,hi⟩ := same_rep.mp ht
  obtain ⟨hx,hv⟩ := (tip_span hk hr).initial_eq ((tip_span hk hs).shift i)
    (by rw [Span.raise_shift]; exact hu) hi
  exact Prod.ext hv ((rep_eq ha).symm.trans ((same_rep.mpr ⟨i,hx⟩).trans (rep_eq hb)))

theorem dest_surj (b : Root N k) (hb : b ∈ targets N k) :
    ∃ a, ∃ _ : a ∈ sources N k, dest hk a = b := by
  obtain ⟨hb,hf⟩ := mem_targets.mp hb
  obtain ⟨u,x,h,he⟩ := fall_span hk hf
  obtain ⟨i,hi⟩ := lift_rep N x
  have hx : x + N • (-i) = rep N x := by
    rw [smul_neg,← sub_eq_add_neg]
    exact sub_eq_of_eq_add hi
  refine ⟨(u,x + N • (-i)),mem_sources.mpr ⟨?_,(h.shift (-i)).root⟩,?_⟩
  · exact hx.symm ▸ rep_mem (Nat.pos_of_ne_zero (NeZero.ne N)) x
  rw [dest,tip_eq hk (h.shift (-i)),upper_eq hk (h.shift (-i)),h.raise_shift (-i),he,
    rep_cycle N b.2 (-i),rep_eq hb]

include hk in
theorem exchange (G : Period N k → Lattice → ℝ) (hG : ∀ u, Cycle N (G u)) :
    (∑ a ∈ sources N k, G (upper hk a) (tip hk a)) = ∑ b ∈ targets N k, G b.1 b.2 := by
  refine sum_bij (fun a _ => dest hk a) (dest_mem hk) (dest_inj hk) (dest_surj hk) ?_
  exact fun a _ => ((hG _).eval_rep _).symm

theorem pair (G : Period N k → Lattice → ℝ) (hG : ∀ u, Cycle N (G u)) :
    (∑ u, ∑ p ∈ fund N, G u p * (B u p - A u p)) =
    ∑ a ∈ sources N k, (G (upper hk a) (tip hk a) - G a.1 a.2) := by
  rw [sum_sub_distrib,exchange hk G hG,targets,sources,sum_filter,sum_filter,
    sum_product,sum_product]
  simp only [root_eq,sum_sub_distrib]
end

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Evaluation of the torus current at a profile with fixed affine windings. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus

open Moves (ex ey)

variable {N : ℕ} {k : Lattice}

def plane (N : ℕ) (k p : Lattice) : ℝ :=
  (k.1:ℝ)/N * p.1 + (k.2:ℝ)/N * p.2

def offset (u : Period N k) (p : Lattice) : ℝ := (u.H p:ℝ) - plane N k p

theorem plane_wind (hn : 0 < N) (k p i : Lattice) :
    plane N k (p + N • i) = plane N k p + dotZ k i := by
  simp [plane,dotZ]
  field_simp
  ring

theorem offset_cycle (hn : 0 < N) (u : Period N k) : Cycle N (offset u) := by
  intro p i
  rw [offset,offset,u.wind,plane_wind hn,Int.cast_add,add_sub_add_right_eq_sub]

theorem dy_sum (hn : 0 < N) (u : Period N k) :
    (∑ p ∈ fund N, dy u p) = (N:ℝ)^2 * ((k.2:ℝ)/N) := by
  have he (p : Lattice) : dy u p = offset u (p+ey) - offset u p + (k.2:ℝ)/N := by
    simp [dy,offset,plane,ey]
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,(offset_cycle hn u).sum_shift hn ey,
    sub_self,zero_add,sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow]

private theorem six (u : Period N k) (x : Lattice) :
    B u x * ((u.H x : ℝ) - u.H (x+ex+ey)) +
      (1-dy u x) * ((u.H (x+ex+ey) : ℝ) - u.H (x+ey)) = 1-dy u x-B u x := by
  have ha := steps u x
  have hb := (steps u (x+ex)).2.2
  have hc := (steps u (x+ey)).2.1
  rw [add_right_comm] at hc
  by_cases b : u.H (x+ey) = u.H x
  · by_cases a : u.H (x+ex) = u.H x
    · simp [B,Front,a,b,dy]
    have h : u.H (x+ex+ey) = u.H x + 1 := by omega
    simp [B,Front,a,b,h,dy]
  have h : u.H (x+ey) = u.H x + 1 := by omega
  simp [B,Front,dy,h]

theorem affine_work (u : Period N k) (x : Lattice) :
    cellWork (offset u) u x =
      ((k.1:ℝ)/N + (k.2:ℝ)/N - 1) * B u x + (1-(k.1:ℝ)/N) * (1-dy u x) := by
  have a : plane N k (x+ex+ey) = plane N k x + (k.1:ℝ)/N + (k.2:ℝ)/N := by
    simp [plane,ex,ey]
    ring
  have b : plane N k (x+ey) = plane N k x + (k.2:ℝ)/N := by
    simp [plane,ey]
    ring
  simp only [cellWork,offset,a,b]
  linear_combination six u x

theorem affine_current (hn : 0 < N) (u : Period N k) :
    (∑ x ∈ fund N, offset u x * (B u x - A u x)) =
      ((k.1:ℝ)/N + (k.2:ℝ)/N - 1) * (∑ x ∈ fund N, B u x) +
      (N:ℝ)^2 * (1-(k.1:ℝ)/N) * (1-(k.2:ℝ)/N) := by
  rw [current hn u (offset_cycle hn u)]
  simp only [affine_work,sum_add_distrib,← mul_sum,sum_sub_distrib,dy_sum hn,
    sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow]
  ring

end AlternatingHeight.Heat.Torus
