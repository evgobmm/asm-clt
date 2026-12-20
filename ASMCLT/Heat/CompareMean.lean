module

public import ASMCLT.Heat.ConcentratePath
public import ASMCLT.Heat.EntropyClip

@[expose] public section

noncomputable section
/-! Rates for updates with a common threshold. -/

open Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Law

variable {I X Y : Type} [Fintype I] (w : I → ℝ) (T : I → X → X)

def drift (f : X → ℝ) (x : X) := ∑ i, w i * (f (T i x) - f x)

def Invariant (μ : Law X) := ∀ f, μ.avg (drift w T f) = 0

theorem invariant_iff (μ : Law X) (hs : 0 < ∑ i, w i) :
    Invariant w T μ ↔ Stationary (fun i => w i / ∑ j, w j) T μ := by
  let d := ∑ i, w i
  have h (f : X → ℝ) :
      drift w T f = d • (update (fun i => w i / d) T f - f) := by
    ext x
    simp only [drift, update, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib,mul_sum,← mul_assoc]
    have ha (i : I) : d * (w i / d) = w i := mul_div_cancel₀ _ hs.ne'
    simp only [ha,← sum_mul]
    rfl
  unfold Invariant Stationary
  apply forall_congr'
  intro f
  rw [h,map_smul,map_sub,smul_eq_mul,mul_eq_zero,or_iff_right (show d ≠ 0 from hs.ne'),
    sub_eq_zero]

theorem joint_invariant [Fintype X] [Fintype Y] (A : I → X → X) (B : I → Y → Y)
    (μ : Law X) (ν : Law Y) (hw : 0 ≤ w) (hs : 0 < ∑ i, w i)
    (ha : Invariant w A μ) (hb : Invariant w B ν) :
    ∃ π, Joint μ ν π ∧ Invariant w (fun i => Prod.map (A i) (B i)) π := by
  simp only [invariant_iff w _ _ hs] at ha hb ⊢
  exact coupling _ A B μ ν (fun i => div_nonneg (hw i) hs.le)
    (by rw [← sum_div,div_self hs.ne']) ha hb

/-- Truncated tail probabilities, using the last clock for all longer cutoffs. -/
def tail (L j : ℕ) : ℝ := if j < L then ((j:ℝ)+1)⁻¹ else 0

def rate (L j : ℕ) := tail L j - tail L (j+1)

theorem rate_nonneg (L j : ℕ) : 0 ≤ rate L j := by
  unfold rate tail
  split_ifs
  · apply sub_nonneg.mpr
    apply inv_anti₀ (by positivity)
    push_cast
    linarith
  · simp; positivity
  · omega
  · simp

theorem rate_sum (L : ℕ) (m : ℕ) (hm : m < L) :
    (∑ j ∈ range L, if m ≤ j then rate L j else 0) = ((m:ℝ)+1)⁻¹ := by
  let u (j : ℕ) := tail L (max m j)
  have e (j : ℕ) : (if m ≤ j then rate L j else 0) = u j - u (j+1) := by
    unfold u rate
    split
    · next h => rw [max_eq_right h,max_eq_right (by omega)]
    · next h => rw [max_eq_left (by omega),max_eq_left (by omega),sub_self]
  simp only [e]
  rw [sum_range_sub']
  simp [u,tail,hm,show L ≠ 0 by omega]

theorem rate_zero (L : ℕ) (h : 2 ≤ L) : rate L 0 = 1/2 := by
  unfold rate tail
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  norm_num

abbrev Bell {P : Type} (S : Finset P) (L : ℕ) := Fin L × ↥S × Bool

variable {P : Type} {S : Finset P} {L : ℕ}

def weight (i : Bell S L) := rate L i.1.val

theorem weight_nonneg : 0 ≤ (weight : Bell S L → ℝ) := fun _ => rate_nonneg _ _

theorem weight_sum (hs : S.Nonempty) (hl : 2 ≤ L) :
    0 < ∑ i : Bell S L, weight i := by
  obtain ⟨p,hp⟩ := hs
  refine sum_pos' (fun _ _ => weight_nonneg _) ⟨(⟨0,by omega⟩,⟨p,hp⟩,true),mem_univ _,?_⟩
  change 0 < rate L 0
  rw [rate_zero L hl]
  norm_num

def ringClock (up down : P → ℕ → X → X) (i : Bell S L) :=
  (if i.2.2 then up else down) i.2.1.val (i.1.val + 1)

theorem drift_formula (L : ℕ) (S : Finset P) (up down : P → ℕ → X → X)
    (f : X → ℝ) (x : X) :
    drift weight (ringClock up down : Bell S L → X → X) f x =
      ∑ j ∈ range L, rate L j * ∑ p ∈ S,
        (f (up p (j+1) x) - f x + (f (down p (j+1) x) - f x)) := by
  rw [drift,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type, ← Finset.sum_attach S, attach_eq_univ,mul_sum]
  apply sum_congr rfl
  intro p _
  simp [ringClock,weight,mul_add]

theorem uniform_invariant [Fintype X] [Nonempty X] (L : ℕ) (S : Finset P)
    (up down : P → ℕ → X → X)
    (h : ∀ j (f : X → ℝ), ∑ x, ∑ p ∈ S,
      (f (up p j x) - f x + (f (down p j x) - f x)) = 0) :
    Invariant weight (ringClock up down : Bell S L → X → X) (uniform X) := by
  intro f
  change 𝔼 x, drift weight (ringClock up down : Bell S L → X → X) f x = 0
  simp only [drift_formula,Fintype.expect_eq_sum_div_card]
  rw [sum_comm]
  simp only [← mul_sum,h,mul_zero,sum_const_zero,zero_div]

end AlternatingHeight.Heat.Law

end

noncomputable section
/-! A closed event has full probability under any invariant law if every
state outside admits a positive-rate step increasing a fixed score. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Law

variable {X I : Type} [Fintype X] [Fintype I] {w : I → ℝ} {T : I → X → X} {μ : Law X}

def atom (μ : Law X) (x : X) : ℝ := μ.avg (fun y => if y = x then 1 else 0)

omit [Fintype X] in
theorem atom_nonneg (μ : Law X) (x : X) : 0 ≤ μ.atom x := by
  rw [← μ.const 0, atom]
  exact μ.mono fun y => by dsimp; split <;> norm_num

theorem avg_eq_sum (μ : Law X) (f : X → ℝ) :
    μ.avg f = ∑ x, μ.atom x * f x := by
  have e : f = ∑ x, f x • (fun y => if y = x then (1:ℝ) else 0) := by
    funext y
    simp [Finset.sum_apply]
  conv_lhs => rw [e, map_sum]
  exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

theorem mono_support {f g : X → ℝ} (μ : Law X)
    (h : ∀ x, 0 < μ.atom x → f x ≤ g x) : μ.avg f ≤ μ.avg g := by
  rw [avg_eq_sum, avg_eq_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (μ.atom_nonneg x).eq_or_lt with he|hx
  · simp only [← he,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

/-- No positive-rate transition from the support can enter a closed event
from outside or leave the support. -/
theorem Invariant.closed (h : Invariant w T μ) (hw : 0 ≤ w) {E : X → Prop}
    (hc : ∀ i x, E x → E (T i x)) {x : X} (hx : 0 < μ.atom x) (he : ¬ E x)
    {i : I} (hi : 0 < w i) : 0 < μ.atom (T i x) ∧ ¬ E (T i x) := by
  let F (y : X) := if E y ∨ μ.atom y = 0 then (1:ℝ) else 0
  have hn (y : X) (hy : 0 < μ.atom y) (j : I) : 0 ≤ w j * (F (T j y) - F y) := by
    apply mul_nonneg (hw j)
    by_cases ha : E y
    · simp [F, ha, hc j y ha]
    simp only [F, ha, hy.ne', or_self, ite_false]
    split <;> norm_num
  have hz := h F
  rw [avg_eq_sum] at hz
  have hm (y : X) (_ : y ∈ univ) : 0 ≤ μ.atom y * drift w T F y := by
    rcases (μ.atom_nonneg y).eq_or_lt with e|hy
    · simp [← e]
    exact mul_nonneg hy.le (sum_nonneg fun j _ => hn y hy j)
  have ht := (sum_eq_zero_iff_of_nonneg hm).mp hz x (mem_univ _)
  have hd := (mul_eq_zero.mp ht).resolve_left hx.ne'
  have hf := (sum_eq_zero_iff_of_nonneg (fun j _ => hn x hx j)).mp hd i (mem_univ _)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hi.ne')
  have hb : ¬ (E (T i x) ∨ μ.atom (T i x) = 0) := by
    intro hb
    simp [F, hb, he, hx.ne'] at e
  exact ⟨lt_of_le_of_ne (μ.atom_nonneg _) (Ne.symm (not_or.mp hb).2), (not_or.mp hb).1⟩

theorem Invariant.full (h : Invariant w T μ) (hw : 0 ≤ w) {E : X → Prop}
    (hc : ∀ i x, E x → E (T i x)) (score : X → ℝ)
    (hs : ∀ x, ¬ E x → ∃ i, 0 < w i ∧ score x < score (T i x))
    (x : X) (hx : 0 < μ.atom x) : E x := by
  by_contra he
  let S := univ.filter fun y => 0 < μ.atom y ∧ ¬ E y
  obtain ⟨y,hy,hm⟩ := S.exists_max_image score ⟨x,mem_filter.mpr ⟨mem_univ _,hx,he⟩⟩
  obtain ⟨_,hp,hb⟩ := mem_filter.mp hy
  obtain ⟨i,hi,ha⟩ := hs y hb
  exact ha.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, h.closed hw hc hp hb hi⟩))

end AlternatingHeight.Heat.Law

end

noncomputable section
/-! The same clocks run on two boards with different fixed sites' values. -/

open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

open Law Moves Contour
variable {n L : ℕ} {S : Finset Lattice} {W V : ASM n}

def Board.tick (i : Bell S L) : Board S W → Board S W :=
  ringClock Board.upClock Board.downClock i

def simultaneous (i : Bell S L) : Board S W × Board S V → Board S W × Board S V :=
  Prod.map (Board.tick i) (Board.tick i)

structure Paired (S : Finset Lattice) (L : ℕ) (W V : ASM n)
    extends Law (Board S W × Board S V) where
  marginal : Joint (Law.uniform _) (Law.uniform _) toLaw
  stationary : Invariant weight (simultaneous (S := S) (L := L)) toLaw

theorem paired (W V : ASM n) (hs : S.Nonempty) (hl : 2 ≤ L) :
    Nonempty (Paired S L W V) := by
  have h (A : ASM n) :
      Invariant weight (Board.tick : Bell S L → Board S A → _) (Law.uniform _) :=
    uniform_invariant L S _ _ Board.clock_balance
  obtain ⟨π,hπ,h'⟩ := joint_invariant _ _ _ _ _ weight_nonneg (weight_sum hs hl) (h W) (h V)
  exact ⟨π,hπ,h'⟩

def highest (k : ℤ) (x : Board S W × Board S V) (p : Lattice) :=
  max (table x.1.val p) (table x.2.val p + k)

def Joins (k : ℤ) (x : Board S W × Board S V) (M : ASM n) :=
  ∀ p ∈ Moves.box n, ClockNear S p → table M p = highest k x p

variable {x : Board S W × Board S V} {M : ASM n} {k : ℤ}

/-- Only upper room on the shifted board is needed. -/
theorem joins_of_room (h : ∀ p ∈ Moves.box n, ClockNear S p →
    table x.2.val p + k ≤ min p.1 p.2) : ∃ M, Joins k x M := by
  have hg : compatible Set.univ (highest k x) := by
    intro p _ q _
    have := valid_table x.1.val p (Set.mem_univ _) q (Set.mem_univ _)
    have := valid_table x.2.val p (Set.mem_univ _) q (Set.mem_univ _)
    unfold highest
    omega
  obtain ⟨N,hN⟩ := realize n _ hg
  refine ⟨N, fun p hp hn => ?_⟩
  obtain ⟨hx,hy,h₁,h₂⟩ := in_box.mp hp
  have he := hN p.1.toNat (by omega) p.2.toNat (by omega)
  simp only [Contour.H,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Prod.mk.eta] at he
  rw [he]
  have := limits x.1.val hp
  have := h p hp hn
  unfold Contour.trim highest
  omega

def tick (i : Bell S L) : ASM n → ASM n :=
  ringClock (Moves.upClock S) (Moves.downClock S) i

theorem tick_val (i : Bell S L) (a : Board S W) :
    (a.tick i).val = tick i a.val := by
  simp only [Board.tick,tick,ringClock]
  split <;> rfl

theorem tick_order {A B : ASM n} (i : Bell S L) (h : ClockLe S k A B) :
    ClockLe S k (tick i A) (tick i B) := by
  unfold tick ringClock
  split
  · exact h.up _ _
  · exact h.down _ _

theorem Joins.dominates (h : Joins k x M) (i : Bell S L) (p : Lattice)
    (hp : p ∈ Moves.box n) (hn : ClockNear S p) :
    highest k (simultaneous i x) p ≤ table (tick i M) p := by
  have h₁ : ClockLe S 0 x.1.val M := by
    intro q hq hu
    rw [h q hq hu,add_zero]
    exact le_max_left _ _
  have h₂ : ClockLe S (-k) x.2.val M := by
    intro q hq hu
    rw [h q hq hu]
    unfold highest
    omega
  change max (table (Board.tick i x.1).val p) (table (Board.tick i x.2).val p + k) ≤ _
  rw [tick_val,tick_val]
  have := tick_order i h₁ p hp hn
  have := tick_order i h₂ p hp hn
  omega

def raisePair (p : Lattice) : Board S W × Board S V → Board S W × Board S V :=
  Prod.map (Board.upClock p 1) (Board.upClock p 1)

def Miss (k : ℤ) (x : Board S W × Board S V) (M : ASM n) (p : Lattice) :=
  highest k (raisePair p x) p ≠ table (Moves.upClock S p 1 M) p

def excess (k : ℤ) (x : Board S W × Board S V) (M : ASM n) (i : Bell S L)
    (p : Lattice) : ℝ :=
  (table (tick i M) p : ℝ) - highest k (simultaneous i x) p

theorem Joins.excess_nonneg (h : Joins k x M) (i : Bell S L) (p : Lattice)
    (hp : p ∈ Moves.box n) (hn : ClockNear S p) :
    0 ≤ excess k x M i p := sub_nonneg.mpr (by exact_mod_cast h.dominates i p hp hn)

def singleBell (hl : 2 ≤ L) (p : ↥S) : Bell S L := (⟨0,by omega⟩,p,true)

theorem singleBell_weight (hl : 2 ≤ L) (p : ↥S) :
    weight (singleBell hl p) = 1/2 := rate_zero L hl

theorem Joins.rate_miss (h : Joins k x M) (hl : 2 ≤ L) (p : ↥S)
    (hp : p.val ∈ Moves.box n) :
    (if Miss k x M p then (1/2 : ℝ) else 0) ≤
      ∑ i : Bell S L, weight i * excess k x M i p := by
  have hn : ClockNear S p := .inl p.property
  refine le_trans ?_ (single_le_sum
    (f := fun i => weight i * excess k x M i p)
    (fun i _ => mul_nonneg (weight_nonneg i) (h.excess_nonneg i p hp hn))
    (mem_univ (singleBell hl p)))
  rw [singleBell_weight]
  split
  · next hm =>
    have he : highest k (simultaneous (singleBell hl p) x) p <
        table (tick (singleBell hl p) M) p :=
      lt_of_le_of_ne (h.dominates _ _ hp hn) hm
    have hx : 1 ≤ excess k x M (singleBell hl p) p := by
      rw [excess,le_sub_iff_add_le]
      exact_mod_cast (show 1 + highest k (simultaneous (singleBell hl p) x) p ≤
        table (tick (singleBell hl p) M) p by omega)
    linarith
  · exact mul_nonneg (by norm_num) (h.excess_nonneg _ p hp hn)

end AlternatingHeight.Heat

end

noncomputable section
/-! A simultaneous stationary coupling respects every additive order
on the pinned boundary. A violation contains a rise on the lower board. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat
open Moves Contour Law

variable {n L : ℕ} {S : Finset Lattice} {W V : ASM n} {k : ℤ}

def WallLe (S : Finset Lattice) (k : ℤ) (W V : ASM n) : Prop :=
  ∀ p ∈ Moves.box n, ClockNear S p → p ∉ S → table W p ≤ table V p + k

theorem WallLe.pit (h : WallLe S k W V) (hs : S ⊆ sites n) (he : ¬ ClockLe S k W V) :
    ∃ p ∈ S, p ∈ pits V := by
  let A := (Moves.box n).filter fun p => ClockNear S p ∧ table V p + k < table W p
  have ha : A.Nonempty := by
    unfold ClockLe at he
    push Not at he
    obtain ⟨p,hp,hn,ht⟩ := he
    exact ⟨p,mem_filter.mpr ⟨hp,hn,ht⟩⟩
  obtain ⟨p,hp,hm⟩ := A.exists_min_image (signed V) ha
  obtain ⟨hb,hn,ht⟩ := mem_filter.mp hp
  have hf : p ∈ S := by
    by_contra ho
    exact ht.not_ge (h p hb hn ho)
  refine ⟨p,hf,Sweep.pit_of_low V (hs hf) ?_⟩
  intro d hd
  by_contra! hl
  have hq : p+d ∈ Moves.box n ∧ ClockNear S (p+d) := by
    obtain ⟨a,b,c,e⟩ := Moves.neighbors (hs hf)
    rcases hd with rfl|rfl|rfl|rfl <;> simp [ClockNear, ← sub_eq_add_neg, hf,a,b,c,e]
  apply hl.not_ge
  apply hm
  refine mem_filter.mpr ⟨hq.1,hq.2,?_⟩
  have hw := (abs_le.mp (signed_step W p hd).le).1
  unfold signed at hl hw
  omega

theorem Law.Invariant.clock_order {X : Type} [Fintype X] {μ : Law X}
    {T : Bell S L → X → X} (h : Invariant weight T μ) (hs : S ⊆ sites n) (hl : 2 ≤ L)
    (F G : X → ASM n) (hf : ∀ i x, F (T i x) = tick i (F x))
    (hg : ∀ i x, G (T i x) = tick i (G x)) (hb : ∀ x, WallLe S k (F x) (G x))
    (x : X) (hx : 0 < μ.atom x) : ClockLe S k (F x) (G x) := by
  refine h.full weight_nonneg (E := fun y => ClockLe S k (F y) (G y)) ?_
    (fun y => totalArea (G y)) ?_ x hx
  · intro i y hy
    rw [hf, hg]
    exact tick_order i hy
  intro y he
  obtain ⟨p,hp,hv⟩ := (hb y).pit hs he
  refine ⟨singleBell hl ⟨p,hp⟩, by rw [singleBell_weight]; norm_num, ?_⟩
  rw [hg]
  change totalArea (G y) < totalArea (Moves.upClock S p 1 (G y))
  obtain ⟨q,hq⟩ := (upReady_one.mpr ⟨hp,hv⟩).link
  rw [← sub_pos, hq.area, pit_reach hv, card_singleton]
  norm_num

theorem Paired.clock_order (π : Paired S L W V) (hs : S ⊆ sites n) (hl : 2 ≤ L)
    (hb : WallLe S k W V) (x : Board S W × Board S V) (hx : 0 < π.toLaw.atom x) :
    ClockLe S k x.1.val x.2.val := by
  refine π.stationary.clock_order hs hl (fun y => y.1.val) (fun y => y.2.val)
    (fun i y => tick_val i y.1) (fun i y => tick_val i y.2) ?_ x hx
  intro y p hp hn ho
  rw [← y.1.fixed p hp ho, ← y.2.fixed p hp ho]
  exact hb p hp hn ho

theorem Paired.reverse_order (π : Paired S L W V) (hs : S ⊆ sites n) (hl : 2 ≤ L)
    (hb : WallLe S k V W) (x : Board S W × Board S V) (hx : 0 < π.toLaw.atom x) :
    ClockLe S k x.2.val x.1.val := by
  refine π.stationary.clock_order hs hl (fun y => y.2.val) (fun y => y.1.val)
    (fun i y => tick_val i y.2) (fun i y => tick_val i y.1) ?_ x hx
  intro y p hp hn ho
  rw [← y.2.fixed p hp ho, ← y.1.fixed p hp ho]
  exact hb p hp hn ho

theorem Paired.max_distance (π : Paired S L W V) (hs : S ⊆ sites n) (hl : 2 ≤ L)
    {d : ℝ} (hb : ∀ p ∈ Moves.box n, ClockNear S p → p ∉ S →
      |(table W p : ℝ) - table V p| ≤ d)
    (x : Board S W × Board S V) (hx : 0 < π.toLaw.atom x)
    (p : Lattice) (hp : p ∈ Moves.box n) (hn : ClockNear S p) :
    |(table x.1.val p : ℝ) - table x.2.val p| ≤ d := by
  have hw : WallLe S ⌊d⌋ W V := by
    intro q hq hc ho
    rw [← sub_le_iff_le_add', Int.le_floor, Int.cast_sub]
    exact (abs_le.mp (hb q hq hc ho)).2
  have hv : WallLe S ⌊d⌋ V W := by
    intro q hq hc ho
    rw [← sub_le_iff_le_add', Int.le_floor, Int.cast_sub]
    have hq' := hb q hq hc ho
    rw [abs_sub_comm] at hq'
    exact (abs_le.mp hq').2
  have a := π.clock_order hs hl hw x hx p hp hn
  have b := π.reverse_order hs hl hv x hx p hp hn
  rw [← sub_le_iff_le_add', Int.le_floor, Int.cast_sub] at a b
  exact abs_sub_le_iff.mpr ⟨a,b⟩

end AlternatingHeight.Heat

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Embed
open Moves Contour

section
/-! The embedded square has enough room for the shifted maximum, and
mixing stationary couplings over periodic exteriors restores both laws. -/

variable {r L N : ℕ} {T U : Tile r} {k : Lattice} {p a : Lattice}

theorem near_region (hp : ClockNear (region r a) p) : p-a ∈ Moves.box r := by
  simp only [ClockNear, mem_region, Moves.interior, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, ex, ey] at hp
  simp only [in_box, Prod.fst_sub, Prod.snd_sub]
  omega

theorem room (x : Fill T) (hp : ClockNear (free r) p) :
    table x.val p + (r : ℤ) + 2 ≤ min p.1 p.2 := by
  have hb := near_region hp
  have he := trace_read x hb
  rw [add_sub_cancel] at he
  have h := (trace x).val.compat _ (box_iff.mp hb) _ (box_origin ..)
  rw [(trace x).val.origin] at h
  have hi := in_box.mp hb
  simp only [distanceCost, corner, base, Prod.fst_sub, Prod.snd_sub] at hi he h
  omega

theorem joins {j : ℤ} (hj : j ≤ r + (2:ℤ)) (x : Fill T × Fill U) :
    ∃ M, Joins j x M := by
  apply joins_of_room
  intro q _ hq
  have := room x.2 hq
  omega

theorem free_nonempty (hr : 2 ≤ r) : (free r).Nonempty :=
  ⟨corner r + (1,1), add_mem_free.mpr (Moves.interior.mpr (by simp only; omega))⟩

theorem board_trace (x : Fill T) : board (trace x).val = x.val :=
  congrArg Board.val ((equiv T).symm_apply_apply x)

abbrev Coupling (T : Tile r) (L : ℕ) (u : Period N k) :=
  Paired (free r) L (board T) (board (sample r u))

def couple (T : Tile r) (u : Period N k) (hr : 2 ≤ r) (hl : 2 ≤ L) :
    Coupling T L u :=
  Classical.choice (paired _ _ (free_nonempty hr) hl)

variable [NeZero N] (π : ∀ u : Period N k, Coupling T L u)

theorem first [Nonempty (Period N k)] (f : Fill T → ℝ) :
    (𝔼 u, (π u).avg (fun x => f x.1)) = 𝔼 x, f x := by
  rw [← Fintype.expect_const (ι := Period N k) (𝔼 x, f x)]
  exact expect_congr rfl fun u _ => (π u).marginal.1 f

theorem second (hr : r ≤ N) (f : ASM (size r) → ℝ) :
    (𝔼 u, (π u).avg (fun x => f x.2.val)) = 𝔼 u : Period N k, f (board (sample r u)) := by
  rw [← sample_uniform hr (fun t => f (board t))]
  refine expect_congr rfl fun u _ => ?_
  simp only [board_trace]
  exact (π u).marginal.2 (fun x => f x.val)
end

section
/-! The sup distance between two simultaneous fillings is bounded by
the sup distance between their traces, throughout the stationary support. -/

variable {r L : ℕ} {T U : Tile r} {p : Lattice} {P : Lattice → ℝ} {d : ℝ}

theorem box_nonempty (r : ℕ) : (Moves.box r).Nonempty :=
  ⟨(0,0), box_iff.mpr (box_origin ..)⟩

def error (P : Lattice → ℝ) (T : Tile r) :=
  (Moves.box r).sup' (box_nonempty r) fun p => |(T.valAt p : ℝ) - P p|

def distance (T U : Tile r) := error (fun p => U.valAt p) T

def NearTrace (P : Lattice → ℝ) (T : Tile r) (d : ℝ) :=
  ∀ p ∈ latticeBoundary r r, |(T.valAt p : ℝ) - P p| ≤ d

def Close (T U : Tile r) (d : ℝ) :=
  NearTrace (fun p => U.valAt p) T d

theorem error_le_iff : error P T ≤ d ↔
    ∀ p ∈ Moves.box r, |(T.valAt p : ℝ) - P p| ≤ d := Finset.sup'_le_iff _ _

theorem le_error (P : Lattice → ℝ) (T : Tile r) (hp : p ∈ Moves.box r) :
    |(T.valAt p : ℝ) - P p| ≤ error P T := error_le_iff.mp le_rfl p hp

theorem error_nonneg (P : Lattice → ℝ) (T : Tile r) : 0 ≤ error P T := by
  obtain ⟨p,hp⟩ := box_nonempty r
  exact (abs_nonneg _).trans (le_error P T hp)

theorem error_triangle (P : Lattice → ℝ) (T U : Tile r) :
    error P T ≤ distance T U + error P U := by
  refine error_le_iff.mpr fun p hp => ?_
  exact (abs_sub_le _ (U.valAt p : ℝ) _).trans
    (add_le_add (le_error (fun q => U.valAt q) T hp) (le_error P U hp))

theorem NearTrace.close (h : NearTrace P T d) (U : Tile r) : Close T U (d + error P U) := by
  intro p hp
  apply (abs_sub_le _ (P p) _).trans
  rw [abs_sub_comm (P p)]
  exact add_le_add (h p hp) (le_error _ U (box_iff.mpr hp.1))

theorem Close.wall (h : Close T U d) (p : Lattice) (_ : p ∈ Moves.box (size r))
    (hn : ClockNear (free r) p) (ho : p ∉ free r) :
    |(table (board T) p : ℝ) - table (board U) p| ≤ d := by
  have hb := near_region hn
  have e := h _ (boundary_iff.mpr ⟨hb, mt mem_region.mpr ho⟩)
  have ht := board_read T hb
  have hu := board_read U hb
  rw [add_sub_cancel] at ht hu
  rw [ht, hu, Int.cast_add, Int.cast_add, add_sub_add_left_eq_sub]
  exact e

theorem Close.distance_le (h : Close T U d)
    (π : Paired (free r) L (board T) (board U)) (hl : 2 ≤ L)
    (x : Fill T × Fill U) (hx : 0 < π.toLaw.atom x) :
    distance (trace x.1).val (trace x.2).val ≤ d := by
  refine error_le_iff.mpr fun p hp => ?_
  by_cases ho : p ∈ sites r
  · have hn : ClockNear (free r) (corner r + p) := Or.inl (add_mem_free.mpr ho)
    have e := π.max_distance (free_subset r) hl h.wall x hx _ (Moves.subset (inside hp)) hn
    rw [trace_read x.1 hp, trace_read x.2 hp, Int.cast_add, Int.cast_add,
      add_sub_add_left_eq_sub] at e
    exact e
  have hb := boundary_iff.mpr ⟨hp,ho⟩
  rw [(trace x.1).property hb, (trace x.2).property hb]
  exact h p hb

/-- Uniform comparison for any profile, for instance an affine plane. -/
theorem Close.expect_error (h : Close T U d) (P : Lattice → ℝ) :
    (𝔼 x : Fill T, error P (trace x).val) ≤ d + 𝔼 y : Fill U, error P (trace y).val := by
  by_cases hr : 2 ≤ r
  · obtain ⟨π⟩ := paired (board T) (board U) (free_nonempty hr) (le_refl 2)
    have a := π.marginal.1 (fun x => error P (trace x).val)
    have b := π.marginal.2 (fun y => error P (trace y).val)
    change _ = 𝔼 x : Fill T, error P (trace x).val at a
    change _ = 𝔼 x : Fill U, error P (trace x).val at b
    rw [← a, ← b, ← π.const d, ← map_add]
    refine π.toLaw.mono_support ?_
    intro x hx
    exact (error_triangle _ _ _).trans (add_le_add (h.distance_le π le_rfl x hx) le_rfl)
  have e (x : Fill T) (y : Fill U) : distance (trace x).val (trace y).val ≤ d := by
    refine error_le_iff.mpr fun p hp => ?_
    have hb := boundary_iff.mpr ⟨hp, show p ∉ sites r by rw [Moves.interior]; omega⟩
    rw [(trace x).property hb, (trace y).property hb]
    exact h p hb
  apply expect_le univ_nonempty
  intro x _
  rw [← sub_le_iff_le_add']
  refine le_expect univ_nonempty fun y _ => ?_
  rw [sub_le_iff_le_add']
  exact (error_triangle _ _ _).trans (add_le_add (e x y) le_rfl)
end

section
/-! Average the support estimate over periodic exteriors. The same
stationary couplings used to control the maximum give the macroscopic
bounds on both input fillings and their difference. -/

variable {r L N : ℕ} {k : Lattice} {T : Tile r} {d : ℝ} {P : Lattice → ℝ}

theorem restrict_board (T : Tile r) : restrict r (corner r) (board T) = T := by
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have hb := box_iff.mpr hp
  have hc : table (board T) (corner r) = base r :=
    at_corner (T := T) ⟨board T,Fixed.refl _ _⟩
  rw [restrict_read _ _ hb, board_read _ hb, hc, add_sub_cancel_left]

/-- Agreement of the two readings at corresponding sites, on the support. -/
theorem NearTrace.support (h : NearTrace P T d) {u : Period N k} (π : Coupling T L u)
    (hl : 2 ≤ L) (x : Fill T × Fill (sample r u)) (hx : 0 < π.toLaw.atom x) :
    distance (trace x.1).val (trace x.2).val ≤ d + error P (sample r u) :=
  (h.close _).distance_le π hl x hx

variable [NeZero N] (π : ∀ u : Period N k, Coupling T L u)

theorem second_error (hr : r ≤ N) (P : Lattice → ℝ) :
    (𝔼 u, (π u).avg (fun x => error P (trace x.2).val)) =
      𝔼 u : Period N k, error P (sample r u) := by
  have e := second π hr (fun M => error P (restrict r (corner r) M))
  simp only [restrict_board] at e
  exact e

variable [Nonempty (Period N k)]

theorem NearTrace.expect_distance (h : NearTrace P T d) (hl : 2 ≤ L) :
    (𝔼 u, (π u).avg (fun x => distance (trace x.1).val (trace x.2).val)) ≤
      d + 𝔼 u : Period N k, error P (sample r u) := by
  rw [← Fintype.expect_const (ι := Period N k) d, ← expect_add_distrib]
  refine expect_le_expect fun u _ => ?_
  rw [← (π u).const (d + error P (sample r u))]
  exact (π u).toLaw.mono_support (h.support (π u) hl)

include π in
theorem NearTrace.coupled_error (h : NearTrace P T d) (hl : 2 ≤ L) (hr : r ≤ N) :
    (𝔼 x : Fill T, error P (trace x).val) ≤
      d + 2 * 𝔼 u : Period N k, error P (sample r u) := by
  calc
    _ = (𝔼 u, (π u).avg (fun x => error P (trace x.1).val)) :=
      (first π (fun x => error P (trace x).val)).symm
    _ ≤ 𝔼 u, ((π u).avg (fun x => distance (trace x.1).val (trace x.2).val) +
        (π u).avg (fun x => error P (trace x.2).val)) := by
      refine expect_le_expect fun u _ => ?_
      rw [← map_add]
      exact (π u).mono fun x => error_triangle _ _ _
    _ ≤ _ := by
      rw [expect_add_distrib, second_error π hr]
      linarith only [h.expect_distance π hl]

/-- This bound needs no separate assumption on the size of the clock
system, including for squares without interior sites. -/
theorem NearTrace.expect_error (h : NearTrace P T d) (hr : r ≤ N) :
    (𝔼 x : Fill T, error P (trace x).val) ≤
      d + 2 * 𝔼 u : Period N k, error P (sample r u) := by
  by_cases ht : 2 ≤ r
  · exact h.coupled_error (fun u => couple T u ht (le_refl 2)) le_rfl hr
  have e := expect_le_expect (s := (univ : Finset (Period N k))) fun u _ =>
    (h.close (sample r u)).expect_error P
  rw [Fintype.expect_const, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
    sample_uniform hr (error P)] at e
  linarith only [e]
end

end AlternatingHeight.Heat.Embed
