module

public import ASMCLT.Heat.SlotBound
public import ASMCLT.Heat.SlotRank
public import ASMCLT.Heat.MassLawUniform

@[expose] public section

noncomputable section
/-! Charge each slot step to at most two links of the corrected form,
or to the row sum of its mark when the step terminates. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

/-- A direct step can take its own mark as the intermediate one. -/
structure SlotRoute (S E : Type) where
  mark : S → E
  step : S → Option S
  via : S → E

variable {V E I S : Type}

namespace SlotRoute

variable (P : SlotRoute S E)

def first (s : S) := (P.step s).map fun _ => (P.mark s, P.via s)
def second (s : S) := (P.step s).map fun t => (P.via s, P.mark t)
def terminal (s : S) := if P.step s = none then some (P.mark s) else none

variable [Fintype S]

def hits {A : Type} (f : S → Option A) (x : A) : ℝ :=
  (univ.filter fun s => f s = some x).card

def load (e f : E) := hits P.first (e,f) + hits P.second (e,f)

def cost (q : E → ℝ) :=
  ∑ s, (q (P.mark s) - slotNext P.step (q ∘ P.mark) s) ^ 2

theorem sum_hits {A : Type} [Fintype A] (f : S → Option A) (w : A → ℝ) :
    ∑ s, (f s).elim 0 w = ∑ x, hits f x * w x := by
  have row (s : S) : (f s).elim 0 w = ∑ x, if f s = some x then w x else 0 := by
    cases h : f s <;> simp
  simp_rw [row]
  rw [sum_comm]
  simp only [hits, ← sum_filter, sum_const, nsmul_eq_mul]

theorem sum_load [Fintype E] (w : E × E → ℝ) :
    ∑ s, ((P.first s).elim 0 w + (P.second s).elim 0 w) =
      ∑ e, ∑ f, P.load e f * w (e,f) := by
  rw [sum_add_distrib, sum_hits, sum_hits, ← sum_add_distrib, Fintype.sum_prod_type]
  simp only [load, add_mul]

end SlotRoute

namespace Network

variable [Fintype V] [Fintype E] [Fintype I] [Fintype S]
    (G : Network V E) {z : I → E → ℝ} {a : I → ℝ}
    {P : SlotRoute S E} {b B D N : ℝ}

/-- Only nontrivial legs use link capacity. Terminal counts are
bounded in units of the row sum, so no uniform lower bound on it
is needed for marks with many contacts. -/
structure SlotCharges (z : I → E → ℝ) (a : I → ℝ) (P : SlotRoute S E)
    (b B D : ℝ) : Prop where
  pos : 0 < b
  off : ∀ e f, e ≠ f → G.M z a e f ≤ 0
  row : ∀ e, 0 ≤ G.kappa z a e
  paths : ∀ s t, P.step s = some t →
    (P.mark s = P.via s ∨ b ≤ G.link z a (P.mark s) (P.via s)) ∧
    (P.via s = P.mark t ∨ b ≤ G.link z a (P.via s) (P.mark t))
  uses : ∀ e f, e ≠ f → P.load e f ≤ B
  exits : ∀ e, SlotRoute.hits P.terminal e ≤ D * G.kappa z a e

/-- The geometric hypotheses for summing the step estimates. -/
structure SlotRanks (P : SlotRoute S E) (N : ℝ) where
  rank : S → ℝ
  post : S → ℝ
  inj : ∀ s u t, P.step s = some t → P.step u = some t → s = u
  link : ∀ s t, P.step s = some t → post s = rank t
  low : ∀ s, -N ≤ rank s
  high : ∀ s, |post s| ≤ N
  count : ∀ e, (Fintype.card {s // P.mark s = e} : ℝ) = 2 * G.mass e
  drift : ∀ e, (Fintype.card {s // P.mark s = e} : ℝ) ≤
    ∑ s : {s // P.mark s = e}, (post s - rank s)

private theorem slot_path (h : G.SlotCharges z a P b B D) (q : E → ℝ) (s : S) :
    let w := fun p : E × E => G.link z a p.1 p.2 * (q p.1 - q p.2)^2
    (q (P.mark s) - slotNext P.step (q ∘ P.mark) s)^2 ≤
      (2 / b) * ((P.first s).elim 0 w + (P.second s).elim 0 w) +
      (P.terminal s).elim 0 (fun e => q e ^ 2) := by
  intro w
  have leg (e f : E) (ha : e = f ∨ b ≤ G.link z a e f) :
      b * (q e - q f)^2 ≤ w (e,f) := by
    rcases ha with h' | h'
    · simp [w, h']
    · exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  cases hs : P.step s with
  | none => simp [SlotRoute.first, SlotRoute.second, SlotRoute.terminal, slotNext, hs]
  | some t =>
    obtain ⟨h₁,h₂⟩ := h.paths s t hs
    simp only [SlotRoute.first, SlotRoute.second, SlotRoute.terminal, slotNext, hs,
      Option.map_some, Option.elim_some, Option.elim_none, reduceCtorEq,
      ite_false, add_zero, Function.comp_apply]
    rw [div_mul_eq_mul_div, le_div_iff₀ h.pos]
    linarith only [leg _ _ h₁, leg _ _ h₂, mul_nonneg h.pos.le
      (sq_nonneg (q (P.mark s) + q (P.mark t) - 2 * q (P.via s)))]

theorem slot_cost (h : G.SlotCharges z a P b B D) (q : E → ℝ) :
    P.cost q ≤ max (4 * B / b) D * G.form z a q := by
  let K := max (4 * B / b) D
  let w (p : E × E) := G.link z a p.1 p.2 * (q p.1 - q p.2)^2
  have hw (e f : E) : 0 ≤ w (e,f) :=
    mul_nonneg (G.link_nonneg z a h.off e f) (sq_nonneg _)
  have hc : 0 ≤ 2 / b := div_nonneg (by norm_num) h.pos.le
  have hl : (2 / b) * (∑ e, ∑ f, P.load e f * w (e,f)) ≤
      K * ((∑ e, ∑ f, w (e,f)) / 2) := by
    rw [← mul_div_assoc, mul_div_right_comm]
    simp only [mul_sum]
    refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
    by_cases he : e = f
    · simp [w, he]
    have hK : (2 / b) * P.load e f ≤ K / 2 := by
      calc
        _ ≤ (2 / b) * B := mul_le_mul_of_nonneg_left (h.uses e f he) hc
        _ = (4 * B / b) / 2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (hw e f)
  have ht : (∑ e, SlotRoute.hits P.terminal e * q e ^ 2) ≤
      K * ∑ e, G.kappa z a e * q e ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h.exits e).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.row e))) (sq_nonneg _)
  have hs := sum_le_sum (s := univ) fun s _ => G.slot_path h q s
  rw [sum_add_distrib, ← mul_sum, P.sum_load, SlotRoute.sum_hits] at hs
  rw [G.form_dirichlet, mul_add]
  exact hs.trans (add_le_add hl ht)

theorem slot_marked (h : G.SlotCharges z a P b B D) (r : G.SlotRanks P N) (q : E → ℝ) :
    ∑ e, G.mass e * q e ^ 2 ≤ 8 * N^2 * max (4 * B / b) D * G.form z a q := by
  have hs := slotBound_by_mark P.step P.mark q r.rank r.post N r.inj r.link r.low r.high r.drift
  rw [slotMass P.mark q G.mass r.count] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left (G.slot_cost h q)
    (show 0 ≤ 16 * N^2 by positivity))
  linarith only [ht]

end Network

end AlternatingHeight.Heat

end

noncomputable section
/-! Restrict the partial injection to pinned boards. In a corner step
the common endpoint requires the additional paired site to be free. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Slot

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {s t r : Slot S W}

def Allowed (s : Slot S W) (v : FlatSlot n) : Prop :=
  (v.lo = s.u.lo → s.u.pos - ex ∈ s.R.free n S) ∧
  (v.hi = s.u.hi → s.u.pos + ey ∈ s.R.free n S)

def Step (s t : Slot S W) : Prop :=
  s.R = t.R ∧ FlatSlot.Step s.u t.u ∧ s.Allowed t.u

theorem Step.unique (h : Step s t) (g : Step s r) : t = r :=
  ext (h.1.symm.trans g.1) (h.2.1.unique g.2.1)

theorem Step.inj (h : Step s t) (g : Step r t) : s = r :=
  ext (h.1.trans g.1.symm) (h.2.1.inj g.2.1)

def step (s : Slot S W) : Option (Slot S W) :=
  if h : ∃ t, Step s t then some h.choose else none

theorem step_eq : s.step = some t ↔
    s.R = t.R ∧ FlatSlot.Step s.u t.u ∧ s.Allowed t.u := by
  change s.step = some t ↔ Step s t
  unfold step
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun ht => h.choose_spec.unique ht⟩
  · rename_i h
    simp [show ¬Step s t from fun ht => h ⟨t,ht⟩]

theorem step_inj (s r t : Slot S W) (hs : s.step = some t) (hr : r.step = some t) :
    s = r :=
  Step.inj (step_eq.mp hs) (step_eq.mp hr)

theorem fixed_lo (s : Slot S W) : Fixed (s.R.free n S) (s.R.asm W) s.u.lo := by
  rw [s.lo]
  exact (s.R.edge S W s.e).lo.fixed

theorem fixed_hi (s : Slot S W) : Fixed (s.R.free n S) (s.R.asm W) s.u.hi := by
  rw [s.hi]
  exact (s.R.edge S W s.e).hi.fixed

def route (via : Slot S W → Edge (Board S W)) : SlotRoute (Slot S W) (Edge (Board S W)) :=
  ⟨Slot.e, step, via⟩

theorem of_fixed (R : Reflection) (hR : R ∈ Reflection.rules) (v : FlatSlot n)
    (hl : Fixed (R.free n S) (R.asm W) v.lo) (hh : Fixed (R.free n S) (R.asm W) v.hi) :
    ∃ s : Slot S W, s.R = R ∧ s.u = v := by
  let l : Board (R.free n S) (R.asm W) := ⟨v.lo,hl⟩
  let u : Board (R.free n S) (R.asm W) := ⟨v.hi,hh⟩
  let e := Edge.mk (linked_chain (x := l) (y := u) v.link)
  obtain ⟨d,hd⟩ := (R.edge S W).surjective e
  exact ⟨⟨d,R,hR,v,by rw [hd]; rfl,by rw [hd]; rfl⟩, rfl, rfl⟩

theorem lift (s : Slot S W) (v : FlatSlot n) (h : FlatSlot.Step s.u v)
    (hf : reach v.lo v.start ⊆ s.R.free n S) :
    ∃ t : Slot S W, s.R = t.R ∧ t.u = v := by
  have hfix : Fixed (s.R.free n S) v.lo v.hi := by
    intro p hp hn
    rw [v.link.change p hp, ite_eq_right (fun h => hn (hf h)), add_zero]
  have hl : Fixed (s.R.free n S) (s.R.asm W) v.lo := by
    have ih : Fixed (s.R.free n S) (s.R.asm W) v.hi → Fixed (s.R.free n S) (s.R.asm W) v.lo :=
      fun h => h.trans hfix.symm
    rcases h with h|h
    · cases h with
      | contact _ _ he => apply ih; rw [he]; exact s.fixed_lo
      | pair _ _ _ he => rw [he]; exact s.fixed_hi
      | corner _ _ _ _ he => rw [he]; exact s.fixed_lo
    · cases h with
      | contact _ _ he => rw [he]; exact s.fixed_hi
      | pair _ _ _ he => apply ih; rw [he]; exact s.fixed_lo
      | corner _ _ _ _ he => apply ih; rw [he]; exact s.fixed_hi
  obtain ⟨t,ht,hu⟩ := of_fixed s.R s.rule v hl (hl.trans hfix)
  exact ⟨t,ht.symm,hu⟩

theorem step_none (s : Slot S W) :
    s.step = none ↔ ∀ v, FlatSlot.Step s.u v →
      ¬(reach v.lo v.start ⊆ s.R.free n S ∧ s.Allowed v) := by
  constructor
  · rintro he v h ⟨hf,ha⟩
    obtain ⟨t,ht,rfl⟩ := s.lift v h hf
    rw [step_eq.mpr ⟨ht,h,ha⟩] at he
    contradiction
  · intro h
    cases he : s.step with
    | none => rfl
    | some t =>
      obtain ⟨hr,ht,ha⟩ := step_eq.mp he
      exact (h t.u ht ⟨by rw [hr]; exact t.free, ha⟩).elim

end AlternatingHeight.Heat.Slot

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! A nontrivial leg of a slot route receives at most 72 charges in
each of the two roles. The bound does not depend on the size or pins. -/

namespace Via

variable {V : Type} [DistribLattice V] {e f g : Edge V}

theorem symm (h : Via e f g) : Via f e g := by
  rcases h with h|h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

/-- The opposite edge is either the intermediate mark, the upper arm
recovered by a join, or the lower arm recovered by a meet. -/
private def other (e g : Edge V) (i : Fin 3) : V × V :=
  match i with
  | 0 => g.val
  | 1 => (e.hi, e.hi ⊔ g.hi)
  | _ => (e.lo ⊓ g.lo, e.lo)

private theorem recover (h : Via e f g) (hne : e ≠ g) : ∃ i, f.val = other e g i := by
  rcases h with he | hf | ⟨a,b,_⟩ | ⟨a,_,b⟩
  · exact (hne he.symm).elim
  · exact ⟨0, by rw [hf]; rfl⟩
  · exact ⟨1, Prod.ext a.symm b⟩
  · exact ⟨2, Prod.ext b a⟩

end Via

namespace Slot

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

private def position (a b c d : Lattice) (j : Fin 6) : Lattice :=
  match j with
  | 0 => d + ex
  | 1 => c + ex
  | 2 => a
  | 3 => c - ey
  | 4 => d - ey
  | _ => b

private theorem positions {u v : FlatSlot n} (h : FlatSlot.Step u v) :
    ∃ j, u.pos = position u.start u.finish v.start v.finish j := by
  rcases h with h|h
  · cases h with
    | contact _ _ _ hy => exact ⟨0, by simp [position,hy]⟩
    | pair _ _ _ _ hx => exact ⟨1, by simp [position,hx]⟩
    | corner _ _ _ hx => exact ⟨2,hx.symm⟩
  · cases h with
    | contact _ _ _ hx => exact ⟨3, by simp [position,hx]⟩
    | pair _ _ _ _ hy => exact ⟨4, by simp [position,hy]⟩
    | corner _ _ _ hx => exact ⟨5,hx.symm⟩

private theorem hits_subset {X Y : Type} [Fintype X] (P : X → Option Y) (a : Y)
    (U : Finset X) (h : ∀ s, P s = some a → s ∈ U) : SlotRoute.hits P a ≤ (#U : ℝ) :=
  Nat.cast_le.mpr (card_le_card (fun s hs => h s (mem_filter.mp hs).2))

/-- Knowing one ordered pair of marks for the leg leaves only three
endpoint pairs for the step, four rules, and six possible source slots. -/
private theorem leg_load (P : Slot S W → Option (Edge (Board S W) × Edge (Board S W)))
    (e f : Edge (Board S W)) (C : Fin 3 → (Board S W × Board S W) × (Board S W × Board S W))
    (h : ∀ s, P s = some (e,f) → ∃ t : Slot S W,
      s.R = t.R ∧ FlatSlot.Step s.u t.u ∧ ∃ i, (s.e.val,t.e.val) = C i) :
    SlotRoute.hits P (e,f) ≤ 72 := by
  let U := univ.filter fun s => P s = some (e,f)
  let T := ↥Reflection.rules × Fin 3 × Fin 6
  have cert (s : ↥U) : ∃ z : T, s.val.R = z.1.val ∧ ∃ t : Slot S W,
      s.val.R = t.R ∧ (s.val.e.val,t.e.val) = C z.2.1 ∧
      s.val.u.pos = position s.val.u.start s.val.u.finish t.u.start t.u.finish z.2.2 := by
    obtain ⟨t,hr,hs,i,hi⟩ := h _ (mem_filter.mp s.property).2
    obtain ⟨j,hj⟩ := positions hs
    exact ⟨(⟨s.val.R,s.val.rule⟩,i,j),rfl,t,hr,hi,hj⟩
  let code := fun s => (cert s).choose
  have hinj : Function.Injective code := by
    intro s r he
    have ha := (cert s).choose_spec
    rw [show (cert s).choose = (cert r).choose from he] at ha
    obtain ⟨hs,t,hst,het,hpt⟩ := ha
    obtain ⟨hr,u,hru,heu,hpu⟩ := (cert r).choose_spec
    have hR := hs.trans hr.symm
    have hT := hst.symm.trans (hR.trans hru)
    have hpair := Prod.mk.inj (het.trans heu.symm)
    have he' : s.val.e = r.val.e := Subtype.ext hpair.1
    have hf' : t.e = u.e := Subtype.ext hpair.2
    obtain ⟨ha,hb⟩ := endpoints he' hR
    obtain ⟨hc,hd⟩ := endpoints hf' hT
    rw [ha,hb,hc,hd] at hpt
    exact Subtype.ext (ext_pos he' hR (hpt.trans hpu.symm))
  have hc : Fintype.card T = 72 := by
    unfold T
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe]
    simp [Reflection.rules]
  have hcard := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, hc] at hcard
  exact (hits_subset P (e,f) U fun s hs => mem_filter.mpr ⟨mem_univ s,hs⟩).trans
    (by exact_mod_cast hcard)

theorem load_via (step : Slot S W → Option (Slot S W))
    (via : Slot S W → Edge (Board S W))
    (hs : ∀ s t, step s = some t → s.R = t.R ∧ FlatSlot.Step s.u t.u)
    (hv : ∀ s t, step s = some t → Via s.e t.e (via s))
    (e f : Edge (Board S W)) (hne : e ≠ f) :
    (SlotRoute.mk Slot.e step via).load e f ≤ 144 := by
  rw [SlotRoute.load, show (144 : ℝ) = 72 + 72 by norm_num]
  apply add_le_add
  · apply leg_load _ e f (fun i => (e.val, Via.other e f i))
    intro s hp
    cases hst : step s with
    | none => simp [SlotRoute.first, hst] at hp
    | some t =>
      simp only [SlotRoute.first, hst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨hr,ht⟩ := hs s t hst
      have h := hv s t hst
      rw [hp.1, hp.2] at h
      obtain ⟨i,hi⟩ := h.recover hne
      exact ⟨t,hr,ht,i,Prod.ext (congrArg Subtype.val hp.1) hi⟩
  · apply leg_load _ e f (fun i => (Via.other f e i, f.val))
    intro s hp
    cases hst : step s with
    | none => simp [SlotRoute.second, hst] at hp
    | some t =>
      simp only [SlotRoute.second, hst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨hr,ht⟩ := hs s t hst
      have h := (hv s t hst).symm
      rw [hp.1, hp.2] at h
      obtain ⟨i,hi⟩ := h.recover hne.symm
      exact ⟨t,hr,ht,i,Prod.ext hi (congrArg Subtype.val hp.2)⟩

/-- Uniform multiplicity for the pinned slot map, with arbitrary choices
of intermediate marks satisfying the endpoint condition. -/
theorem load_le (via : Slot S W → Edge (Board S W))
    (hv : ∀ s t : Slot S W, s.step = some t → Via s.e t.e (via s))
    (e f : Edge (Board S W)) (hne : e ≠ f) :
    (route via).load e f ≤ 144 :=
  load_via step via (fun _ _ h => ⟨(step_eq.mp h).1, (step_eq.mp h).2.1⟩) hv e f hne

end Slot
end

section
/-! A rank deficit is matched by a surplus in the reflected copy of the mark. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

namespace FlatSlot

open Reflection

private theorem col_pair (M : ASM n) {a : Lattice} (ha : a ∈ sites n)
    (hx : table M (a-ex) = table M a - 1) (hy : table M (a-ey) = table M a)
    (hx' : table M (a+ex) = table M a + 1) (hy' : table M (a+ey) = table M a) :
    frontFlat (col.asm M) (col.site n a) ∧ backFlat (col.asm M) (col.site n a) := by
  obtain ⟨b,c,d,e⟩ := neighbors ha
  rw [frontFlat,backFlat,
    show col.site n a+ex = col.site n (a+ex) by ext <;> simp [Reflection.site,ex],
    show col.site n a+ey = col.site n (a-ey) by ext <;> simp [Reflection.site,ey]; omega,
    show col.site n a-ex = col.site n (a-ex) by ext <;> simp [Reflection.site,ex],
    show col.site n a-ey = col.site n (a+ey) by ext <;> simp [Reflection.site,ey]; omega,
    col.table_asm M b,col.table_asm M c,col.table_asm M d,col.table_asm M e,
    col.table_asm M (Moves.subset ha),hx,hy,hx',hy']
  simp only [Reflection.height,Prod.fst_sub,Prod.fst_add,ex,ey]
  omega

private theorem row_pair (M : ASM n) {a : Lattice} (ha : a ∈ sites n)
    (hx : table M (a-ex) = table M a) (hy : table M (a-ey) = table M a - 1)
    (hx' : table M (a+ex) = table M a) (hy' : table M (a+ey) = table M a + 1) :
    frontFlat (row.asm M) (row.site n a) ∧ backFlat (row.asm M) (row.site n a) := by
  obtain ⟨b,c,d,e⟩ := neighbors ha
  rw [frontFlat,backFlat,
    show row.site n a+ex = row.site n (a-ex) by ext <;> simp [Reflection.site,ex]; omega,
    show row.site n a+ey = row.site n (a+ey) by ext <;> simp [Reflection.site,ey],
    show row.site n a-ex = row.site n (a+ex) by ext <;> simp [Reflection.site,ex]; omega,
    show row.site n a-ey = row.site n (a-ey) by ext <;> simp [Reflection.site,ey],
    row.table_asm M b,row.table_asm M c,row.table_asm M d,row.table_asm M e,
    row.table_asm M (Moves.subset ha),hx,hy,hx',hy']
  simp only [Reflection.height,Prod.snd_sub,Prod.snd_add,ex,ey]
  omega

private theorem col_contact (u : FlatSlot n) (hn : u.pos.1 ≠ 1)
    (hf : frontFlat u.lo (u.pos-ex)) (hb : ¬backFlat u.lo (u.pos-ex))
    (hl : u.start.2 < u.pos.2) :
    frontFlat (col.asm u.hi) (col.site n (u.pos-ex)) ∧
    backFlat (col.asm u.hi) (col.site n (u.pos-ex)) := by
  have hr := u.south_row hf
  have hs : u.pos-ex ∈ sites n := by
    have := interior.mp u.site
    simp only [interior,ex,Prod.fst_sub,Prod.snd_sub]
    omega
  have off (p : Lattice) (hp : p ∈ Moves.box n) (hl : p.1 < u.start.1) :
      table u.hi p = table u.lo p := by
    have hn : p ∉ reach u.lo u.start := fun h => hl.not_ge (u.between h).1.1
    rw [u.link.change p hp,ite_eq_right hn,add_zero]
  obtain ⟨ha,hc,_,hd⟩ := neighbors hs
  have eq := off _ (Moves.subset hs) (by simp [ex]; omega)
  have hy : table u.lo (u.pos-ex-ey) = table u.lo (u.pos-ex) := by
    refine le_antisymm (ordered _ (by simp [Prod.le_def,ey])) ?_
    rw [u.back.1,u.eq_start,← u.link.up.2.1.1]
    apply ordered
    simp only [Prod.le_def,ex,ey,Prod.fst_sub,Prod.snd_sub]
    omega
  apply col_pair u.hi hs
  · rw [off _ ha (by simp [ex]; omega),eq]
    have h := steps u.lo (u.pos-ex-ex)
    rw [sub_add_cancel] at h
    have : table u.lo (u.pos-ex-ex) ≠ table u.lo (u.pos-ex) := fun h => hb ⟨h,hy⟩
    omega
  · rw [off _ hc (by simp [ex,ey]; omega),eq,hy]
  · rw [sub_add_cancel,eq,u.raised,u.back.1]
  · rw [off _ hd (by simp [ex,ey]; omega),eq,hf.2]

private theorem row_contact (u : FlatSlot n)
    (hb : backFlat u.hi (u.pos+ey)) (hf : ¬frontFlat u.hi (u.pos+ey))
    (hl : u.pos.1 < u.finish.1) :
    frontFlat (row.asm u.lo) (row.site n (u.pos+ey)) ∧
    backFlat (row.asm u.lo) (row.site n (u.pos+ey)) := by
  have hr := u.west_column hb
  have hs := u.west_site hb
  have off (p : Lattice) (hp : p ∈ Moves.box n) (hl : u.finish.2 < p.2) :
      table u.lo p = table u.hi p := by
    have hn : p ∉ reach u.lo u.start := fun h => hl.not_ge (u.between h).2.2
    rw [u.link.change p hp,ite_eq_right hn,add_zero]
  obtain ⟨ha,_,hc,hd⟩ := neighbors hs
  have eq := off _ (Moves.subset hs) (by simp [ey]; omega)
  have hx : table u.hi (u.pos+ey+ex) = table u.hi (u.pos+ey) := by
    refine le_antisymm ?_ (steps _ _).1
    rw [u.front.2,u.eq_finish,← u.link.down.2.1.2]
    apply ordered
    simp only [Prod.le_def,ex,ey,Prod.fst_add,Prod.snd_add]
    omega
  apply row_pair u.lo hs
  · rw [off _ ha (by simp [ey,ex]; omega),eq,hb.1]
  · rw [add_sub_cancel_right,eq,u.front.2,u.raised]
    omega
  · rw [off _ hc (by simp [ey,ex]; omega),eq,hx]
  · rw [off _ hd (by simp [ey]; omega),eq]
    have := steps u.hi (u.pos+ey)
    have : table u.hi (u.pos+ey+ey) ≠ table u.hi (u.pos+ey) := fun h => hf ⟨hx,h⟩
    omega

private theorem col_compensate (u : FlatSlot n) (hn : u.pos.1 ≠ 1)
    (hf : frontFlat u.lo (u.pos-ex)) (hb : ¬backFlat u.lo (u.pos-ex))
    (hl : u.start.2 < u.pos.2) (ha) :
    u.gain + (u.toggle false ha).gain = 2 := by
  let v := u.toggle false ha
  obtain ⟨hf',hb'⟩ := u.col_contact hn hf hb hl
  have eq : v.pos-ex = col.site n (u.pos-ex) := by
    change col.site n u.pos-ex = _
    ext <;> simp [Reflection.site,ex]
  have hp : frontFlat v.lo (v.pos-ex) ∧ backFlat v.lo (v.pos-ex) := by
    rw [eq]
    exact ⟨hf',hb'⟩
  have hn' : v.pos.1 ≠ 1 := hn
  have hl' : v.start.2 < v.finish.2 := by
    change (n : ℤ) - u.finish.2 < n - u.start.2
    have := u.le_finish.2
    omega
  change u.gain + v.gain = 2
  rw [gain,gain,ite_eq_right hn,ite_eq_left hf,ite_eq_right hb,ite_eq_right hn',
    ite_eq_left hp.1,ite_eq_left hp.2,ite_eq_left hl']
  change 1 - (u.pos.2 - u.start.2) + (1 + ((n - u.start.2) - (n - u.pos.2))) = (2 : ℤ)
  omega

private theorem row_compensate (u : FlatSlot n)
    (hb : backFlat u.hi (u.pos+ey)) (hf : ¬frontFlat u.hi (u.pos+ey))
    (hl : u.pos.1 < u.finish.1) (ha) :
    u.gain + (u.toggle true ha).gain = 2 := by
  let v := u.toggle true ha
  obtain ⟨hf',hb'⟩ := u.row_contact hb hf hl
  have eq : v.pos+ey = row.site n (u.pos+ey) := by
    change row.site n u.pos+ey = _
    ext <;> simp [Reflection.site,ey]
  have hp : frontFlat v.hi (v.pos+ey) ∧ backFlat v.hi (v.pos+ey) := by
    rw [eq]
    exact ⟨hf',hb'⟩
  have hl' : v.start.1 < v.finish.1 := by
    change (n : ℤ) - u.finish.1 < n - u.start.1
    have := u.start_le.1
    omega
  change u.gain + v.gain = 2
  rw [gain,gain,ite_eq_right (u.west_not_last hb),
    ite_eq_right (fun h => u.source_test.mp h hb),ite_eq_right hf,
    ite_eq_right (v.west_not_last hp.2),ite_eq_right (fun h => v.source_test.mp h hp.2),
    ite_eq_left hp.1,ite_eq_left hl']
  change 1 - (u.finish.1 - u.pos.1) + (1 + ((n - u.pos.1) - (n - u.finish.1))) = (2 : ℤ)
  omega

private theorem compensate (u : FlatSlot n) (v : Bool) (ha)
    (h : u.gain < 1) : u.gain + (u.toggle v ha).gain = 2 := by
  have hu := u.start_le
  have hv := u.le_finish
  simp only [Prod.le_def] at hu hv
  rw [gain] at h
  split at h
  · omega
  next hn =>
    split at h
    next hf =>
      split at h
      · split at h <;> omega
      next hb =>
        cases v
        · exact u.col_compensate hn hf hb (by omega) ha
        · change u.start.2 = u.finish.2 at ha
          omega
    next hn' =>
      have hb : backFlat u.hi (u.pos+ey) := by_contradiction fun hn => hn' (u.source_test.mpr hn)
      split at h
      · split at h <;> omega
      next hf =>
        cases v
        · change u.start.1 = u.finish.1 at ha
          omega
        · exact u.row_compensate hb hf (by omega) ha

theorem gain_toggle (u : FlatSlot n) (v : Bool) (ha) : 2 ≤ u.gain + (u.toggle v ha).gain := by
  by_cases h : u.gain < 1
  · exact (u.compensate v ha h).ge
  by_cases h' : (u.toggle v ha).gain < 1
  · have := (u.toggle v ha).compensate v (u.toggle_axis v ha) h'
    rw [toggle_toggle,add_comm] at this
    exact this.ge
  omega

end FlatSlot

namespace Slot

private def mate (s : Slot S W) :=
  if h : s.u.start.1 = s.u.finish.1 then s.toggle false h
  else s.toggle true (s.u.axis.resolve_left h)

private theorem mate_e (s : Slot S W) : s.mate.e = s.e := by
  unfold mate
  split <;> rfl

private theorem mate_mate (s : Slot S W) : s.mate.mate = s := by
  by_cases h : s.u.start.1 = s.u.finish.1
  · have hh : (s.toggle false h).u.start.1 = (s.toggle false h).u.finish.1 := h.symm
    have hm : s.mate = s.toggle false h := by rw [mate,dite_eq_left h]
    rw [hm,mate,dite_eq_left hh,toggle_toggle]
  · have hh : (s.toggle true (s.u.axis.resolve_left h)).u.start.1 ≠
        (s.toggle true (s.u.axis.resolve_left h)).u.finish.1 := by
      change (n : ℤ) - s.u.finish.1 ≠ n - s.u.start.1
      omega
    have hm : s.mate = s.toggle true (s.u.axis.resolve_left h) := by rw [mate,dite_eq_right h]
    rw [hm,mate,dite_eq_right hh,toggle_toggle]

private theorem mate_gain (s : Slot S W) : 2 ≤ s.u.gain + s.mate.u.gain := by
  unfold mate
  split
  next h => exact s.u.gain_toggle false h
  next h => exact s.u.gain_toggle true (s.u.axis.resolve_left h)

theorem sum_gain (e : Edge (Board S W)) :
    (Fintype.card {s : Slot S W // s.e = e} : ℝ) ≤
    ∑ s : {s : Slot S W // s.e = e}, (s.val.u.gain : ℝ) := by
  let A := {s : Slot S W // s.e = e}
  let f : A → A := fun s => ⟨s.val.mate,(mate_e _).trans s.property⟩
  have hi : Function.Involutive f := fun s => Subtype.ext (mate_mate _)
  let m : Equiv.Perm A := ⟨f,f,hi,hi⟩
  let g : A → ℝ := fun s => s.val.u.gain
  have h : ∑ _ : A, (2 : ℝ) ≤ ∑ s : A, (g s + g (m s)) := by
    refine sum_le_sum fun s _ => ?_
    change (2 : ℝ) ≤ (s.val.u.gain : ℝ) + (s.val.mate.u.gain : ℝ)
    exact_mod_cast mate_gain s.val
  rw [sum_add_distrib,Equiv.sum_comp m g,sum_const,card_univ,nsmul_eq_mul] at h
  change (Fintype.card A : ℝ) ≤ ∑ s : A, g s
  linarith only [h]

end Slot
end

end AlternatingHeight.Heat

end

noncomputable section
/-! Rank certificates for the ambient square and for arbitrary pins. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Slot

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

variable (via : Slot S W → Edge (Board S W))

private theorem same_fiber (e : Edge (Board S W)) :
    @Subtype.fintype (Slot S W) (fun s => (route via).mark s = e)
      (fun s => Classical.propDecidable ((route via).mark s = e)) _ =
    (inferInstance : Fintype {s : Slot S W // s.e = e}) := Subsingleton.elim _ _

def shifted (z : Reflection → ℤ) (N : ℤ)
    (bounds : ∀ s : Slot S W, |s.u.rank - z s.R| ≤ N ∧ |s.u.post - z s.R| ≤ N) :
    (Board.rank S W).graph.SlotRanks (route via) (N : ℝ) where
  rank s := ((s.u.rank - z s.R : ℤ) : ℝ)
  post s := ((s.u.post - z s.R : ℤ) : ℝ)
  inj := step_inj
  link := by
    intro s t h
    obtain ⟨he,hu,_⟩ := step_eq.mp h
    rw [hu.post_eq,he]
  low := by
    intro s
    exact_mod_cast (abs_le.mp (bounds s).1).1
  high := by
    intro s
    exact_mod_cast (bounds s).2
  count := by
    intro e
    rw [same_fiber via e]
    exact Slot.count e
  drift := by
    intro e
    rw [same_fiber via e]
    refine (sum_gain e).trans ?_
    apply le_of_eq
    refine sum_congr rfl fun s _ => ?_
    simp only [FlatSlot.post,Int.cast_sub,Int.cast_add]
    ring

/-- Uniform certificate, independent of the set of free sites. -/
def ranks :
    (Board.rank S W).graph.SlotRanks (route via) (n : ℝ) := by
  have hb (s : Slot S W) :
      |s.u.rank - 0| ≤ (n : ℤ) ∧ |s.u.post - 0| ≤ (n : ℤ) := by
    rw [sub_zero,sub_zero]
    exact ⟨s.u.rank_bound,s.u.post_bound⟩
  simpa only [Int.cast_natCast] using shifted via (fun _ => 0) n hb

end AlternatingHeight.Heat.Slot
