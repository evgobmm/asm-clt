module

public import ASMCLT.Heat.BoardRank

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! Drift of one directional rule. Each lost lowering and newly barred rise
contributes an extra unit, in addition to the two boundary contact counts. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y : Board S W}
    {M N : ASM n} {p : Lattice}

private theorem border_value (M : ASM n) (hp : p ∈ border n) :
    B M p = 1 - table M (p+ex) - table M (p+ey) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  rw [grid_mem] at ha
  rw [interior] at hb
  have hx := limits M (show p+ex ∈ Moves.box n by simp [in_box,ex]; omega)
  have hy := limits M (show p+ey ∈ Moves.box n by simp [in_box,ey]; omega)
  simp only [B,frontFlat,border_zero hp,Prod.fst_add,Prod.snd_add,ex,ey] at hx hy ⊢
  split <;> omega

private theorem shift_border (M N : ASM n) (d : Lattice) (P : Lattice → Prop) [DecidablePred P]
    (hd : d = ex ∧ P = (fun p => p.1 = 1) ∨ d = ey ∧ P = (fun p => p.2 = 1)) :
    (∑ p ∈ border n, deltaAt M N (p+d)) =
      ∑ p ∈ sites n, if P p then deltaAt M N p else 0 := by
  rw [← sum_filter]
  symm
  trans ∑ p ∈ (border n).image (· + d), deltaAt M N p
  · apply sum_subset
    · intro q hq
      refine mem_image.mpr ⟨q-d,?_,sub_add_cancel ..⟩
      rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [border,grid_mem,interior,ex,ey] at hq ⊢ <;> omega
    · intro q hq hn
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
      have hh : z+d ∈ Moves.box n ∧ z+d ∉ sites n := by
        rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp [border,grid_mem,interior,in_box,ex,ey] at hz hn ⊢ <;> omega
      have := limits M hh.1
      have := limits N hh.1
      have := interior.not.mp hh.2
      simp [deltaAt,show table N (z+d) = table M (z+d) by omega]
  · exact sum_image (add_left_injective d).injOn

theorem unitCount_sub (M N : ASM n) :
    unitCount N - unitCount M =
      ∑ p ∈ sites n, ((if p.1 = 1 then deltaAt M N p else 0) +
        (if p.2 = 1 then deltaAt M N p else 0)) := by
  trans ∑ p ∈ border n, ((B M p : ℝ) - B N p)
  · rw [sum_sub_distrib]
    linarith only [unit_border M,unit_border N]
  rw [sum_add_distrib,← shift_border M N ex (fun p => p.1 = 1) (Or.inl ⟨rfl,rfl⟩),
    ← shift_border M N ey (fun p => p.2 = 1) (Or.inr ⟨rfl,rfl⟩),← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [border_value _ hp,deltaAt,Int.cast_sub,Int.cast_one]
  ring

def flatCharge (x y : Board S W) (p : Lattice) : ℝ :=
  (if p.1 = 1 then deltaAt x.val y.val p else 0) +
  (if p.2 = 1 then deltaAt x.val y.val p else 0) +
  (if barredUp S y.val p ∧ ¬ barredUp S x.val p then 1 else 0) +
  (if barredDown S x.val p ∧ ¬ barredDown S y.val p then 1 else 0)

def flatDrift (x y : Board S W) := ∑ p ∈ sites n, flatCharge x y p

theorem flatCharge_nonneg (h : x ≤ y) (hp : p ∈ sites n) : 0 ≤ flatCharge x y p := by
  have hd : 0 ≤ deltaAt x.val y.val p := sub_nonneg.mpr (Int.cast_le.mpr (h p (Moves.subset hp)))
  unfold flatCharge
  exact add_nonneg (add_nonneg (add_nonneg (by split <;> positivity)
    (by split <;> positivity)) (by split <;> positivity)) (by split <;> positivity)

theorem flatDrift_nonneg (h : x ≤ y) : 0 ≤ flatDrift x y :=
  sum_nonneg fun _ hp => flatCharge_nonneg h hp

private theorem freeFlux_eq (S : Finset Lattice) (M : ASM n) (p : Lattice) :
    freeFlux S M p = flux (fun _ => 1) M p + (if barredUp S M p then 1 else 0) -
      (if barredDown S M p then 1 else 0) := by
  unfold freeFlux Moves.flux barredUp barredDown
  split_ifs <;> first | norm_num; done | grind

private theorem gain {P Q : Prop} (h : P → Q) :
    (if Q ∧ ¬ P then (1:ℝ) else 0) = (if Q then 1 else 0) - (if P then 1 else 0) := by
  by_cases hp : P
  · simp [hp,h hp]
  · simp [hp]

theorem flatDrift_eq (h : x ≤ y) :
    flatDrift x y = (∑ p ∈ sites n, freeFlux S y.val p) - ∑ p ∈ sites n, freeFlux S x.val p := by
  unfold flatDrift flatCharge
  rw [sum_add_distrib,sum_add_distrib,← unitCount_sub,unitCount,unitCount,Z,Z,
    ← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [gain (Board.raise h).up,gain (Board.raise h).down,freeFlux_eq,freeFlux_eq]
  ring

theorem flat_flux_sub (h : x ≤ y) :
    (∑ e : Edge (Board S W), if FlatRule e then
      (if e.hi = y then (1:ℝ) else 0) - (if e.lo = y then 1 else 0) else 0) -
    (∑ e : Edge (Board S W), if FlatRule e then
      (if e.hi = x then (1:ℝ) else 0) - (if e.lo = x then 1 else 0) else 0) = flatDrift x y := by
  rw [flat_flux,flat_flux,flatDrift_eq h]
end

section
/-! Square symmetries on pinned boards. A reflection in one axis reverses
the board order and the reading order along an increasing mark. -/

open Moves Contour

inductive Reflection where
  | id | col | row | half | transpose | anti
  deriving DecidableEq

namespace Reflection

variable (R : Reflection) {n : ℕ} {p q d : Lattice} {l k : ℕ}
    {W U : ASM n} {S : Finset Lattice}

def site (R : Reflection) (n : ℕ) (p : Lattice) : Lattice :=
  match R with
  | .id => p
  | .col => (p.1, n - p.2)
  | .row => (n - p.1, p.2)
  | .half => rev n p
  | .transpose => p.swap
  | .anti => (rev n p).swap

def neg (R : Reflection) : Bool :=
  match R with
  | .col | .row => true
  | _ => false

def vec (R : Reflection) (d : Lattice) : Lattice :=
  match R with
  | .id => d
  | .col => (d.1, -d.2)
  | .row => (-d.1, d.2)
  | .half => -d
  | .transpose => d.swap
  | .anti => -d.swap

def height (R : Reflection) (n : ℕ) (p : Lattice) (h : ℤ) : ℤ :=
  match R with
  | .id | .transpose => h
  | .half | .anti => h + n - p.1 - p.2
  | .col => p.1 - h
  | .row => p.2 - h

@[simp] theorem site_site (n : ℕ) (p : Lattice) : R.site n (R.site n p) = p := by
  cases R <;> simp [site, rev]

def perm (n : ℕ) : Equiv.Perm Lattice :=
  ⟨R.site n, R.site n, R.site_site n, R.site_site n⟩

theorem site_inj (n : ℕ) : Function.Injective (R.site n) := (R.perm n).injective

@[simp] theorem site_box : R.site n p ∈ Moves.box n ↔ p ∈ Moves.box n := by
  cases R <;> simp only [in_box, site, rev, Prod.fst_swap, Prod.snd_swap] <;> omega

@[simp] theorem site_sites : R.site n p ∈ sites n ↔ p ∈ sites n := by
  cases R <;> simp only [interior, site, rev, Prod.fst_swap, Prod.snd_swap] <;> omega

theorem site_add (n : ℕ) (p d : Lattice) :
    R.site n (p+d) = R.site n p + R.vec d := by
  cases R <;> ext <;> simp [site, vec, rev] <;> ring

theorem site_walk (n : ℕ) (p d : Lattice) (k : ℕ) :
    R.site n (p + k • d) = R.site n p + k • R.vec d := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, R.site_add, ih, succ_nsmul, add_assoc]

theorem vec_unit (hd : UnitDir d) : UnitDir (R.vec d) := by
  rcases hd with rfl | rfl | rfl | rfl <;> cases R <;>
    norm_num [vec, UnitDir, ex, ey, Prod.ext_iff]

theorem asm_exists (W : ASM n) :
    ∃ U : ASM n, ∀ p ∈ Moves.box n, table U (R.site n p) = R.height n p (table W p) := by
  let g (p : Lattice) := R.height n (R.site n p) (table W (R.site n p))
  have hg : compatible Set.univ g := by
    intro x _ y _
    have h := valid_table W (R.site n x) (Set.mem_univ _) (R.site n y) (Set.mem_univ _)
    have k := valid_table W (R.site n y) (Set.mem_univ _) (R.site n x) (Set.mem_univ _)
    cases R <;> simp only [g, height, site, rev, Prod.fst_swap, Prod.snd_swap,
      distanceCost] at * <;> omega
  obtain ⟨U,h⟩ := realize n g hg
  refine ⟨U, fun p hp => ?_⟩
  have ht : ∀ q ∈ Moves.box n, table U q = Contour.trim n q (g q) := by
    intro q hq
    obtain ⟨a,b,c,d⟩ := in_box.mp hq
    simpa [H, Int.toNat_of_nonneg a, Int.toNat_of_nonneg b] using
      h q.1.toNat (by omega) q.2.toNat (by omega)
  rw [ht _ (R.site_box.mpr hp)]
  simp only [g, site_site]
  have hb := limits W hp
  cases R <;> simp only [height, site, rev, Prod.fst_swap, Prod.snd_swap, Contour.trim] <;> omega

def asm (W : ASM n) : ASM n :=
  if R = .id then W else if R = .half then rotate W else (R.asm_exists W).choose

theorem table_asm (W : ASM n) (hp : p ∈ Moves.box n) :
    table (R.asm W) (R.site n p) = R.height n p (table W p) := by
  unfold asm
  split
  · subst R; rfl
  split
  · subst R; exact rotated W hp
  · exact (R.asm_exists W).choose_spec p hp

theorem signed_asm (W : ASM n) (hp : p ∈ Moves.box n) :
    signed (R.asm W) (R.site n p) =
      if R.neg then -signed W p - n else signed W p := by
  rw [signed, R.table_asm W hp]
  cases R <;> simp [signed, site, rev, height, neg] <;> ring

@[simp] theorem asm_asm (W : ASM n) : R.asm (R.asm W) = W := by
  apply Contour.ext
  intro i hi j hj
  have hp : ((i:ℤ),(j:ℤ)) ∈ Moves.box n := in_box.mpr (by simp [hi,hj])
  have h := R.table_asm (R.asm W) (R.site_box.mpr hp)
  rw [site_site, R.table_asm W hp] at h
  unfold H
  rw [h]
  cases R <;> simp [site, rev, height] <;> ring

def matrices (n : ℕ) : Equiv.Perm (ASM n) :=
  ⟨R.asm, R.asm, R.asm_asm, R.asm_asm⟩

def free (n : ℕ) (S : Finset Lattice) := S.image (R.site n)

@[simp] theorem site_free : R.site n p ∈ R.free n S ↔ p ∈ S :=
  by simp [free, (R.site_inj n).eq_iff]

@[simp] theorem free_free (n : ℕ) (S : Finset Lattice) :
    R.free n (R.free n S) = S := by
  simp [free, image_image, Function.comp_def]

theorem fixed (h : Fixed S W U) : Fixed (R.free n S) (R.asm W) (R.asm U) := by
  intro q
  obtain ⟨p, hp⟩ := (R.perm n).surjective q
  change R.site n p = q at hp
  subst q
  rw [site_box, site_free]
  intro hp hs
  rw [R.table_asm W hp, R.table_asm U hp, h p hp hs]

def board (S : Finset Lattice) (W : ASM n) :
    Board S W ≃ Board (R.free n S) (R.asm W) where
  toFun x := ⟨R.asm x.val, R.fixed x.fixed⟩
  invFun y := ⟨R.asm y.val, by simpa using R.fixed y.fixed⟩
  left_inv x := Board.ext (R.asm_asm x.val)
  right_inv y := Board.ext (R.asm_asm y.val)

variable {x y : Board S W}

@[simp] theorem board_val (x : Board S W) : (R.board S W x).val = R.asm x.val := rfl

def lower (x y : Board S W) := R.board S W (if R.neg then y else x)
def upper (x y : Board S W) := R.board S W (if R.neg then x else y)

theorem delta (x y : Board S W) (hp : p ∈ Moves.box n) :
    table (R.upper x y).val (R.site n p) - table (R.lower x y).val (R.site n p) =
      table y.val p - table x.val p := by
  simp only [lower, upper, board_val, R.table_asm _ hp]
  cases R <;> simp [height, neg]

theorem lower_le_upper : R.lower x y ≤ R.upper x y ↔ x ≤ y := by
  constructor
  · intro h p hp
    have := h _ (R.site_box.mpr hp)
    have := R.delta x y hp
    omega
  · intro h q hq
    obtain ⟨p, hp⟩ := (R.perm n).surjective q
    change R.site n p = q at hp
    subst q
    have := h _ (R.site_box.mp hq)
    have := R.delta x y (R.site_box.mp hq)
    omega

private theorem chain_equiv {α β : Type} [PartialOrder α] [PartialOrder β]
    (e : α ≃ β) (h : ∀ x y, e x ≤ e y ↔ x ≤ y) (x y : α) :
    ChainBetween (e x) (e y) ↔ ChainBetween x y := by
  simp only [ChainBetween, lt_iff_le_not_ge, h]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hc u v a b c d
    exact (hc ((h _ _).mpr a) ((h _ _).mpr b) ((h _ _).mpr c)
      ((h _ _).mpr d)).imp (h _ _).mp (h _ _).mp
  · intro hc u v
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    simp only [h]
    exact fun a b c d => hc a b c d

theorem chain : ChainBetween (R.lower x y) (R.upper x y) ↔ ChainBetween x y := by
  have he (v w : Board S W) := R.lower_le_upper (x := v) (y := w)
  cases hn : R.neg
  · simp only [lower, upper, hn, Bool.false_eq_true, ite_false] at he ⊢
    exact chain_equiv (R.board S W) he x y
  · simp only [lower, upper, hn, ite_true] at he ⊢
    have h := chain_equiv (α := (Board S W)ᵒᵈ) (R.board S W) (fun u v => he v u) y x
    exact h.trans ⟨ChainBetween.dual, ChainBetween.dual⟩

def switch {α β : Type} (b : Bool) (f : α ≃ β) : α × α ≃ β × β where
  toFun x := (f (if b then x.2 else x.1), f (if b then x.1 else x.2))
  invFun y := (f.symm (if b then y.2 else y.1), f.symm (if b then y.1 else y.2))
  left_inv _ := by cases b <;> simp
  right_inv _ := by cases b <;> simp

def edge (S : Finset Lattice) (W : ASM n) :
    Edge (Board S W) ≃ Edge (Board (R.free n S) (R.asm W)) :=
  (switch R.neg (R.board S W)).subtypeEquiv fun _ => R.chain.symm

@[simp] theorem edge_lo (e : Edge (Board S W)) :
    (R.edge S W e).lo = R.lower e.lo e.hi := rfl

@[simp] theorem edge_hi (e : Edge (Board S W)) :
    (R.edge S W e).hi = R.upper e.lo e.hi := rfl

/-- The index in the original mark corresponding to index k after reflection. -/
def idx (l k : ℕ) := if R.neg then l - 1 - k else k

def start (n : ℕ) (p d : Lattice) (l : ℕ) := R.site n (p + R.idx l 0 • d)

def dir (d : Lattice) := if R.neg then -R.vec d else R.vec d

theorem idx_lt (hk : k < l) : R.idx l k < l := by unfold idx; split <;> omega

theorem idx_idx (hk : k < l) : R.idx l (R.idx l k) = k := by
  unfold idx
  split <;> omega

theorem dir_unit (hd : UnitDir d) : UnitDir (R.dir d) := by
  unfold dir
  split
  · exact (R.vec_unit hd).neg
  · exact R.vec_unit hd

@[simp] theorem dir_dir (d : Lattice) : R.dir (R.dir d) = d := by
  cases R <;> ext <;> simp [dir, neg, vec]

theorem point (n : ℕ) (p d : Lattice) (hk : k < l) :
    R.start n p d l + k • R.dir d = R.site n (p + R.idx l k • d) := by
  rw [start, R.site_walk, R.site_walk, add_assoc]
  cases h : R.neg
  · simp [dir, idx, h]
  · simp only [dir, idx, h, ite_true, Nat.sub_zero, smul_neg, ← sub_eq_add_neg]
    have he : (l-1) • R.vec d = (l-1-k) • R.vec d + k • R.vec d := by
      rw [← add_smul, Nat.sub_add_cancel (by omega : k ≤ l-1)]
    rw [he, add_sub_cancel_right]

theorem mem_segment_iff :
    R.site n q ∈ segment (R.start n p d l) (R.dir d) l ↔ q ∈ segment p d l := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_segment.mp h
    rw [R.point n p d hi] at he
    exact mem_segment.mpr ⟨_, R.idx_lt hi, R.site_inj n he⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_segment.mp h
    refine mem_segment.mpr ⟨_, R.idx_lt hi, ?_⟩
    rw [R.point n p d (R.idx_lt hi), R.idx_idx hi]

theorem segment_eq (n : ℕ) (p d : Lattice) (l : ℕ) :
    segment (R.start n p d l) (R.dir d) l = R.free n (segment p d l) := by
  ext q
  obtain ⟨p, hp⟩ := (R.perm n).surjective q
  change R.site n p = q at hp
  subst q
  rw [R.mem_segment_iff, site_free]

theorem straight (h : StraightMark x y p d l) :
    StraightMark (R.lower x y) (R.upper x y) (R.start n p d l) (R.dir d) l := by
  refine ⟨h.pos, R.dir_unit h.dir, ?_, ?_, ?_⟩
  · intro i hi
    rw [R.point n p d hi, site_sites]
    exact h.inside _ (R.idx_lt hi)
  · intro q hq
    obtain ⟨u,hu⟩ := (R.perm n).surjective q
    change R.site n u = q at hu
    subst q
    simp only [R.mem_segment_iff]
    have ht := R.site_box.mp hq
    have := R.delta x y ht
    have := h.change u ht
    omega
  · have hs (j : ℕ) (hj : j < l) :
        signed (R.lower x y).val (R.site n (p + j • d)) =
          if R.neg then -(signed x.val p + j + 2) - n else signed x.val p + j := by
      have hp := Moves.subset (h.inside j hj)
      have hc : signed y.val (p + j • d) = signed x.val (p + j • d) + 2 := by
        have := h.at_site (mem_segment.mpr ⟨j,hj,rfl⟩)
        unfold signed
        omega
      simp only [lower, board_val, R.signed_asm _ hp]
      split <;> simp_all only [h.slope j hj]
    intro i hi
    rw [R.point n p d hi, hs _ (R.idx_lt hi), start, hs _ (R.idx_lt h.pos)]
    unfold idx
    split <;> omega

theorem edge_straight {e : Edge (Board S W)} (h : StraightMark e.lo e.hi p d l) :
    StraightMark (R.edge S W e).lo (R.edge S W e).hi (R.start n p d l) (R.dir d) l :=
  R.straight h

theorem edge_dist (e : Edge (Board S W)) :
    (Board.rank (R.free n S) (R.asm W)).dist (R.edge S W e).lo (R.edge S W e).hi =
      (Board.rank S W).dist e.lo e.hi := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  exact (R.edge_straight h).dist.trans h.dist.symm

/-- The four coordinate systems for the plateau rule. -/
def rules : Finset Reflection := {id, col, row, half}

theorem rules_sum {α : Type*} [AddCommMonoid α] (f : Reflection → α) :
    ∑ R ∈ rules, f R = f id + (f col + (f row + f half)) := by
  simp [rules, sum_insert]

theorem sum_flat (e : Edge (Board S W)) :
    (∑ R ∈ rules, if FlatRule (R.edge S W e) then (1:ℝ) else 0) =
      2 * (Board.rank S W).copies e.lo e.hi := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  have he (T : Reflection) : (if FlatRule (T.edge S W e) then (1:ℝ) else 0) =
      if l = 1 ∨ T.dir d = -ex ∨ T.dir d = -ey then 1 else 0 := by
    simp only [(T.edge_straight h).flat_iff]
  rw [rules_sum]
  simp_rw [he, h.copies]
  by_cases hl : l = 1
  · norm_num [hl]
  rcases h.dir with rfl | rfl | rfl | rfl <;>
    norm_num [hl, dir, vec, neg, ex, ey, Prod.ext_iff]

/-- False reflects columns for a horizontal mark, true reflects rows
for a vertical mark. -/
def axis (v : Bool) := if v then row else col

def toggle (R : Reflection) (v : Bool) : Reflection :=
  match R with
  | .id => axis v
  | .col => if v then half else id
  | .row => if v then id else half
  | .half => axis (!v)
  | r => r

variable (v : Bool)

@[simp] theorem toggle_toggle : (R.toggle v).toggle v = R := by
  cases R <;> cases v <;> rfl

@[simp] theorem toggle_mem : R.toggle v ∈ rules ↔ R ∈ rules := by
  cases R <;> cases v <;> decide

theorem toggle_site (hR : R ∈ rules) (n : ℕ) (p : Lattice) :
    (R.toggle v).site n p = (axis v).site n (R.site n p) := by
  simp [rules] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> cases v <;>
    simp [toggle, site, axis, rev]

theorem toggle_neg (hR : R ∈ rules) : (R.toggle v).neg = !R.neg := by
  simp [rules] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> cases v <;> rfl

theorem toggle_asm (hR : R ∈ rules) (W : ASM n) :
    (R.toggle v).asm W = (axis v).asm (R.asm W) := by
  have he (p : Lattice) (hp : p ∈ Moves.box n) :
      table ((R.toggle v).asm W) p = table ((axis v).asm (R.asm W)) p := by
    obtain ⟨q,hq⟩ := ((R.toggle v).perm n).surjective p
    change (R.toggle v).site n q = p at hq
    subst p
    have hu := (R.toggle v).site_box.mp hp
    rw [(R.toggle v).table_asm W hu, R.toggle_site v hR,
      (axis v).table_asm _ (R.site_box.mpr hu), R.table_asm W hu]
    simp [rules] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> cases v <;>
      simp [toggle, site, axis, height, rev] <;> ring
  exact Contour.ext fun i hi j hj => he (i,j) (in_box.mpr (by simp [hi,hj]))

theorem toggle_lo (hR : R ∈ rules) (e : Edge (Board S W)) :
    ((R.toggle v).edge S W e).lo.val = (axis v).asm (R.edge S W e).hi.val := by
  simp only [edge_lo, edge_hi, lower, upper, board_val, R.toggle_asm v hR,
    R.toggle_neg v hR]
  cases R.neg <;> rfl

theorem toggle_hi (hR : R ∈ rules) (e : Edge (Board S W)) :
    ((R.toggle v).edge S W e).hi.val = (axis v).asm (R.edge S W e).lo.val := by
  simp only [edge_lo, edge_hi, lower, upper, board_val, R.toggle_asm v hR,
    R.toggle_neg v hR]
  cases R.neg <;> rfl

/-- Reflect along the physical interval and interchange the boards. -/
theorem reflect_linked (h : Linked W p U q)
    (ha : if v then p.2 = q.2 else p.1 = q.1) :
    Linked ((axis v).asm U) ((axis v).site n q) ((axis v).asm W) ((axis v).site n p) := by
  let x : Board (Moves.box n) W := ⟨W, Fixed.refl _ _⟩
  let y : Board (Moves.box n) W := ⟨U, fun _ hb hn => (hn hb).elim⟩
  obtain ⟨d,l,hm,hd,he⟩ := straight_of_linked (x := x) (y := y) h
  let a := if v then -ex else -ey
  have hl := hm.pos
  have hda : d = a ∨ l = 1 := by
    cases v <;> rcases hd with rfl | rfl <;>
      simp [a, ex, ey, Prod.ext_iff] at ha he ⊢ <;> omega
  have hm' : StraightMark x y q a l := by
    rcases hda with hda|hda
    · exact hda ▸ hm
    · subst l
      exact (hm.single rfl).straight (by cases v <;> simp [a, UnitDir])
  have he' : p = q + (l-1) • a := by
    rw [he]
    rcases hda with hda|hda <;> simp [hda]
  have hn : (axis v).neg = true := by cases v <;> rfl
  have hu : (axis v).dir a = -ex ∨ (axis v).dir a = -ey := by
    cases v <;> norm_num [axis, a, dir, vec, neg, ex, ey, Prod.ext_iff]
  have hn' : (axis v).start n q a l = (axis v).site n p := by
    simp [start, idx, hn, he']
  have ht := ((axis v).straight hm').linked hu
  rw [(axis v).point n q a (by omega : l-1 < l), hn'] at ht
  simpa [idx, hn, lower, upper, x, y] using ht

private theorem reach_iff (h : Linked W p U q) {r : Lattice} (hr : r ∈ Moves.box n) :
    r ∈ reach W p ↔ table W r < table U r := by
  rw [h.change r hr]
  split <;> simp [*]

theorem reflect_reach (h : Linked W p U q)
    (ha : if v then p.2 = q.2 else p.1 = q.1) {r : Lattice} :
    (axis v).site n r ∈ reach ((axis v).asm U) ((axis v).site n q) ↔ r ∈ reach W p := by
  by_cases hr : r ∈ Moves.box n
  · rw [reach_iff (reflect_linked v h ha) ((axis v).site_box.mpr hr),
      reach_iff h hr, (axis v).table_asm W hr, (axis v).table_asm U hr]
    cases v <;> simp [axis, height]
  · simp [reach, hr]

end Reflection
end

section
/-! The area drift and the row sums of the corrected form are nonnegative
in every increasing direction, including in the presence of pins. -/

variable {V : Type} [DistribLattice V] [Fintype V] {I : Type} [Fintype I]
    {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y : Board S W}

private def unitInc (x : V) (e : Edge V) : ℝ :=
  (if e.hi = x then 1 else 0) - (if e.lo = x then 1 else 0)

private theorem lap_unit (A : Rank V) (x : V) :
    A.graph.lap A.val x = ∑ e : Edge V, A.copies e.lo e.hi * unitInc x e := by
  simp only [Network.lap,Network.div,A.d_val,mul_one]
  apply sum_congr rfl
  intro e _
  simp [Network.inc,Rank.graph,unitInc,mul_sub,mul_ite]
  congr 2

theorem Rank.kappa_val (A : Rank V) (z : I → Edge V → ℝ) (a : I → ℝ)
    (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * A.graph.d F e = 0) (e : Edge V) :
    A.graph.kappa z a e =
      A.copies e.lo e.hi * (A.graph.lap A.val e.hi - A.graph.lap A.val e.lo) := by
  rw [Network.kappa_eq _ _ _ hz A.val A.d_val,Network.mass,A.d_eq]
  change A.copies e.lo e.hi * A.dist e.lo e.hi * (_ / A.dist e.lo e.hi) = _
  have := A.dist_pos e.lt
  field_simp

private theorem rule_drift (R : Reflection) (h : x ≤ y) :
    (∑ e : Edge (Board S W), (if FlatRule (R.edge S W e) then (1:ℝ) else 0) *
      (unitInc y e - unitInc x e)) = flatDrift (R.lower x y) (R.upper x y) := by
  rw [← flat_flux_sub (R.lower_le_upper.mpr h),← sum_sub_distrib]
  apply Fintype.sum_equiv (R.edge S W)
  intro e
  by_cases hf : FlatRule (R.edge S W e)
  · rw [ite_eq_left hf,ite_eq_left hf,ite_eq_left hf,one_mul]
    cases hn : R.neg <;>
      simp only [R.edge_hi,R.edge_lo,Reflection.upper,Reflection.lower,hn,
        Bool.false_eq_true,ite_false,ite_true,(R.board S W).injective.eq_iff,unitInc]
    ring
  · simp [hf]

namespace Board

theorem drift (h : x ≤ y) :
    (rank S W).graph.lap (rank S W).val y - (rank S W).graph.lap (rank S W).val x =
    (∑ R ∈ Reflection.rules, flatDrift (R.lower x y) (R.upper x y)) / 2 := by
  simp_rw [← rule_drift _ h]
  rw [lap_unit,lap_unit,← sum_sub_distrib,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul,
    sum_comm (s := Reflection.rules)]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul, Reflection.sum_flat]
  ring

theorem drift_nonneg (h : x ≤ y) :
    0 ≤ (rank S W).graph.lap (rank S W).val y - (rank S W).graph.lap (rank S W).val x := by
  rw [drift h]
  exact div_nonneg (sum_nonneg fun R _ => flatDrift_nonneg (R.lower_le_upper.mpr h))
    (by norm_num)

variable (z : I → Edge (Board S W) → ℝ) (a : I → ℝ)
    (hz : ∀ (F : Board S W → ℝ) i, ∑ e, z i e * (rank S W).graph.d F e = 0)
include hz

theorem kappa_nonneg (e : Edge (Board S W)) : 0 ≤ (rank S W).graph.kappa z a e := by
  rw [Rank.kappa_val _ _ _ hz]
  exact mul_nonneg ((rank S W).copies_pos ..).le (drift_nonneg e.lt.le)

end Board

def Reflection.allowed (R : Reflection) (d : Lattice) : Prop :=
  R.dir d = -Moves.ex ∨ R.dir d = -Moves.ey

namespace Board

variable {R : Reflection} {ρ : Lattice → Prop} {ε : ℝ}

theorem admits_iff_flat (hρ : ∀ d, UnitDir d → (ρ d ↔ R.allowed d))
    (e : Edge (Board S W)) :
    Admits ρ e.lo e.hi ↔ FlatRule (R.edge S W e) := by
  obtain ⟨_,d,_,he⟩ := e.chain.straight
  rw [he.admits,(R.edge_straight he).flat_iff,hρ d he.dir]
  rfl

theorem mix_drift (h : x ≤ y) (hε : 0 < ε)
    (hρ : ∀ d, UnitDir d → (ρ d ↔ R.allowed d)) :
    (mixRank S W ρ hε).graph.lap (mixRank S W ρ hε).val y -
      (mixRank S W ρ hε).graph.lap (mixRank S W ρ hε).val x =
    ε * ((rank S W).graph.lap (rank S W).val y - (rank S W).graph.lap (rank S W).val x) +
      flatDrift (R.lower x y) (R.upper x y) := by
  rw [← rule_drift R h,lap_unit,lap_unit,lap_unit,lap_unit,
    ← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have he : (mixRank S W ρ hε).copies e.lo e.hi =
      ε * (rank S W).copies e.lo e.hi + if FlatRule (R.edge S W e) then 1 else 0 := by
    simp only [mixRank,admits_iff_flat hρ e]
  rw [he]
  ring

theorem mix_drift_nonneg (h : x ≤ y) (hε : 0 < ε)
    (hρ : ∀ d, UnitDir d → (ρ d ↔ R.allowed d)) :
    0 ≤ (mixRank S W ρ hε).graph.lap (mixRank S W ρ hε).val y -
      (mixRank S W ρ hε).graph.lap (mixRank S W ρ hε).val x := by
  rw [mix_drift h hε hρ]
  exact add_nonneg (mul_nonneg hε.le (drift_nonneg h)) (flatDrift_nonneg (R.lower_le_upper.mpr h))

theorem mix_kappa_nonneg (hε : 0 < ε) (hρ : ∀ d, UnitDir d → (ρ d ↔ R.allowed d))
    (z : I → Edge (Board S W) → ℝ) (a : I → ℝ)
    (hz : ∀ (F : Board S W → ℝ) i, ∑ e, z i e * (mixRank S W ρ hε).graph.d F e = 0)
    (e : Edge (Board S W)) : 0 ≤ (mixRank S W ρ hε).graph.kappa z a e := by
  rw [Rank.kappa_val _ _ _ hz]
  exact mul_nonneg ((mixRank S W ρ hε).copies_pos ..).le (mix_drift_nonneg e.lt.le hε hρ)

end Board
end

end AlternatingHeight.Heat
