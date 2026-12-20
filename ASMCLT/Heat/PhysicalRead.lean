module

public import Mathlib.Order.Prod.Lex.Basic
public import ASMCLT.Heat.ExteriorRead

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Descend
open Moves Contour Sweep

section
/-! Descending paths for the signed height. Every shortest path to a
descendant descends, and hence every coordinate rectangle below it lies
in the same set of descendants. -/

variable {n : ℕ} {M : ASM n} {p a b : Lattice} {S T : Finset Lattice}
  {W : ASM n} {w x y z : Board S W}

def all (M : ASM n) (p : Lattice) : Finset Lattice :=
  (Moves.box n).filter fun q => table M p = table M q + distanceCost p q

def strict (M : ASM n) (p : Lattice) := (all M p).erase p

def Closed (M : ASM n) (T : Finset Lattice) : Prop := ∀ p ∈ T, all M p ⊆ T

theorem mem_all : a ∈ all M p ↔
    a ∈ Moves.box n ∧ table M p = table M a + distanceCost p a :=
  mem_filter

theorem subset_box (M : ASM n) (p : Lattice) : all M p ⊆ Moves.box n := filter_subset _ _

theorem strict_subset (M : ASM n) (p : Lattice) : strict M p ⊆ all M p :=
  erase_subset _ _

theorem mem_strict : a ∈ strict M p ↔ a ≠ p ∧ a ∈ all M p := mem_erase

theorem self_mem (M : ASM n) (hp : p ∈ Moves.box n) : p ∈ all M p :=
  mem_all.mpr ⟨hp,by rw [cost_self,add_zero]⟩

theorem tax_zero : tax p a = 0 ↔ a = p := by
  rw [tax,Prod.ext_iff]
  simp only [abs_eq_max_neg]
  omega

theorem tax_nonneg (p a : Lattice) : 0 ≤ tax p a := by unfold tax; positivity

theorem mem_signed : a ∈ all M p ↔
    a ∈ Moves.box n ∧ signed M p = signed M a + tax p a := by
  rw [mem_all]
  apply and_congr_right
  intro _
  unfold signed tax distanceCost
  simp only [abs_eq_max_neg]
  omega

theorem signed_bound (M : ASM n) (p a : Lattice) :
    signed M p ≤ signed M a + tax p a := by
  have h := valid_table M p (Set.mem_univ _) a (Set.mem_univ _)
  unfold distanceCost at h
  unfold signed tax
  simp only [abs_eq_max_neg]
  omega

theorem all_closed (M : ASM n) (p : Lattice) : Closed M (all M p) := by
  intro a ha b hb
  obtain ⟨_,he⟩ := mem_all.mp ha
  obtain ⟨hx,hf⟩ := mem_all.mp hb
  refine mem_all.mpr ⟨hx,?_⟩
  have := valid_table M p (Set.mem_univ _) b (Set.mem_univ _)
  have := cost_triangle p a b
  omega

theorem trans (ha : a ∈ all M p) (hb : b ∈ all M a) :
    b ∈ all M p ∧ tax p b = tax p a + tax a b := by
  have h := all_closed M p a ha hb
  have := (mem_signed.mp ha).2
  have := (mem_signed.mp hb).2
  have := (mem_signed.mp h).2
  exact ⟨h,by omega⟩

theorem all_mutual (ha : a ∈ all M p) (hb : p ∈ all M a) : a = p := by
  have := (trans ha hb).2
  have := tax_nonneg p a
  have := tax_nonneg a p
  have h : tax p p = 0 := tax_zero.mpr rfl
  exact tax_zero.mp (by omega)

theorem strict_closed (M : ASM n) (p : Lattice) : Closed M (strict M p) := by
  intro a ha b hb
  obtain ⟨hn,ha⟩ := mem_strict.mp ha
  refine mem_strict.mpr ⟨?_,(trans ha hb).1⟩
  rintro rfl
  exact hn (all_mutual ha hb)

theorem between (hb : b ∈ all M p) (ha : a ∈ Moves.box n)
    (ht : tax p b = tax p a + tax a b) : a ∈ all M p ∧ b ∈ all M a := by
  obtain ⟨hb,he⟩ := mem_signed.mp hb
  have := signed_bound M p a
  have := signed_bound M a b
  exact ⟨mem_signed.mpr ⟨ha,by omega⟩,mem_signed.mpr ⟨hb,by omega⟩⟩

theorem sub_strict (ha : a ∈ strict M p) : all M a ⊆ strict M p :=
  strict_closed M p a ha

theorem strict_insert (M : ASM n) (hp : p ∈ Moves.box n) :
    insert p (strict M p) = all M p := insert_erase (self_mem M hp)

theorem adjacent (M : ASM n) (hp : p ∈ Moves.box n) (ha : a ∈ Moves.box n)
    (ht : tax p a = 1) : a ∈ strict M p ∨ p ∈ strict M a := by
  have hr := signed_bound M p a
  have hl := signed_bound M a p
  rw [show tax a p = tax p a by simp [tax,abs_sub_comm]] at hl
  have he : a ≠ p := tax_zero.not.mp (by omega)
  rw [mem_strict,mem_strict,mem_signed,mem_signed]
  suffices h : signed M p = signed M a + 1 ∨ signed M a = signed M p + 1 by
    rw [show tax a p = tax p a by simp [tax,abs_sub_comm],ht]
    exact h.imp (fun h => ⟨he,ha,h⟩) fun h => ⟨he.symm,hp,h⟩
  unfold signed tax at *
  simp only [abs_eq_max_neg] at *
  omega
end

section
variable {n : ℕ} {M : ASM n} {p a b : Lattice} {S T : Finset Lattice}
  {W : ASM n} {w x y z : Board S W}

structure Added (x y : Board S W) (T : Finset Lattice) : Prop where
  eq : ∀ p ∈ Moves.box n, table y.val p = table x.val p + if p ∈ T then 1 else 0

theorem Added.inj (h : Added x y T) (h' : Added z y T) : x = z := by
  apply Board.eq_of_table
  intro p hp
  exact add_right_cancel ((h.eq _ hp).symm.trans (h'.eq _ hp))

theorem Added.unique (h : Added x y T) (h' : Added x z T) : y = z :=
  Board.eq_of_table fun _ hp => (h.eq _ hp).trans (h'.eq _ hp).symm

theorem Added.le (h : Added x y T) : x ≤ y := by
  intro p hp
  rw [h.eq _ hp]
  split <;> omega

theorem Added.free (h : Added x y T) (hb : T ⊆ Moves.box n) : T ⊆ S := by
  intro p hp
  by_contra hn
  have he := h.eq p (hb hp)
  rw [ite_eq_left hp, (y.fixed.symm.trans x.fixed) _ (hb hp) hn] at he
  omega

theorem Added.site (h : Added x y T) (hb : T ⊆ Moves.box n) : T ⊆ sites n := by
  intro p hp
  have he := h.eq p (hb hp)
  rw [ite_eq_left hp] at he
  have := limits y.val (hb hp)
  have := limits x.val (hb hp)
  exact Moves.interior.mpr (by omega)

theorem Added.single (h : Added x y T) (h' : Added x z (insert p T))
    (hp : p ∈ sites n) (hn : p ∉ T) : Single y z p := by
  refine ⟨hp,fun q hq => ?_⟩
  rw [h.eq _ hq,h'.eq _ hq]
  by_cases he : q = p
  · subst q
    simp [hn]
  · simp [he]

theorem add_exists (hc : Closed x.val T) (hs : T ⊆ S) (hf : T ⊆ sites n) :
    ∃ y, Added x y T := by
  let f (p : Lattice) := table x.val p + if p ∈ T then 1 else 0
  have h : compatible (↑(Moves.box n)) f := by
    intro p _ q hq
    have h := valid_table x.val p (Set.mem_univ _) q (Set.mem_univ _)
    have hh (hp : p ∈ T) (hn : q ∉ T) :
        table x.val p ≠ table x.val q + distanceCost p q :=
      fun he => hn (hc _ hp (mem_all.mpr ⟨hq,he⟩))
    unfold f
    split_ifs with hp hq <;> first | omega | have := hh hp hq; omega
  have h₀ : (0,0) ∈ Moves.box n := in_box.mpr (by simp)
  obtain ⟨hv,he⟩ := extend_valid h ⟨_,h₀⟩
  obtain ⟨M,hM⟩ := realize n _ hv
  have ht (p) (hp : p ∈ Moves.box n) : table M p = f p := by
    obtain ⟨ha,hb,hd,he'⟩ := in_box.mp hp
    have hh : table M p = Contour.trim n p (extendHeight ↑(Moves.box n) f p) := by
      simpa [H,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] using
        hM p.1.toNat (by omega) p.2.toNat (by omega)
    rw [hh,he hp]
    have h₁ : (0,p.2) ∈ Moves.box n := in_box.mpr (by dsimp; omega)
    have h₂ : (p.1,0) ∈ Moves.box n := in_box.mpr (by dsimp; omega)
    have h₃ := h p hp _ h₁
    have h₄ := h p hp _ h₂
    have hz (q) (hq : q ∈ Moves.box n) (hz : q.1 = 0 ∨ q.2 = 0) : f q = 0 := by
      have hn : q ∉ T := by
        intro hh
        have := interior.mp (hf hh)
        omega
      unfold f
      rw [ite_eq_right hn]
      have := limits x.val hq
      omega
    rw [hz _ h₁ (.inl rfl)] at h₃
    rw [hz _ h₂ (.inr rfl)] at h₄
    simp only [distanceCost] at h₃ h₄
    have hl : table x.val p ≤ f p := by unfold f; split <;> omega
    have := limits x.val hp
    unfold Contour.trim
    omega
  have hfix : Fixed S W M := by
    intro p hp hn
    rw [ht p hp,x.fixed p hp hn]
    simp [f,show p ∉ T from fun h => hn (hs h)]
  exact ⟨⟨M,hfix⟩,⟨ht⟩⟩
end

section
variable {n : ℕ} {M : ASM n} {p a b : Lattice} {S T : Finset Lattice}
  {W : ASM n} {w x y z : Board S W}

variable {e f : Edge (Board S W)} {q : Edge (Board S W) → ℝ}

def Good (x : Board S W) (p : Lattice) : Prop :=
  p ∈ Moves.box n ∧ all x.val p ⊆ S ∧ all x.val p ⊆ sites n

def Mark (x : Board S W) (p : Lattice) (e : Edge (Board S W)) : Prop :=
  Added x e.lo (strict x.val p) ∧ Added x e.hi (all x.val p)

theorem Mark.good (h : Mark x p e) : Good x p := by
  refine ⟨?_,h.2.free (subset_box ..),h.2.site (subset_box ..)⟩
  by_contra hn
  have hh : strict x.val p = all x.val p :=
    erase_eq_of_notMem (fun h => hn (subset_box _ _ h))
  exact e.lt.ne ((show Added x e.lo (all x.val p) from hh ▸ h.1).unique h.2)

theorem Good.site (h : Good x p) : p ∈ sites n := h.2.2 (self_mem _ h.1)

theorem Mark.single (h : Mark x p e) : Single e.lo e.hi p :=
  h.1.single ((strict_insert _ h.good.1).symm ▸ h.2) h.good.site (notMem_erase _ _)

theorem Mark.unique (h : Mark x p e) (h' : Mark x p f) : e = f :=
  Edge.ext (h.1.unique h'.1) (h.2.unique h'.2)

theorem Good.exists_mark (h : Good x p) : ∃ e, Mark x p e := by
  have hs := strict_subset x.val p
  obtain ⟨a,ha⟩ := add_exists (strict_closed x.val p) (hs.trans h.2.1) (hs.trans h.2.2)
  obtain ⟨b,hb⟩ := add_exists (all_closed x.val p) h.2.1 h.2.2
  have hq := ha.single ((strict_insert _ h.1).symm ▸ hb) h.site (notMem_erase _ _)
  have hc : ChainBetween a b := by
    refine ⟨hq.lt,?_⟩
    intro v w hav hvb haw hwb
    rcases hav.eq_or_lt with rfl|ht
    · exact .inl haw
    rcases hvb.eq_or_lt with rfl|hu
    · exact .inr hwb
    exact (hq.covBy.2 ht hu).elim
  exact ⟨Edge.mk hc,ha,hb⟩

def label (q : Edge (Board S W) → ℝ) (x : Board S W) (p : Lattice) : ℝ :=
  if h : Good x p then q h.exists_mark.choose else 0

theorem Mark.label_eq (h : Mark x p e) (q : Edge (Board S W) → ℝ) :
    label q x p = q e := by
  rw [label,dite_eq_left h.good,h.good.exists_mark.choose_spec.unique h]

theorem all_singleton (h : Single x y p) : all x.val p = {p} := by
  ext a
  rw [mem_singleton]
  constructor
  · intro ha
    obtain ⟨ha,he⟩ := mem_all.mp ha
    by_contra hn
    have hv := valid_table y.val p (Set.mem_univ _) a (Set.mem_univ _)
    rw [h.at_site,h.change _ ha,ite_eq_right hn] at hv
    omega
  · rintro rfl
    exact self_mem _ (Moves.subset h.site)

theorem mark_singleton (h : Single e.lo e.hi p) : Mark e.lo p e := by
  rw [Mark,strict,all_singleton h]
  refine ⟨⟨fun q _ => ?_⟩,⟨fun q hq => ?_⟩⟩
  · simp
  · simpa using h.change q hq
end

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! A fixed tie-breaking order lets us describe each intermediate
board by two descendant sets and the position of the next rise. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Descend
open Moves Sweep

variable {n : ℕ} {M : ASM n} {p q a b : Lattice} {A T : Finset Lattice}

def priority (p a : Lattice) : ℤ ×ₗ ℤ ×ₗ ℤ := toLex (tax p a, toLex a)

def earlier (p : Lattice) (A : Finset Lattice) (a : Lattice) :=
  A.filter fun b => priority p a < priority p b

theorem telescope (p : Lattice) (A : Finset Lattice) (g : Finset Lattice → ℝ)
    (w : Lattice → ℝ)
    (h : ∀ a ∈ A, |g (earlier p A a) - g (insert a (earlier p A a))| ≤ w a) :
    |g ∅ - g A| ≤ ∑ a ∈ A, w a := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hl⟩ := exists_min_image A (priority p) hne
  have he : earlier p A a = A.erase a := by
    ext b
    rw [earlier,mem_filter,mem_erase]
    constructor
    · exact fun ⟨hb,hb'⟩ => ⟨fun e => hb'.ne (congrArg _ e.symm),hb⟩
    rintro ⟨hb,hb'⟩
    exact ⟨hb',(hl b hb').lt_of_ne fun e => hb (congrArg (fun x : ℤ ×ₗ ℤ ×ₗ ℤ => ofLex (ofLex x).2) e.symm)⟩
  have hh := h a ha
  rw [he,insert_erase ha] at hh
  rw [← sum_erase_add _ _ ha]
  refine (abs_sub_le _ (g (A.erase a)) _).trans (add_le_add (ih _ (erase_ssubset ha) ?_) hh)
  intro b hb
  have he' : earlier p (A.erase a) b = earlier p A b := by
    ext c
    simp only [earlier,mem_filter,mem_erase]
    exact ⟨fun ⟨⟨_,h₁⟩,h₂⟩ => ⟨h₁,h₂⟩, fun ⟨h₁,h₂⟩ =>
      ⟨⟨by rintro rfl; exact h₂.not_ge (hl b (mem_erase.mp hb).2),h₁⟩,h₂⟩⟩
  rw [he']
  exact h b (mem_erase.mp hb).2

/-- The strict descendants of p other than q and its descendants. -/
def extra (M : ASM n) (p q : Lattice) := strict M p \ all M q

def Layer (M : ASM n) (p q : Lattice) (T : Finset Lattice) :=
  T ⊆ extra M p q ∧
  ∀ a ∈ T, ∀ b ∈ extra M p q, priority p a < priority p b → b ∈ T

theorem earlier_layer (M : ASM n) (p q a : Lattice) :
    Layer M p q (earlier p (extra M p q) a) :=
  ⟨filter_subset _ _,fun _ hc _ hb hk => mem_filter.mpr ⟨hb,(mem_filter.mp hc).2.trans hk⟩⟩

theorem next_layer (ha : a ∈ extra M p q) :
    Layer M p q (insert a (earlier p (extra M p q) a)) := by
  have h := earlier_layer M p q a
  refine ⟨insert_subset ha h.1,fun c hc b hb hbc => mem_insert_of_mem ?_⟩
  rcases mem_insert.mp hc with rfl|hc
  · exact mem_filter.mpr ⟨hb,hbc⟩
  · exact h.2 _ hc _ hb hbc

theorem Layer.closed (h : Layer M p q T) (ht : tax p q = 1) :
    Closed M (strict M q ∪ T) := by
  intro a ha b hb
  rcases mem_union.mp ha with hq|ha
  · exact mem_union_left _ (sub_strict hq hb)
  rcases eq_or_ne b a with rfl|hne
  · exact mem_union_right _ ha
  have he := (mem_sdiff.mp (h.1 ha)).1
  have hb' := (trans (mem_strict.mp he).2 hb).2
  have hgt : tax p a < tax p b := by
    have := tax_zero.not.mpr hne
    have := tax_nonneg a b
    omega
  by_cases hq : b ∈ all M q
  · refine mem_union_left _ (mem_strict.mpr ⟨?_,hq⟩)
    rintro rfl
    have := tax_zero.not.mpr (mem_strict.mp he).1
    have := tax_nonneg p a
    omega
  exact mem_union_right _ (h.2 _ ha _ (mem_sdiff.mpr ⟨sub_strict he hb,hq⟩)
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hgt)))

theorem Layer.subset (h : Layer M p q T) (hq : q ∈ strict M p) :
    insert q (strict M q ∪ T) ⊆ strict M p := by
  exact insert_subset hq (union_subset ((strict_subset _ _).trans (sub_strict hq))
    (h.1.trans sdiff_subset))

theorem Layer.avoid (h : Layer M p q T) (hq : q ∈ Moves.box n) :
    q ∉ strict M q ∪ T := by
  rw [mem_union]
  exact not_or.mpr ⟨notMem_erase _ _,fun he =>
    (mem_sdiff.mp (h.1 he)).2 (self_mem _ hq)⟩

end AlternatingHeight.Heat.Descend

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Descend
open Moves Contour Sweep

section
/-! Four monotone boundary words describing a set of descendants. -/

variable {n : ℕ} {M : ASM n} {p a b : Lattice} {S T : Finset Lattice}
  {W : ASM n} {w x y z : Board S W}

namespace Code

variable {r : ℕ} {s : Bool × Bool} {i j k l : Fin (r+1)}

def move (u : ℤ) (v : Bool) (i : ℕ) := if v then u+(i:ℤ) else u-(i:ℤ)

def point (p : Lattice) (s : Bool × Bool) (i j : ℕ) : Lattice :=
  (move p.1 s.1 i,move p.2 s.2 j)

private theorem move_le {u : ℤ} {v : Bool} {i k : ℕ} (hi : i ≤ k) :
    min u (move u v k) ≤ move u v i ∧ move u v i ≤ max u (move u v k) ∧
      |u - move u v k| = |u - move u v i| + |move u v i - move u v k| := by
  cases v <;> simp only [move,ite_true,Bool.false_eq_true,ite_false,abs_eq_max_neg] <;> omega

theorem below (hp : p ∈ Moves.box n) (hs : point p s k l ∈ all M p)
    (ha : i ≤ k) (hb : j ≤ l) : point p s i j ∈ all M p := by
  have h₁ := move_le (u := p.1) (v := s.1) (Fin.le_def.mp ha)
  have h₂ := move_le (u := p.2) (v := s.2) (Fin.le_def.mp hb)
  have hv := in_box.mp (subset_box _ _ hs)
  have hq : point p s i j ∈ Moves.box n := by
    rw [in_box] at hp ⊢
    simp only [point] at hv ⊢
    omega
  refine (between hs hq ?_).1
  simp only [tax,point]
  rw [h₁.2.2,h₂.2.2]
  ring

def row (p : Lattice) (s : Bool × Bool) (T : Finset Lattice)
    (i : Fin (r+1)) : Finset (Fin (r+1)) :=
  univ.filter fun j => point p s i j ∈ T

theorem mem_row : j ∈ row p s T i ↔ point p s i j ∈ T := by simp [row]

theorem row_subset (hp : p ∈ Moves.box n) (ha : i ≤ k) :
    row p s (all M p) k ⊆ row p s (all M p) i := by
  intro j hj
  exact mem_row.mpr (below hp (mem_row.mp hj) ha (le_refl j))

def cut (p : Lattice) (s : Bool × Bool) (T : Finset Lattice)
    (i : Fin (r+1)) : Fin (2*r+2) :=
  ⟨i.val + (r+1 - #(row p s T i)),by omega⟩

theorem cut_strict (M : ASM n) (hp : p ∈ Moves.box n) (s : Bool × Bool) :
    StrictMono (cut (r := r) p s (all M p)) := by
  intro i k hk
  have h := card_le_card (row_subset (M := M) (s := s) hp hk.le)
  simp only [cut,Fin.lt_def]
  omega

def word (p : Lattice) (r : ℕ) (T : Finset Lattice) :
    Bool × Bool → Set (Fin (2*r+2)) :=
  fun s => Set.range (cut (r := r) p s T)

private theorem row_total {N : ASM n} (hp : p ∈ Moves.box n) :
    row p s (all M p) i ⊆ row p s (all N p) i ∨
      row p s (all N p) i ⊆ row p s (all M p) i := by
  by_cases h : row p s (all M p) i ⊆ row p s (all N p) i
  · exact .inl h
  obtain ⟨j,hj,hn⟩ := not_subset.mp h
  right
  intro l hl
  rcases le_total l j with h|h
  · exact mem_row.mpr (below hp (mem_row.mp hj) (le_refl i) h)
  · exact (hn (mem_row.mpr (below hp (mem_row.mp hl) (le_refl i) h))).elim

theorem row_eq {N : ASM n} (hp : p ∈ Moves.box n)
    (he : word p r (all M p) = word p r (all N p)) :
    row p s (all M p) i = row p s (all N p) i := by
  have h := (cut_strict (r := r) M hp s).range_inj_of_wellFoundedLT
    (cut_strict N hp s) |>.mp (congrFun he s)
  have he' := congrArg Fin.val (congrFun h i)
  have hb (T : Finset Lattice) : #(row p s T i) ≤ r+1 := by
    simpa using card_le_univ (row p s T i)
  have := hb (all M p)
  have := hb (all N p)
  simp only [cut] at he'
  rcases row_total (M := M) (N := N) (s := s) (i := i) hp with h|h
  · exact eq_of_subset_of_card_le h (by omega)
  · exact (eq_of_subset_of_card_le h (by omega)).symm

theorem point_surj (ha : a ∈ Sweep.square p r) :
    ∃ s : Bool × Bool, ∃ i j : Fin (r+1), point p s i j = a := by
  have h {v u : ℤ} (hv : |v-u| ≤ r) : ∃ b : Bool, ∃ i : Fin (r+1), move u b i = v := by
    rw [abs_eq_max_neg] at hv
    rcases le_total u v with hu|hu
    · exact ⟨true,⟨(v-u).toNat,by omega⟩,by simp [move]; omega⟩
    · exact ⟨false,⟨(u-v).toNat,by omega⟩,by simp [move]; omega⟩
  obtain ⟨h₁,h₂⟩ := Sweep.mem_square.mp ha
  obtain ⟨v,i,hi⟩ := h h₁
  obtain ⟨w,j,hj⟩ := h h₂
  exact ⟨(v,w),i,j,Prod.ext hi hj⟩

theorem word_inj {N : ASM n} (hp : p ∈ Moves.box n) (hm : all M p ⊆ Sweep.square p r)
    (hn : all N p ⊆ Sweep.square p r) (he : word p r (all M p) = word p r (all N p)) :
    all M p = all N p := by
  ext a
  by_cases ha : a ∈ Sweep.square p r
  · obtain ⟨s,i,j,rfl⟩ := point_surj ha
    rw [← mem_row (i := i) (j := j),← mem_row (i := i) (j := j),row_eq hp he]
  · exact iff_of_false (fun h => ha (hm h)) (fun h => ha (hn h))

theorem card (r : ℕ) : Fintype.card (Bool × Bool → Set (Fin (2*r+2))) = 2^(8*(r+1)) := by
  rw [Fintype.card_fun,Fintype.card_set,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool,← pow_mul]
  congr 1
  ring

end Code

variable {r : ℕ}

theorem count_family (hp : p ∈ Moves.box n) (A : Finset (Finset Lattice))
    (ha : ∀ T ∈ A, ∃ M : ASM n, all M p = T)
    (hb : ∀ T ∈ A, T ⊆ Sweep.square p r) :
    #A ≤ 2^(8*(r+1)) := by
  rw [← Code.card,← card_univ]
  apply card_le_card_of_injOn (Code.word p r) (fun _ _ => mem_univ _)
  intro T ht U hu he
  obtain ⟨M,rfl⟩ := ha _ ht
  obtain ⟨N,rfl⟩ := ha _ hu
  exact Code.word_inj hp (hb _ ht) (hb _ hu) he

theorem count (hp : p ∈ Moves.box n) (A : Finset (Board S W))
    (hb : ∀ x ∈ A, all x.val p ⊆ Sweep.square p r) :
    #(A.image fun x => all x.val p) ≤ 2^(8*(r+1)) := by
  apply count_family hp
  · intro T ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact ⟨x.val,rfl⟩
  · intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hb _ hx
end

section
variable {n : ℕ} {M : ASM n} {p a b : Lattice} {S T : Finset Lattice}
  {W : ASM n} {w x y z : Board S W}

variable {r k : ℕ}

private theorem axis {l : ℕ} (ha : a ∉ Sweep.square p r) (hl : l ≤ r+1) :
    ∃ d : Lattice, UnitDir d ∧ tax p a = l + tax (p - l • d) a := by
  rw [Sweep.mem_square] at ha
  have h : a.1 + l ≤ p.1 ∨ a.2 + l ≤ p.2 ∨ p.1 + l ≤ a.1 ∨ p.2 + l ≤ a.2 := by
    simp only [abs_eq_max_neg] at ha
    omega
  rcases h with h|h|h|h
  · exact ⟨ex,.inl rfl,by simp [tax,ex,abs_eq_max_neg]; omega⟩
  · exact ⟨ey,.inr (.inl rfl),by simp [tax,ey,abs_eq_max_neg]; omega⟩
  · exact ⟨-ex,.inr (.inr (.inl rfl)),by simp [tax,ex,abs_eq_max_neg]; omega⟩
  · exact ⟨-ey,.inr (.inr (.inr rfl)),by simp [tax,ey,abs_eq_max_neg]; omega⟩

theorem raw_run (_hp : p ∈ Moves.box n) (h : ¬ all M p ⊆ Sweep.square p r)
    (hk : 0 < k) (hr : k ≤ r+2) : Edge.RawRun M p k := by
  obtain ⟨a,ha,hn⟩ := not_subset.mp h
  let l := k-1
  obtain ⟨d,hd,ht⟩ := axis hn (show l ≤ r+1 by unfold l; omega)
  let q := p - l • d
  have he : q + l • d = p := sub_add_cancel _ _
  have hs := (mem_signed.mp ha).2
  have hb := signed_bound M q a
  change tax p a = l + tax q a at ht
  refine ⟨q,d,hd,mem_segment.mpr ⟨l,by unfold l; omega,he⟩,fun i hi => ?_⟩
  have hu := signed_walk_le M (q+i • d) hd (l-i)
  rw [add_assoc,← add_nsmul,Nat.add_sub_of_le (by unfold l; omega),he] at hu
  exact le_antisymm (signed_walk_le M q hd i) (by omega)
end

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Testing the mean descendant label against the local activity. -/

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Descend
open Moves Edge

def meanRead {n : ℕ} {W : ASM n} (q : Edge (Board (sites n) W) → ℝ) (z : Plane) : ℝ :=
  𝔼 x, label q x (Embed.locator n z)

def MeanLaw {W : ∀ n, ASM n} (l : Filter ℕ) (R : ∀ n, Rank (Board (sites n) (W n)))
    (Ω : Set Plane) (a : Plane → ℝ) : Prop :=
  ∀ B : ℝ, ∀ f, Effective.Test Ω f → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
    ∀ q : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |q e| ≤ B) →
      pair (scaledMass (R n)) q (operator (R n) q) ≤ B →
      |pair (scaledMass (R n)) q (labels R f n) -
        (∫ z in Ω, f z * a z * meanRead q z)| ≤ ε

end AlternatingHeight.Heat.Descend
