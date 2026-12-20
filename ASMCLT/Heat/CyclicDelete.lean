module

public import ASMCLT.Heat.GridPinned

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Cyclic
open Moves Contour

section
/-! Conditional averages over the late side of the antidiagonal.
Ordered exterior heights give ordered conditional averages. -/

variable {n : ℕ} {F G : ASM n → ℝ} {M N : ASM n}

def late (n : ℕ) := (sites n).filter fun p => (n:ℤ) < p.1+p.2

def project (F : ASM n → ℝ) (X : ASM n) := 𝔼 y : Board (late n) X, F y.val

def Late (F : ASM n → ℝ) :=
  ∀ X Y : ASM n, (∀ p ∈ Moves.box n, (n:ℤ) ≤ p.1+p.2 → table X p = table Y p) → F X = F Y

def TraceEq (M N : ASM n) :=
  ∀ p ∈ Moves.box n, p.1+p.2 = (n:ℤ) → table M p = table N p

theorem project_mean (F : ASM n → ℝ) : (𝔼 X, project F X) = 𝔼 X, F X :=
  Embed.board_uniform _ _

theorem project_pair (F G : ASM n → ℝ) (h : ∀ X Y, Fixed (late n) X Y → G X = G Y) :
    (𝔼 X, project F X * G X) = 𝔼 X, F X * G X := by
  rw [← project_mean (fun X => F X * G X)]
  refine expect_congr rfl fun X _ => ?_
  rw [project,project,expect_mul]
  exact expect_congr rfl fun y _ => congrArg (F y.val * ·) (h _ _ y.fixed)

theorem project_fixed (F : ASM n → ℝ) (h : Fixed (late n) M N) :
    project F M = project F N := by
  let e : Board (late n) M ≃ Board (late n) N :=
    ⟨fun x => ⟨x.val,h.symm.trans x.fixed⟩,fun y => ⟨y.val,h.trans y.fixed⟩,fun _ => rfl,
      fun _ => rfl⟩
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)
end

section
/-! A table can be checked locally on the square. In particular,
two boards agreeing on the antidiagonal can exchange either half. -/

variable {n : ℕ} {M N : ASM n} {p q : Lattice}

def gap (p q : Lattice) := |p.1-q.1| + |p.2-q.2|

private theorem next_site (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n) (he : p ≠ q) :
    ∃ r ∈ Moves.box n, gap p r = 1 ∧ gap r q < gap p q ∧
      distanceCost p q = distanceCost p r + distanceCost r q := by
  have ha := in_box.mp hp
  have hb := in_box.mp hq
  rw [Ne,Prod.ext_iff] at he
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · refine ⟨p+ex,?_⟩
    simp only [in_box,gap,distanceCost,ex,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]
    omega
  · rcases lt_or_gt_of_ne (show p.2 ≠ q.2 from fun k => he ⟨h,k⟩) with t|t
    · refine ⟨p+ey,?_⟩
      simp only [in_box,gap,distanceCost,ey,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]
      omega
    refine ⟨p-ey,?_⟩
    simp only [in_box,gap,distanceCost,ey,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg]
    omega
  refine ⟨p-ex,?_⟩
  simp only [in_box,gap,distanceCost,ex,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg]
  omega

theorem realize_local (W : ASM n) (f : Lattice → ℤ)
    (hw : ∀ p ∈ Moves.box n, p ∉ sites n → f p = table W p)
    (hs : ∀ p ∈ Moves.box n, ∀ q ∈ Moves.box n, gap p q = 1 →
      f p ≤ f q + distanceCost p q) :
    ∃ X : ASM n, ∀ p ∈ Moves.box n, table X p = f p := by
  have h (q : Lattice) (hq : q ∈ Moves.box n) (p : Lattice) (hp : p ∈ Moves.box n) :
      f p ≤ f q + distanceCost p q := by
    induction p using (measure (fun r => (gap r q).toNat)).wf.induction with
    | h p ih =>
    by_cases he : p = q
    · subst p; simp [distanceCost]
    obtain ⟨r,hr,hpr,hrq,hd⟩ := next_site hp hq he
    have h' := ih r (show (gap r q).toNat < (gap p q).toNat from by
      have hn : 0 ≤ gap r q := add_nonneg (abs_nonneg _) (abs_nonneg _)
      omega) hr
    have := hs p hp r hr hpr
    omega
  have hc : compatible Set.univ (fun p => f (Embed.project n p)) := by
    intro p _ q _
    exact (h _ (Embed.box_iff.mpr (Embed.project_mem n q)) _
      (Embed.box_iff.mpr (Embed.project_mem n p))).trans
        (add_le_add le_rfl (Embed.project_cost n p q))
  obtain ⟨X,hX⟩ := Embed.realize_exact W hc fun p hp hi => by
    rw [Embed.project_eq hp,hw p hp hi]
  exact ⟨X, fun p hp => (hX p hp).trans (congrArg f (Embed.project_eq hp))⟩

theorem wall_same (M N : ASM n) (hp : p ∈ Moves.box n) (hi : p ∉ sites n) :
    table M p = table N p := ((Board.full M).symm N).fixed p hp hi

theorem table_ext (h : ∀ p ∈ Moves.box n, table M p = table N p) : M = N :=
  Contour.ext fun i hi j hj => h (i,j) (in_box.mpr (by simp [hi,hj]))

theorem glue (h : TraceEq M N) :
    ∃ X : Board (late n) M, ∀ p ∈ Moves.box n, (n:ℤ) ≤ p.1+p.2 → table X.val p = table N p := by
  let f (p : Lattice) := if p.1+p.2 ≤ (n:ℤ) then table M p else table N p
  have hm (p) (he : p.1+p.2 ≤ (n:ℤ)) : f p = table M p := ite_eq_left he
  have hn (p) (hp : p ∈ Moves.box n) (he : (n:ℤ) ≤ p.1+p.2) : f p = table N p := by
    unfold f
    split
    next hl => exact h p hp (le_antisymm hl he)
    rfl
  have hw (p) (hp : p ∈ Moves.box n) (hi : p ∉ sites n) : f p = table M p := by
    unfold f
    rw [wall_same N M hp hi,ite_self]
  have hs (p) (hp : p ∈ Moves.box n) (q) (hq : q ∈ Moves.box n) (hg : gap p q = 1) :
      f p ≤ f q + distanceCost p q := by
    by_cases ha : p.1+p.2 ≤ (n:ℤ) ∧ q.1+q.2 ≤ (n:ℤ)
    · rw [hm p ha.1,hm q ha.2]
      exact valid_table M p trivial q trivial
    simp only [gap,abs_eq_max_neg] at hg
    rw [hn p hp (by omega),hn q hq (by omega)]
    exact valid_table N p trivial q trivial
  obtain ⟨X,hX⟩ := realize_local M f hw hs
  have hf : Fixed (late n) M X := by
    intro p hp hi
    rw [hX p hp]
    by_cases hs : p ∈ sites n
    · exact (hm p (le_of_not_gt fun hg => hi (mem_filter.mpr ⟨hs,hg⟩))).symm
    exact (hw p hp hs).symm
  exact ⟨⟨X,hf⟩,fun p hp he => (hX p hp).trans (hn p hp he)⟩
end

section
/-! Reflection on the fixed trace converts the projection square
to the mixed moment of the two reflected observables. -/

variable {n : ℕ} {M N : ASM n} {F : ASM n → ℝ}

theorem TraceEq.symm (h : TraceEq M N) : TraceEq N M :=
  fun p hp he => (h p hp he).symm

theorem fixed_trace (h : Fixed (late n) M N) : TraceEq M N := by
  intro p hp he
  exact h p hp fun ht => (mem_filter.mp ht).2.ne he.symm

private def replace (h : TraceEq M N) (x : Board (late n) M) : Board (late n) N :=
  (glue (N := x.val) (M := N)
    (fun p hp he => (h.symm p hp he).trans (fixed_trace x.fixed p hp he))).choose

private theorem replace_late (h : TraceEq M N) (x : Board (late n) M) :
    ∀ p ∈ Moves.box n, (n:ℤ) ≤ p.1+p.2 → table (replace h x).val p = table x.val p :=
  (glue (N := x.val) (M := N)
    (fun p hp he => (h.symm p hp he).trans (fixed_trace x.fixed p hp he))).choose_spec

private theorem replace_back (h : TraceEq M N) (x : Board (late n) M) :
    replace h.symm (replace h x) = x := by
  apply Board.eq_of_table
  intro p hp
  by_cases hx : p ∈ late n
  · have h₀ := (mem_filter.mp hx).2.le
    exact (replace_late h.symm _ p hp h₀).trans (replace_late h x p hp h₀)
  exact ((replace h.symm (replace h x)).fixed p hp hx).symm.trans (x.fixed p hp hx)

theorem project_diag (hF : Late F) (h : TraceEq M N) : project F M = project F N := by
  let e : Board (late n) M ≃ Board (late n) N :=
    ⟨replace h,replace h.symm,replace_back h,replace_back h.symm⟩
  exact Fintype.expect_equiv e _ _ fun x => (hF _ _ (replace_late h x)).symm

theorem trace_anti (M : ASM n) : TraceEq M (Reflection.anti.asm M) := by
  intro p hp he
  have h := Reflection.anti.table_asm M hp
  have eq : Reflection.anti.site n p = p := by
    ext <;> simp only [Reflection.site,rev,Prod.fst_swap,Prod.snd_swap] <;> omega
  rw [eq,Reflection.height] at h
  omega

theorem fixed_anti (h : Fixed (late n) M N) (p : Lattice) (hp : p ∈ Moves.box n)
    (he : (n:ℤ) ≤ p.1+p.2) :
    table (Reflection.anti.asm M) p = table (Reflection.anti.asm N) p := by
  have hs := Reflection.anti.site_box.mpr hp
  have hu : Reflection.anti.site n p ∉ late n := by
    simp only [late,mem_filter,Reflection.site,rev,Prod.fst_swap,Prod.snd_swap]
    omega
  have hx := Reflection.anti.table_asm M hs
  have hy := Reflection.anti.table_asm N hs
  rw [Reflection.site_site,h _ hs hu] at hx
  rw [Reflection.site_site] at hy
  exact hx.trans hy.symm

theorem project_sq (hF : Late F) :
    (𝔼 X : ASM n, project F X ^ 2) = 𝔼 X : ASM n, F X * F (Reflection.anti.asm X) := by
  rw [← project_pair F (fun X => F (Reflection.anti.asm X))
    (fun _ _ h => hF _ _ (fixed_anti h))]
  simp only [sq]
  rw [project_pair F (project F) (fun _ _ h => project_fixed F h)]
  apply Fintype.expect_equiv (Reflection.anti.matrices n)
  intro X
  change F X * project F X = project F (Reflection.anti.asm X) *
    F (Reflection.anti.asm (Reflection.anti.asm X))
  rw [Reflection.asm_asm,project_diag hF (trace_anti X),mul_comm]
end

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
/-! Two disjoint nearest-neighbor paths cannot connect alternating
corners of the square. We count signed crossings of a horizontal ray
from a moving site. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Cyclic
open Moves

variable {n : ℕ} {p q r s : Lattice} {U V : Lattice → Prop}

inductive Walk (U : Lattice → Prop) (p : Lattice) : Lattice → Prop
  | start (hp : U p) : Walk U p p
  | step {q r : Lattice} (h : Walk U p q) (hg : gap q r = 1) (hr : U r) : Walk U p r

theorem Walk.end_mem (h : Walk U p q) : U q := by cases h <;> assumption

theorem Walk.start_mem (h : Walk U p q) : U p := by
  induction h <;> assumption

def nw : Lattice := (1,1)
def se (n : ℕ) : Lattice := ((n:ℤ)-1,(n:ℤ)-1)
def ne (n : ℕ) : Lattice := (1,(n:ℤ)-1)
def sw (n : ℕ) : Lattice := ((n:ℤ)-1,1)

private def level (p : Lattice) : ℤ := if 0 < p.2 then 1 else 0

private def ray (p q : Lattice) : ℤ :=
  if 0 < p.1 then level q - level p else 0

private theorem horizontal (h : p.2 = q.2) : ray p q = 0 := by
  simp [ray,level,h]

private theorem across (ha : gap p q = 1) (hb : gap r s = 1)
    (h₁ : p ≠ r) (h₂ : p ≠ s) (h₃ : q ≠ r) (h₄ : q ≠ s)
    (hx : p.2 = q.2) (hy : r.1 = s.1) :
    ray (p-r) (p-s) = ray (q-r) (q-s) := by
  simp only [gap,abs_eq_max_neg,Ne,Prod.ext_iff] at *
  simp only [ray,level,Prod.fst_sub,Prod.snd_sub,hx]
  split_ifs <;> omega

private theorem turn (ha : gap p q = 1) (hb : gap r s = 1)
    (h₁ : p ≠ r) (h₂ : p ≠ s) (h₃ : q ≠ r) (h₄ : q ≠ s) :
    ray (p-r) (q-r) + ray (q-r) (q-s) = ray (p-r) (p-s) + ray (p-s) (q-s) := by
  have axes {a b : Lattice} (h : gap a b = 1) : a.1 = b.1 ∨ a.2 = b.2 := by
    simp only [gap,abs_eq_max_neg] at h
    omega
  rcases axes ha with hx|hx
  · rcases axes hb with hy|hy
    · simp only [ray,Prod.fst_sub,hx,hy]
      split <;> ring
    rw [horizontal (p := q-r) (q := q-s) (by simp [hy]),
      horizontal (p := p-r) (q := p-s) (by simp [hy]),add_zero,zero_add]
    simp only [gap,abs_eq_max_neg,Ne,Prod.ext_iff] at *
    simp only [ray,level,Prod.fst_sub,Prod.snd_sub,hy]
    split_ifs <;> omega
  rw [horizontal (p := p-r) (q := q-r) (by simp [hx]),
    horizontal (p := p-s) (q := q-s) (by simp [hx]),add_zero,zero_add]
  rcases axes hb with hy|hy
  · exact (across ha hb h₁ h₂ h₃ h₄ hx hy).symm
  rw [horizontal (p := q-r) (q := q-s) (by simp [hy]),
    horizontal (p := p-r) (q := p-s) (by simp [hy])]

private def terminal (n : ℕ) (q : Lattice) : ℤ := if q.2 < n-1 then 1 else 0

private theorem edge_terminal (hr : r ∈ sites n) (hs : s ∈ sites n)
    (hg : gap r s = 1) (h : se n ≠ r) (h' : se n ≠ s) :
    terminal n r + ray (se n-r) (se n-s) = terminal n s := by
  simp only [terminal,ray,level,Prod.fst_sub,Prod.snd_sub,gap,abs_eq_max_neg,interior,
    Ne,Prod.ext_iff,se] at *
  split_ifs <;> omega

private theorem potential (hu : ∀ p, U p → p ∈ sites n) (hv : ∀ p, V p → p ∈ sites n)
    (hs : ∀ p, U p → ¬V p) (h₁ : U (se n)) (h : Walk V (ne n) r) :
    ∃ F : Lattice → ℤ, F nw = 0 ∧ F (se n) = terminal n r ∧
      ∀ p q, U p → U q → gap p q = 1 → F q = F p + ray (p-r) (q-r) := by
  induction h with
  | start h =>
    refine ⟨fun _ => 0,rfl,by simp [terminal,ne],?_⟩
    intro p q hp hq _
    have := interior.mp (hu p hp)
    have := interior.mp (hu q hq)
    simp only [ray,level,ne,Prod.fst_sub,Prod.snd_sub]
    split_ifs <;> omega
  | @step r s h hg hs' ih =>
    obtain ⟨F,hF,hG,hH⟩ := ih
    have hne (p) (hp : U p) (q) (hq : V q) : p ≠ q := by
      rintro rfl
      exact hs _ hp hq
    refine ⟨fun p => F p + ray (p-r) (p-s),?_,?_,?_⟩
    · have := interior.mp (hv _ h.end_mem)
      simp only [hF]
      simp only [ray,nw,Prod.fst_sub]
      split_ifs <;> omega
    · dsimp only
      rw [hG]
      exact edge_terminal (hv _ h.end_mem) (hv _ hs') hg
        (hne _ h₁ _ h.end_mem) (hne _ h₁ _ hs')
    intro p q hp hq hpq
    dsimp only
    rw [hH _ _ hp hq hpq,add_assoc,turn hpq hg (hne _ hp _ h.end_mem)
      (hne _ hp _ hs') (hne _ hq _ h.end_mem) (hne _ hq _ hs'),add_assoc]

theorem crossing (hn : 2 ≤ n) (hu : ∀ p, U p → p ∈ sites n) (hv : ∀ p, V p → p ∈ sites n)
    (hs : ∀ p, U p → ¬V p) (ha : Walk U nw (se n)) (hb : Walk V (ne n) (sw n)) :
    False := by
  obtain ⟨F,hF,hG,hH⟩ := potential hu hv hs ha.end_mem hb
  have he (p) (hp : Walk U nw p) : F p = 0 := by
    induction hp with
    | start => exact hF
    | step h hg hq ih =>
      have := interior.mp (hu _ h.end_mem)
      rw [hH _ _ h.end_mem hq hg,ih]
      simp only [ray,sw,Prod.fst_sub]
      split_ifs <;> omega
  rw [he _ ha] at hG
  unfold terminal at hG
  by_cases h : n = 2
  · subst n
    exact hs _ ha.start_mem hb.start_mem
  rw [ite_eq_left (show (sw n).2 < (n:ℤ)-1 by simp [sw]; omega)] at hG
  omega

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Cyclic
open Moves Contour

section
/-! Exchange the connected component of a discrepancy between two boards.
Boundary neighbors agree, so the exchange preserves every step constraint. -/

variable {n : ℕ} {M N : ASM n} {p q r : Lattice}

def diff (M N : ASM n) (p : Lattice) := p ∈ sites n ∧ table M p ≠ table N p

theorem diff_comm (M N : ASM n) : diff M N = diff N M :=
  funext fun _ => propext (and_congr_right fun _ => ne_comm)

def component (M N : ASM n) (p q : Lattice) := Walk (diff M N) p q

theorem component_comm (M N : ASM n) (p : Lattice) : component M N p = component N M p := by
  unfold component
  rw [diff_comm]

private theorem seam (h : component M N p q) (hg : gap q r = 1) (hr : r ∈ Moves.box n)
    (hh : ¬component M N p r) : table M r = table N r := by
  by_cases hi : r ∈ sites n
  · exact by_contra fun he => hh (.step h hg ⟨hi,he⟩)
  exact wall_same _ _ hr hi

theorem recolor_exists (M N : ASM n) (p : Lattice) :
    ∃ X : ASM n, ∀ q ∈ Moves.box n,
      table X q = if component M N p q then table N q else table M q := by
  apply realize_local M
  · intro q _ hq
    exact ite_eq_right fun h => hq (Walk.end_mem h).1
  intro q hq r hr hg
  have hm := valid_table M q trivial r trivial
  have hn := valid_table N q trivial r trivial
  by_cases h : component M N p q
  · rw [ite_eq_left h]
    split
    · exact hn
    next he => exact hn.trans_eq (by rw [seam h hg hr he])
  rw [ite_eq_right h]
  split
  next he =>
    have hg' : gap r q = 1 := by
      rw [gap,abs_sub_comm,abs_sub_comm r.2]
      exact hg
    rwa [← seam he hg' hq h] at hn
  exact hm

def recolor (M N : ASM n) (p : Lattice) := (recolor_exists M N p).choose

theorem recolor_table (M N : ASM n) (p : Lattice) (hq : q ∈ Moves.box n) :
    table (recolor M N p) q = if component M N p q then table N q else table M q :=
  (recolor_exists M N p).choose_spec q hq

theorem recolor_at (M N : ASM n) (p : Lattice) (hp : p ∈ sites n) :
    table (recolor M N p) p = table N p := by
  rw [recolor_table M N p (Moves.subset hp)]
  by_cases h : table M p = table N p
  · simp [h]
  exact ite_eq_left (.start ⟨hp,h⟩)

theorem diff_recolor (M N : ASM n) (p : Lattice) :
    diff (recolor M N p) (recolor N M p) = diff M N := by
  ext q
  by_cases hq : q ∈ sites n
  · rw [diff,diff,recolor_table _ _ _ (Moves.subset hq),
      recolor_table _ _ _ (Moves.subset hq),component_comm N M]
    split
    · exact and_congr_right fun _ => ne_comm
    rfl
  simp [diff,hq]

theorem recolor_twice (M N : ASM n) (p : Lattice) :
    recolor (recolor M N p) (recolor N M p) p = M := by
  apply table_ext
  intro q hq
  rw [recolor_table _ _ _ hq,recolor_table _ _ _ hq,recolor_table _ _ _ hq,component_comm N M]
  unfold component
  rw [diff_recolor]
  split <;> rfl

theorem walk_below (h : component M N p q) (hp : table M p ≤ table N p) :
    Walk (fun a => a ∈ sites n ∧ table M a < table N a) p q := by
  unfold component at h
  induction h with
  | start h => exact .start ⟨h.1,lt_of_le_of_ne hp h.2⟩
  | @step q r h hg hr ih =>
    apply Walk.step ih hg
    refine ⟨hr.1,lt_of_le_of_ne ?_ hr.2⟩
    have hq := ih.end_mem.2
    have h₁ := valid_table M r trivial q trivial
    have h₂ := valid_table N q trivial r trivial
    simp only [gap,distanceCost,abs_eq_max_neg] at *
    omega
end

section
/-! Boards with prescribed opposite corner entries, and their shifted
partners with the other pair of corners prescribed. -/

variable {n : ℕ}

def EndOne (X : ASM n) := table X (se n) = (n:ℤ)-1
def StartOne (X : ASM n) := table X nw = 1

abbrev Corner (n : ℕ) := {X : ASM n // EndOne X}
abbrev Both (n : ℕ) := {X : ASM n // EndOne X ∧ StartOne X}

theorem nw_site (hn : 2 ≤ n) : nw ∈ sites n := by simp [interior,nw]; omega
theorem se_site (hn : 2 ≤ n) : se n ∈ sites n := by simp [interior,se]; omega
theorem ne_site (hn : 2 ≤ n) : ne n ∈ sites n := by simp [interior,ne]; omega
theorem sw_site (hn : 2 ≤ n) : sw n ∈ sites n := by simp [interior,sw]; omega

theorem anti_end (hn : 2 ≤ n) (X : ASM n) :
    EndOne (Reflection.anti.asm X) ↔ StartOne X := by
  have h := Reflection.anti.table_asm X (Moves.subset (nw_site hn))
  change table _ (se n) = table X nw + n - 1 - 1 at h
  rw [EndOne,StartOne,h]
  omega

theorem row_end (hn : 2 ≤ n) (X : ASM n) :
    EndOne (Reflection.row.asm X) ↔ table X (ne n) = 0 := by
  have h := Reflection.row.table_asm X (Moves.subset (ne_site hn))
  change table _ (se n) = ((n:ℤ)-1) - table X (ne n) at h
  rw [EndOne,h]
  omega

theorem col_end (hn : 2 ≤ n) (X : ASM n) :
    EndOne (Reflection.col.asm X) ↔ table X (sw n) = 0 := by
  have h := Reflection.col.table_asm X (Moves.subset (sw_site hn))
  change table _ (se n) = ((n:ℤ)-1) - table X (sw n) at h
  rw [EndOne,h]
  omega

theorem lower_exists (X : Both n) :
    ∃ Y : ASM n, ∀ p ∈ sites n, table Y p = table X.val p - 1 := by
  have h : compatible Set.univ (fun p => table X.val p - 1) := by
    intro p _ q _
    have := valid_table X.val p trivial q trivial
    dsimp only
    omega
  obtain ⟨Y,hY⟩ := Embed.realize_table n _ h
  refine ⟨Y,fun p hp => ?_⟩
  rw [hY _ (Moves.subset hp)]
  have h₁ := valid_table X.val nw trivial p trivial
  have h₂ := valid_table X.val (se n) trivial p trivial
  have h₃ := limits X.val (Moves.subset hp)
  rw [show table X.val nw = 1 from X.property.2] at h₁
  rw [show table X.val (se n) = (n:ℤ)-1 from X.property.1] at h₂
  simp only [distanceCost,nw,se] at h₁ h₂
  rw [Moves.interior] at hp
  unfold Contour.trim
  omega

def lower (X : Both n) : ASM n := (lower_exists X).choose

theorem lower_table (X : Both n) {p : Lattice} (hp : p ∈ sites n) :
    table (lower X) p = table X.val p - 1 :=
  (lower_exists X).choose_spec p hp

theorem lower_injective : Function.Injective (lower (n := n)) := by
  intro X Y h
  apply Subtype.ext
  apply table_ext
  intro p hp
  by_cases hi : p ∈ sites n
  · have he := congrArg (fun Z => table Z p) h
    rw [lower_table X hi,lower_table Y hi] at he
    omega
  exact wall_same _ _ hp hi

theorem lower_ne (hn : 2 ≤ n) (X : Both n) : table (lower X) (ne n) = 0 := by
  have hi := ne_site hn
  have h := limits X.val (Moves.subset hi)
  have h' := limits (lower X) (Moves.subset hi)
  rw [lower_table X hi] at h' ⊢
  simp only [ne] at *
  omega

theorem lower_sw (hn : 2 ≤ n) (X : Both n) : table (lower X) (sw n) = 0 := by
  have hi := sw_site hn
  have h := limits X.val (Moves.subset hi)
  have h' := limits (lower X) (Moves.subset hi)
  rw [lower_table X hi] at h' ⊢
  simp only [sw] at *
  omega
end

section
/-! The unweighted four-corner inequality by a two-branch injection. -/

variable {n : ℕ} {M N X Y : ASM n} {p : Lattice}

private theorem alternate (hn : 2 ≤ n) (H : ASM n) (K : Both n)
    (h : component H K.val nw (se n)) : ¬component (lower K) H (ne n) (sw n) := by
  intro h'
  have hw : table H nw ≤ table K.val nw := by
    have ht := limits H (Moves.subset (nw_site hn))
    rw [show table K.val nw = 1 from K.property.2]
    simp only [nw] at *
    omega
  have he : table (lower K) (ne n) ≤ table H (ne n) := by
    rw [lower_ne hn]
    exact (limits H (Moves.subset (ne_site hn))).1
  apply crossing hn (fun _ h => h.1) (fun _ h => h.1) _ (walk_below h hw) (walk_below h' he)
  intro p hp hp'
  have h₀ := hp'.2
  rw [lower_table K hp.1] at h₀
  have := hp.2
  omega

private theorem recover (h₁ : recolor M N p = recolor X Y p)
    (h₂ : recolor N M p = recolor Y X p) : M = X := by
  have he := congrArg₂ (fun a b => recolor a b p) h₁ h₂
  simpa only [recolor_twice] using he

private def branch (hn : 2 ≤ n) (z : ASM n × Both n) :
    (Corner n × Corner n) ⊕ (Corner n × Corner n) :=
  if h : component z.1 z.2.val nw (se n) then
    Sum.inr (⟨Reflection.row.asm (recolor z.1 (lower z.2) (ne n)), by
      rw [row_end hn,recolor_at _ _ _ (ne_site hn),lower_ne hn]⟩,
      ⟨Reflection.col.asm (recolor (lower z.2) z.1 (ne n)), by
        rw [col_end hn,recolor_table _ _ _ (Moves.subset (sw_site hn)),
          ite_eq_right (alternate hn _ _ h),lower_sw hn]⟩)
  else
    Sum.inl (⟨Reflection.anti.asm (recolor z.1 z.2.val nw), by
      rw [anti_end hn,StartOne,recolor_at _ _ _ (nw_site hn)]
      exact z.2.property.2⟩,
      ⟨recolor z.2.val z.1 nw,by
        rw [EndOne,recolor_table _ _ _ (Moves.subset (se_site hn)),
          component_comm z.2.val z.1,ite_eq_right h]
        exact z.2.property.1⟩)

private theorem branch_injective (hn : 2 ≤ n) : Function.Injective (branch hn) := by
  intro a b h
  unfold branch at h
  split at h <;> split at h
  · simp only [Sum.inr.injEq,Prod.mk.injEq,Subtype.mk.injEq] at h
    have h₁ := congrArg Reflection.row.asm h.1
    have h₂ := congrArg Reflection.col.asm h.2
    rw [Reflection.asm_asm,Reflection.asm_asm] at h₁ h₂
    exact Prod.ext (recover h₁ h₂) (lower_injective (recover h₂ h₁))
  · cases h
  · cases h
  · simp only [Sum.inl.injEq,Prod.mk.injEq,Subtype.mk.injEq] at h
    have h₁ := congrArg Reflection.anti.asm h.1
    rw [Reflection.asm_asm,Reflection.asm_asm] at h₁
    exact Prod.ext (recover h₁ h.2) (Subtype.ext (recover h.2 h₁))

theorem corner_bound (hn : 2 ≤ n) :
    Fintype.card (ASM n) * Fintype.card (Both n) ≤ 2 * Fintype.card (Corner n)^2 := by
  simpa only [Fintype.card_prod,Fintype.card_sum,sq,two_mul] using
    Fintype.card_le_of_injective _ (branch_injective hn)
end

section
/-! Adding or deleting a final corner one. Reflecting this operation
in the horizontal coordinate realizes the cyclic column move. -/

variable {n : ℕ} {p : Lattice}

theorem se_succ (n : ℕ) : se (n+1) = ((n:ℤ),(n:ℤ)) := by simp [se]

theorem box_succ (hp : p ∈ Moves.box n) : p ∈ Moves.box (n+1) := by
  have := in_box.mp hp
  rw [in_box]
  omega

theorem inner_box (hp : p ∈ sites (n+1)) : p ∈ Moves.box n := by
  have := Moves.interior.mp hp
  rw [in_box]
  omega

theorem append_exists (X : ASM n) :
    ∃ Y : Corner (n+1), ∀ p ∈ Moves.box n, table Y.val p = table X p := by
  obtain ⟨Y,hY⟩ := Embed.realize_table (n+1) _ (valid_table X)
  have h (p) (hp : p ∈ Moves.box n) : table Y p = table X p := by
    rw [hY _ (box_succ hp)]
    have := limits X hp
    unfold Contour.trim
    omega
  refine ⟨⟨Y,?_⟩,h⟩
  rw [EndOne,se_succ,h _ (in_box.mpr (by simp))]
  have := limits X (show ((n:ℤ),(n:ℤ)) ∈ Moves.box n from in_box.mpr (by simp))
  simp only at this
  omega

theorem restrict_exists (Y : Corner (n+1)) :
    ∃ X : ASM n, ∀ p ∈ Moves.box n, table X p = table Y.val p := by
  obtain ⟨X,hX⟩ := Embed.realize_table n _ (valid_table Y.val)
  refine ⟨X,fun p hp => ?_⟩
  have h := valid_table Y.val (se (n+1)) trivial p trivial
  rw [show table Y.val (se (n+1)) = ((n+1:ℕ):ℤ)-1 from Y.property,se_succ] at h
  have := limits Y.val (box_succ hp)
  have hm := in_box.mp hp
  rw [hX _ hp]
  simp only [distanceCost] at h
  unfold Contour.trim
  omega

def append (n : ℕ) : ASM n ≃ Corner (n+1) where
  toFun X := (append_exists X).choose
  invFun Y := (restrict_exists Y).choose
  left_inv X := table_ext fun p hp => ((restrict_exists _).choose_spec p hp).trans
    ((append_exists X).choose_spec p hp)
  right_inv Y := by
    apply Subtype.ext
    apply table_ext
    intro p hp
    by_cases hi : p ∈ sites (n+1)
    · exact ((append_exists _).choose_spec _ (inner_box hi)).trans
        ((restrict_exists Y).choose_spec _ (inner_box hi))
    exact wall_same _ _ hp hi

theorem append_table (X : ASM n) (hp : p ∈ Moves.box n) :
    table (append n X).val p = table X p :=
  (append_exists X).choose_spec _ hp

theorem shifted_table (X : ASM n) (hp : p ∈ sites (n+1)) :
    table (Reflection.col.asm (append n (Reflection.col.asm X)).val) p =
      table X (p-ey) := by
  have ha := Moves.interior.mp hp
  have hb : p-ey ∈ Moves.box n := by
    simp only [in_box,ey,Prod.fst_sub,Prod.snd_sub]
    omega
  have hc := Reflection.col.site_box.mpr hb
  have h := Reflection.col.table_asm (append n (Reflection.col.asm X)).val (box_succ hc)
  rw [append_table _ hc,Reflection.table_asm _ _ hb] at h
  have eq : Reflection.col.site (n+1) (Reflection.col.site n (p-ey)) = p := by
    ext <;> simp [Reflection.site,ey]
  rw [eq] at h
  simp only [Reflection.height,Reflection.site,Prod.fst_sub,ey] at h ⊢
  omega
end

end AlternatingHeight.Heat.Cyclic
