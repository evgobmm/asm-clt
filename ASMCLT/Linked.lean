module

public import ASMCLT.Tight
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Order.Sublattice

@[expose] public section

noncomputable section
/-! Changing the origin of heights gives a distributive lattice for every pin.
This allows order inequalities even for observables of height differences. -/

open ASM.Paper ASM.Paper.Surface Set
open scoped Classical

namespace AlternatingHeight.Ordered

abbrev Grid (n : ℕ) := Fin (n+1) × Fin (n+1)

variable {n : ℕ}

def node (M : ASM n) (p : Grid n) := corner M p.1 p.2

def anchor (a : Grid n) (M : ASM n) (p : Grid n) := node M p - node M a

theorem node_zero (M : ASM n) : node M 0 = 0 := by simp [node,corner]

theorem recover (a : Grid n) (M : ASM n) (p : Grid n) :
    node M p = anchor a M p - anchor a M 0 := by simp [anchor,node_zero]

theorem read_node (M : ASM n) (p : Grid n) :
    cornerSum (code M) p.1.val p.2.val = node M p := by
  rw [corner_rows]
  have e (k : Fin n) : ASM.Paper.lineSum (code M k) p.2.val = lineSum (M.val k) p.2.val :=
    code_line _ _
  simp only [e,node,corner]

theorem anchor_inj (hn : 0 < n) (a : Grid n) :
    Function.Injective (anchor a) := by
  intro M N he
  apply code_inj
  apply actual_inj (hn := hn) (valid M) (valid N)
  apply patch_ext_grid
  intro i hi j hj
  let p : Grid n := (⟨i,by omega⟩,⟨j,by omega⟩)
  rw [actualPatch,actualPatch,asm_patch_read hn (valid M) hi hj,asm_patch_read hn (valid N) hi hj]
  exact (read_node M p).trans (by rw [recover a M p,he,←recover,←read_node])

theorem closed (hn : 0 < n) (a : Grid n) (op : ℤ → ℤ → ℤ)
    (hm : ∀ {x y z w}, x ≤ z → y ≤ w → op x y ≤ op z w)
    (hs : ∀ x y t, op (x+t) (y+t) = op x y + t) (hz : op 0 0 = 0)
    (M N : ASM n) :
    (fun p => op (anchor a M p) (anchor a N p)) ∈ range (anchor a) := by
  let T (B : ASM n) := actualPatch hn (valid B)
  have hw (B : ASM n) : WallPatch (T B) := rounded_wall (profile_mem hn B) hn
  let f (B : ASM n) (x : Surface.Lattice) := (T B).valAt x - node B a
  let g (x : Surface.Lattice) := op (f M x) (f N x)
  have hc (B : ASM n) : compatible (latticeBox n n) (f B) := by
    intro x hx y hy
    have := (T B).compat x hx y hy
    unfold f
    omega
  have hg : compatible (latticeBox n n) g := by
    intro x hx y hy
    unfold g
    rw [← hs]
    exact hm (hc M x hx y hy) (hc N x hx y hy)
  let U := toPatch g hg
  have hu : WallPatch U := by
    apply wall_in_class (hw M)
    intro x hx
    rw [show U = _ from rfl,toPatch_read hg hx.1]
    simp only [g,f,(wall_eq_boundary (hw N) (hw M) hx),Patch.origin,zero_sub]
    have h := hs (-node M a) (-node N a) ((T M).valAt x)
    simp only [add_comm (-(node _ a)),←sub_eq_add_neg] at h
    omega
  let B := decode _ (patch_isASM hu)
  have hb (p : Grid n) : node B p = op (anchor a M p) (anchor a N p) - g (0,0) := by
    have e (C : ASM n) : atGrid (T C) p.1.val p.2.val = node C p :=
      (asm_patch_read hn (valid C) (by omega) (by omega)).trans (read_node C p)
    rw [←read_node,show code B = _ from code_decode ..,patch_corner hu (by omega) (by omega)]
    rw [atGrid,show U = _ from rfl,toPatch_read hg (box_fin ..)]
    simp only [atGrid] at e
    simp only [g,f,e,anchor]
  refine ⟨B,funext fun p => ?_⟩
  rw [anchor,hb,hb]
  simp [anchor,hz]

open Finset

variable {w F u : ASM n → ℝ} {a : Grid n}

end AlternatingHeight.Ordered

end

noncomputable section
/-! Corner heights as integer Lipschitz functions. Clip a table to the domain-wall
bounds and recover the corresponding alternating sign matrix. -/

open ASM.Paper ASM.Paper.Surface
open scoped Classical

namespace AlternatingHeight.Contour

variable {n : ℕ}

def table (M : ASM n) : Lattice → ℤ :=
  if hn : 0 < n then globalPatch (actualPatch hn (valid M)) else fun _ => 0

theorem valid_table (M : ASM n) : compatible Set.univ (table M) := by
  unfold table
  split
  · exact (globalPatch_valid _).1
  · intro p _ q _
    simpa using cost_nonneg p q

def H (M : ASM n) (i j : ℕ) := table M (i,j)

theorem read (M : ASM n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    H M i j = cornerSum (code M) i j := by
  by_cases hn : 0 < n
  · rw [H,table,dite_eq_left hn,(globalPatch_valid _).2 (box_fin ⟨i,by omega⟩ ⟨j,by omega⟩)]
    exact asm_patch_read hn (valid M) hi hj
  · simp [H,table,hn,show i = 0 by omega,cornerSum]

theorem ext {M N : ASM n} (h : ∀ i ≤ n, ∀ j ≤ n, H M i j = H N i j) : M = N := by
  apply code_inj
  funext i j
  apply encode.symm.injective
  apply Subtype.ext
  change integerEntry (code M i j) = integerEntry (code N i j)
  rw [corner_entry,corner_entry]
  simp only [← read _ (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt),
    ← read _ i.isLt (Nat.le_of_lt j.isLt),← read _ (Nat.le_of_lt i.isLt) j.isLt,
    ← read _ i.isLt j.isLt,h _ (Nat.le_of_lt i.isLt) _ (Nat.le_of_lt j.isLt),
    h _ i.isLt _ (Nat.le_of_lt j.isLt),h _ (Nat.le_of_lt i.isLt) _ j.isLt,h _ i.isLt _ j.isLt]

theorem mono (M : ASM n) {i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l) :
    H M i j ≤ H M k l := by
  have h := valid_table M (i,j) (Set.mem_univ _) (k,l) (Set.mem_univ _)
  simp only [distanceCost] at h
  unfold H
  omega

theorem wall (M : ASM n) {i : ℕ} (hi : i ≤ n) :
    H M i 0 = 0 ∧ H M 0 i = 0 ∧ H M i n = i ∧ H M n i = i := by
  by_cases hn : 0 < n
  · have hw := rounded_wall (profile_mem hn M) hn
    have he (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
        H M a b = atGrid (actualPatch hn (valid M)) a b :=
      (read M ha hb).trans (asm_patch_read hn (valid M) ha hb).symm
    rw [he _ _ hi (Nat.zero_le _),he _ _ (Nat.zero_le _) hi,he _ _ hi le_rfl,he _ _ le_rfl hi]
    exact ⟨(hw.1 _ hi).1,(hw.2 _ hi).1,(hw.1 _ hi).2,(hw.2 _ hi).2⟩
  · simp [H,table,hn,show i = 0 by omega]

theorem bounds (M : ASM n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    0 ≤ H M i j ∧ H M i j ≤ min (i:ℤ) j ∧ (i:ℤ)+j-n ≤ H M i j := by
  have hl := valid_table M (i,n) (Set.mem_univ _) (i,j) (Set.mem_univ _)
  change H M i n ≤ H M i j + _ at hl
  simp only [distanceCost] at hl
  have := mono M (Nat.zero_le i) (le_refl j)
  have hv := mono M (le_refl i) hj
  have hu := mono M hi (le_refl j)
  obtain ⟨_,h₁,_,h₂⟩ := wall M hj
  have he := (wall M hi).2.2.1
  omega

def trim (n : ℕ) (p : Lattice) (z : ℤ) :=
  max 0 (max (p.1+p.2-n) (min z (min p.1 p.2)))

theorem realize (n : ℕ) (g : Lattice → ℤ) (hg : compatible Set.univ g) :
    ∃ M : ASM n, ∀ i ≤ n, ∀ j ≤ n, H M i j = trim n (i,j) (g (i,j)) := by
  let G (p : Lattice) := trim n p (g p)
  have hc : compatible (latticeBox n n) G := by
    intro p _ q _
    have := hg p (Set.mem_univ _) q (Set.mem_univ _)
    unfold G trim distanceCost at *
    omega
  let T := toPatch G hc
  have he (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : atGrid T i j = G (i,j) := by
    have h₀ : G (0,0) = 0 := by simp [G,trim]
    rw [atGrid,show T = _ from rfl,toPatch_read hc (box_fin ⟨i,by omega⟩ ⟨j,by omega⟩),h₀,sub_zero]
  have hw : WallPatch T := by
    constructor <;> intro i hi
    · rw [he _ _ hi (Nat.zero_le _),he _ _ hi le_rfl]
      simp only [G,trim,Nat.cast_zero]
      omega
    · rw [he _ _ (Nat.zero_le _) hi,he _ _ le_rfl hi]
      simp only [G,trim,Nat.cast_zero]
      omega
  refine ⟨decode _ (patch_isASM hw),fun i hi j hj => ?_⟩
  rw [read _ hi hj,code_decode,patch_corner hw hi hj,he _ _ hi hj]

end AlternatingHeight.Contour

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Moves

section
/-! An interval move is determined by its starting site. In the corner-sum
coordinates used here the interval has constant height. -/

open Contour

def ex : Lattice := (1,0)
def ey : Lattice := (0,1)

def box (n : ℕ) : Finset Lattice := Icc (0,0) ((n:ℤ),n)

def sites (n : ℕ) : Finset Lattice := Icc (1,1) ((n:ℤ)-1,(n:ℤ)-1)

variable {n : ℕ} {x y p : Lattice} {M N : ASM n}

theorem in_box : p ∈ box n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n := by
  simp only [box,mem_Icc,Prod.le_def]
  tauto

theorem interior : p ∈ sites n ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 < n ∧ p.2 < n := by
  simp only [sites,mem_Icc,Prod.le_def]
  omega

theorem subset (hx : x ∈ sites n) : x ∈ box n := in_box.mpr (by have := interior.mp hx; omega)

theorem neighbors (hx : x ∈ sites n) :
    x-ex ∈ box n ∧ x-ey ∈ box n ∧ x+ex ∈ box n ∧ x+ey ∈ box n := by
  have := interior.mp hx
  simp only [in_box,ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  omega

theorem limits (M : ASM n) (hp : p ∈ box n) :
    0 ≤ table M p ∧ table M p ≤ p.1 ∧ table M p ≤ p.2 ∧ p.1+p.2-n ≤ table M p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := in_box.mp hp
  have h := bounds M (show p.1.toNat ≤ n by omega) (show p.2.toNat ≤ n by omega)
  simpa only [H,Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg h₂,Prod.mk.eta,le_min_iff,
    and_assoc] using h

def totalArea (M : ASM n) : ℝ := ∑ p ∈ sites n, (table M p : ℝ)

def Below (M N : ASM n) := ∀ p ∈ box n, table M p ≤ table N p

def deltaAt (M N : ASM n) (p : Lattice) : ℝ := table N p - (table M p : ℝ)

theorem total_delta (M N : ASM n) :
    (∑ p ∈ box n, deltaAt M N p) = totalArea N - totalArea M := by
  rw [totalArea,totalArea,← sum_sub_distrib]
  symm
  apply sum_subset (fun _ h => subset h)
  intro p hp hn
  have := limits M hp
  have := limits N hp
  rw [interior] at hn
  simp [show table N p = table M p by omega]

theorem ordered (M : ASM n) (h : x ≤ y) : table M x ≤ table M y := by
  have := valid_table M x (Set.mem_univ _) y (Set.mem_univ _)
  simp only [distanceCost,Prod.le_def] at *
  omega

theorem steps (M : ASM n) (p : Lattice) :
    table M p ≤ table M (p+ex) ∧ table M (p+ex) ≤ table M p + 1 ∧
    table M p ≤ table M (p+ey) ∧ table M (p+ey) ≤ table M p + 1 := by
  have h (a b : Lattice) := valid_table M a (Set.mem_univ _) b (Set.mem_univ _)
  have := h p (p+ex)
  have := h (p+ex) p
  have := h p (p+ey)
  have := h (p+ey) p
  simp only [distanceCost,ex,ey,Prod.fst_add,Prod.snd_add] at *
  omega

def backFlat (M : ASM n) (p : Lattice) :=
  table M (p-ex) = table M p ∧ table M (p-ey) = table M p

def frontFlat (M : ASM n) (p : Lattice) :=
  table M (p+ex) = table M p ∧ table M (p+ey) = table M p

def Rise (M : ASM n) (x : Lattice) :=
  x ∈ sites n ∧ backFlat M x ∧ ¬ frontFlat M x

def Fall (M : ASM n) (y : Lattice) :=
  y ∈ sites n ∧ frontFlat M y ∧ ¬ backFlat M y

def reach (M : ASM n) (x : Lattice) :=
  (box n).filter fun p => x ≤ p ∧ table M p = table M x

def past (M : ASM n) (y : Lattice) :=
  (box n).filter fun p => p ≤ y ∧ table M p = table M y

theorem rise_room (h : Rise M x) :
    table M x < x.1 ∧ table M x < x.2 := by
  obtain ⟨a,b,_⟩ := neighbors h.1
  have := limits M a
  have := limits M b
  have := h.2.1
  simp only [backFlat,ex,ey,Prod.fst_sub,Prod.snd_sub] at *
  omega

theorem fall_room (h : Fall M y) :
    0 < table M y ∧ y.1+y.2-n < table M y := by
  obtain ⟨a,b,c,d⟩ := neighbors h.1
  have := limits M c
  have := limits M a
  have := limits M b
  have := h.2.1
  have := h.2.2
  have := ordered M (show y-ex ≤ y by simp [Prod.le_def,ex])
  have := ordered M (show y-ey ≤ y by simp [Prod.le_def,ey])
  simp only [backFlat,frontFlat,ex,ey,Prod.fst_add,Prod.snd_add] at *
  omega

theorem reach_inside (h : Rise M x) : reach M x ⊆ sites n := by
  intro p hp
  obtain ⟨hp,hx,he⟩ := mem_filter.mp hp
  have := in_box.mp hp
  have := limits M hp
  have := rise_room h
  have := interior.mp h.1
  simp only [Prod.le_def,interior] at *
  omega

theorem past_inside (h : Fall M y) : past M y ⊆ sites n := by
  intro p hp
  obtain ⟨hp,hx,he⟩ := mem_filter.mp hp
  have := limits M hp
  have := fall_room h
  have := interior.mp h.1
  simp only [Prod.le_def,interior] at *
  omega
end

section
/-! Build the raised and lowered boards by an explicit cone. The operation
changes the height by one on the whole reachable interval and nowhere else. -/

open Contour

variable {n : ℕ} {x y p : Lattice} {M N : ASM n}

theorem forced_raise (h : Rise M x) :
    ∃ N : ASM n, ∀ p ∈ box n,
      table N p = table M p + if p ∈ reach M x then 1 else 0 := by
  let g p := max (table M p) (table M x + 1 - distanceCost x p)
  have hg : compatible Set.univ g := by
    intro p _ q _
    have := cost_triangle x p q
    have := valid_table M p (Set.mem_univ _) q (Set.mem_univ _)
    unfold g
    omega
  obtain ⟨N,hN⟩ := realize n g hg
  refine ⟨N,fun p hp => ?_⟩
  obtain ⟨hx,hy,h₁,h₂⟩ := in_box.mp hp
  have he := hN p.1.toNat (by omega) p.2.toNat (by omega)
  simp only [H,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Prod.mk.eta] at he
  rw [he]
  have := limits M hp
  have := rise_room h
  simp only [reach,mem_filter,hp,true_and]
  by_cases e : x ≤ p
  · have hd : distanceCost x p = 0 := by
      simp only [Prod.le_def,distanceCost] at *
      omega
    have := ordered M e
    simp only [Contour.trim,g,hd,e,true_and]
    simp only [Prod.le_def] at e
    split <;> omega
  · have ht : table M x + 1 - distanceCost x p ≤ table M p := by
      have := valid_table M (x-ex) (Set.mem_univ _) p (Set.mem_univ _)
      have := valid_table M (x-ey) (Set.mem_univ _) p (Set.mem_univ _)
      have := h.2.1
      simp only [distanceCost,ex,ey,Prod.fst_sub,Prod.snd_sub,backFlat,Prod.le_def] at *
      omega
    simp only [g,Contour.trim,e,false_and,ite_false,max_eq_left ht]
    omega

theorem forced_lower (h : Fall M y) :
    ∃ N : ASM n, ∀ p ∈ box n,
      table N p = table M p - if p ∈ past M y then 1 else 0 := by
  let g p := min (table M p) (table M y - 1 + distanceCost p y)
  have hg : compatible Set.univ g := by
    intro p _ q _
    have := cost_triangle p q y
    have := valid_table M p (Set.mem_univ _) q (Set.mem_univ _)
    unfold g
    omega
  obtain ⟨N,hN⟩ := realize n g hg
  refine ⟨N,fun p hp => ?_⟩
  obtain ⟨hx,hy,h₁,h₂⟩ := in_box.mp hp
  have he := hN p.1.toNat (by omega) p.2.toNat (by omega)
  simp only [H,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Prod.mk.eta] at he
  rw [he]
  have := limits M hp
  have := fall_room h
  simp only [past,mem_filter,hp,true_and]
  by_cases e : p ≤ y
  · have hd : distanceCost p y = 0 := by
      simp only [Prod.le_def,distanceCost] at *
      omega
    have := ordered M e
    simp only [Contour.trim,g,hd,e,true_and]
    simp only [Prod.le_def] at e
    split <;> omega
  · have ht : table M p ≤ table M y - 1 + distanceCost p y := by
      have := valid_table M p (Set.mem_univ _) (y+ex) (Set.mem_univ _)
      have := valid_table M p (Set.mem_univ _) (y+ey) (Set.mem_univ _)
      have := h.2.1
      simp only [distanceCost,ex,ey,Prod.fst_add,Prod.snd_add,frontFlat,Prod.le_def] at *
      omega
    simp only [g,Contour.trim,e,false_and,ite_false,min_eq_left ht]
    omega

theorem straight {x y : Lattice} (h : x ≤ y) (he : table M y = table M x) :
    x.1 = y.1 ∨ x.2 = y.2 ∨ frontFlat M x ∧ backFlat M y := by
  by_cases hu : x.1 = y.1
  · exact Or.inl hu
  by_cases hv : x.2 = y.2
  · exact Or.inr (Or.inl hv)
  have mid (p : Lattice) (hp : x ≤ p) (hq : p ≤ y) : table M p = table M x :=
    le_antisymm ((ordered _ hq).trans_eq he) (ordered _ hp)
  right
  right
  rw [frontFlat,backFlat,he]
  refine ⟨⟨mid _ ?_ ?_,mid _ ?_ ?_⟩,mid _ ?_ ?_,mid _ ?_ ?_⟩ <;>
    simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ex,ey] at * <;> omega

theorem last (h : Rise M x) :
    ∃ y ∈ reach M x, ∀ p ∈ reach M x, p ≤ y := by
  have hx : x ∈ reach M x := mem_filter.mpr ⟨subset h.1,le_rfl,rfl⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image _ (fun p : Lattice => p.1+p.2) ⟨x,hx⟩
  refine ⟨y,hy,fun p hp => ?_⟩
  have hh {u : Lattice} (hu : u ∈ reach M x) :
      x ≤ u ∧ (table M (x+ex) ≠ table M x → x.1 = u.1) ∧
        (table M (x+ey) ≠ table M x → x.2 = u.2) := by
    obtain ⟨_,he,hv⟩ := mem_filter.mp hu
    have hs := steps M x
    refine ⟨he,?_,?_⟩
    · intro e
      by_contra hn
      have ht := ordered M (show x+ex ≤ u by simp [ex,Prod.le_def] at *; omega)
      omega
    · intro e
      by_contra hn
      have ht := ordered M (show x+ey ≤ u by simp [ey,Prod.le_def] at *; omega)
      omega
  have := hh hy
  have := hh hp
  have := h.2.2
  have := hm p hp
  simp only [Prod.le_def,frontFlat] at *
  grind

theorem earliest (h : Fall M y) :
    ∃ x ∈ past M y, ∀ p ∈ past M y, x ≤ p := by
  have hy : y ∈ past M y := mem_filter.mpr ⟨subset h.1,le_rfl,rfl⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image _ (fun p : Lattice => p.1+p.2) ⟨y,hy⟩
  refine ⟨x,hx,fun p hp => ?_⟩
  have hh {u : Lattice} (hu : u ∈ past M y) :
      u ≤ y ∧ (table M (y-ex) ≠ table M y → u.1 = y.1) ∧
        (table M (y-ey) ≠ table M y → u.2 = y.2) := by
    obtain ⟨_,he,hv⟩ := mem_filter.mp hu
    refine ⟨he,?_,?_⟩
    · intro e
      by_contra hn
      have := ordered M (show u ≤ y-ex by simp [ex,Prod.le_def] at *; omega)
      have := ordered M (show y-ex ≤ y by simp [ex,Prod.le_def])
      omega
    · intro e
      by_contra hn
      have := ordered M (show u ≤ y-ey by simp [ey,Prod.le_def] at *; omega)
      have := ordered M (show y-ey ≤ y by simp [ey,Prod.le_def])
      omega
  have := hh hx
  have := hh hp
  have := h.2.2
  have := hm p hp
  simp only [Prod.le_def,backFlat] at *
  grind
end

section
/-! The two endpoints determine one another, even for intervals of length one. -/

open Contour

variable {n : ℕ} {x y p : Lattice} {M N : ASM n}

structure Linked (M : ASM n) (x : Lattice) (N : ASM n) (y : Lattice) : Prop where
  up : Rise M x
  down : Fall N y
  same : reach M x = past N y
  change : ∀ p ∈ box n, table N p = table M p + if p ∈ reach M x then 1 else 0

theorem forward (h : Rise M x) : ∃ N y, Linked M x N y := by
  obtain ⟨y,hy,hl⟩ := last h
  obtain ⟨N,he⟩ := forced_raise h
  have hi := reach_inside h hy
  obtain ⟨hb,hxy,hv⟩ := mem_filter.mp hy
  have hh : table N y = table M x + 1 := by rw [he y hb,ite_eq_left hy,hv]
  have eq : reach M x = past N y := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha,_,ht⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨ha,hl _ hp,by rw [he p ha,ite_eq_left hp,ht,hh]⟩
    · intro hp
      obtain ⟨ha,hu,ht⟩ := mem_filter.mp hp
      have := ordered M hu
      by_contra hn
      rw [he p ha,ite_eq_right hn] at ht
      omega
  refine ⟨N,y,h,⟨hi,?_,?_⟩,eq,he⟩
  · obtain ⟨_,_,hc,hd⟩ := neighbors hi
    have ea : y+ex ∉ reach M x := fun hp => by
      have := hl _ hp
      simp [Prod.le_def,ex] at this
    have eb : y+ey ∉ reach M x := fun hp => by
      have := hl _ hp
      simp [Prod.le_def,ey] at this
    have := steps M y
    have := steps N y
    rw [frontFlat,he _ hc,he _ hd,ite_eq_right ea,ite_eq_right eb]
    rw [he _ hc,he _ hd,ite_eq_right ea,ite_eq_right eb] at this
    omega
  · rintro ⟨hu,hw⟩
    obtain ⟨ha,hb,_⟩ := neighbors hi
    have u := (mem_filter.mp (show y-ex ∈ reach M x from eq.symm ▸
      (show y-ex ∈ past N y from mem_filter.mpr ⟨ha,by simp [Prod.le_def,ex],hu⟩))).2.1
    have w := (mem_filter.mp (show y-ey ∈ reach M x from eq.symm ▸
      (show y-ey ∈ past N y from mem_filter.mpr ⟨hb,by simp [Prod.le_def,ey],hw⟩))).2.1
    have := straight hxy hv
    have := h.2.2
    simp only [Prod.le_def,ex,ey,Prod.fst_sub,Prod.snd_sub] at u w
    grind

theorem backward (h : Fall N y) : ∃ M x, Linked M x N y := by
  obtain ⟨x,hx,hl⟩ := earliest h
  obtain ⟨M,he⟩ := forced_lower h
  have hi := past_inside h hx
  obtain ⟨hb,hxy,hv⟩ := mem_filter.mp hx
  have hh : table M x = table N y - 1 := by rw [he x hb,ite_eq_left hx,hv]
  have eq : reach M x = past N y := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha,hu,ht⟩ := mem_filter.mp hp
      have := ordered N hu
      by_contra hn
      rw [he p ha,ite_eq_right hn] at ht
      omega
    · intro hp
      obtain ⟨ha,_,ht⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨ha,hl _ hp,by rw [he p ha,ite_eq_left hp,ht,hh]⟩
  refine ⟨M,x,⟨hi,?_,?_⟩,h,eq,fun p hp => by rw [he p hp,eq,sub_add_cancel]⟩
  · obtain ⟨ha,hb,_⟩ := neighbors hi
    have ea : x-ex ∉ past N y := fun hp => by
      have := hl _ hp
      simp [Prod.le_def,ex] at this
    have eb : x-ey ∉ past N y := fun hp => by
      have := hl _ hp
      simp [Prod.le_def,ey] at this
    have t := (steps N (x-ex)).2.1
    have u := (steps N (x-ey)).2.2.2
    rw [sub_add_cancel] at t u
    have := ordered M (show x-ey ≤ x by simp [Prod.le_def,ey])
    rw [backFlat,he _ ha,he _ hb,ite_eq_right ea,ite_eq_right eb]
    rw [he _ hb,ite_eq_right eb] at this
    have w := ordered M (show x-ex ≤ x by simp [Prod.le_def,ex])
    rw [he _ ha,ite_eq_right ea] at w
    omega
  · rintro ⟨hu,hw⟩
    obtain ⟨_,_,ha,hb⟩ := neighbors hi
    have u := (mem_filter.mp (show x+ex ∈ past N y from eq ▸
      (show x+ex ∈ reach M x from mem_filter.mpr ⟨ha,by simp [Prod.le_def,ex],hu⟩))).2.1
    have w := (mem_filter.mp (show x+ey ∈ past N y from eq ▸
      (show x+ey ∈ reach M x from mem_filter.mpr ⟨hb,by simp [Prod.le_def,ey],hw⟩))).2.1
    have := straight hxy hv.symm
    have := h.2.2
    simp only [Prod.le_def,ex,ey,Prod.fst_add,Prod.snd_add] at u w
    grind

theorem Linked.level (h : Linked M x N y) : table N y = table M x + 1 := by
  have hy : y ∈ reach M x := h.same.symm ▸
    (show y ∈ past N y from mem_filter.mpr ⟨subset h.down.1,le_rfl,rfl⟩)
  obtain ⟨hb,_,hv⟩ := mem_filter.mp hy
  rw [h.change y hb,ite_eq_left hy,hv]

theorem Linked.unique {N' : ASM n} {z : Lattice}
    (h : Linked M x N y) (g : Linked M x N' z) : N = N' ∧ y = z := by
  have e : N = N' := by
    apply Contour.ext
    intro i hi j hj
    have hb : ((i:ℤ),(j:ℤ)) ∈ box n := in_box.mpr (by dsimp; omega)
    rw [H,H,h.change _ hb,g.change _ hb]
  subst N'
  have hp := h.same.symm.trans g.same
  have hy : y ∈ past N y := mem_filter.mpr ⟨subset h.down.1,le_rfl,rfl⟩
  have hz : z ∈ past N z := mem_filter.mpr ⟨subset g.down.1,le_rfl,rfl⟩
  rw [hp] at hy
  rw [← hp] at hz
  exact ⟨rfl,le_antisymm (mem_filter.mp hy).2.1 (mem_filter.mp hz).2.1⟩

theorem Linked.inj {M' : ASM n} {z : Lattice}
    (h : Linked M x N y) (g : Linked M' z N y) : M = M' ∧ x = z := by
  have hp := h.same.trans g.same.symm
  have e : M = M' := by
    apply Contour.ext
    intro i hi j hj
    have hb : ((i:ℤ),(j:ℤ)) ∈ box n := in_box.mpr (by dsimp; omega)
    have a := h.change _ hb
    rw [hp,g.change _ hb] at a
    exact (add_right_cancel a).symm
  subst M'
  have hx : x ∈ reach M x := mem_filter.mpr ⟨subset h.up.1,le_rfl,rfl⟩
  have hz : z ∈ reach M z := mem_filter.mpr ⟨subset g.up.1,le_rfl,rfl⟩
  rw [hp] at hx
  rw [← hp] at hz
  exact ⟨rfl,le_antisymm (mem_filter.mp hz).2.1 (mem_filter.mp hx).2.1⟩

theorem Linked.area (h : Linked M x N y) : totalArea N - totalArea M = #(reach M x) := by
  have hs : reach M x ⊆ sites n := fun _ hq => reach_inside h.up hq
  have he : (sites n).filter (· ∈ reach M x) = reach M x := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hs h))
  rw [totalArea,totalArea,← sum_sub_distrib]
  trans ∑ q ∈ sites n, if q ∈ reach M x then (1:ℝ) else 0
  · apply sum_congr rfl
    intro q hq
    rw [h.change q (subset hq)]
    split <;> simp
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
end

end AlternatingHeight.Moves
