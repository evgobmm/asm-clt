module

public import ASMCLT.Linked

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Moves

section
/-! Summing a discrete difference over marked intervals. -/

open Contour

variable {n : ℕ}

abbrev Mark (n : ℕ) := ASM n × Lattice

def starts (n : ℕ) := ((univ : Finset (ASM n)) ×ˢ sites n).filter fun p => Rise p.1 p.2
def ends (n : ℕ) := ((univ : Finset (ASM n)) ×ˢ sites n).filter fun p => Fall p.1 p.2

theorem start {p : Mark n} : p ∈ starts n ↔ Rise p.1 p.2 :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,h.1⟩,h⟩⟩

theorem finish {p : Mark n} : p ∈ ends n ↔ Fall p.1 p.2 :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,h.1⟩,h⟩⟩

theorem hasPair (p : Mark n) :
    ∃ q : Mark n, p ∈ starts n → Linked p.1 p.2 q.1 q.2 := by
  by_cases h : p ∈ starts n
  · obtain ⟨N,y,hy⟩ := forward (start.mp h)
    exact ⟨(N,y),fun _ => hy⟩
  exact ⟨p,fun h' => (h h').elim⟩

def pair (p : Mark n) := (hasPair p).choose

theorem paired {p : Mark n} (hp : p ∈ starts n) : Linked p.1 p.2 (pair p).1 (pair p).2 :=
  (hasPair p).choose_spec hp

def level (p : Mark n) := table p.1 p.2

theorem sum_pair {α : Type} [AddCommMonoid α] (F : Mark n → α) :
    ∑ p ∈ starts n, F (pair p) = ∑ p ∈ ends n, F p := by
  apply sum_bij (fun p _ => pair p)
  · exact fun p hp => finish.mpr (paired hp).down
  · intro p hp q hq e
    have h := paired hp
    rw [e] at h
    exact Prod.ext (h.inj (paired hq)).1 (h.inj (paired hq)).2
  · intro q hq
    obtain ⟨M,x,h⟩ := backward (finish.mp hq)
    have hp : (M,x) ∈ starts n := start.mpr h.up
    exact ⟨(M,x),hp,Prod.ext ((paired hp).unique h).1 ((paired hp).unique h).2⟩
  · exact fun _ _ => rfl

theorem exchange (b : ℤ → ℝ) (F : ASM n → ℝ) :
    ∑ p ∈ starts n, b (level p) * F (pair p).1 =
    ∑ q ∈ ends n, b (level q - 1) * F q.1 := by
  rw [← sum_pair (fun q : Mark n => b (level q - 1) * F q.1)]
  apply sum_congr rfl
  intro p hp
  simp only [level,(paired hp).level,add_sub_cancel_right]

def flux (b : ℤ → ℝ) (M : ASM n) (x : Lattice) :=
  (if Fall M x then b (table M x - 1) else 0) -
  (if Rise M x then b (table M x) else 0)

def Z (b : ℤ → ℝ) (M : ASM n) := ∑ x ∈ sites n, flux b M x

def diff (F : ASM n → ℝ) (p : Mark n) := F (pair p).1 - F p.1

theorem balance (b : ℤ → ℝ) (F : ASM n → ℝ) :
    ∑ M, Z b M * F M = ∑ p ∈ starts n, b (level p) * diff F p := by
  simp only [diff,mul_sub,sum_sub_distrib]
  rw [exchange]
  simp only [ends,starts,sum_filter,level,
    sum_product,Z,flux,sum_mul,sub_mul,ite_mul,zero_mul,sum_sub_distrib]

theorem centered (b : ℤ → ℝ) : ∑ M : ASM n, Z b M = 0 := by
  simpa [diff] using balance b (fun _ : ASM n => 1)
end

section
/-! A half-turn exchanges the flat and unit interval rules. The sum
of their local imbalances is the ordinary discrete Laplacian. -/

open Contour

variable {n : ℕ} {p : Lattice}

def rev (n : ℕ) (p : Lattice) : Lattice := ((n:ℤ)-p.1,(n:ℤ)-p.2)

@[simp] theorem rev_rev (n : ℕ) (p : Lattice) : rev n (rev n p) = p := by
  simp [rev]

@[simp] theorem rev_box : rev n p ∈ box n ↔ p ∈ box n := by
  simp only [in_box,rev]
  omega

@[simp] theorem rev_sites : rev n p ∈ sites n ↔ p ∈ sites n := by
  simp only [interior,rev]
  omega

theorem rotate_exists (M : ASM n) : ∃ N : ASM n, ∀ p ∈ box n,
    table N (rev n p) = table M p + n - p.1 - p.2 := by
  let g (q : Lattice) := table M (rev n q) + q.1 + q.2 - n
  have hg : compatible Set.univ g := by
    intro x _ y _
    have := valid_table M (rev n x) (Set.mem_univ _) (rev n y) (Set.mem_univ _)
    simp only [distanceCost,g,rev] at *
    omega
  obtain ⟨N,h⟩ := realize n g hg
  refine ⟨N,fun p hp => ?_⟩
  set q := rev n p
  have hq : q ∈ box n := rev_box.mpr hp
  have e : table N q = Contour.trim n q (g q) := by
    obtain ⟨a,b,c,d⟩ := in_box.mp hq
    simpa [H,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b] using
      h q.1.toNat (by omega) q.2.toNat (by omega)
  have := limits M hp
  rw [e]
  simp only [g,q,rev_rev,Contour.trim]
  unfold rev
  dsimp
  omega

def rotate (M : ASM n) := (rotate_exists M).choose

theorem rotated (M : ASM n) (hp : p ∈ box n) :
    table (rotate M) (rev n p) = table M p + n - p.1 - p.2 :=
  (rotate_exists M).choose_spec _ hp

@[simp] theorem rotate_rotate (M : ASM n) : rotate (rotate M) = M := by
  apply Contour.ext
  intro i hi j hj
  have hp : ((i:ℤ),(j:ℤ)) ∈ box n := in_box.mpr (by dsimp; omega)
  have := rotated (rotate M) (rev_box.mpr hp)
  rw [rev_rev,rotated M hp] at this
  simp only [rev] at this
  unfold H
  omega

def spin (n : ℕ) : Equiv.Perm (ASM n) :=
  ⟨rotate,rotate,rotate_rotate,rotate_rotate⟩
end

section
/-! With a fixed exterior the correction for inadmissible moves is increasing. -/

open Contour

variable {n : ℕ} {M N : ASM n} {p : Lattice} {S : Finset Lattice}

def Fixed (S : Finset Lattice) (M N : ASM n) :=
  ∀ q ∈ box n, q ∉ S → table M q = table N q

structure Raise (S : Finset Lattice) (M N : ASM n) : Prop where
  fixed : Fixed S M N
  le : ∀ q ∈ box n, table M q ≤ table N q

def barredUp (S : Finset Lattice) (M : ASM n) (p : Lattice) : Prop :=
  Rise M p ∧ ¬reach M p ⊆ S

def barredDown (S : Finset Lattice) (M : ASM n) (p : Lattice) : Prop :=
  Fall M p ∧ ¬past M p ⊆ S

theorem Raise.up (h : Raise S M N) (hu : barredUp S M p) : barredUp S N p := by
  obtain ⟨⟨hp,⟨h₁,h₂⟩,hf⟩,hb⟩ := hu
  obtain ⟨q,hq,hs⟩ := not_subset.mp hb
  obtain ⟨hq,hp',he⟩ := mem_filter.mp hq
  have h₀ : table M p = table N p :=
    le_antisymm (h.le p (subset hp)) ((ordered N hp').trans_eq ((h.fixed q hq hs).symm.trans he))
  obtain ⟨ha,hb,hc,hd⟩ := neighbors hp
  have ea := ordered N (show p-ex ≤ p by simp [Prod.le_def,ex])
  have eb := ordered N (show p-ey ≤ p by simp [Prod.le_def,ey])
  have ec := ordered M (show p ≤ p+ex by simp [Prod.le_def,ex])
  have ed := ordered M (show p ≤ p+ey by simp [Prod.le_def,ey])
  have := h.le _ ha
  have := h.le _ hb
  have := h.le _ hc
  have := h.le _ hd
  refine ⟨⟨hp,⟨by omega,by omega⟩,?_⟩,fun e => hs (e (mem_filter.mpr
    ⟨hq,hp',by rw [← h.fixed _ hq hs,he,h₀]⟩))⟩
  rintro ⟨a,b⟩
  exact hf ⟨by omega,by omega⟩

theorem Raise.down (h : Raise S M N) (hu : barredDown S N p) : barredDown S M p := by
  obtain ⟨⟨hp,⟨h₁,h₂⟩,hf⟩,hb⟩ := hu
  obtain ⟨q,hq,hs⟩ := not_subset.mp hb
  obtain ⟨hq,hp',he⟩ := mem_filter.mp hq
  have h₀ : table M p = table N p :=
    le_antisymm (h.le p (subset hp)) (((h.fixed q hq hs).trans he).symm.trans_le (ordered M hp'))
  obtain ⟨ha,hb,hc,hd⟩ := neighbors hp
  have ea := ordered N (show p-ex ≤ p by simp [Prod.le_def,ex])
  have eb := ordered N (show p-ey ≤ p by simp [Prod.le_def,ey])
  have ec := ordered M (show p ≤ p+ex by simp [Prod.le_def,ex])
  have ed := ordered M (show p ≤ p+ey by simp [Prod.le_def,ey])
  have := h.le _ ha
  have := h.le _ hb
  have := h.le _ hc
  have := h.le _ hd
  refine ⟨⟨hp,⟨by omega,by omega⟩,?_⟩,fun e => hs (e (mem_filter.mpr
    ⟨hq,hp',by rw [h.fixed _ hq hs,he,h₀]⟩))⟩
  rintro ⟨a,b⟩
  exact hf ⟨by omega,by omega⟩

def freeFlux (S : Finset Lattice) (M : ASM n) (p : Lattice) : ℝ :=
  (if Fall M p ∧ past M p ⊆ S then 1 else 0) -
    (if Rise M p ∧ reach M p ⊆ S then 1 else 0)

def across (S : Finset Lattice) (n : ℕ) := S.image (rev n)

@[simp] theorem mem_across : rev n p ∈ across S n ↔ p ∈ S := by
  have hi : Function.Injective (rev n) := Function.LeftInverse.injective (rev_rev n)
  simp [across,mem_image,hi.eq_iff]
end

section
/-! Restrict moves to an arbitrary set of free sites. -/

open Contour

variable {n : ℕ} {M N : ASM n} {p : Lattice} {S : Finset Lattice}

def freeSum (S : Finset Lattice) (M : ASM n) := ∑ x ∈ S, freeFlux S M x

theorem free_all (hs : S ⊆ sites n) (M : ASM n) :
    freeSum S M = ∑ p ∈ sites n, freeFlux S M p := by
  apply sum_subset hs
  intro p hp hu
  have hu₁ : ¬reach M p ⊆ S := fun e => hu (e (mem_filter.mpr ⟨subset hp,le_rfl,rfl⟩))
  have hu₂ : ¬past M p ⊆ S := fun e => hu (e (mem_filter.mpr ⟨subset hp,le_rfl,rfl⟩))
  simp [freeFlux,hu₁,hu₂]

def openStarts (n : ℕ) (S : Finset Lattice) :=
  (starts n).filter fun p => reach p.1 p.2 ⊆ S

theorem free_exchange (F : ASM n → ℝ) (S : Finset Lattice) :
    (∑ p ∈ openStarts n S, F (pair p).1) =
      ∑ p ∈ ends n, if past p.1 p.2 ⊆ S then F p.1 else 0 := by
  rw [← sum_pair (fun p => if past p.1 p.2 ⊆ S then F p.1 else 0),openStarts,sum_filter]
  exact sum_congr rfl fun p hp => by rw [(paired hp).same]

theorem free_balance (hs : S ⊆ sites n) (F : ASM n → ℝ) :
    ∑ M, freeSum S M * F M = ∑ p ∈ openStarts n S, diff F p := by
  simp only [diff,sum_sub_distrib]
  rw [free_exchange]
  simp only [free_all hs,freeFlux,openStarts,ends,starts,sum_filter,sum_product,
    sum_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,ite_and]

theorem open_fixed {p' : Mark n} (hp : p' ∈ openStarts n S) :
    Fixed S p'.1 (pair p').1 := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  intro q hq hn
  rw [(paired ha).change q hq,ite_eq_right (fun h => hn (hb h)),add_zero]

theorem across_sub (hs : S ⊆ sites n) : across S n ⊆ sites n := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact rev_sites.mpr (hs hq)

theorem Fixed.rot (h : Fixed (across S n) M N) : Fixed S (rotate M) (rotate N) := by
  intro q hq hn
  have he (W : ASM n) : table (rotate W) q = table W (rev n q) + n -
      (rev n q).1 - (rev n q).2 := by simpa only [rev_rev] using rotated W (rev_box.mpr hq)
  rw [he,he,h _ (rev_box.mpr hq) (fun hh => hn (mem_across.mp hh))]
end

section
/-! Positive association on the set of all completions of fixed heights. -/

open Contour Ordered

variable {n : ℕ} {S : Finset Lattice} {M N : ASM n}

def completions (S : Finset Lattice) (M : ASM n) := univ.filter (Fixed S M)

@[simp] theorem completes : N ∈ completions S M ↔ Fixed S M N := by simp [completions]

theorem Fixed.refl (S : Finset Lattice) (M : ASM n) : Fixed S M M := fun _ _ _ => rfl

theorem Fixed.symm (h : Fixed S M N) : Fixed S N M := fun q a b => (h q a b).symm

theorem Fixed.trans {K : ASM n} (h : Fixed S M N) (k : Fixed S N K) :
    Fixed S M K := fun q a b => (h q a b).trans (k q a b)

theorem same_pins : completions S M = completions S N ↔ Fixed S M N := by
  constructor
  · intro h
    exact completes.mp (h.symm ▸ (completes.mpr (Fixed.refl S N)))
  intro h
  ext W
  simp only [completes]
  exact ⟨h.symm.trans,h.trans⟩

def IncFree (S : Finset Lattice) (F : ASM n → ℝ) :=
  ∀ M N, Raise S M N → F M ≤ F N

theorem anchor_at {p : Lattice} (hp : p ∈ box n) :
    ∃ i : Grid n, ∀ W : ASM n, anchor 0 W i = table W p := by
  obtain ⟨a,b,c,d⟩ := in_box.mp hp
  let i : Grid n := (⟨p.1.toNat,by omega⟩,⟨p.2.toNat,by omega⟩)
  refine ⟨i,fun W => ?_⟩
  rw [anchor,node_zero,sub_zero,← read_node,← read W (Nat.le_of_lt_succ i.1.isLt)
    (Nat.le_of_lt_succ i.2.isLt)]
  simp [i,H,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b]

def imageAt (S : Finset Lattice) (W : ASM n) (M : ↥(completions S W)) := anchor 0 M.val

theorem closed_pins (hn : 0 < n) (S : Finset Lattice) (W : ASM n)
    (op : ℤ → ℤ → ℤ) (hm : ∀ {x y z w}, x ≤ z → y ≤ w → op x y ≤ op z w)
    (hs : ∀ x y t, op (x+t) (y+t) = op x y + t) (hz : ∀ x, op x x = x)
    (M N : ↥(completions S W)) :
    (fun i => op (anchor 0 M.val i) (anchor 0 N.val i)) ∈ Set.range (imageAt S W) := by
  obtain ⟨B,hb⟩ := closed hn 0 op hm hs (hz 0) M.val N.val
  have h : Fixed S W B := by
    intro p hp hq
    obtain ⟨i,hi⟩ := anchor_at hp
    have := congrFun hb i
    rw [hi,hi,hi,← completes.mp M.property _ hp hq,← completes.mp N.property _ hp hq,hz] at this
    exact this.symm
  exact ⟨⟨B,completes.mpr h⟩,hb⟩

def pinned (hn : 0 < n) (S : Finset Lattice) (W : ASM n) : Sublattice (Grid n → ℤ) where
  carrier := Set.range (imageAt S W)
  supClosed' := by
    rintro _ ⟨M,rfl⟩ _ ⟨N,rfl⟩
    exact closed_pins hn S W max (fun a b => max_le_max a b) max_add_add_right max_self M N
  infClosed' := by
    rintro _ ⟨M,rfl⟩ _ ⟨N,rfl⟩
    exact closed_pins hn S W min (fun a b => min_le_min a b) min_add_add_right min_self M N
end

section
/-! Unit weights give a boundary observable. It cannot see a move above
level zero. -/

open Contour

variable {n : ℕ} {x y p : Lattice} {M N : ASM n}

def A (M : ASM n) (p : Lattice) : ℤ := if backFlat M p then 1 else 0
def B (M : ASM n) (p : Lattice) : ℤ := if frontFlat M p then 1 else 0

theorem cell (M : ASM n) (i j : ℕ) :
    B M (i,j) - A M (↑(i+1:ℕ),↑(j+1:ℕ)) =
      (H M (i+1) (j+1) - H M (i+1) j) - (H M i (j+1) - H M i j) := by
  have := steps M (i,j)
  have := (steps M ((i:ℤ)+1,j)).2.2
  have := (steps M (i,(j:ℤ)+1)).1
  have := (steps M (i,(j:ℤ)+1)).2.1
  simp only [A,B,H,frontFlat,backFlat,ex,ey,Prod.mk_add_mk,Prod.mk_sub_mk,
    Nat.cast_add,Nat.cast_one,add_zero,sub_zero,add_sub_cancel_right] at *
  split_ifs <;> omega

def node (d : ℕ) (p : ℕ × ℕ) : Lattice := (↑(p.1+d),↑(p.2+d))

def grid (n d : ℕ) := (range n ×ˢ range n).image (node d)

theorem grid_mem {d : ℕ} :
    p ∈ grid n d ↔ d ≤ p.1 ∧ d ≤ p.2 ∧ p.1 < (n:ℤ)+d ∧ p.2 < (n:ℤ)+d := by
  simp only [grid,mem_image,mem_product,mem_range,node]
  constructor
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩
    dsimp
    omega
  · intro h
    exact ⟨((p.1-d).toNat,(p.2-d).toNat),by dsimp; omega,by ext <;> dsimp <;> omega⟩

theorem telescope (M : ASM n) :
    ∑ p ∈ grid n 0, B M p - ∑ p ∈ grid n 1, A M p = n := by
  have inj (d : ℕ) : Function.Injective (node d) := by
    intro u v e
    simpa [node,Prod.ext_iff] using e
  unfold grid
  rw [sum_image (inj 0).injOn,sum_image (inj 1).injOn,← sum_sub_distrib,sum_product]
  simp only [node,Nat.add_zero,cell]
  have row (i : ℕ) (hi : i ∈ range n) :
      ∑ j ∈ range n, ((H M (i+1) (j+1) - H M (i+1) j) - (H M i (j+1) - H M i j)) = 1 := by
    rw [sum_sub_distrib,sum_range_sub,sum_range_sub]
    have := wall M (show i+1 ≤ n from mem_range.mp hi)
    have := wall M (show i ≤ n by have := mem_range.mp hi; omega)
    omega
  rw [sum_congr rfl row]
  simp

theorem outer_A {p : Lattice} (hp : p ∈ grid n 1) (hn : p ∉ sites n)
    (W : ASM n) : A W p = 0 := by
  unfold A
  apply ite_eq_right
  intro hf
  have := grid_mem.mp hp
  rw [interior] at hn
  have := limits W (show p ∈ box n from in_box.mpr (by omega))
  have := limits W (show p-ex ∈ box n from in_box.mpr (by simp [ex]; omega))
  have := limits W (show p-ey ∈ box n from in_box.mpr (by simp [ey]; omega))
  simp only [backFlat,Prod.fst_sub,Prod.snd_sub,ex,ey] at *
  omega

def border (n : ℕ) := grid n 0 \ sites n

def unitCount (M : ASM n) := Z (fun _ => 1) M

theorem unit_border (M : ASM n) :
    unitCount M + ∑ p ∈ border n, (B M p : ℝ) = n := by
  have hs : sites n ⊆ grid n 0 := fun p hp => grid_mem.mpr (by have := interior.mp hp; omega)
  have ha : ∑ p ∈ sites n, A M p = ∑ p ∈ grid n 1, A M p := by
    apply sum_subset (fun p hp => grid_mem.mpr (by have := interior.mp hp; omega))
    exact fun p hp hu => outer_A hp hu _
  rw [← Int.cast_sum]
  have hz : unitCount M = ↑(∑ p ∈ sites n, (B M p - A M p)) := by
    rw [unitCount,Z,Int.cast_sum]
    apply sum_congr rfl
    intro p hp
    by_cases ha : frontFlat M p <;> by_cases hb : backFlat M p <;>
      simp [flux,Rise,Fall,B,A,hp,ha,hb]
  rw [hz,← Int.cast_add,← Int.cast_natCast,Int.cast_inj,sum_sub_distrib,ha,
    sub_add_eq_add_sub,add_comm _ (∑ p ∈ border n, _),border,sum_sdiff hs,telescope]

theorem border_zero (hp : p ∈ border n) (M : ASM n) : table M p = 0 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  have := grid_mem.mp h
  have := limits M (show p ∈ box n from in_box.mpr (by omega))
  rw [interior] at h'
  omega
end

section
/-! Record the strict local minima of the function 2H(i,j) − i − j.
The positions and heights suffice to reconstruct the board. Within each row
the heights are strictly increasing, so two subsets of the grid suffice. -/

open Contour

variable {n : ℕ} {x y p : Lattice} {M N : ASM n}

def pit (M : ASM n) (p : Lattice) :=
  backFlat M p ∧ table M p < table M (p+ex) ∧ table M p < table M (p+ey)

def pits (M : ASM n) := (sites n).filter (pit M)

theorem pit_rise (hp : p ∈ pits M) : Rise M p := by
  obtain ⟨hi,hf,ht,_⟩ := mem_filter.mp hp
  exact ⟨hi,hf,fun e => ht.ne e.1.symm⟩

def signed (M : ASM n) (p : Lattice) := 2 * table M p - p.1 - p.2

theorem compare (h : ∀ p ∈ pits M, table N p ≤ table M p) (hp : p ∈ box n) :
    table N p ≤ table M p := by
  by_contra! he
  let S := (box n).filter fun x => table M x < table N x
  obtain ⟨x,hx,hm⟩ := exists_min_image S (signed M) ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨hb,ht⟩ := mem_filter.mp hx
  have hi : x ∈ sites n := by
    have := limits M hb
    have := limits N hb
    exact interior.mpr (by omega)
  have hs (y : Lattice) (hy : y ∈ box n) (hy' : table M y < table N y) :=
    hm y (mem_filter.mpr ⟨hy,hy'⟩)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := neighbors hi
  apply ht.not_ge
  apply h
  refine mem_filter.mpr ⟨hi,⟨?_,?_⟩,?_,?_⟩
  · have hq := hs _ h₁
    have hu := (steps M (x-ex)).1
    have hv := (steps N (x-ex)).2.1
    rw [sub_add_cancel] at hu hv
    simp only [signed,ex,Prod.fst_sub,Prod.snd_sub] at hq hu hv ⊢
    omega
  · have hq := hs _ h₂
    have hu := (steps M (x-ey)).2.2.1
    have hv := (steps N (x-ey)).2.2.2
    rw [sub_add_cancel] at hu hv
    simp only [signed,ey,Prod.fst_sub,Prod.snd_sub] at hq hu hv ⊢
    omega
  · have hq := hs _ h₃
    have hu := (steps M x).1
    have hv := (steps N x).1
    simp only [signed,ex,Prod.fst_add,Prod.snd_add] at hq hu hv ⊢
    omega
  · have hq := hs _ h₄
    have hu := (steps M x).2.2.1
    have hv := (steps N x).2.2.1
    simp only [signed,ey,Prod.fst_add,Prod.snd_add] at hq hu hv ⊢
    omega
end

section
/-! The comparison is valid against any increasing test on a pinned fiber. -/

open Ordered

variable {n : ℕ} {S : Finset Lattice} {F G : ASM n → ℝ}

theorem pins_nonneg (hn : 0 < n) (W : ASM n) (hf : IncFree S F) (hg : IncFree S G)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    (∑ M ∈ completions S W, F M) * (∑ M ∈ completions S W, G M) ≤
      #(completions S W) * ∑ M ∈ completions S W, F M * G M := by
  have inj : Function.Injective (imageAt S W) :=
    fun _ _ h => Subtype.ext (anchor_inj hn 0 h)
  let e : ↥(completions S W) ≃ pinned hn S W := Equiv.ofInjective _ inj
  let := Fintype.ofEquiv (↥(completions S W)) e
  let g (x : pinned hn S W) := (e.symm x).val
  have ha (x : pinned hn S W) : anchor 0 (g x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hu (U : ASM n → ℝ) (h : IncFree S U) : Monotone (U ∘ g) := by
    intro x y hxy
    apply h
    refine ⟨(completes.mp (e.symm x).property).symm.trans
      (completes.mp (e.symm y).property),?_⟩
    intro p hp
    obtain ⟨i,hi⟩ := anchor_at hp
    rw [← hi,← hi,ha,ha]
    exact hxy i
  have he (U : ASM n → ℝ) : ∑ x, U (g x) = ∑ M ∈ completions S W, U M := by
    rw [← sum_attach (completions S W) U,attach_eq_univ]
    exact e.symm.sum_comp (fun M => U M.val)
  have h := fkg (F ∘ g) (G ∘ g) (fun _ => (1:ℝ)) (fun _ => zero_le_one)
    (fun _ => hF _) (fun _ => hG _) (hu F hf) (hu G hg) (fun _ _ => le_rfl)
  have hc : Fintype.card (↥(pinned hn S W)) = #(completions S W) :=
    (Fintype.card_congr e.symm).trans (Fintype.card_coe _)
  simpa only [Function.comp_apply,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,hc,
    he F,he G,he (fun M => F M * G M)] using h

theorem pins_assoc (hn : 0 < n) (W : ASM n) (hf : IncFree S F) (hg : IncFree S G) :
    (∑ M ∈ completions S W, F M) * (∑ M ∈ completions S W, G M) ≤
      #(completions S W) * ∑ M ∈ completions S W, F M * G M := by
  obtain ⟨b,hb⟩ := (Set.finite_range F).bddBelow
  obtain ⟨c,hc⟩ := (Set.finite_range G).bddBelow
  have h := pins_nonneg hn W (F := fun M => F M - b) (G := fun M => G M - c) (S := S)
    (fun M N h => sub_le_sub (hf M N h) le_rfl) (fun M N h => sub_le_sub (hg M N h) le_rfl)
    (fun M => sub_nonneg.mpr (hb (Set.mem_range_self M)))
    (fun M => sub_nonneg.mpr (hc (Set.mem_range_self M)))
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at h
  linarith only [h]
end

end AlternatingHeight.Moves
