module

public import ASMCLT.Heat.SmoothGridPatch

@[expose] public section

noncomputable section
/-! Recording one symbol from a finite alphabet costs at most the log
of its size. The remaining entropy is the mean log size of the fiber. -/

open Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Mosaic

variable {X A : Type} [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]

def multiplicity (f : X → A) (a : A) : ℝ := Fintype.card {x // f x = a}

omit [Fintype A] [Nonempty X] [Nonempty A] in
theorem multiplicity_pos (f : X → A) (x : X) : 0 < multiplicity f (f x) := by
  have : Nonempty {y // f y = f x} := ⟨⟨x,rfl⟩⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

private theorem budget (f : X → A) :
    (𝔼 x, (Fintype.card X : ℝ) / Fintype.card A / multiplicity f (f x)) ≤ 1 := by
  let d := (Fintype.card X : ℝ) / Fintype.card A
  have hd : 0 ≤ d := by unfold d; positivity
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),one_mul,
    ← Fintype.sum_fiberwise' f (fun a => d / multiplicity f a)]
  calc
    _ ≤ ∑ _a : A, d := by
      apply sum_le_sum
      intro a _
      rw [sum_const,card_univ,nsmul_eq_mul]
      change multiplicity f a * (d / multiplicity f a) ≤ d
      by_cases h : multiplicity f a = 0
      · simpa only [h,zero_mul] using hd
      rw [mul_div_cancel₀ _ h]
    _ = _ := by unfold d; rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem record_bound (f : X → A) :
    Real.log (Fintype.card X) ≤ Real.log (Fintype.card A) +
      𝔼 x, Real.log (multiplicity f (f x)) := by
  have h (x : X) : Real.log (Fintype.card X) - Real.log (Fintype.card A) -
      Real.log (multiplicity f (f x)) ≤
      (Fintype.card X : ℝ) / Fintype.card A / multiplicity f (f x) - 1 := by
    have h₁ := multiplicity_pos f x
    rw [← Real.log_div (by positivity) (by positivity),← Real.log_div (by positivity) h₁.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have ha := expect_le_expect (s := univ) (fun x _ => h x)
  rw [expect_sub_distrib,Fintype.expect_const,expect_sub_distrib,Fintype.expect_const] at ha
  linarith only [ha,budget f]

end AlternatingHeight.Heat.Mosaic

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Mosaic
open Moves Embed

section
/-! One bit per uncovered vertex suffices to describe all tile boundaries.
Every nonzero uncovered vertex has an uncovered predecessor. -/

variable {s : ℕ} {ι : Type} {R : ι → Frame} {p q : Lattice}

structure Layout (s : ℕ) (R : ι → Frame) : Prop where
  sep : separatedFrames R
  fits : ∀ i, (R i).carrier ⊆ latticeBox s s

def grid (s : ℕ) (R : ι → Frame) : Finset Lattice :=
  (Moves.box s).filter fun p => ∀ i, p ∉ (R i).core

theorem grid_mem : p ∈ grid s R ↔ p ∈ Moves.box s ∧ ∀ i, p ∉ (R i).core :=
  mem_filter

theorem Layout.edge (h : Layout s R) (i : ι) (hp : p ∈ (R i).edge) : p ∈ grid s R := by
  obtain ⟨hb,hn⟩ := Frame.mem_edge.mp hp
  refine grid_mem.mpr ⟨box_iff.mpr (h.fits i hb),fun j => ?_⟩
  by_cases he : j = i
  · exact he.symm ▸ hn
  exact fun hc => Set.disjoint_left.mp (h.sep j i he) hc hb

theorem Layout.origin (h : Layout s R) (i : ι) : (R i).o ∈ grid s R :=
  h.edge i (Frame.mem_edge.mpr ⟨(R i).origin_mem,fun ⟨h,_⟩ => lt_irrefl _ h⟩)

def prev (s : ℕ) (R : ι → Frame) (p : Lattice) :=
  if p-ex ∈ grid s R then p-ex else p-ey

private theorem Layout.prev_mem (h : Layout s R) (hp : p ∈ grid s R) (hn : p ≠ 0) :
    prev s R p ∈ grid s R := by
  obtain ⟨hb,ho⟩ := grid_mem.mp hp
  rw [in_box] at hb
  rw [prev]
  split
  · assumption
  next hx =>
    by_cases ha : p.1 = 0
    · have hy : p.2 ≠ 0 := fun e => hn (Prod.ext ha e)
      refine grid_mem.mpr ⟨by simp only [in_box,ey,Prod.fst_sub,Prod.snd_sub]; omega,?_⟩
      intro i hi
      have he := in_box.mp (box_iff.mpr (h.fits i (R i).origin_mem))
      have := hi.1
      simp only [ey,Prod.fst_sub] at this
      omega
    have hm : p-ex ∈ Moves.box s := by simp only [in_box,ex,Prod.fst_sub,Prod.snd_sub]; omega
    obtain ⟨i,hi⟩ : ∃ i, p-ex ∈ (R i).core := by
      by_contra! hv
      exact hx (grid_mem.mpr ⟨hm,hv⟩)
    have hz : p ∉ (R i).core := ho i
    apply h.edge i
    simp only [Frame.mem_edge,Frame.mem_carrier,Frame.core,Set.mem_ofPred_eq,
      ex,ey,Prod.fst_sub,Prod.snd_sub] at hi hz ⊢
    omega

def bits (s : ℕ) (R : ι → Frame) (T : Tile s) (p : ↥(grid s R)) : Bool :=
  decide (T.valAt p = T.valAt (prev s R p))

private theorem prev_step (h : Layout s R) (hp : p ∈ grid s R) (hn : p ≠ 0) (T : Tile s) :
    T.valAt p = T.valAt (prev s R p) ∨ T.valAt p = T.valAt (prev s R p) + 1 := by
  have hb := box_iff.mp (grid_mem.mp hp).1
  have hq := box_iff.mp (grid_mem.mp (h.prev_mem hp hn)).1
  have ha := T.compat _ hb _ hq
  have hc := T.compat _ hq _ hb
  unfold prev at ha hc ⊢
  split_ifs at ha hc ⊢ <;> simp [distanceCost,ex,ey] at ha hc ⊢ <;> omega

theorem Layout.read {T U : Tile s} (h : Layout s R) (he : bits s R T = bits s R U)
    (hp : p ∈ grid s R) : T.valAt p = U.valAt p := by
  induction hx : (p.1+p.2).toNat using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : p = 0
    · subst p
      exact T.origin.trans U.origin.symm
    have hq := h.prev_mem hp hz
    have hd : ((prev s R p).1 + (prev s R p).2).toNat < n := by
      have := in_box.mp (grid_mem.mp hq).1
      unfold prev at this ⊢
      split_ifs at this ⊢ <;> simp only [ex,ey,Prod.fst_sub,Prod.snd_sub] at this ⊢ <;> omega
    have heq := ih _ hd hq rfl
    have hb := congrFun he ⟨p,hp⟩
    simp only [bits,decide_eq_decide] at hb
    have := prev_step h hp hz T
    have := prev_step h hp hz U
    omega
end

section
/-! After recording the grid, the tile interiors determine the complete
sample. This applies to any nonempty family of distinct anchored patches. -/

variable {s : ℕ} {ι X : Type} {R : ι → Frame} {p : Lattice} {T U : Tile s}

theorem Layout.read_piece (h : Layout s R) (i : ι) (T : Tile s) (hp : p ∈ (R i).carrier) :
    (piece T (R i)).valAt (p-(R i).o) = T.valAt p - T.valAt (R i).o := by
  rw [piece_read _ _ hp,(globalPatch_valid T).2 (h.fits i hp),
    (globalPatch_valid T).2 (h.fits i (R i).origin_mem)]

theorem Layout.tile_edge (h : Layout s R) (i : ι) (he : bits s R T = bits s R U) :
    Set.EqOn (piece T (R i)).valAt (piece U (R i)).valAt
      (latticeBoundary (R i).n (R i).k) := by
  intro p hp
  have hb := (R i).shift_mem hp.1
  have hd : (R i).o+p ∈ (R i).edge := by
    change (R i).o+p-(R i).o ∈ latticeBoundary (R i).n (R i).k
    rwa [add_sub_cancel_left]
  have hv := h.read_piece i T hb
  have hw := h.read_piece i U hb
  rw [add_sub_cancel_left,h.read he (h.edge i hd),h.read he (h.origin i)] at hv
  rw [add_sub_cancel_left] at hw
  exact hv.trans hw.symm

theorem Layout.injective (h : Layout s R) (he : bits s R T = bits s R U)
    (ht : ∀ i, piece T (R i) = piece U (R i)) : T = U := by
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  by_cases ho : ∀ i, p ∉ (R i).core
  · exact h.read he (grid_mem.mpr ⟨box_iff.mpr hp,ho⟩)
  push Not at ho
  obtain ⟨i,hi⟩ := ho
  have hb := (R i).core_subset hi
  have hv := h.read_piece i T hb
  rw [ht i,h.read_piece i U hb,h.read he (h.origin i)] at hv
  exact (sub_left_inj.mp hv).symm

abbrev codes (f : X → Tile s) (R : ι → Frame) (x : X) :=
  {y // (bits s R ∘ f) y = bits s R (f x)}

private def paint (h : Layout s R) (f : X → Tile s) (x : X) (y : codes f R x) (i : ι) :
    boundaryClass (piece (f x) (R i)) :=
  ⟨piece (f y.val) (R i),h.tile_edge i y.property⟩

private theorem paint_inj (h : Layout s R) {f : X → Tile s} (hf : Function.Injective f)
    (x : X) : Function.Injective (paint h f x) := by
  intro y z he
  apply Subtype.ext
  apply hf
  apply h.injective (y.property.trans z.property.symm)
  intro i
  exact congrArg (fun t : boundaryClass (piece (f x) (R i)) => t.val) (congrFun he i)
variable [Fintype ι] [Fintype X]

private theorem multiplicity_le {A : Type} (f : X → A) (x : X)
    {C : ι → Type} [∀ i, Fintype (C i)]
    (g : {y // f y = f x} → (i : ι) → C i) (hg : Function.Injective g) :
    multiplicity f (f x) ≤ ∏ i, (Fintype.card (C i) : ℝ) := by
  rw [← Nat.cast_prod]
  apply Nat.cast_le.mpr
  simpa only [Fintype.card_pi] using Fintype.card_le_of_injective g hg

theorem Layout.product_bound (h : Layout s R) {f : X → Tile s} (hf : Function.Injective f)
    (x : X) : multiplicity (bits s R ∘ f) (bits s R (f x)) ≤
      ∏ i, (classCount (piece (f x) (R i)) : ℝ) := by
  exact multiplicity_le (bits s R ∘ f) x (C := fun i => boundaryClass (piece (f x) (R i)))
    (paint h f x) (paint_inj h hf x)

theorem Layout.upper [Nonempty X] (h : Layout s R) {f : X → Tile s}
    (hf : Function.Injective f) :
    Real.log (Fintype.card X) ≤
      (∑ i, 𝔼 x : X, Real.log (classCount (piece (f x) (R i)))) + #(grid s R) := by
  refine (record_bound (bits s R ∘ f)).trans ?_
  rw [add_comm,← expect_sum_comm]
  refine add_le_add (expect_le_expect fun x _ => ?_) ?_
  · rw [← Real.log_prod (fun i _ => (Nat.cast_pos.mpr (classCount_pos _) : (0:ℝ) <
        classCount (piece (f x) (R i))).ne')]
    exact Real.log_le_log (multiplicity_pos _ x) (h.product_bound hf x)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
end

section
/-! Exact count of grid vertices in a family of square tiles. -/

variable {s k d : ℕ} {ι : Type} {a : ι → Lattice} {p q : Lattice}

def squares (k : ℕ) (a : ι → Lattice) (i : ι) : Frame := ⟨a i,k,k⟩

theorem region_core (i : ι) : p ∈ region k (a i) ↔ p ∈ (squares k a i).core := by
  simp only [mem_region,Moves.interior,Prod.fst_sub,Prod.snd_sub,Frame.core,
    Set.mem_ofPred_eq,squares]
  omega

theorem region_size (p : Lattice) (k : ℕ) : #(region k p) = (k-1)^2 := by
  rw [region,card_image_of_injective _ (add_right_injective p),sites,
    card_Icc_prod,Int.card_Icc,sq]
  congr 1 <;> dsimp only <;> omega

theorem box_size (s : ℕ) : #(Moves.box s) = (s+1)^2 := by
  rw [Moves.box,card_Icc_prod,Int.card_Icc,sq]
  congr 1

variable [Fintype ι]

theorem Layout.grid_size (h : Layout s (squares k a)) :
    #(grid s (squares k a)) + Fintype.card ι * (k-1)^2 = (s+1)^2 := by
  let C (i : ι) := region k (a i)
  have hc : univ.biUnion C ⊆ Moves.box s := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact box_iff.mpr (h.fits i ((squares k a i).core_subset ((region_core i).mp hi)))
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint C := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (h.sep i j hn) ((region_core i).mp hi)
      ((squares k a j).core_subset ((region_core j).mp hj))
  have he : grid s (squares k a) = Moves.box s \ univ.biUnion C := by
    ext p
    simp only [grid_mem,mem_sdiff,mem_biUnion,mem_univ,true_and,not_exists,C,region_core]
  rw [he,← box_size,← card_sdiff_add_card_eq_card hc]
  congr 1
  rw [card_biUnion hd]
  simp only [C,region_size,sum_const,card_univ,smul_eq_mul]

theorem Layout.grid_real (h : Layout s (squares k a)) (hk : 0 < k) :
    (#(grid s (squares k a)):ℝ) + Fintype.card ι * ((k:ℝ)-1)^2 = ((s:ℝ)+1)^2 := by
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) h.grid_size
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_sub hk] using hc

def index (i : Fin d × Fin d) : Lattice := (i.1.val,i.2.val)

def aligned (k d : ℕ) (i : Fin d × Fin d) : Lattice := k • index i

theorem aligned_layout (k d : ℕ) : Layout (k*d) (squares k (aligned k d)) := by
  constructor
  · intro i j hn
    apply separated (le_refl k) (index i) (index j)
    intro e
    apply hn
    simpa [index,Prod.ext_iff,Fin.ext_iff] using e
  intro i p hp
  have hx := Nat.mul_le_mul_left k i.1.isLt
  have hy := Nat.mul_le_mul_left k i.2.isLt
  rw [Nat.mul_succ] at hx hy
  rw [Frame.mem_carrier] at hp
  simp [squares,aligned,index] at hp
  rw [box_membership,Nat.cast_mul]
  have hx' : (k:ℤ) * i.1.val + k ≤ k * (d:ℤ) := by exact_mod_cast hx
  have hy' : (k:ℤ) * i.2.val + k ≤ k * (d:ℤ) := by exact_mod_cast hy
  have : (0:ℤ) ≤ k * (i.1.val:ℤ) := by positivity
  have : (0:ℤ) ≤ k * (i.2.val:ℤ) := by positivity
  omega

theorem aligned_area (hk : 0 < k) (hd : 0 < d) :
    (#(grid (k*d) (squares k (aligned k d))):ℝ) ≤ 4*k*(d:ℝ)^2 := by
  have he := (aligned_layout k d).grid_real hk
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at he
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hn := mul_le_mul_of_nonneg_left hd' (by positivity : (0:ℝ) ≤ k * (d:ℝ))
  nlinarith only [he,hn,hd']
end

end AlternatingHeight.Heat.Mosaic

end

noncomputable section
/-! All offsets of the mesh together use each possible tile origin once. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Mosaic
open Embed Moves SmoothGrid

variable {s k : ℕ} {a p q : Lattice}

def residue (k : ℕ) (p : Lattice) : Lattice := (p.1 % k,p.2 % k)

def group (s k : ℕ) (a : Lattice) :=
  (Moves.box (s-k)).filter fun p => residue k p = a

def frames (s k : ℕ) (a : Lattice) := squares k (fun p : ↥(group s k a) => p.val)

theorem residue_mem (hk : 0 < k) (p : Lattice) : residue k p ∈ cells k := by
  have hv : (0:ℤ) < k := by exact_mod_cast hk
  exact mem_cells.mpr ⟨Int.emod_nonneg _ hv.ne',Int.emod_lt_of_pos _ hv,
    Int.emod_nonneg _ hv.ne',Int.emod_lt_of_pos _ hv⟩

theorem sum_offsets {B : Type} [AddCommMonoid B] (s : ℕ) (hk : 0 < k) (f : Lattice → B) :
    ∑ a ∈ cells k, ∑ p ∈ group s k a, f p = ∑ p ∈ Moves.box (s-k), f p :=
  sum_fiberwise_of_maps_to (fun p _ => residue_mem hk p) f

private theorem unique_origin {x y z : ℤ} (he : x % k = y % k)
    (hx : x < z) (hx' : z < x+k) (hy : y ≤ z) (hy' : z ≤ y+k) : x = y := by
  have hd : x / k = y / k := by
    have h₁ := Int.emod_add_mul_ediv x k
    have h₂ := Int.emod_add_mul_ediv y k
    rcases lt_trichotomy (x/k) (y/k) with h|h|h
    · have := mul_le_mul_of_nonneg_left (show x/k+1 ≤ y/k by omega) (Int.natCast_nonneg k)
      rw [mul_add,mul_one] at this
      omega
    · exact h
    have := mul_le_mul_of_nonneg_left (show y/k+1 ≤ x/k by omega) (Int.natCast_nonneg k)
    rw [mul_add,mul_one] at this
    omega
  rw [← Int.emod_add_mul_ediv x k,he,hd,Int.emod_add_mul_ediv]

theorem offset_layout (h : k ≤ s) (a : Lattice) : Layout s (frames s k a) := by
  constructor
  · intro i j hn
    apply Set.disjoint_left.mpr
    intro p hi hj
    have he := (mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm
    have ht := Frame.mem_carrier.mp hj
    exact hn (Subtype.ext (Prod.ext
      (unique_origin (x := i.val.1) (y := j.val.1) (z := p.1) (k := k) (congrArg Prod.fst he) hi.1 hi.2.1 ht.1 ht.2.1)
      (unique_origin (x := i.val.2) (y := j.val.2) (z := p.2) (k := k) (congrArg Prod.snd he) hi.2.2.1 hi.2.2.2 ht.2.2.1 ht.2.2.2)))
  intro i p hp
  have := in_box.mp (mem_filter.mp i.property).1
  simp only [Frame.mem_carrier,frames,squares] at hp
  rw [box_membership]
  omega

theorem sum_grid (hk : 0 < k) (h : k ≤ s) :
    (∑ a ∈ cells k, (#(grid s (frames s k a)):ℝ)) =
      (k:ℝ)^2 * (s+1:ℝ)^2 - ((s:ℝ)-k+1)^2 * ((k:ℝ)-1)^2 := by
  have hc : (∑ a ∈ cells k, (#(group s k a):ℝ)) = ((s:ℝ)-k+1)^2 := by
    have hh := sum_offsets s hk (fun _ => (1:ℝ))
    simpa only [sum_const,nsmul_eq_mul,mul_one,box_size,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one,Nat.cast_sub h] using hh
  have hg := sum_congr (s₁ := cells k) rfl fun a _ => (offset_layout h a).grid_real hk
  simp only [Fintype.card_coe,sum_add_distrib,← sum_mul,hc,sum_const,nsmul_eq_mul,
    cells_card,Nat.cast_pow] at hg
  exact eq_sub_of_add_eq hg

private theorem area_ineq {s k : ℝ} (hk : 1 ≤ k) (h : k ≤ s) :
    k^2 * (s+1)^2 - (s-k+1)^2 * (k-1)^2 ≤ 4*s*k*(s+k^2) := by
  have hs : 1 ≤ s := hk.trans h
  let x := k*(s+1)
  let y := (s-k+1)*(k-1)
  have hd : x-y ≤ s+k^2 := by unfold x y; linarith only [hk]
  have hn : 0 ≤ x+y := by
    have := sub_nonneg.mpr h
    have := sub_nonneg.mpr hk
    unfold x y
    positivity
  have hu : x+y ≤ 4*s*k := by unfold x y; nlinarith only [hk,h]
  calc
    _ = (x+y)*(x-y) := by unfold x y; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd hn).trans (mul_le_mul_of_nonneg_right hu (by positivity))

theorem grid_bound (hk : 0 < k) (h : k ≤ s) :
    (∑ a ∈ cells k, (#(grid s (frames s k a)):ℝ)) ≤
      4*(s:ℝ)*k*(s+(k:ℝ)^2) := by
  rw [sum_grid hk h]
  exact area_ineq (by exact_mod_cast hk) (by exact_mod_cast h)

end AlternatingHeight.Heat.Mosaic

end

noncomputable section
/-! For periodic heights every tile has the same law by stationarity.
The grid overhead per unit area is at most four divided by the tile side. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Mosaic
open Embed Entropy

variable {N k d : ℕ} {v : Lattice} {ι : Type} {a : ι → Lattice}

theorem Layout.periodic_piece (h : Layout N (squares k a)) (u : Period N v) (i : ι) :
    piece u.square (squares k a i) = sample k (Period.shift (a i) u) := by
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have hb := (squares k a i).shift_mem hp
  have he := h.read_piece i u.square hb
  rw [add_sub_cancel_left,u.square_read _ (h.fits i hb),
    u.square_read _ (h.fits i (squares k a i).origin_mem)] at he
  exact he.trans (sample_read (r := k) (Period.shift (a i) u) (box_iff.mpr hp)).symm

theorem periodic_sum [NeZero (k*d)] [Nonempty (Period (k*d) v)]
    (hk : 0 < k) (hd : 0 < d) :
    Real.log (Fintype.card (Period (k*d) v)) ≤
      (d:ℝ)^2 * (𝔼 u : Period (k*d) v, logCount (sample k u)) + 4*k*(d:ℝ)^2 := by
  let H := aligned_layout k d
  refine (H.upper (Period.square_injective (k := v) (by positivity))).trans
    (add_le_add ?_ (aligned_area hk hd))
  have he (i : Fin d × Fin d) :
      (𝔼 u : Period (k*d) v, Real.log (classCount (piece u.square
        (squares k (aligned k d) i)))) = 𝔼 u : Period (k*d) v, logCount (sample k u) := by
    rw [← Period.stationary (aligned k d i) (fun u : Period (k*d) v => logCount (sample k u))]
    exact expect_congr rfl fun u _ => congrArg logCount (H.periodic_piece u i)
  simp only [he,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,sq,le_refl]

theorem periodic_upper [NeZero N] [Nonempty (Period N v)] (hk : 0 < k) (hd : k ∣ N) :
    Real.log (Fintype.card (Period N v)) ≤
      ((N:ℝ)/k)^2 * (𝔼 u : Period N v, logCount (sample k u)) + 4*(N:ℝ)^2/k := by
  obtain ⟨d,rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => NeZero.ne (k*d) (by rw [h,mul_zero]))
  refine (periodic_sum hk hd).trans_eq ?_
  rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  congr 1
  field_simp

end AlternatingHeight.Heat.Mosaic

end

noncomputable section
/-! Lower bounds on the entropy sum from disjoint square tiles. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Mosaic Embed Entropy

variable {s k d : ℕ} {w : Lattice → ℝ}

private theorem layout (hd : k*d ≤ s) : Layout s (squares k (aligned k d)) := by
  refine ⟨(aligned_layout k d).sep, fun i p hp => ?_⟩
  have := box_membership.mp ((aligned_layout k d).fits i hp)
  exact box_membership.mpr (by omega)

private theorem cell_fit (hd : k*d ≤ s) (i : Fin d × Fin d)
    (p : Lattice) (hp : p ∈ cells k) : aligned k d i + p ∈ cells s := by
  have h := mem_cells.mp hp
  have hf (q : Lattice) (hq : q ∈ latticeBox k k) : aligned k d i + q ∈ latticeBox s s :=
    (layout hd).fits i ((squares k (aligned k d) i).shift_mem hq)
  have ha := box_membership.mp (hf p (box_membership.mpr (by omega)))
  have hb := box_membership.mp (hf (p.1+1,p.2+1) (box_membership.mpr (by omega)))
  simp only [mem_cells,Prod.fst_add,Prod.snd_add] at ha hb ⊢
  omega

private theorem cell_inj (hk : 0 < k) :
    Set.InjOn (fun x : (Fin d × Fin d) × Lattice => aligned k d x.1 + x.2)
      (↑((univ : Finset (Fin d × Fin d)) ×ˢ cells k)) := by
  have h (p : Lattice) (hp : p ∈ cells k) (i : Fin d × Fin d) :
      ((aligned k d i + p).1 / (k:ℤ), (aligned k d i + p).2 / (k:ℤ)) = index i := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_cells.mp hp
    rw [add_comm]
    simp only [aligned,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul,
      Int.add_mul_ediv_left _ _ (Int.natCast_pos.mpr hk).ne',Int.ediv_eq_zero_of_lt h₁ h₂,
      Int.ediv_eq_zero_of_lt h₃ h₄,zero_add]
  rintro ⟨i,p⟩ hp ⟨j,q⟩ hq he
  change aligned k d i + p = aligned k d j + q at he
  have hi := h p (mem_product.mp hp).2 i
  rw [he,h q (mem_product.mp hq).2 j] at hi
  have hj : j = i := by simpa [index,Prod.ext_iff,Fin.ext_iff] using hi
  subst j
  rw [add_left_cancel he]

theorem aligned_sum (hw : Valid Set.univ w) (hk : 0 < k) (hd : k*d ≤ s) (he : s ≤ k*d + k) :
    ∑ p ∈ cells s, entropy (grad w p) ≤
      (∑ i, ∑ p ∈ cells k, entropy (grad w (aligned k d i + p))) + 2*s*k := by
  have hu := partial_sum _ _ (cell_inj (d := d) hk)
    (fun x hx => cell_fit hd x.1 x.2 (mem_product.mp hx).2)
    (fun p _ => (entropy_range hw p).2)
  rw [sum_product,card_product,card_univ,cells_card,Fintype.card_prod,Fintype.card_fin] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  rw [show d*d*k^2 = (k*d)^2 by ring,Nat.cast_pow]
  exact strip_area hd he

theorem grid_sum (hw : Valid Set.univ w) (hk : 0 < k) (T : Tile s) {c : ℝ}
    (hl : ∀ B : Frame, B.n = k → B.k = k → B.carrier ⊆ latticeBox s s →
      ∑ p ∈ cells k, entropy (grad w (B.o + p)) ≤ Real.log (classCount (piece T B)) + c) :
    ∑ p ∈ cells s, entropy (grad w p) ≤
      logCount T + (↑(s/k):ℝ)^2 * c + 2*s*k := by
  have hd : k * (s/k) ≤ s := Nat.mul_div_le _ _
  have he : s ≤ k * (s/k) + k := by
    have := Nat.mod_add_div s k
    have := Nat.mod_lt s hk
    omega
  refine (aligned_sum hw hk hd he).trans (add_le_add ?_ le_rfl)
  let B := squares k (aligned k (s/k))
  have hsum := sum_le_sum (s := univ) (fun i _ => hl (B i) rfl rfl ((layout hd).fits i))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,← sq] at hsum
  exact hsum.trans (add_le_add (frames_log_count T (layout hd).sep (layout hd).fits) le_rfl)

end AlternatingHeight.Heat.SmoothGrid
