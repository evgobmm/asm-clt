module

public import ASMCLT.Heat.CompareMean
public import ASMCLT.Heat.ConcentrateMax
public import ASMCLT.Heat.Mesh
public import Mathlib.Tactic.LinearCombination
public import ASMCLT.Heat.Resolvent
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Atoms.Finite

@[expose] public section

noncomputable section
/-! Stationarity charges every discrepancy to the drift of the maximum.
The board used to realize the maximum can depend on the state. -/

open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

open Law Moves Contour Sweep
variable {n L : ℕ} {S : Finset Lattice} {W V : ASM n} {p : Lattice} {k : ℤ}

abbrev Pair (S : Finset Lattice) (W V : ASM n) := Board S W × Board S V

def errorAt (k : ℤ) (x : Pair S W V) (p : Lattice) :=
  Bad k (x.1.val,x.2.val) p

theorem errorAt.miss {x : Pair S W V} {M : ASM n} (h : errorAt k x p)
    (hm : Joins k x M) (hp : p ∈ sites n) (hu : p ∈ S) : Miss k x M p := by
  have e (d : Lattice) (hd : UnitDir d) : table M (p+d) + 0 = highest k x (p+d) := by
    rw [add_zero]
    obtain ⟨a,b,c,d'⟩ := neighbors hp
    apply hm
    · rcases hd with rfl | rfl | rfl | rfl <;> simp [←sub_eq_add_neg, a,b,c,d']
    · rcases hd with rfl | rfl | rfl | rfl <;> simp [ClockNear,hu,←sub_eq_add_neg]
  have ht := Bad.noncommute (s := 0) (A := M) h hp hu
    ((add_zero _).trans (hm p (Moves.subset hp) (.inl hu))) e S S
  rw [add_zero] at ht
  exact ht.ne

def tested (S : Finset Lattice) (w : Lattice → ℝ) (M : ASM n) :=
  ∑ p ∈ S, w p * (table M p : ℝ)

def pairTest (w : Lattice → ℝ) (k : ℤ) (x : Pair S W V) :=
  ∑ p ∈ S, w p * (highest k x p : ℝ)

def generator (S : Finset Lattice) (L : ℕ) (w : Lattice → ℝ) (M : ASM n) :=
  drift weight (tick (S := S) (L := L)) (tested S w) M

theorem Joins.excess_sum {M : ASM n} {x : Pair S W V} (h : Joins k x M)
    (hs : S ⊆ sites n) (L : ℕ) (w : Lattice → ℝ) :
    (∑ p ∈ S, w p * ∑ i : Bell S L, weight i * excess k x M i p) =
      generator S L w M -
      drift weight (simultaneous (S := S) (L := L)) (pairTest w k) x := by
  have e : tested S w M = pairTest w k x := by
    apply sum_congr rfl
    intro p hp
    rw [h p (Moves.subset (hs hp)) (.inl hp)]
  simp only [generator,drift,e,←sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_right]
  simp only [tested,pairTest,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  unfold excess
  ring

theorem Joins.charge {M : ASM n} {x : Pair S W V} (h : Joins k x M)
    (hs : S ⊆ sites n) (hl : 2 ≤ L) {w : Lattice → ℝ} (hw : 0 ≤ w) :
    (∑ p ∈ S, if errorAt k x p then w p else 0) ≤
      2 * (generator S L w M -
      drift weight (simultaneous (S := S) (L := L)) (pairTest w k) x) := by
  rw [← h.excess_sum hs,mul_sum]
  apply sum_le_sum
  intro p hp
  have ht := mul_le_mul_of_nonneg_left
    (h.rate_miss hl ⟨p,hp⟩ (Moves.subset (hs hp))) (hw p)
  by_cases he : errorAt k x p
  · rw [ite_eq_left he]
    rw [ite_eq_left (he.miss h (hs hp) hp)] at ht
    linarith
  rw [ite_eq_right he]
  have hn : 0 ≤ w p := hw p
  split at ht <;> linarith

def defectAt (K : Finset ℤ) (x : Pair S W V) (p : Lattice) := ∃ k ∈ K, errorAt k x p

theorem Paired.defect_le (π : Paired S L W V) (hs : S ⊆ sites n) (hl : 2 ≤ L)
    {w : Lattice → ℝ} (hw : 0 ≤ w) (K : Finset ℤ) (A : ℤ → Pair S W V → ASM n)
    (ha : ∀ k ∈ K, ∀ x, Joins k x (A k x)) :
    π.avg (fun x => ∑ p ∈ S, if defectAt K x p then w p else 0) ≤
      2 * ∑ k ∈ K, π.avg (fun x => generator S L w (A k x)) := by
  let F (k : ℤ) (x : Pair S W V) := ∑ p ∈ S, if errorAt k x p then w p else 0
  refine le_trans (b := π.avg (∑ k ∈ K, F k)) (π.mono ?_) ?_
  · intro x
    rw [Finset.sum_apply]
    unfold F
    rw [sum_comm]
    apply sum_le_sum
    intro p _
    have h₀ (k : ℤ) (_ : k ∈ K) :
        (0:ℝ) ≤ if errorAt k x p then w p else 0 := by split; exact hw p; exact le_rfl
    split
    · next hd =>
      obtain ⟨k,hk,he⟩ := hd
      simpa only [ite_eq_left he] using single_le_sum h₀ hk
    · exact sum_nonneg h₀
  rw [map_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  let G (x : Pair S W V) := generator S L w (A k x)
  let D : Pair S W V → ℝ := drift weight (simultaneous (S := S) (L := L)) (pairTest w k)
  have h : F k ≤ (2:ℝ) • (G - D) := fun x => (ha k hk x).charge hs hl hw
  have he : π.avg D = 0 := π.stationary _
  simpa only [map_smul,map_sub,he,sub_zero,smul_eq_mul] using π.mono h

end AlternatingHeight.Heat

end

noncomputable section
/-! A periodic sample with slopes separated from 0 and 1 is unlikely to
supply a low perimeter cone, uniformly over centers and periods. -/

open ASM.Paper.Surface Finset Filter
open scoped BigOperators Classical Topology

namespace AlternatingHeight.Heat
open Moves Sweep

variable {N l R r : ℕ} {k c q : Lattice} {σ δ : ℝ}

namespace Period

def Margin (N : ℕ) (k : Lattice) (σ : ℝ) : Prop :=
  (k.1:ℝ)/N ∈ Set.Icc σ (1-σ) ∧ (k.2:ℝ)/N ∈ Set.Icc σ (1-σ)

def Low (u : Period N k) (c : Lattice) (R r : ℕ) : Prop :=
  ∃ q ∈ Sweep.square c R, ¬Inside c R q ∧
    2*(u.H q - u.H c) - (q.1-c.1) - (q.2-c.2) + tax q c ≤ 8*r

private theorem axis_margin {a : ℝ} (ha : a ∈ Set.Icc σ (1-σ)) (x : ℝ) :
    2*σ*|x| ≤ 2*(a*x) - x + |x| := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [mul_le_mul_of_nonneg_right ha.1 hx]
  rw [abs_of_nonpos hx]
  linarith [mul_le_mul_of_nonpos_right ha.2 hx]

variable [NeZero N] [Nonempty (Period N k)]

theorem Margin.cone (hk : Margin N k σ) (q c : Lattice) :
    2*σ*tax q c ≤ 2*(mean N k q - mean N k c) -
      ((q.1:ℝ)-c.1) - ((q.2:ℝ)-c.2) + tax q c := by
  rw [mean_plane,mean_plane,tax]
  push_cast
  linarith [axis_margin hk.1 ((q.1:ℝ)-c.1),axis_margin hk.2 ((q.2:ℝ)-c.2)]

def start (c : Lattice) (R : ℕ) : Lattice := (c.1-R,c.2-R)

private theorem local_mem (hq : q ∈ Sweep.square c R) :
    q - start c R ∈ Moves.box (2*R) := by
  simp only [mem_square, abs_le] at hq
  simp only [in_box,start,Prod.fst_sub,Prod.snd_sub]
  omega

omit [Nonempty (Period N k)] in
private theorem local_dev (a : Lattice) (u : Period N k) (q : Lattice) :
    dev (q-a) (shift a u) = dev q u - dev a u := by
  have hm := mean_add N k a (q-a)
  rw [add_sub_cancel] at hm
  rw [dev,dev,dev,shift_H,add_sub_cancel,Int.cast_sub,hm]
  ring

theorem not_low (hσ : 0 < σ) (hk : Margin N k σ) (hr : 8*(r:ℝ) < σ*R)
    {u : Period N k} (hu : Near (2*R) (σ/8) (shift (start c R) u)) :
    ¬ Low u c R r := by
  rintro ⟨q,hq,hn,hl⟩
  have hb : (R:ℝ) ≤ tax q c := by
    have := abs_nonneg (q.1-c.1)
    have := abs_nonneg (q.2-c.2)
    unfold Inside at hn
    exact_mod_cast (show (R:ℤ) ≤ tax q c by unfold tax; omega)
  have hq' := hu _ (local_mem hq)
  have hc' := hu _ (local_mem (show c ∈ Sweep.square c R by simp [mem_square]))
  rw [local_dev,abs_le, Nat.cast_mul,Nat.cast_ofNat] at hq' hc'
  have hl' : 2*((u.H q:ℝ)-u.H c) - ((q.1:ℝ)-c.1) - ((q.2:ℝ)-c.2) + tax q c ≤
      8*(r:ℝ) := by exact_mod_cast hl
  unfold dev at hq' hc'
  linarith only [hr,hl',hq'.1,hc'.2,hk.cone q c,mul_le_mul_of_nonneg_left hb hσ.le]

theorem low_le (c : Lattice) (hσ : 0 < σ) (hk : Margin N k σ) (hr : 8*(r:ℝ) < σ*R) :
    (𝔼 u : Period N k, if Low u c R r then (1:ℝ) else 0) ≤
      𝔼 u : Period N k, if Near (2*R) (σ/8) u then (0:ℝ) else 1 := by
  rw [← stationary (start c R)
    (fun u : Period N k => if Near (2*R) (σ/8) u then (0:ℝ) else 1)]
  apply expect_le_expect
  intro u _
  by_cases hu : Near (2*R) (σ/8) (shift (start c R) u)
  · simp [hu,not_low hσ hk hr hu]
  simp only [ite_eq_right hu]
  split <;> norm_num

theorem low_eventually (r : ℕ) (hσ : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)],
      Margin N k σ → ∀ c, (𝔼 u : Period N k, if Low u c R r then (1:ℝ) else 0) ≤ δ := by
  have h : Tendsto (fun R : ℕ => 2*R) atTop atTop :=
    tendsto_atTop_mono (fun R => show R ≤ 2*R by omega) tendsto_id
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (8*(r:ℝ))).eventually_lt_const hσ,
    h.eventually (near_eventually (by positivity : 0 < σ/8) hd)] with R hR hr h' N i k j hk c
  exact (low_le c hσ hk ((div_lt_iff₀ (by positivity : 0 < (R:ℝ))).mp hr)).trans (h' N k)

end Period

namespace Embed

theorem low_sample (u : Period N k) (hs : Sweep.square c R ⊆ Moves.box l)
    (h : Low (board (sample l u)) (corner l + c) R r) : Period.Low u c R r := by
  obtain ⟨z,hz,hn,hl⟩ := h
  obtain ⟨q,rfl⟩ : ∃ q, z = corner l + q := ⟨z - corner l, by abel⟩
  have hq : q ∈ Sweep.square c R := by simpa [mem_square] using hz
  refine ⟨q,hq,by simpa [Inside] using hn,?_⟩
  have hc := hs (show c ∈ Sweep.square c R by simp [mem_square])
  rw [signed,signed,board_read _ (hs hq),board_read _ hc,sample_read u (hs hq),
    sample_read u hc] at hl
  simp only [tax,Prod.fst_add,Prod.snd_add,add_sub_add_left_eq_sub] at hl ⊢
  omega

variable [NeZero N]

theorem low_le (hs : Sweep.square c R ⊆ Moves.box l) :
    (𝔼 u : Period N k, if Low (board (sample l u)) (corner l + c) R r then (1:ℝ) else 0) ≤
      𝔼 u : Period N k, if Period.Low u c R r then (1:ℝ) else 0 := by
  apply expect_le_expect
  intro u _
  split
  · rename_i h
    simp [low_sample u hs h]
  split <;> norm_num

theorem low_coupled {L : ℕ} {T : Tile l} (π : ∀ u : Period N k, Coupling T L u)
    (hl : l ≤ N) (hs : Sweep.square c R ⊆ Moves.box l) :
    (𝔼 u, (π u).avg (fun x => if Low x.2.val (corner l + c) R r then (1:ℝ) else 0)) ≤
      𝔼 u : Period N k, if Period.Low u c R r then (1:ℝ) else 0 := by
  rw [second π hl (fun J => if Low J (corner l + c) R r then (1:ℝ) else 0)]
  exact low_le hs

/-- Uniformly over torus windings with a given slope margin, any coupled
square and any center whose perimeter fits inside the square. -/
theorem low_eventually (r : ℕ) (hσ : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)],
      Period.Margin N k σ → ∀ l ≤ N, ∀ c, Sweep.square c R ⊆ Moves.box l →
      ∀ {L : ℕ} {T : Tile l} (π : ∀ u : Period N k, Coupling T L u),
        (𝔼 u, (π u).avg (fun x => if Low x.2.val (corner l + c) R r then (1:ℝ) else 0)) ≤ δ := by
  filter_upwards [Period.low_eventually r hσ hd] with R h N i k j hk l hl c hs L T π
  exact (low_coupled π hl hs).trans (h N k hk c)

end Embed
end AlternatingHeight.Heat

end

noncomputable section
/-! Summation by parts for a spatially weighted count of flat roots.
Only cells incident to the support contribute to the bound. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {K : ℝ}

private theorem weighted_roots (M : ASM n) (G : Lattice → ℝ) (hS : S ⊆ sites n)
    (hz : ∀ p ∈ Moves.box n, p ∉ S → G p = 0) :
    (∑ p ∈ S, G p * flux (fun _ => 1) M p) =
      ∑ t ∈ range n ×ˢ range n, (G (Moves.node 0 t) * B M (Moves.node 0 t) -
        G (Moves.node 1 t) * A M (Moves.node 1 t)) := by
  have ht (d : ℕ) (hd : d ≤ 1) (f : Lattice → ℤ) :
      (∑ p ∈ S, G p * f p) =
      ∑ t ∈ range n ×ˢ range n, G (Moves.node d t) * f (Moves.node d t) := by
    have hi : Function.Injective (Moves.node d) := fun u v h => by
      simpa [Moves.node,Prod.ext_iff] using h
    rw [← sum_image hi.injOn (f := fun p => G p * f p)]
    change _ = ∑ p ∈ grid n d, _
    apply sum_subset
    · exact fun p hp => grid_mem.mpr (by have := interior.mp (hS hp); omega)
    intro p hp hn
    rw [hz p (in_box.mpr (by have := grid_mem.mp hp; omega)) hn,zero_mul]
  rw [sum_sub_distrib,← ht 0 (by decide) (B M),← ht 1 le_rfl (A M),← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases a : backFlat M p <;> by_cases b : frontFlat M p <;>
    simp [Moves.flux,Rise,Fall,A,B,a,b,hS hp]

private def bindCost (S : Finset Lattice) (K : ℝ) (p : Lattice) := if p ∈ S then K else 0

private theorem sum_bindCost (n : ℕ) (f : ℕ × ℕ → Lattice)
    (hi : Function.Injective f) (hk : 0 ≤ K) :
    ∑ t ∈ range n ×ˢ range n, bindCost S K (f t) ≤ K * #S := by
  rw [← sum_image hi.injOn (f := bindCost S K)]
  unfold bindCost
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ hk
  exact_mod_cast card_le_card (fun p hp => (mem_filter.mp hp).2)

theorem cell_bound (M : ASM n) (G : Lattice → ℝ) (hS : S ⊆ sites n)
    (hz : ∀ p ∈ Moves.box n, p ∉ S → G p = 0) (hk : 0 ≤ K)
    (hL : ∀ p ∈ Moves.box n, ∀ q ∈ Moves.box n, |p.1-q.1| + |p.2-q.2| = 1 →
      |G p - G q| ≤ K) :
    |∑ p ∈ S, G p * flux (fun _ => 1) M p| ≤ 6 * K * #S := by
  let d (i j : ℕ) : ℝ := (H M (i+1) j : ℝ) - H M i j
  let F (i j : ℕ) := G (i,j) * d i j
  let R := range n ×ˢ range n
  let nw := Moves.node 0
  let se := Moves.node 1
  let ne (t : ℕ × ℕ) := nw t + ey
  let c := bindCost S K
  have hz' : ∑ t ∈ R, (F t.1 (t.2+1) - F t.1 t.2) = 0 := by
    rw [sum_product]
    apply sum_eq_zero
    intro i hi
    rw [sum_range_sub (F i)]
    have := mem_range.mp hi
    simp [F,hz ((i:ℤ),n) (in_box.mpr (by dsimp;omega))
      (fun h => by have := interior.mp (hS h);dsimp at this;omega),
      hz ((i:ℤ),0) (in_box.mpr (by dsimp;omega))
      (fun h => by have := interior.mp (hS h);dsimp at this;omega)]
  have hd (i j : ℕ) : |d i j| ≤ 1 := by
    have hh := steps M (i,j)
    simp only [ex,Prod.mk_add_mk,add_zero] at hh
    unfold d
    rw [← Int.cast_sub,← Int.cast_abs]
    rw [← Int.cast_one (R := ℝ),Int.cast_le]
    simp only [abs_le,H,Nat.cast_add,Nat.cast_one]
    omega
  have cost (p q : Lattice) (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
      (ht : |G p-G q| ≤ K) : |G p-G q| ≤ c p+c q := by
    by_cases a : p ∈ S <;> by_cases b : q ∈ S <;>
      simp [c,bindCost,a,b] <;> first | linarith | simp [hz p hp a,hz q hq b]
  rw [weighted_roots M G hS hz,← sub_zero (∑ _t ∈ _, _),← hz',← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ t ∈ R, ((c (nw t)+c (ne t)) +
      ((c (nw t)+c (ne t)) + (c (ne t)+c (se t)))))
  · apply sum_le_sum
    rintro ⟨i,j⟩ ht
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    have := mem_range.mp hi
    have := mem_range.mp hj
    have h₀ : nw (i,j) ∈ Moves.box n := by simp [nw,Moves.node,in_box]; omega
    have h₁ : ne (i,j) ∈ Moves.box n := by simp [ne,nw,Moves.node,in_box,ey]; omega
    have h₂ : se (i,j) ∈ Moves.box n := by simp [se,Moves.node,in_box]; omega
    have a := cost _ _ h₀ h₁ (hL _ h₀ _ h₁ (by simp [ne,ey]))
    have b := cost _ _ h₁ h₂ (hL _ h₁ _ h₂ (by simp [ne,nw,se,Moves.node,ey]))
    have dz := (abs_sub_le _ (G (ne (i,j))) _).trans (add_le_add a b)
    have he : (B M (nw (i,j)) : ℝ) - A M (se (i,j)) = d i (j+1) - d i j := by
      rw [← Int.cast_sub,show B M (nw (i,j)) - A M (se (i,j)) = _ from cell M i j]
      unfold d
      push_cast
      ring
    change |G (nw (i,j)) * B M (nw (i,j)) - G (se (i,j)) * A M (se (i,j)) -
      (F i (j+1) - F i j)| ≤ _
    have hA : |(A M (se (i,j)) : ℝ)| ≤ 1 := by unfold A; split <;> simp
    have hF : F i (j+1) = G (ne (i,j)) * d i (j+1) := by simp [F,ne,nw,Moves.node,ey]
    rw [hF,show F i j = G (nw (i,j)) * d i j from rfl]
    apply le_trans (b := |(G (nw (i,j))-G (ne (i,j))) * d i (j+1) +
      (G (nw (i,j))-G (se (i,j))) * A M (se (i,j))|)
    · apply le_of_eq
      congr 1
      linear_combination G (nw (i,j)) * he
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hd i (j+1))).trans a)
      ((mul_le_of_le_one_right (abs_nonneg _) hA).trans dz)
  have hi (d : ℕ) : Function.Injective (Moves.node d) := fun u v h => by
    simpa [Moves.node,Prod.ext_iff] using h
  have hne : Function.Injective ne := fun _ _ h => hi 0 (add_right_cancel h)
  simp only [sum_add_distrib]
  have a := sum_bindCost (S := S) n nw (hi 0) hk
  have b := sum_bindCost (S := S) n ne hne hk
  have e := sum_bindCost (S := S) n se (hi 1) hk
  unfold c R
  linarith only [a,b,e]

end AlternatingHeight.Heat

end

noncomputable section
/-! The edges are precisely the nontrivial chain intervals. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

variable {V : Type} [DistribLattice V]

structure Rank (V : Type) [DistribLattice V] where
  val : V → ℝ
  mono : StrictMono val
  modular : ∀ x y, val (x ⊔ y) + val (x ⊓ y) = val x + val y
  step : ∀ {x y}, x ⋖ y → val y - val x = 1
  copies : V → V → ℝ
  copies_pos : ∀ x y, 0 < copies x y
  arm : ∀ {x y v w}, ChainBetween x y → ChainBetween v w →
    y ≤ x ⊔ w → y ⊓ v ≤ x → copies v w ≤ copies x y

abbrev Edge (V : Type) [DistribLattice V] := {p : V × V // ChainBetween p.1 p.2}

namespace Edge

def lo (e : Edge V) := e.val.1
def hi (e : Edge V) := e.val.2

theorem chain (e : Edge V) : ChainBetween e.lo e.hi := e.property

theorem lt (e : Edge V) : e.lo < e.hi := e.chain.1

@[ext] theorem ext {e f : Edge V} (h : e.lo = f.lo) (k : e.hi = f.hi) : e = f :=
  Subtype.ext (Prod.ext h k)

def mk {x y : V} (h : ChainBetween x y) : Edge V := ⟨(x,y),h⟩

@[simp] theorem lo_mk {x y : V} (h : ChainBetween x y) : (mk h).lo = x := rfl
@[simp] theorem hi_mk {x y : V} (h : ChainBetween x y) : (mk h).hi = y := rfl

end Edge

namespace Rank

variable (R : Rank V) {x y v w : V}

def dist (x y : V) := R.val y - R.val x

def r (x y : V) := R.dist x y / R.copies x y

theorem dist_pos (h : x < y) : 0 < R.dist x y := sub_pos.mpr (R.mono h)

theorem r_pos (h : x < y) : 0 < R.r x y := div_pos (R.dist_pos h) (R.copies_pos _ _)

@[simp] theorem r_self (x : V) : R.r x x = 0 := by simp [r, dist]

theorem dist_le (h : x ≤ y) (k : v ≤ w) (l : y ≤ x ⊔ w) (m : y ⊓ v ≤ x) :
    R.dist x y ≤ R.dist v w := by
  have a := R.modular x (y ⊓ w)
  have ea : x ⊔ (y ⊓ w) = y := by
    conv => lhs; arg 1; rw [← inf_eq_right.mpr h]
    rw [← inf_sup_left, inf_eq_left.mpr l]
  rw [ea] at a
  have b := R.mono.monotone
    (le_inf m (le_inf inf_le_left (inf_le_right.trans k)) : y ⊓ v ≤ x ⊓ (y ⊓ w))
  have c := R.mono.monotone (sup_le inf_le_right k : (y ⊓ w) ⊔ v ≤ w)
  have e := R.modular (y ⊓ w) v
  rw [inf_assoc, inf_eq_right.mpr k] at e
  unfold dist
  linarith

theorem r_le (h : ChainBetween x y) (k : ChainBetween v w) (l : y ≤ x ⊔ w)
    (m : y ⊓ v ≤ x) : R.r x y ≤ R.r v w :=
  div_le_div₀ (R.dist_pos k.1).le (R.dist_le h.1.le k.1.le l m)
    (R.copies_pos _ _) (R.arm h k l m)

def graph : Network V (Edge V) where
  src := Edge.lo
  dst := Edge.hi
  len e := R.dist e.lo e.hi
  mult e := R.copies e.lo e.hi
  len_pos e := R.dist_pos e.lt
  mult_pos _ := R.copies_pos ..

theorem d_eq (F : V → ℝ) (e : Edge V) :
    R.graph.d F e = (F e.hi - F e.lo) / R.dist e.lo e.hi := rfl

theorem d_val (e : Edge V) : R.graph.d R.val e = 1 :=
  div_self (R.dist_pos e.lt).ne'

theorem r_mul (x y : V) : R.r x y * R.copies x y = R.dist x y :=
  div_mul_cancel₀ _ (R.copies_pos _ _).ne'

theorem connected [Fintype V] : R.graph.Connected := by
  intro F h x y
  have move {a b : V} (hab : a ≤ b) : F a = F b := by
    revert hab
    refine wellFounded_gt.induction (C := fun v : V => v ≤ b → F v = F b) a ?_
    intro v ih hv
    rcases hv.eq_or_lt with h' | h'
    · rw [h']
    obtain ⟨w, hw, hb⟩ := exists_covBy_le_of_lt h'
    have hc : ChainBetween v w := by
      refine ⟨hw.lt, fun p q a₁ b₁ a₂ b₂ => ?_⟩
      rcases a₁.eq_or_lt with he | hp
      · exact Or.inl (he ▸ a₂)
      exact Or.inr (b₂.trans (b₁.eq_or_lt.resolve_right (hw.2 hp)).ge)
    have he := congrFun h (Edge.mk hc)
    rw [d_eq, Edge.hi_mk, Edge.lo_mk, Pi.zero_apply, div_eq_zero_iff] at he
    exact (sub_eq_zero.mp (he.resolve_right (R.dist_pos hw.lt).ne')).symm.trans (ih w hw.lt hb)
  exact (move (le_sup_left : x ≤ x ⊔ y)).trans (move le_sup_right).symm

end Rank

end AlternatingHeight.Heat

end

noncomputable section
/-! Flat intervals are the plateau moves retained by the pins. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y : Board S W}
    {p q d : Lattice} {l : ℕ} {e : Edge (Board S W)}

def FlatRule (e : Edge (Board S W)) : Prop := ∃ p q, Linked e.lo.val p e.hi.val q

private theorem segment_Icc (hd : d = -ex ∨ d = -ey) (q : Lattice) (hl : 0 < l) :
    segment q d l = Icc (q + (l-1) • d) q := by
  ext z
  rw [mem_segment,mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases hd with rfl|rfl <;> simp [ex,ey,Prod.le_def] <;> omega
  · intro h
    refine ⟨(q.1-z.1 + (q.2-z.2)).toNat, ?_, ?_⟩ <;>
      rcases hd with rfl|rfl <;> simp [ex,ey,Prod.ext_iff,Prod.le_def] at h ⊢ <;> omega

theorem straight_of_linked (h : Linked x.val p y.val q) :
    ∃ d l, StraightMark x y q d l ∧ (d = -ex ∨ d = -ey) ∧ p = q + (l-1) • d := by
  have hq : q ∈ reach x.val p := h.same.symm ▸ mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩
  obtain ⟨hq,hpq,he⟩ := mem_filter.mp hq
  have hr : reach x.val p = Icc p q := by
    ext z
    rw [mem_Icc]
    constructor
    · intro hz
      exact ⟨(mem_filter.mp hz).2.1,(mem_filter.mp (h.same ▸ hz : z ∈ past y.val q)).2.1⟩
    rintro ⟨ha,hb⟩
    have hbox := Icc_subset_Icc (mem_Icc.mp (Moves.subset h.up.1)).1 (mem_Icc.mp hq).2
    exact mem_filter.mpr ⟨hbox (mem_Icc.mpr ⟨ha,hb⟩),ha,
      le_antisymm ((ordered x.val hb).trans_eq he) (ordered x.val ha)⟩
  have hv : p.1 = q.1 ∨ p.2 = q.2 :=
    (straight hpq he).imp_right (fun a => a.resolve_right (fun b => h.up.2.2 b.1))
  let k := (q.1-p.1 + (q.2-p.2)).toNat + 1
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨d,hd,hp⟩ : ∃ d : Lattice, (d = -ex ∨ d = -ey) ∧ p = q + (k-1) • d := by
    rcases hv with ha|ha
    · exact ⟨-ey,Or.inr rfl,by simp [ey,k,Prod.ext_iff,Prod.le_def] at hpq ⊢; omega⟩
    · exact ⟨-ex,Or.inl rfl,by simp [ex,k,Prod.ext_iff,Prod.le_def] at hpq ⊢; omega⟩
  rw [hp,← segment_Icc hd q hk,← hp] at hr
  have hm (i : ℕ) (hi : i < k) : q + i • d ∈ reach x.val p := by
    rw [hr]; exact mem_segment.mpr ⟨i,hi,rfl⟩
  refine ⟨d,k,⟨hk,Or.inr (Or.inr hd),fun i hi => reach_inside h.up (hm i hi),?_,?_⟩,hd,hp⟩
  · intro z hz
    rw [h.change z hz,hr]
  · intro i hi
    unfold signed
    rw [(mem_filter.mp (hm i hi)).2.2,he]
    rcases hd with rfl|rfl <;> simp [ex,ey] <;> omega

private theorem linked_of_reach (hp : p ∈ sites n) (hq : q ∈ reach x.val p)
    (hm : ∀ z ∈ reach x.val p, z ≤ q) (hv : p.1 = q.1 ∨ p.2 = q.2)
    (hc : ∀ z ∈ Moves.box n,
      table y.val z = table x.val z + if z ∈ reach x.val p then 1 else 0) :
    Linked x.val p y.val q := by
  obtain ⟨ha,hb,ht,hu⟩ := neighbors hp
  have hr : Rise x.val p := by
    refine ⟨hp,?_,?_⟩
    · have hy := hc p (Moves.subset hp)
      rw [ite_eq_left (show p ∈ reach x.val p from mem_filter.mpr ⟨Moves.subset hp,le_rfl,rfl⟩)] at hy
      have hx := (steps y.val (p-ex)).2.1
      have hw := (steps y.val (p-ey)).2.2.2
      rw [sub_add_cancel,hc _ ha,ite_eq_right (by simp [reach,Prod.le_def,ex])] at hx
      rw [sub_add_cancel,hc _ hb,ite_eq_right (by simp [reach,Prod.le_def,ey])] at hw
      have := ordered x.val (show p-ex ≤ p by simp [Prod.le_def,ex])
      have := ordered x.val (show p-ey ≤ p by simp [Prod.le_def,ey])
      unfold backFlat
      omega
    · rintro ⟨ha,hb⟩
      have a := hm (p+ex) (mem_filter.mpr ⟨ht,by simp [Prod.le_def,ex],ha⟩)
      have b := hm (p+ey) (mem_filter.mpr ⟨hu,by simp [Prod.le_def,ey],hb⟩)
      simp [Prod.le_def,ex,ey] at a b
      omega
  obtain ⟨N,z,h⟩ := forward hr
  have hn : N = y.val := by
    apply Contour.ext
    intro i hi j hj
    have hb : ((i:ℤ),(j:ℤ)) ∈ Moves.box n := in_box.mpr (by dsimp; omega)
    rw [H,H,h.change _ hb,hc _ hb]
  have hz : z = q := le_antisymm
    (hm z (h.same.symm ▸ mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩))
    (mem_filter.mp (h.same ▸ hq : q ∈ past N z)).2.1
  rwa [hn,hz] at h

theorem StraightMark.linked (h : StraightMark x y q d l) (hd : d = -ex ∨ d = -ey) :
    Linked x.val (q + (l-1) • d) y.val q := by
  let p := q + (l-1) • d
  have hl := h.pos
  have hi : l-1 < l := by omega
  have hs : segment q d l = Icc p q := segment_Icc hd q hl
  have hp : p ∈ segment q d l := mem_segment.mpr ⟨l-1,hi,rfl⟩
  have ht : table x.val p = table x.val q := by
    have := h.slope (l-1) hi
    unfold signed at this
    dsimp only [p]
    rcases hd with rfl|rfl <;> simp [ex,ey] at this ⊢ <;> omega
  have hr : reach x.val p = segment q d l := by
    ext z
    constructor
    · intro hz
      obtain ⟨hb,ha,he⟩ := mem_filter.mp hz
      exact (h.mem_iff hb).mpr (he.trans_lt ((show table x.val p < table y.val p by
        rw [h.at_site hp]; omega).trans_le (ordered y.val ha)))
    · intro hz
      obtain ⟨ha,hb⟩ := mem_Icc.mp (hs ▸ hz : z ∈ Icc p q)
      exact mem_filter.mpr ⟨Moves.subset (h.segment_subset hz),ha,
        le_antisymm ((ordered x.val hb).trans_eq ht.symm) (ordered x.val ha)⟩
  apply linked_of_reach (h.segment_subset hp)
  · rw [hr]; exact segment_start hl
  · rw [hr,hs]; exact fun _ hz => (mem_Icc.mp hz).2
  · rcases hd with rfl|rfl <;> simp [p,ex,ey]
  · rw [hr]; exact h.change

theorem StraightMark.flat_iff (h : StraightMark e.lo e.hi q d l) :
    FlatRule e ↔ l = 1 ∨ d = -ex ∨ d = -ey := by
  constructor
  · rintro ⟨a,b,hab⟩
    obtain ⟨d',k,g,hd,_⟩ := straight_of_linked hab
    by_cases hl : l = 1
    · exact Or.inl hl
    rw [(h.unique g).2.2 (by have := h.pos; omega)]
    exact Or.inr hd
  · rintro (hl|hd)
    · exact ⟨_,_,((h.single hl).straight (d := -ex) (by simp [UnitDir])).linked (Or.inl rfl)⟩
    exact ⟨_,_,h.linked hd⟩

theorem linked_chain (h : Linked x.val p y.val q) : ChainBetween x y := by
  obtain ⟨_,_,g,_⟩ := straight_of_linked h
  exact g.chain

theorem linked_free (h : Linked x.val p y.val q) : reach x.val p ⊆ S := by
  intro z hz
  by_contra hn
  have hb := (mem_filter.mp hz).1
  have he := (x.fixed.symm.trans y.fixed) z hb hn
  rw [h.change z hb,ite_eq_left hz] at he
  omega

theorem linked_endpoints {M N : ASM n} {p' q' : Lattice}
    (h : Linked M p N q) (g : Linked M p' N q') : p = p' ∧ q = q' := by
  have le {a b c d : Lattice} (u : Linked M a N b) (v : Linked M c N d) : c ≤ a := by
    have ha := Moves.subset u.up.1
    have hs : a ∈ reach M a := mem_filter.mpr ⟨ha,le_rfl,rfl⟩
    have he := u.change a ha
    rw [ite_eq_left hs,v.change a ha] at he
    by_cases ht : a ∈ reach M c
    · exact (mem_filter.mp ht).2.1
    rw [ite_eq_right ht] at he
    omega
  have he := le_antisymm (le g h) (le h g)
  exact ⟨he,(h.unique (he.symm ▸ g)).2⟩

def FlatRule.rise (h : FlatRule e) := h.choose
def FlatRule.fall (h : FlatRule e) := h.choose_spec.choose

theorem FlatRule.linked (h : FlatRule e) : Linked e.lo.val h.rise e.hi.val h.fall :=
  h.choose_spec.choose_spec

theorem free_rise (hu : Rise x.val p) (hs : reach x.val p ⊆ S) :
    ∃ y : Board S W, ∃ q, Linked x.val p y.val q := by
  obtain ⟨N,q,h⟩ := forward hu
  refine ⟨⟨N,?_⟩,q,h⟩
  intro z hz hn
  rw [h.change z hz,ite_eq_right (fun t => hn (hs t)),add_zero,x.fixed z hz hn]

theorem free_fall (hu : Fall y.val q) (hs : past y.val q ⊆ S) :
    ∃ x : Board S W, ∃ p, Linked x.val p y.val q := by
  obtain ⟨M,p,h⟩ := backward hu
  refine ⟨⟨M,?_⟩,p,h⟩
  intro z hz hn
  rw [y.fixed z hz hn,h.change z hz,h.same,ite_eq_right (fun t => hn (hs t)),add_zero]

def flatOut (x : Board S W) := univ.filter (fun e : Edge (Board S W) => FlatRule e ∧ e.lo = x)
def flatIn (x : Board S W) := univ.filter (fun e : Edge (Board S W) => FlatRule e ∧ e.hi = x)
def riseSites (x : Board S W) := (sites n).filter (fun p => Rise x.val p ∧ reach x.val p ⊆ S)
def fallSites (x : Board S W) := (sites n).filter (fun q => Fall x.val q ∧ past x.val q ⊆ S)

def riseEquiv (x : Board S W) : ↥(flatOut x) ≃ ↥(riseSites x) := by
  let h (a : ↥(flatOut x)) : FlatRule a.val := (mem_filter.mp a.property).2.1
  let k (a : ↥(flatOut x)) : a.val.lo = x := (mem_filter.mp a.property).2.2
  let f (a : ↥(flatOut x)) : ↥(riseSites x) := ⟨(h a).rise, by
    have g := (h a).linked
    rw [(k a)] at g
    exact mem_filter.mpr ⟨g.up.1,g.up,linked_free g⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have he : (h a).rise = (h b).rise := congrArg Subtype.val hab
    have hl := (k a).trans (k b).symm
    have g := (h a).linked
    rw [he,hl] at g
    exact Subtype.ext (Edge.ext hl (Board.ext (g.unique (h b).linked).1))
  · rintro ⟨p,hp⟩
    obtain ⟨_,hu,hs⟩ := mem_filter.mp hp
    obtain ⟨y,q,g⟩ := free_rise (x := x) hu hs
    let a : ↥(flatOut x) := ⟨Edge.mk (linked_chain g),
      mem_filter.mpr ⟨mem_univ _,⟨p,q,g⟩,rfl⟩⟩
    exact ⟨a,Subtype.ext (linked_endpoints (h a).linked g).1⟩

def fallEquiv (y : Board S W) : ↥(flatIn y) ≃ ↥(fallSites y) := by
  let h (a : ↥(flatIn y)) : FlatRule a.val := (mem_filter.mp a.property).2.1
  let k (a : ↥(flatIn y)) : a.val.hi = y := (mem_filter.mp a.property).2.2
  let f (a : ↥(flatIn y)) : ↥(fallSites y) := ⟨(h a).fall, by
    have g := (h a).linked
    rw [(k a)] at g
    exact mem_filter.mpr ⟨g.down.1,g.down,g.same ▸ linked_free g⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have he : (h a).fall = (h b).fall := congrArg Subtype.val hab
    have hl := (k a).trans (k b).symm
    have g := (h a).linked
    rw [he,hl] at g
    exact Subtype.ext (Edge.ext (Board.ext (g.inj (h b).linked).1) hl)
  · rintro ⟨q,hq⟩
    obtain ⟨_,hu,hs⟩ := mem_filter.mp hq
    obtain ⟨x,p,g⟩ := free_fall (y := y) hu hs
    let a : ↥(flatIn y) := ⟨Edge.mk (linked_chain g),
      mem_filter.mpr ⟨mem_univ _,⟨p,q,g⟩,rfl⟩⟩
    exact ⟨a,Subtype.ext (linked_endpoints (h a).linked g).2⟩

theorem flat_flux (x : Board S W) :
    (∑ e : Edge (Board S W), if FlatRule e then
      (if e.hi = x then (1:ℝ) else 0) - (if e.lo = x then 1 else 0) else 0) =
    ∑ p ∈ sites n, freeFlux S x.val p := by
  have hr : #(flatOut x) = #(riseSites x) := by
    simpa using Fintype.card_congr (riseEquiv x)
  have hf : #(flatIn x) = #(fallSites x) := by
    simpa using Fintype.card_congr (fallEquiv x)
  trans (#(flatIn x) : ℝ) - #(flatOut x)
  · rw [← sum_filter, sum_sub_distrib, ← sum_filter, ← sum_filter]
    simp [flatIn,flatOut,filter_filter]
  rw [hr,hf]
  simp [freeFlux,sum_sub_distrib,fallSites,riseSites]

end AlternatingHeight.Heat
