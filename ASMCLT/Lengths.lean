module

public import ASMCLT.PinnedFKG

@[expose] public section

/-! A first moment bound for all interval lengths, without estimates on
straight runs. Weight the mixed differences by the sum of the coordinates. -/

noncomputable section

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Moves

open Contour

variable {n : ℕ} {M N : ASM n} {x y : Lattice}

def rankAt (p : Lattice) := p.1+p.2

theorem span_eq (h : Linked M x N y) :
    (#(reach M x) : ℤ) = rankAt y - (rankAt x - 1) := by
  have hy : y ∈ reach M x := h.same.symm ▸ mem_filter.mpr ⟨subset h.down.1,le_rfl,rfl⟩
  obtain ⟨hy,hxy,he⟩ := mem_filter.mp hy
  have hr : reach M x = Icc x y := by
    ext p
    rw [mem_Icc]
    constructor
    · intro hp
      exact ⟨(mem_filter.mp hp).2.1,(mem_filter.mp (h.same ▸ hp : p ∈ past N y)).2.1⟩
    rintro ⟨hx,hp⟩
    have hb := Icc_subset_Icc (mem_Icc.mp (subset h.up.1)).1 (mem_Icc.mp hy).2
    exact mem_filter.mpr ⟨hb (mem_Icc.mpr ⟨hx,hp⟩),hx,
      le_antisymm ((ordered M hp).trans_eq he) (ordered M hx)⟩
  rw [hr,card_Icc_prod,Int.card_Icc,Int.card_Icc]
  have hs := (straight hxy he).imp_right (fun u => u.resolve_right (fun z => h.up.2.2 z.1))
  rcases hs with e|e <;> simp [rankAt,e] <;> simp only [Prod.le_def] at hxy <;> omega

def current (M : ASM n) (p : Lattice) :=
  (if Fall M p then rankAt p else 0) - (if Rise M p then rankAt p - 1 else 0)

theorem first_moment (M : ASM n) : ∑ p ∈ sites n, current M p ≤ 2*(n:ℤ)^2 := by
  let g (i j : ℕ) := (H M (i+1) (j+1) - H M (i+1) j) - (H M i (j+1) - H M i j)
  have hrow (i : ℕ) (hi : i ∈ range n) : ∑ j ∈ range n, g i j = 1 := by
    unfold g
    rw [sum_sub_distrib,sum_range_sub,sum_range_sub]
    have := wall M (show i+1 ≤ n from mem_range.mp hi)
    have := wall M (show i ≤ n by have := mem_range.mp hi; omega)
    omega
  have hcol (j : ℕ) (hj : j ∈ range n) : ∑ i ∈ range n, g i j = 1 := by
    simp only [g,sub_sub_sub_comm (H M (_+1) (j+1)) (H M (_+1) j)]
    rw [sum_sub_distrib,sum_range_sub (fun i => H M i (j+1)),sum_range_sub (fun i => H M i j)]
    have := wall M (show j+1 ≤ n from mem_range.mp hj)
    have := wall M (show j ≤ n by have := mem_range.mp hj; omega)
    omega
  have ht : (∑ p ∈ grid n 0, rankAt p * B M p) -
      (∑ p ∈ grid n 1, (rankAt p - 2) * A M p) ≤ 2*(n:ℤ)^2 := by
    have inj (d : ℕ) : Function.Injective (node d) := by
      intro u v e
      simpa [node,Prod.ext_iff] using e
    have hw (i j : ℕ) : rankAt (node 1 (i,j)) - 2 = rankAt (node 0 (i,j)) := by
      simp only [rankAt,node]
      omega
    unfold grid
    rw [sum_image (inj 0).injOn,sum_image (inj 1).injOn,← sum_sub_distrib,sum_product]
    have ht : ∑ i ∈ range n, (i:ℤ) ≤ (n:ℤ)^2 := by
      have h := sum_le_sum (s := range n) (fun i hi => (show (i:ℤ) ≤ n by
        have := mem_range.mp hi
        omega))
      simpa [sq] using h
    have e (i j : ℕ) : B M (node 0 (i,j)) - A M (node 1 (i,j)) = g i j := cell M i j
    simp only [hw,← mul_sub,e]
    simp only [show ∀ i j, rankAt (node 0 (i,j)) = (i:ℤ)+j from
      fun _ _ => rfl,add_mul,sum_add_distrib]
    rw [sum_comm (f := fun i j : ℕ => (j:ℤ) * g i j)]
    simp only [← mul_sum]
    rw [sum_congr rfl (fun (i : ℕ) hi => congrArg ((i:ℤ) * ·) (hrow i hi)),
      sum_congr rfl (fun (j : ℕ) hj => congrArg ((j:ℤ) * ·) (hcol j hj))]
    simp only [mul_one]
    omega
  have hA : ∑ p ∈ sites n, (rankAt p - 2) * A M p =
      ∑ p ∈ grid n 1, (rankAt p - 2) * A M p := by
    apply sum_subset
    · exact fun p hp => grid_mem.mpr (by have := interior.mp hp; omega)
    intro p hp hn
    rw [outer_A hp hn,mul_zero]
  have hB : ∑ p ∈ sites n, rankAt p * B M p ≤ ∑ p ∈ grid n 0, rankAt p * B M p := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => grid_mem.mpr (by have := interior.mp hp; omega)
    intro p hp _
    have := grid_mem.mp hp
    unfold B rankAt
    split <;> simp
    omega
  refine le_trans ?_ ((sub_le_sub hB (ge_of_eq hA)).trans ht)
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have := interior.mp hp
  by_cases e : frontFlat M p <;> by_cases u : backFlat M p <;>
    simp [current,A,B,Fall,Rise,hp,e,u,rankAt]

def lengthSum (W : ASM n → ℝ) :=
  ∑ p ∈ starts n, (#(reach p.1 p.2) : ℝ) * W p.1

theorem rank_identity (W : ASM n → ℝ) :
    lengthSum W + ∑ p ∈ starts n, (rankAt (pair p).2:ℝ) * diff W p =
      ∑ M, (∑ p ∈ sites n, (current M p:ℝ)) * W M := by
  have h (p : Mark n) (hp : p ∈ starts n) :
      (#(reach p.1 p.2) : ℝ) * W p.1 + (rankAt (pair p).2:ℝ) * diff W p =
        (rankAt (pair p).2:ℝ) * W (pair p).1 - ((rankAt p.2:ℝ)-1)*W p.1 := by
    have ht : (#(reach p.1 p.2) : ℝ) = (rankAt (pair p).2:ℝ) - ((rankAt p.2:ℝ)-1) := by
      exact_mod_cast span_eq (paired hp)
    rw [ht,diff]
    ring
  rw [lengthSum,← sum_add_distrib,sum_congr rfl h,sum_sub_distrib,
    sum_pair (fun p : Mark n => (rankAt p.2:ℝ) * W p.1)]
  simp only [current,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one,sub_mul,ite_mul,
    zero_mul,sum_sub_distrib,sum_mul]
  simp only [ends,starts,sum_filter,sum_product,← sum_sub_distrib,ite_sub_ite,sub_zero]

theorem rank_inequality (W : ASM n → ℝ) (hw : ∀ M, 0 ≤ W M) :
    lengthSum W + ∑ p ∈ starts n, (rankAt (pair p).2:ℝ) * diff W p ≤
      2 * (n:ℝ)^2 * ∑ M, W M := by
  rw [rank_identity,mul_sum]
  exact sum_le_sum fun M _ => mul_le_mul_of_nonneg_right (by exact_mod_cast first_moment M) (hw M)

theorem increasing_length (W : ASM n → ℝ) (hw : ∀ M, 0 ≤ W M)
    (hm : ∀ p ∈ starts n, 0 ≤ diff W p) :
    lengthSum W ≤ 2 * (n:ℝ)^2 * ∑ M, W M := by
  refine le_trans (le_add_of_nonneg_right (sum_nonneg ?_)) (rank_inequality W hw)
  intro p hp
  have := interior.mp (paired hp).down.1
  apply mul_nonneg _ (hm p hp)
  exact_mod_cast (show 0 ≤ rankAt (pair p).2 by unfold rankAt; omega)

theorem length_upper (n : ℕ) :
    ∑ p ∈ starts n, (#(reach p.1 p.2) : ℝ) ≤ 2*(n:ℝ)^2 * Fintype.card (ASM n) := by
  simpa [lengthSum] using increasing_length (fun _ : ASM n => 1) (fun _ => zero_le_one)
    (fun _ _ => by simp [diff])

end AlternatingHeight.Moves
