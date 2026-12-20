module

public import ASMPoint.Transfer
public import ASMCLT.Heat.PhysicalMatrixSeparate
public import ASMCLT.Heat.ConcentratePath

/-! The interpolation error is at most two units before centering.
A lower-left lattice vertex suffices even if the observation lies on a grid line. -/

@[expose] public section
noncomputable section

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology
namespace AlternatingHeight.Point
open Moves Contour Heat

variable {n r : ℕ} {p q : Lattice} {z : Plane}

def base (n : ℕ) (z : Plane) : Lattice := (⌊n*z.1⌋, ⌊n*z.2⌋)

theorem mesh_base (hn : 0 < n) (z : Plane) :
    dist z (meshPoint n (base n z)) ≤ 1 / (n:ℝ) := by
  have h (x : ℝ) : dist x ((⌊n*x⌋:ℤ) / (n:ℝ)) ≤ 1 / (n:ℝ) := by
    rw [Real.dist_eq, sub_div' (by positivity : (n:ℝ) ≠ 0), abs_div, Nat.abs_cast, mul_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (n*x)]
  rw [Prod.dist_eq]
  exact max_le (h z.1) (h z.2)

theorem base_tendsto {x : ℕ → Plane} (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => meshPoint n (base n (x n))) atTop (𝓝 z) := by
  apply hx.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mesh_base hn _

theorem nodal_height (M : ASM n) (z : Plane) :
    height M z = ∑ p ∈ Moves.box n, (table M p:ℝ) * SquareHats.hat n p z := by
  let f (p : Ordered.Grid n) : Lattice := (p.1.val,p.2.val)
  have hb (p : Ordered.Grid n) : f p ∈ Moves.box n :=
    in_box.mpr (by dsimp [f]; omega)
  have hi : Function.Injective f := by
    intro p q he
    simpa [f,Prod.ext_iff,Fin.ext_iff] using he
  have he (p : Ordered.Grid n) (W : ASM n) : table W (f p) = corner W p.1 p.2 :=
    (read W (by omega) (by omega)).trans (Ordered.read_node W p)
  have hs : Moves.box n = univ.image f := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨a,b,c,d⟩ := in_box.mp hp
      exact mem_image.mpr ⟨(⟨p.1.toNat,by omega⟩,⟨p.2.toNat,by omega⟩),mem_univ _,by
        simp [f,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b]⟩
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact hb q
  rw [hs,sum_image hi.injOn,Fintype.sum_prod_type,height]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [he, mul_assoc]
  simp [SquareHats.hat,basis,Moves.tent,hat,f]

theorem hat_box (hz : z ∈ square) (hh : SquareHats.hat n p z ≠ 0) : p ∈ Moves.box n := by
  have bound (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℤ) (hi : Moves.tent n i x ≠ 0) :
      0 ≤ i ∧ i ≤ n := by
    have h : |n*x-i| < 1 := by_contra fun hn => hi (max_eq_left (by linarith))
    have h₁ : -1 < i := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith [(abs_lt.mp h).2,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.1]
    have h₂ : i < (n:ℤ)+1 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith [(abs_lt.mp h).1,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) hx.2]
    omega
  obtain ⟨h₁,h₂⟩ := bound z.1 hz.1 p.1 (left_ne_zero_of_mul hh)
  obtain ⟨h₃,h₄⟩ := bound z.2 hz.2 p.2 (right_ne_zero_of_mul hh)
  exact in_box.mpr ⟨h₁,h₃,h₂,h₄⟩

theorem table_lip (M : ASM n) (p q : Lattice) :
    |(table M p : ℝ) - table M q| ≤ (Sweep.tax p q : ℝ) := by
  have h := valid_table M p (Set.mem_univ _) q (Set.mem_univ _)
  have k := valid_table M q (Set.mem_univ _) p (Set.mem_univ _)
  have h' : |table M p - table M q| ≤ Sweep.tax p q := by
    simp only [distanceCost, Sweep.tax, abs_eq_max_neg] at *
    omega
  exact_mod_cast h'

theorem discretize (hn : 0 < n) (hz : z ∈ square) (M : ASM n) :
    |height M z - (table M (base n z):ℝ)| ≤ 2 := by
  have h := SquareHats.partition hn fun i hi => hat_box hz hi
  rw [nodal_height, ← mul_one (table M (base n z):ℝ), ← h, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ p ∈ Moves.box n, 2 * SquareHats.hat n p z) _ (by rw [← mul_sum,h,mul_one])
  apply sum_le_sum
  intro p _
  rw [← sub_mul, abs_mul, abs_of_nonneg (SquareHats.hat_nonneg (i := p) (x := z) (N := n))]
  by_cases hp : SquareHats.hat n p z = 0
  · simp [hp]
  apply mul_le_mul_of_nonneg_right _ SquareHats.hat_nonneg
  apply (table_lip ..).trans
  have h' := SquareHats.near_nodes hp
  have hu : Sweep.tax p (base n z) ≤ 2 := by
    simp only [Sweep.tax,base,SquareHats.nodes,mem_product,SquareHats.pair,mem_insert,
      mem_singleton,abs_eq_max_neg] at *
    omega
  exact_mod_cast hu

end AlternatingHeight.Point
