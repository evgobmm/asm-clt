module

public import ASMCLT.PinnedFKG

@[expose] public section

noncomputable section
/-! A uniform bound for the mass of one bilinear interpolation weight. -/

open ASM.Paper.Surface Finset MeasureTheory Real
open scoped Classical

namespace AlternatingHeight.Moves

def tent (n : ℕ) (x : ℤ) (a : ℝ) := max 0 (1 - |(n:ℝ)*a - x|)

def basis (n : ℕ) (p : Lattice) (z : Plane) := tent n p.1 z.1 * tent n p.2 z.2

theorem basis_int (n : ℕ) (p : Lattice) : IntegrableOn (basis n p) square :=
  (show Continuous (basis n p) by unfold basis tent; fun_prop).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

end AlternatingHeight.Moves

end

noncomputable section
/-! Gains along a move for the actual area test with bilinear interpolation. -/

open ASM.Paper.Surface Finset MeasureTheory
open scoped Classical

namespace AlternatingHeight.Moves

open Contour

variable {n : ℕ} {M N : ASM n} {x y : Lattice}

theorem nodal (M N : ASM n) (z : Plane) :
    height N z - height M z = ∑ p ∈ box n, deltaAt M N p * basis n p z := by
  let f (p : Ordered.Grid n) : Lattice := (p.1.val,p.2.val)
  have hb (p : Ordered.Grid n) : f p ∈ box n :=
    in_box.mpr (by dsimp [f]; omega)
  have hi : Function.Injective f := by
    intro p q he
    simpa [f,Prod.ext_iff,Fin.ext_iff] using he
  have he (p : Ordered.Grid n) (W : ASM n) : table W (f p) = corner W p.1 p.2 :=
    (read W (by omega) (by omega)).trans (Ordered.read_node W p)
  have hs : box n = univ.image f := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨a,b,c,d⟩ := in_box.mp hp
      exact mem_image.mpr ⟨(⟨p.1.toNat,by omega⟩,⟨p.2.toNat,by omega⟩),mem_univ _,by
        simp [f,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b]⟩
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact hb q
  rw [hs,sum_image hi.injOn,Fintype.sum_prod_type,height,height,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [deltaAt,he,he,← sub_mul,← sub_mul,mul_assoc]
  simp [basis,tent,hat,f]

end AlternatingHeight.Moves
