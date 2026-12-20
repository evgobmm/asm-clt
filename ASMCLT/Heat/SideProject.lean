module

public import ASMCLT.Heat.TiltReadHits
public import ASMCLT.Heat.CyclicDelete

@[expose] public section

/-! Conditioning the last row on the early triangle preserves every
early pairing. Its second moment is at most one. -/

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Side
open Moves Contour

variable {n k i j : ℕ} {M N : ASM n} {p : Lattice}

theorem bottom_late : Cyclic.Late (bottom (n := n)) := by
  intro M N he
  apply sum_congr rfl
  intro p hp
  split
  · have h := Moves.interior.mp hp
    simp only [centeredHeight,deltaAt,he p (Moves.subset hp) (by omega)]
  · rfl

theorem bottom_mean (hn : 1 < n) : (𝔼 M : ASM n, bottom M) = 0 := by
  simp only [Fintype.expect_eq_sum_div_card,bottom_eq (k := n-2) (by omega : n-2+2 = n),
    demean_sum,zero_div]

theorem bottom_left (hn : 1 < n) : (𝔼 M : ASM n, bottom M * left M) ≤ 1 := by
  let k := n-2
  have hk : k+2=n := by unfold k; omega
  have hl : ∑ M : ASM n, left M = 0 := by
    simp_rw [show ∀ M : ASM n, left M = unitCount M - top M by
      intro M; rw [unit_eq]; ring,top_eq]
    rw [sum_sub_distrib,show (∑ M : ASM n, unitCount M) = 0 from
      Moves.centered (fun _ => 1),demean_sum,sub_self]
  have he (M : ASM n) : bottom M * left M =
      unitCount M * row k M - demean (row 0) M * row k M -
        ((∑ X : ASM n, row k X) / Fintype.card (ASM n)) * left M := by
    rw [unit_eq,top_eq,bottom_eq hk]
    unfold demean
    ring
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),one_mul]
  simp only [he,sum_sub_distrib,← mul_sum,hl,mul_zero,sub_zero]
  exact (sub_le_self _ (end_rows hk).1).trans (last_pairing hk)

def projected (M : ASM n) := Cyclic.project bottom M

theorem project_pair (hp : p ∈ sites n) (hd : p.1 + p.2 ≤ n) :
    response (n := n) projected p = response (n := n) bottom p := by
  apply Cyclic.project_pair bottom (fun M => (table M p : ℝ))
  intro X Y h
  rw [h p (Moves.subset hp) (by simp [Cyclic.late,not_lt.mpr hd])]

theorem project_mean (hn : 1 < n) : (𝔼 M : ASM n, projected M) = 0 :=
  (Cyclic.project_mean _).trans (bottom_mean hn)

theorem project_sq (hn : 1 < n) : (𝔼 M : ASM n, projected M ^ 2) ≤ 1 := by
  simp only [projected,Cyclic.project_sq bottom_late,bottom_anti]
  exact bottom_left hn

end AlternatingHeight.Heat.Side
