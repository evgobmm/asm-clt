module

public import Paper.Definitions
public import ASMCLT.Linked
public import ASMPoint.Counting

/-! Corner sums give a bijection between alternating sign matrices and height
tables with domain-wall boundary data. With a planar boundary, the same grid
gives the counts in the definition of surface tension. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Finset ASM.Paper.Surface
open scoped Classical Topology

namespace ASMFluctuations.Bridge

def patchEquiv (n : ℕ) : Height n ≃ AlternatingHeight.Patch n n where
  toFun h i j := ⟨(h i j).val, by rw [← two_mul]; exact (h i j).isLt⟩
  invFun h i j := ⟨(h i j).val, by rw [two_mul]; exact (h i j).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem patch_value {n : ℕ} (h : Height n) (i j : Grid n) :
    (patchEquiv n h i j).val = (h i j).val := rfl

theorem legal_iff {n : ℕ} (h : Height n) :
    AlternatingHeight.legalPatch (patchEquiv n h) ↔
      (h 0 0).val = 0 ∧ ASMFluctuations.admissible h := by
  constructor
  · rintro ⟨h₀, hx, hy⟩
    exact ⟨congrArg Fin.val h₀, fun i j => ⟨hx i j, hy j i⟩⟩
  rintro ⟨h₀, hs⟩
  exact ⟨Fin.ext h₀, fun i j => (hs i j).1, fun i j => (hs j i).2⟩

open AlternatingHeight.Contour

variable {n : ℕ}

/-- The integer corner table, recorded as nonnegative heights on the finite grid. -/
def encode (M : AlternatingHeight.ASM n) : Height n := fun i j =>
  ⟨(H M i.val j.val).toNat, by
    have := bounds M (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    omega⟩

theorem encode_value (M : AlternatingHeight.ASM n) (i j : Grid n) :
    ((encode M i j).val : ℤ) = H M i.val j.val :=
  Int.toNat_of_nonneg (bounds M (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)).1

theorem encode_sum (M : AlternatingHeight.ASM n) (i j : Grid n) :
    ((encode M i j).val : ℤ) = ASM.Paper.cornerSum (AlternatingHeight.code M) i.val j.val :=
  (encode_value M i j).trans (read M (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

theorem encode_corner (M : AlternatingHeight.ASM n) (i j : Grid n) :
    ((encode M i j).val : ℤ) = AlternatingHeight.corner M i j :=
  (encode_sum M i j).trans (AlternatingHeight.Ordered.read_node M (i,j))

theorem encode_mem (M : AlternatingHeight.ASM n) : encode M ∈ Ω n := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i j
    let A := AlternatingHeight.code M
    have hx : ((encode M i.succ j).val : ℤ) = (encode M i.castSucc j).val +
        ASM.Paper.lineSum (A i) j.val := by
      rw [encode_sum, encode_sum]
      exact corner_next A i.isLt j.val
    have hy : ((encode M j i.succ).val : ℤ) = (encode M j i.castSucc).val +
        ASM.Paper.lineSum (fun k => A k i) j.val := by
      rw [encode_sum, encode_sum]
      exact corner_next_y A j.val i.isLt
    have hv : ASM.Paper.IsASM A := AlternatingHeight.valid M
    have hu := hv.2.2.1 i j
    have hw := hv.2.2.2 i j
    unfold step
    omega
  intro i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := wall M (Nat.le_of_lt_succ i.isLt)
  simp [encode,h₁,h₂,h₃,h₄]

theorem ensemble_nonempty (n : ℕ) : (Ω n).Nonempty :=
  ⟨_, encode_mem (Classical.ofNonempty : AlternatingHeight.ASM n)⟩

theorem encode_injective : Function.Injective (encode (n := n)) := by
  intro M N h
  apply AlternatingHeight.Contour.ext
  intro i hi j hj
  let p : Grid n := ⟨i, Nat.lt_succ_of_le hi⟩
  let q : Grid n := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (encode_value M p q).symm.trans (by rw [h, encode_value])

/-- The inverse construction takes the mixed nearest-neighbor differences of the table. -/
theorem encode_exists {h : Height n} (hh : h ∈ Ω n) :
    ∃ M : AlternatingHeight.ASM n, encode M = h := by
  obtain ⟨ha, hb⟩ := (mem_filter.mp hh).2
  let T := AlternatingHeight.asPatch ((legal_iff h).mpr ⟨(hb 0).1, ha⟩)
  have hv (i j : Grid n) : atGrid T i.val j.val = (h i j).val :=
    read_fin (patchEquiv n h) i j
  have hw : WallPatch T := by
    constructor
    · intro t ht
      let i : Grid n := ⟨t, Nat.lt_succ_of_le ht⟩
      have h₀ := hv i 0
      have hn := hv i (Fin.last n)
      rw [(hb i).2.1, Nat.cast_zero] at h₀
      rw [(hb i).2.2.2] at hn
      exact ⟨h₀,hn⟩
    intro t ht
    let i : Grid n := ⟨t, Nat.lt_succ_of_le ht⟩
    have h₀ := hv 0 i
    have hn := hv (Fin.last n) i
    rw [(hb i).1, Nat.cast_zero] at h₀
    rw [(hb i).2.2.1] at hn
    exact ⟨h₀,hn⟩
  refine ⟨AlternatingHeight.decode _ (patch_isASM hw), ?_⟩
  funext i j
  apply Fin.ext
  apply Nat.cast_injective (R := ℤ)
  rw [encode_sum, AlternatingHeight.code_decode,
    patch_corner hw (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)]
  exact hv i j

/-- The corner-sum bijection at size n. -/
def ensembleEquiv (n : ℕ) : AlternatingHeight.ASM n ≃ ↥(Ω n) :=
  Equiv.ofBijective (fun M => ⟨encode M, encode_mem M⟩)
    ⟨fun _ _ h => encode_injective (congrArg Subtype.val h), by
      intro h
      obtain ⟨M, he⟩ := encode_exists h.property
      exact ⟨M, Subtype.ext he⟩⟩

theorem mean_eq (n : ℕ) (F : Height n → ℝ) :
    mean n F = ∫ M, F (encode M) ∂AlternatingHeight.uniform n := by
  rw [mean, AlternatingHeight.uniformIntegral, ← sum_attach (Ω n) F, attach_eq_univ,
    ← Fintype.card_coe, ← Fintype.card_congr (ensembleEquiv n)]
  exact congrArg (· / _) (Equiv.sum_comp (ensembleEquiv n) (fun h => F h.val)).symm

theorem C_eq (M : AlternatingHeight.ASM n) (z : Point) :
    C n (encode M) z = AlternatingHeight.height M z := by
  rw [C, AlternatingHeight.height]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← encode_corner, Int.cast_natCast]
  rfl

theorem centered_eq (M : AlternatingHeight.ASM n) (z : Point) :
    centered n (encode M) z = AlternatingHeight.centered M z := by
  rw [centered, mean_eq, AlternatingHeight.centered]
  simp only [C_eq]

/-! ## Boundary data of a prescribed slope -/

theorem filling_count (p : Point) (n : ℕ) :
    (fillings n p).card = AlternatingHeight.pinnedCount n p := by
  rw [← Fintype.card_coe, AlternatingHeight.pinnedCount]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (patchEquiv n) fun h => ?_
  rw [fillings, Finset.mem_filter, and_iff_right (Finset.mem_univ _), legal_iff]
  have b : AlternatingHeight.planeBoundary p (patchEquiv n h) ↔
      ∀ i j : Grid n, i.val = 0 ∨ i.val = n ∨ j.val = 0 ∨ j.val = n →
        ((h i j).val : ℤ) = ⌊p.1 * i.val + p.2 * j.val⌋ := by
    unfold AlternatingHeight.planeBoundary
    simp only [patch_value, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr (by tauto) Iff.rfl
  rw [b]
  constructor
  · rintro ⟨ha, hb⟩
    have h₀ := hb 0 0 (Or.inl rfl)
    exact ⟨⟨by simpa using h₀, ha⟩, hb⟩
  exact fun h => ⟨h.1.2, h.2⟩

theorem surface_tension {e : FieldOnPlane} (he : AlternatingHeight.PinnedEntropy e) :
    isSurfaceTension (-e) := by
  intro p hp
  have hp' : p ∈ AlternatingHeight.square := ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
  simp only [← Finset.card_pos, filling_count, Pi.neg_apply, neg_neg]
  exact ⟨AlternatingHeight.Point.pinnedCount_pos hp', he p hp⟩

end ASMFluctuations.Bridge
