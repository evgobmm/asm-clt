module

public import ASMPoint.Statement
public import ASMCLT.Heat.TiltAffineTail
public import ASMCLT.Heat.GridMeanImprove

/-! Identifying the entropy in the Lean statement with the fixed square-boundary
definition of Section 1.1. All heights here use the corner-sum convention. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface
open scoped Classical Topology

namespace AlternatingHeight

def planeBoundary {n : ℕ} (p : Plane) (U : Patch n n) : Prop :=
  ∀ i j : Fin (n + 1), i = 0 ∨ j = 0 ∨ i = Fin.last n ∨ j = Fin.last n →
    ((U i j).val : ℤ) = ⌊p.1 * i.val + p.2 * j.val⌋

def pinnedCount (n : ℕ) (p : Plane) : ℕ :=
  Fintype.card {U : Patch n n // legalPatch U ∧ planeBoundary p U}

def PinnedEntropy (e : Plane → ℝ) : Prop :=
  ∀ p ∈ openSquare, Tendsto (fun n : ℕ => Real.log (pinnedCount n p) / (n:ℝ)^2)
    atTop (𝓝 (e p))

namespace Point

variable {n : ℕ} {p : Plane}

def pinned (p : Plane) (hp : p ∈ square) (n : ℕ) :=
  planePatch n n hp.1 hp.2 0

theorem pinned_value (hp : p ∈ square) (i j : Fin (n + 1)) :
    (((pinned p hp n).val i j).val : ℤ) = ⌊p.1*i.val + p.2*j.val⌋ := by
  rw [← read_fin]
  change (planePatch n n hp.1 hp.2 0).valAt _ = _
  rw [planePatch_read _ _ (box_fin i j)]
  simp [floorPlane,planeAt]

theorem planeBoundary_iff (hp : p ∈ square) (U : Patch n n) :
    planeBoundary p U ↔ sameBoundary U (pinned p hp n).val := by
  have h (i j : Fin (n + 1)) :
      ((U i j).val : ℤ) = ⌊p.1*i.val + p.2*j.val⌋ ↔ U i j = (pinned p hp n).val i j := by
    rw [← pinned_value hp i j, Nat.cast_inj, ← Fin.ext_iff]
  simp only [planeBoundary, h, sameBoundary]
  constructor
  · exact fun f => ⟨fun j => ⟨f _ _ (.inl rfl),f _ _ (.inr (.inr (.inl rfl)))⟩,
      fun i => ⟨f _ _ (.inr (.inl rfl)),f _ _ (.inr (.inr (.inr rfl)))⟩⟩
  · rintro ⟨hf,hg⟩ i j (rfl|rfl|rfl|rfl)
    · exact (hf j).1
    · exact (hg i).1
    · exact (hf j).2
    · exact (hg i).2

theorem pinnedCount_eq (hp : p ∈ square) (n : ℕ) :
    pinnedCount n p = classCount (pinned p hp n) := by
  unfold pinnedCount
  simp_rw [planeBoundary_iff hp]
  exact count_eq ((legal_iff _).mpr (pinned p hp n).property)

theorem pinnedCount_pos (hp : p ∈ square) (n : ℕ) : 0 < pinnedCount n p :=
  (pinnedCount_eq hp n).symm ▸ classCount_pos _

open Heat.Entropy

theorem pinned_error (hp : p ∈ square) (hn : 0 < n) :
    |Real.log (pinnedCount n p) - (n:ℝ)^2 * entropy p| ≤ 4*price n + 4*n := by
  let U := pinned p hp n
  have h (z : Lattice) (hz : z ∈ latticeBoundary n n) :
      |(U.valAt z:ℝ) - planeAt p.1 p.2 z| ≤ 1 := by
    dsimp only [U,pinned]
    rw [planePatch_read _ _ hz.1]
    simp only [floorPlane,add_zero,Int.floor_zero,sub_zero]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (planeAt p.1 p.2 z), Int.lt_floor_add_one (planeAt p.1 p.2 z)]
  have hl := affine_lower U hn hp.1 hp.2 h
  have hu := affine_upper U hn hp.1 hp.2 h
  rw [pinnedCount_eq hp n]
  change |logCount U - (n:ℝ)^2 * entropy p| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hl,hu,price_nonneg n,Nat.cast_nonneg (α := ℝ) n]

theorem pinned_entropy : PinnedEntropy entropy := by
  intro p hp
  have hc : p ∈ square :=
    ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
  have hu := (Heat.Torus.price_small.const_mul 4).add (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
  rw [mul_zero, zero_add] at hu
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hu)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq, div_sub' (by positivity : (n:ℝ)^2 ≠ 0), abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply (div_le_div_of_nonneg_right (pinned_error hc hn) (sq_nonneg _)).trans_eq
  field_simp

end Point
end AlternatingHeight
