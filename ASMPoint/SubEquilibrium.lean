module

public import ASMPoint.SubErgodic

/-! The sampling limit satisfies the moment, polarization and averaging identities used for local duality. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k n r : ℕ}
  {α : Fin k → Weights} {F G : Obs W} {ε B c : ℝ}

theorem sampled_affine (α : Fin k → Weights) (F G : Obs W) (t : ℝ) (n : ℕ) :
    sampled α (fun n X => F n X + t * G n X) n = sampled α F n + t * sampled α G n := by
  simp only [sampled,expect_add_distrib,← mul_expect,mul_add,sum_add_distrib]
  rw [mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem sampled_expand (α : Fin k → Weights) (F G : Obs W) (t : ℝ) (n : ℕ) :
    sampled α (fun n X => (F n X + t * G n X)^2) n =
      sampled α (fun n X => F n X ^ 2) n +
      2*t * sampled α (fun n X => F n X * G n X) n +
        t^2 * sampled α (fun n X => G n X ^ 2) n := by
  have he (n : ℕ) (X : Frame (W n)) : (F n X + t * G n X)^2 =
      F n X ^ 2 + 2*t * (F n X * G n X) + t^2 * G n X ^ 2 := by ring
  simp only [he,sampled_affine]

theorem equilibrium_expand (hω : (ω : Filter ℕ) ≤ atTop)
    (ha : ∀ i, Weight z (α i)) (hf : Bdd F) (hg : Bdd G) (t : ℝ) :
    equilibrium ω α (fun n X => (F n X + t * G n X)^2) =
      equilibrium ω α (fun n X => F n X ^ 2) +
      2*t * equilibrium ω α (fun n X => F n X * G n X) +
        t^2 * equilibrium ω α (fun n X => G n X ^ 2) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  have h₁ := sampled_limit hω ha (hA.pow 2).bdd
  have h₂ := (sampled_limit hω ha (hA.product hB).bdd).const_mul (2*t)
  have h₃ := (sampled_limit hω ha (hB.pow 2).bdd).const_mul (t^2)
  exact tendsto_nhds_unique (sampled_limit hω ha ((hA.affine hB t).pow 2).bdd)
    (((h₁.add h₂).add h₃).congr' (Eventually.of_forall fun n =>
      (sampled_expand α F G t n).symm))

theorem equilibrium_bound (hω : (ω : Filter ℕ) ≤ atTop)
    (ha : ∀ i, Weight z (α i)) (hf : Bound F 1) :
    |equilibrium ω α F| ≤ equilibrium ω α (1 : Obs W) := by
  apply le_of_tendsto_of_tendsto (sampled_limit hω ha hf.bdd).abs
    (sampled_limit hω ha UnitTest.one.2.bdd)
  exact Eventually.of_forall fun n => by
    rw [sampled_one]
    simpa only [mul_one] using sampled_bound hf α n

theorem equilibrium_law (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (ha : ∀ i, Weight z (α i)) : Law (equilibrium (W:=W) ω α) := by
  refine ⟨?_,fun _ hf => equilibrium_bound hω ha hf.2,?_,?_,?_,?_⟩
  · exact (abs_nonneg _).trans (equilibrium_bound hω ha (UnitTest.one (W:=W)).2)
  · intro F hf
    have hh := hf.2.pow 2
    rw [one_pow] at hh
    exact (le_abs_self _).trans (equilibrium_bound hω ha hh)
  · rintro F ⟨A,hA⟩
    exact ge_of_tendsto (sampled_limit hω ha (hA.pow 2).bdd)
      (Eventually.of_forall (sampled_sq_nn α F))
  · exact fun _ _ hf hg => equilibrium_expand hω ha hf hg
  exact fun _ ht hb _ he => spatial_average hω hz ha ht hb he

end AlternatingHeight.Point.Cell.Sublinear
