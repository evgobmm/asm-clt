module

public import ASMPoint.SubCurrent
public import ASMPoint.SubEquilibrium

/-! Superposition transfers the weighted fourth-moment estimate to the joint local law. The mean-zero condition is required only for the superposition. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Real Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k : ℕ}
  {α : Fin k → Weights} {Q : Fin k → Field W} {F : Obs W}

def currents (ω : Ultrafilter ℕ) (α : Fin k → Weights)
    (Q : Fin k → Field W) : Current W :=
  fun t F => ∑ i, responseLimit ω (α i) (Q i) t F

theorem current_limit (hω : (ω : Filter ℕ) ≤ atTop)
    (hc : Cluster ω z α Q) (t : Lattice) (hf : Bdd F) :
    Tendsto (fun n => ∑ i, correlate (α i) (Q i) t F n)
      (ω : Filter ℕ) (𝓝 (currents ω α Q t F)) :=
  tendsto_finsetSum univ fun i _ =>
    correlate_limit hω (hc i).modest (hc i).weight t hf

theorem current_cocycle (hω : (ω : Filter ℕ) ≤ atTop)
    (hc : Cluster ω z α Q) : Cocycle (currents ω α Q) := by
  intro s t F hf
  rw [currents,currents,currents,← sum_add_distrib]
  exact sum_congr rfl fun i _ =>
    response_cocycle hω (hc i).modest (hc i).weight s t F hf

theorem current_centered (hω : (ω : Filter ℕ) ≤ atTop)
    (hc : Cluster ω z α Q) (hm : Balanced ω α Q) (d : Bool) :
    currents ω α Q (dir d) 1 = 0 := by
  apply tendsto_nhds_unique (current_limit hω hc _ UnitTest.one.2.bdd)
  simp only [correlate_one]
  exact hm _ (dir_ok d)

theorem individual_moment (hω : (ω : Filter ℕ) ≤ atTop)
    (hc : Cluster ω z α Q) (t : Lattice) (i : Fin k) :
    ∃ K ≥ (0:ℝ), ∀ F A, Bound F A →
      responseLimit ω (α i) (Q i) t F ^ 2 ≤
        K * A * √(equilibrium ω α (fun n X => F n X ^ 2)) := by
  have hi := (hc i).weight
  obtain ⟨K,hK,hu⟩ := asymptotic_moment hω hi.wet (hc i).modest hi.stable hi.focus t
  refine ⟨K,hK,fun F A hf => ?_⟩
  have hv := sampled_limit hω (fun j => (hc j).weight) (hf.pow 2).bdd
  apply le_of_tendsto_of_tendsto (correlate_limit hω (hc i).modest hi t hf.bdd |>.pow 2)
    (hv.sqrt.const_mul (K*A))
  filter_upwards [hu] with n hn
  apply (hn F A hf).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hf.nonneg)
  apply sqrt_le_sqrt
  rw [sampled_sum]
  exact single_le_sum (fun j _ => readout_sq_nn (α j) F n) (mem_univ i)

theorem current_paired (hω : (ω : Filter ℕ) ≤ atTop)
    (hc : Cluster ω z α Q) (t : Lattice) :
    Paired (equilibrium ω α) (currents ω α Q t) := by
  constructor
  · intro F G hf hg c
    rw [currents,currents,currents,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ =>
      response_linear hω (hc i).modest (hc i).weight t hf hg c
  choose K hK hk using individual_moment hω hc t
  refine ⟨(#(univ : Finset (Fin k)):ℝ) * ∑ i, K i,
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hK i),fun F A hf => ?_⟩
  rw [currents]
  refine (sum_square_bound univ _).trans ?_
  rw [mul_assoc _ (∑ i, K i),mul_assoc (#(univ : Finset (Fin k)):ℝ),sum_mul,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hk i F A hf) (Nat.cast_nonneg _)

theorem current_growth (hω : (ω : Filter ℕ) ≤ atTop)
    (hc : Cluster ω z α Q) (hm : Balanced ω α Q) :
    Growth (currents ω α Q) := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl h =>
    intro ε he
    refine ⟨0,le_rfl,fun t F _ => ?_⟩
    rw [currents,sum_of_isEmpty,_root_.abs_zero,add_zero]
    positivity
  | inr h =>
    have hz := (hc (Classical.choice h)).weight.wet
    exact (current_cocycle hω hc).sublinear
      (equilibrium_law hω hz (fun i => (hc i).weight))
      (fun _ => current_paired hω hc _) (current_centered hω hc hm)

end AlternatingHeight.Point.Cell.Sublinear
