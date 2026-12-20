module

public import ASMPoint.SubCorrelation
public import ASMPoint.Mixture

/-! Unnormalized local law from the sum of squared weights. Translation invariance holds for bounded observations, including ones which vary with the board size. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k n : ℕ}
  {α : Fin k → Weights} {F G : Obs W} {a : Weights} {A B : ℝ}

def sampled (α : Fin k → Weights) (F : Obs W) (n : ℕ) :=
  ∑ p ∈ sites n, sigma α n p * 𝔼 x, F n (p,x)

def equilibrium (ω : Ultrafilter ℕ) (α : Fin k → Weights) (F : Obs W) :=
  limUnder (ω : Filter ℕ) (sampled α F)

theorem sampled_sum (α : Fin k → Weights) (F : Obs W) (n : ℕ) :
    sampled α F n = ∑ i, readout (α i) F n := by
  simp only [sampled,sigma,readout,sum_mul]
  rw [sum_comm]

theorem sampled_one (α : Fin k → Weights) (W : Background) (n : ℕ) :
    sampled α (1 : Obs W) n = ∑ p ∈ sites n, sigma α n p := by
  simp only [sampled,Pi.one_apply,Fintype.expect_const,mul_one]

theorem sampled_sq_nn (α : Fin k → Weights) (F : Obs W) (n : ℕ) :
    0 ≤ sampled α (fun n X => F n X ^ 2) n :=
  sum_nonneg fun _ _ => mul_nonneg (sigma_nn ..) (expect_nonneg fun _ _ => sq_nonneg _)

theorem sampled_bound (hf : Bound F A) (α : Fin k → Weights) (n : ℕ) :
    |sampled α F n| ≤ (∑ p ∈ sites n, sigma α n p)*A := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_of_nonneg (sigma_nn ..)]
  exact mul_le_mul_of_nonneg_left (mean_bound hf ..) (sigma_nn ..)

theorem active_bound (ha : ∀ i, Weight z (α i)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∑ p ∈ sites n, sigma α n p ≤ C := by
  choose C hp hc using fun i => (ha i).stable
  refine ⟨1 + ∑ i, C i,add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => (hp i).le),?_⟩
  filter_upwards [eventually_all.mpr hc] with n hn
  rw [show (∑ p ∈ sites n, sigma α n p) = ∑ i, ∑ p ∈ sites n, α i n p ^ 2 from sum_comm]
  exact (sum_le_sum (fun i _ => hn i _)).trans (le_add_of_nonneg_left zero_le_one)

theorem sampled_limit (hω : (ω : Filter ℕ) ≤ atTop)
    (ha : ∀ i, Weight z (α i)) (hf : Bdd F) :
    Tendsto (sampled α F) (ω : Filter ℕ) (𝓝 (equilibrium ω α F)) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,_,hB⟩ := active_bound ha
  apply bounded_ultralimit (a:=-(B*A)) (b:=B*A)
  filter_upwards [hB.filter_mono hω] with n hn
  exact abs_le.mp ((sampled_bound hA α n).trans (mul_le_mul_of_nonneg_right hn hA.nonneg))

theorem readout_shift (ha : Weight z a) (hf : Bdd F) (t : Lattice) :
    Tendsto (fun n => readout a (shift t F) n - readout a F n) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hf
  have h := hA.nonneg
  exact ha.change t (fun n p => 𝔼 x, F n (p,x)) (B:=A+1) (by positivity)
    (Eventually.of_forall fun _ _ => (mean_bound hA ..).trans (le_add_of_nonneg_right one_pos.le))

theorem equilibrium_shift (hω : (ω : Filter ℕ) ≤ atTop)
    (ha : ∀ i, Weight z (α i)) (hf : Bdd F) (t : Lattice) :
    equilibrium ω α (shift t F) = equilibrium ω α F := by
  have h₁ := (tendsto_finsetSum univ fun i _ => readout_shift (ha i) hf t).mono_left hω
  rw [sum_const_zero] at h₁
  have h₂ := sampled_limit hω ha hf
  obtain ⟨A,hA⟩ := hf
  apply tendsto_nhds_unique (sampled_limit hω ha (hA.translate t).bdd)
  rw [← zero_add (equilibrium ω α F)]
  apply (h₁.add h₂).congr'
  exact Eventually.of_forall fun n => by simp only [sampled_sum,sum_sub_distrib,sub_add_cancel]

end AlternatingHeight.Point.Cell.Sublinear
