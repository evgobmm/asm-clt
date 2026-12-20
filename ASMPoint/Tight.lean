module

public import ASMPoint.Label

/-! A self-consistent bound for the second moment. The error in the evaluation formula is small relative to the standard deviation of the source. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n A a : ℕ} {z : Plane} {x : ℕ → Plane} {v : Centers}
    {W : Background} {H c C K : ℝ} {P D : ℝ → ℝ}

theorem sqrtwidth_zero :
    Tendsto (fun n => scale n * √(2*(width n:ℝ)+1)) atTop (𝓝 0) := by
  have h := ((width_small.const_mul 2).add log_atTop.inv_tendsto_atTop).sqrt
  rw [mul_zero,zero_add,sqrt_zero] at h
  apply h.congr'
  filter_upwards [log_atTop.eventually (eventually_gt_atTop 0)] with n hn
  rw [scale,Pi.inv_apply,← mul_div_assoc,← one_div (log n),← add_div,sqrt_div (by positivity),
    div_eq_inv_mul]

theorem relative_zero (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) (W : Background)
    (A a : ℕ) (H c C : ℝ) :
    Tendsto (fun n => relativeCost (W n) (location x n) A a H c C (activity z)) atTop (𝓝 0) := by
  have ht := ((local_fourth hz hx W).mul_const (4*(1+3*C))).sqrt.sqrt
  have hs := ((scale_zero.mul_const (√(unitCost a H c))).add
    (sqrtwidth_zero.mul_const (4* (2^13*fourthCost a H c C)))).add (ht.const_mul (costBound A))
  simp only [zero_mul,mul_zero,sqrt_zero,zero_add] at hs
  apply hs.congr'
  exact Eventually.of_forall fun n => by
    unfold relativeCost localCost siteError factor
    ring

def scaledMean (W : Background) (v : Centers) (P : ℝ → ℝ) (n : ℕ) :=
  scale n * u (current W v P n) (v n)

theorem relative_evaluation (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (W : Background) (hP : SmoothProbe P D K) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      |meanForce W (location x) P n - activity z * scaledMean W (location x) P n| ≤
        δ n * sd (forcing (W:=W) (location x) P n) := by
  obtain ⟨A,C,_,h⟩ := buffered hz hx W hP
  obtain ⟨a,H,c,_,_,_,hr⟩ := block_runs hz hx
  refine ⟨_,relative_zero hz hx W A a H c C,?_⟩
  filter_upwards [h,hr,current_covariance W _ P (block_inside hz hx)] with n hb hn he
  rw [he]
  exact hb.relative (hn (W n)) _

theorem uniform_u (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (W : Background) (hP : SmoothProbe P D K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      |scaledMean W (location x) P n| ≤ M * sd (forcing (W:=W) (location x) P n) := by
  obtain ⟨A,C,_,h⟩ := buffered hz hx W hP
  refine ⟨costBound A * √(√(4*(1+3*C))),mul_nonneg (costBound_nn _) (sqrt_nonneg _),?_⟩
  filter_upwards [h] with n h
  have ht := h.center (fun _ => 1)
  rw [scaledMean,abs_mul,abs_of_nonneg (show 0 ≤ scale n from inv_nonneg.mpr (sqrt_nonneg _))]
  simpa only [dual_one,factor,one_pow,Fintype.expect_const,one_mul] using ht

theorem linear_identity (W : Background) (v : Centers) (n : ℕ) :
    (sd (forcing (W:=W) v id n))^2 = 1 + meanForce W v id n := by
  rw [sd_sq]
  simp only [forcing,centeredProbe,meanForce,averaged,sample_zero,id_eq,sub_zero,sq]

theorem sd_one {U : ASM n} (F : States U → ℝ) : 1 ≤ sd F :=
  one_le_sqrt.mpr (le_add_of_nonneg_right (expect_nonneg fun _ _ => sq_nonneg _))

theorem tight_sd (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) (W : Background) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, sd (forcing (W:=W) (location x) id n) ≤ M := by
  obtain ⟨δ,hδ,hd⟩ := relative_evaluation hz hx W linear_probe
  obtain ⟨M,hM,he⟩ := uniform_u hz hx W linear_probe
  have ha := activity_pos hz
  refine ⟨2+activity z*M,by linarith [mul_nonneg ha.le hM],?_⟩
  filter_upwards [hd,he,hδ.eventually_le_const one_pos] with n h₁ h₂ h₃
  let σ := sd (forcing (W:=W) (location x) id n)
  have hs : 1 ≤ σ := sd_one _
  have h₄ := (le_abs_self _).trans (h₁.trans
    (mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hs)))
  have h₅ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) ha.le
  have h₆ : σ ^ 2 = _ := linear_identity W (location x) n
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hs)
  linarith only [h₄,h₅,h₆,hs]

theorem block_tight (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z)) (W : Background) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, (𝔼 s, (averaged W (location x) n s)^2) ≤ M := by
  obtain ⟨M,_,h⟩ := tight_sd hz hx W
  refine ⟨M^2,sq_nonneg _,?_⟩
  filter_upwards [h] with n hn
  have hh := pow_le_pow_left₀ (sd_pos _).le hn 2
  rw [linear_identity] at hh
  simp only [meanForce,id_eq,← sq] at hh
  linarith only [hh]

end AlternatingHeight.Point
