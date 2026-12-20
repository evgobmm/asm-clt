module

public import ASMPoint.Response

/-! Incidence identities for a block observation and the increment of a smooth probe.
The factor of two on singleton rises is already part of the network multiplicity. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

variable {n r : ℕ} {W : ASM n} {p : Lattice} {t : ℝ}

def crop (p : Lattice) (r : ℕ) (e : Rises W) :=
  𝔼 y ∈ Sweep.square p r, if y ∈ e.support then (1:ℝ) else 0

def sample (W : ASM n) (p : Lattice) (r : ℕ) (t : ℝ) (s : States W) :=
  t * block p r s.val

def centeredProbe (P : ℝ → ℝ) (X : States W → ℝ) (s : States W) :=
  P (X s) - 𝔼 a, P (X a)

def out (X : Rises W → ℝ) (s : States W) : ℝ :=
  ∑ e : Rises W, if e.lo = s then (net W).mult e * X e else 0

def rising (X : Rises W → ℝ) : ℝ :=
  (∑ e, (net W).mult e * X e) / Fintype.card (States W)

def intensity (p : Lattice) (r : ℕ) (s : States W) := out (crop p r) s

theorem rising_expect (X : Rises W → ℝ) : rising X = 𝔼 s, out X s := by
  rw [rising,Fintype.expect_eq_sum_div_card]
  simp only [out]
  rw [sum_comm]
  simp

theorem rising_mul (X : Rises W → ℝ) (f : States W → ℝ) :
    rising (fun e => X e * f e.lo) = 𝔼 s, out X s * f s := by
  rw [Fintype.expect_eq_sum_div_card,rising]
  simp only [out,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [mul_assoc]

theorem rising_mono {X Y : Rises W → ℝ} (h : ∀ e, X e ≤ Y e) : rising X ≤ rising Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (h _) ((net W).mult_pos e).le) (by positivity)

theorem rising_abs (X : Rises W → ℝ) : |rising X| ≤ rising (fun e => |X e|) := by
  rw [rising,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [abs_mul,abs_of_pos ((net W).mult_pos _)] using
    abs_sum_le_sum_abs (fun e => (net W).mult e * X e) univ

theorem rising_sub (X Y : Rises W → ℝ) :
    rising (fun e => X e - Y e) = rising X - rising Y := by
  simp only [rising,mul_sub,sum_sub_distrib,sub_div]

theorem rising_scale (a : ℝ) (X : Rises W → ℝ) :
    rising (fun e => a * X e) = a * rising X := by
  unfold rising
  simp_rw [mul_left_comm _ a]
  rw [← mul_sum,mul_div_assoc]

theorem sample_zero (W : ASM n) (p : Lattice) (r : ℕ) (t : ℝ) :
    𝔼 s, sample W p r t s = 0 := by
  simp only [sample,← mul_expect,← board_integral,block_centered,mul_zero]

theorem probe_zero (X : States W → ℝ) (P : ℝ → ℝ) : 𝔼 s, centeredProbe P X s = 0 := by
  simp only [centeredProbe,expect_sub_distrib,Fintype.expect_const,sub_self]

theorem crop_mem (p : Lattice) (r : ℕ) (e : Rises W) : crop p r e ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · apply expect_nonneg
    intro i _
    split <;> norm_num
  · apply expect_le (square_ne _ _)
    intro i _
    split <;> norm_num

theorem sample_jump (hs : Sweep.square p r ⊆ Moves.box n) (t : ℝ) (e : Rises W) :
    sample W p r t e.hi - sample W p r t e.lo = t * crop p r e := by
  unfold sample block
  rw [← mul_sub, ← expect_sub_distrib]
  congr 1
  apply expect_congr rfl
  intro y hy
  simp [latticeHeight, e.change (hs hy)]

theorem sample_covariance (hs : Sweep.square p r ⊆ Moves.box n) (t : ℝ)
    {F : States W → ℝ} {q : Rises W → ℝ} (h : Response W F q) :
    (𝔼 s, sample W p r t s * F s) = t * rising (fun e => crop p r e * q e) := by
  rw [← h.divergence, Fintype.expect_eq_sum_div_card,(net W).adjoint,rising,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [Network.mass, Network.d]
  change _ * ((sample W p r t e.hi - sample W p r t e.lo) / _) * _ = _
  rw [sample_jump hs]
  have hh := (net W).len_pos e
  field_simp

theorem probe_covariance {P : ℝ → ℝ} (hs : Sweep.square p r ⊆ Moves.box n) (t : ℝ)
    {q : Rises W → ℝ} (h : Response W (centeredProbe P (sample W p r t)) q) :
    (𝔼 s, sample W p r t s * P (sample W p r t s)) =
      t * rising (fun e => crop p r e * q e) := by
  simpa only [centeredProbe, mul_sub,expect_sub_distrib,← expect_mul,sample_zero,zero_mul,sub_zero]
    using sample_covariance hs t h

def interaction (q b : Rises W → ℝ) : ℝ :=
  (net W).pairing (rates W).z (rates W).coeff b q / Fintype.card (States W)

theorem Response.test {F : States W → ℝ} {q : Rises W → ℝ} (h : Response W F q)
    (b : Rises W → ℝ) :
    interaction q b = rising (fun e => b e * (F e.hi - F e.lo)) := by
  unfold interaction Network.pairing rising
  congr 1
  apply sum_congr rfl
  intro e _
  change b e * action W q e = _
  rw [h.eqn, Network.mass,Network.d]
  change b e * (_ * ((F e.hi - F e.lo) / _)) = _
  have hh := (net W).len_pos e
  field_simp

variable {P D : ℝ → ℝ} {K : ℝ}

theorem probe_jump (hP : SmoothProbe P D K) (hs : Sweep.square p r ⊆ Moves.box n)
    (ht : 0 ≤ t) (e : Rises W) :
    let F := centeredProbe P (sample W p r t)
    F e.hi - F e.lo ∈ Set.Icc (0:ℝ) (K * (t * crop p r e)) := by
  have hh : 0 ≤ t * crop p r e := mul_nonneg ht (crop_mem _ _ _).1
  simp only [centeredProbe,sub_sub_sub_cancel_right]
  exact ⟨sub_nonneg.mpr (hP.increasing (sub_nonneg.mp ((sample_jump hs t e).symm ▸ hh))),
    (le_abs_self _).trans ((hP.lip _ _).trans_eq (by rw [sample_jump hs,abs_of_nonneg hh]))⟩

theorem probe_d (hP : SmoothProbe P D K) (hs : Sweep.square p r ⊆ Moves.box n)
    (ht : 0 ≤ t) (e : Rises W) :
    (net W).d (centeredProbe P (sample W p r t)) e ∈ Set.Icc (0:ℝ) (K*t) := by
  obtain ⟨h₁,h₂⟩ := probe_jump hP hs ht e
  refine ⟨div_nonneg h₁ ((net W).len_pos e).le, ?_⟩
  apply (div_le_iff₀ ((net W).len_pos e)).mpr
  have hk := hP.nonneg
  exact h₂.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht (crop_mem _ _ _).2) hk).trans
    (le_mul_of_one_le_right (by positivity) (len_one _)))

end AlternatingHeight.Point
