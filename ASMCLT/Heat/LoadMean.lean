module

public import ASMCLT.Heat.CompareRunsSum

@[expose] public section

/-! Drift of a difference of centered tents, separating the exceptional
length contribution before taking second moments. -/

open Finset ASM.Paper.Surface
open scoped Classical BigOperators
noncomputable section
namespace AlternatingHeight.Heat.Triangle

open Moves FlatEdge Embed
variable {n L R K : ℕ} {S T : Finset Lattice} {ε : ℝ}

theorem count_mean (W : ASM n) (S T : Finset Lattice) (K : ℕ) :
    (𝔼 x : Board S W, longCount T K x.val) = longMean S T K W := by
  rw [longMean,←expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp only [longCount,←sum_boole,ite_not]

theorem exceptional_mean (W : ASM n) (L K : ℕ) (hε : 0 < ε) (hr : 0 < R)
    (hi : S ⊆ sites n) (ht : ∀ c ∈ T, Sweep.square c (2*R) ⊆ S) :
    (𝔼 x : Board S W, exceptional S T R L K x.val) ≤
      windowFactor R * (40 * ε * #S + (200/ε^3) * longMean S T K W) := by
  have h := expect_le_expect (s := (univ : Finset (Board S W))) fun x _ =>
    exceptional_bound x.val L K hε hr (fun _ hp => Moves.subset (hi hp)) ht
  simp only [←div_mul_eq_mul_div,←mul_expect,expect_add_distrib,Fintype.expect_const,
    count_mean] at h
  exact h

def lossFactor (R K : ℕ) (ε : ℝ) :=
  72 * (2*(K:ℝ)+1)^4 + 2 * windowFactor R * (200/ε^3)

def runFactor (R : ℕ) := 160000 * (2 / (R:ℝ)^3)^2

theorem work_pair (hr : 0 < R) (hK : 4*R+10 ≤ K) (hi : S ⊆ sites n)
    (hs : ∀ c ∈ T, Sweep.square c K ⊆ S) (hL : #S ≤ L) (hε : 0 < ε)
    {W V : ASM n} (π : Paired S L W V) :
    π.avg (work T R L) ≤
      runFactor R * (runsMean S T R K W + runsMean S T R K V) +
      lossFactor R K ε * (longMean S T K W + longMean S T K V) +
      160 * windowFactor R * ε * #S := by
  have ht (c : Lattice) (hc : c ∈ T) : Sweep.square c (2*R) ⊆ S :=
    (Sweep.sub_square (show 2*R ≤ K by omega)).trans (hs c hc)
  refine (avg_split_work π ht K).trans ?_
  have h := shortWork_pair hr hK hi hs hL W V
  have ha := exceptional_mean W L K hε hr hi ht
  have hb := exceptional_mean V L K hε hr hi ht
  unfold lossFactor runFactor
  linarith only [h,ha,hb]

theorem budget (hr : 0 < R) :
    ∃ ε > (0:ℝ), ∃ η > (0:ℝ),
      ((R:ℝ)^4 * (160 * windowFactor R * ε) ≤ 1) ∧
      ∀ K, (R:ℝ)^4 * lossFactor R K ε * η ≤ (2*(K:ℝ)+1)^4 := by
  have hw : 0 ≤ windowFactor R := by unfold windowFactor; positivity
  let ε := (1 + (R:ℝ)^4 * (160 * windowFactor R))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  let A := 2 * windowFactor R * (200/ε^3)
  have ha : 0 ≤ A := by unfold A; positivity
  let η := ((R:ℝ)^4 * (72 + A))⁻¹
  have hη : 0 < η := by unfold η; positivity
  refine ⟨ε,he,η,hη,?_,?_⟩
  · rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he.le).trans_eq ?_
    exact mul_inv_cancel₀ (by positivity)
  intro K
  let B := (2*(K:ℝ)+1)^4
  have hb : 1 ≤ B := one_le_pow₀ (by simp)
  have h : lossFactor R K ε ≤ (72+A)*B := by
    change 72*B+A ≤ (72+A)*B
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right ha hb)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (R:ℝ)^4)) hη.le).trans_eq ?_
  rw [←mul_assoc,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]

theorem scale {A N Z F D m η : ℝ} (hr : 0 < R)
    (h₁ : (R:ℝ)^4 * (160 * windowFactor R * ε) ≤ 1)
    (h₂ : (R:ℝ)^4 * lossFactor R K ε * η ≤ (2*(K:ℝ)+1)^4)
    (he : 0 < ε) (hm : m ≤ N^2)
    (hf : F ≤ A * (R:ℝ)^2 * N^2)
    (ht : (2*(K:ℝ)+1)^4 * D ≤ η*N^2)
    (hz : Z ≤ runFactor R * F + lossFactor R K ε * D + 160 * windowFactor R * ε * m) :
    (R:ℝ)^4 * Z ≤ (640000*A+2)*N^2 := by
  have hw : 0 ≤ windowFactor R := by unfold windowFactor; positivity
  have hb : 0 ≤ lossFactor R K ε := by unfold lossFactor; positivity
  have h : (R:ℝ)^4 * (lossFactor R K ε * D) ≤ N^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (2*(K:ℝ)+1)^4 by positivity)
    calc
      _ = (R:ℝ)^4 * lossFactor R K ε * ((2*(K:ℝ)+1)^4 * D) := by ring
      _ ≤ (R:ℝ)^4 * lossFactor R K ε * (η*N^2) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  have ha : (R:ℝ)^4 * (runFactor R * F) ≤ 640000*A*N^2 := by
    unfold runFactor
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
      (by positivity : 0 ≤ 160000 * (2 / (R:ℝ)^3)^2)) (by positivity)).trans_eq ?_
    field_simp
    ring
  have hc : (R:ℝ)^4 * (160 * windowFactor R * ε * m) ≤ N^2 := by
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    exact mul_le_of_le_one_left (sq_nonneg _) h₁
  apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (R:ℝ)^4)).trans
  linarith only [h,ha,hc]

theorem scaled_work {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)] {U : Tile n}
    (π : ∀ u : Period N k, Coupling U L u)
    (hr : 0 < R) (hK : 4*R+10 ≤ K) (hs : ∀ c ∈ T, Sweep.square c K ⊆ free n)
    (hl : (size n)^2 ≤ L) {η A : ℝ} (he : 0 < ε)
    (h₁ : (R:ℝ)^4 * (160 * windowFactor R * ε) ≤ 1)
    (h₂ : (R:ℝ)^4 * lossFactor R K ε * η ≤ (2*(K:ℝ)+1)^4)
    (hf : (𝔼 u : Period N k, (runsMean (free n) T R K (board U) +
      runsMean (free n) T R K (board (sample n u)))) ≤ A*(R:ℝ)^2*(n:ℝ)^2)
    (ht : (2*(K:ℝ)+1)^4 * (𝔼 u : Period N k, (longMean (free n) T K (board U) +
      longMean (free n) T K (board (sample n u)))) ≤ η*(n:ℝ)^2) :
    (R:ℝ)^4 * (𝔼 u, (π u).avg (work T R L)) ≤ (640000*A+2)*(n:ℝ)^2 := by
  have hm : #(free n) ≤ n^2 := by
    apply card_image_le.trans
    simp only [sites,card_Icc_prod,Int.card_Icc,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hL := hm.trans ((Nat.pow_le_pow_left (show n ≤ size n by unfold size; omega) 2).trans hl)
  have hz := expect_le_expect (s := (univ : Finset (Period N k))) fun u _ =>
    work_pair hr hK (free_subset n) hs hL he (π u)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,
    Fintype.expect_const] at hz
  exact scale (m := #(free n)) hr h₁ h₂ he (by exact_mod_cast hm) hf ht hz

end AlternatingHeight.Heat.Triangle
