module

public import ASMPoint.Singleton
public import ASMPoint.Region

/-! A deterministic bound on the spatial Dirichlet energy of every dual pairing with the elementary label. The constants are independent of the observation point within the buffered square. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n d : ℕ} {v p t : Lattice} {W : ASM n} {F : States W → ℝ}
    {q : Rises W → ℝ} {B C : ℝ}

def sd (F : States W → ℝ) := √(1 + 𝔼 s, (F s)^2)

theorem sd_pos (F : States W → ℝ) : 0 < sd F :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (expect_nonneg fun _ _ => sq_nonneg _))

theorem sd_sq (F : States W → ℝ) : (sd F)^2 = 1 + 𝔼 s, (F s)^2 :=
  sq_sqrt (add_nonneg zero_le_one (expect_nonneg fun _ _ => sq_nonneg _))

def dual (q : Rises W → ℝ) (T : States W → ℝ) (p : Lattice) :=
  𝔼 s, T s * label q s p

def factor (C : ℝ) (T : States W → ℝ) :=
  √(√((𝔼 s, (T s)^4) * (4*(1+3*C))))

def energyDensity (q : Rises W → ℝ) (d : ℕ) (B : ℝ) (p : Lattice) :=
  2^25 * baseCharge (rates W) q p / Fintype.card (States W) + 4*B^2 / Descend.penalty d

def density (q : Rises W → ℝ) (d : ℕ) (B : ℝ) (p : Lattice) :=
  √(energyDensity q d B p)

theorem density_nonneg (q : Rises W → ℝ) (d : ℕ) (B : ℝ) (p : Lattice) :
    0 ≤ density q d B p := sqrt_nonneg _

theorem density_sq (q : Rises W → ℝ) (d : ℕ) (B : ℝ) (p : Lattice) :
    (density q d B p)^2 = energyDensity q d B p := by
  have := base_nonneg (rates W) q p
  have := penalty_pos d
  exact sq_sqrt (by unfold energyDensity; positivity)

theorem density_total (hq : Response W F q) (S : Finset Lattice) (hs : S ⊆ sites n)
    (hsmall : (n:ℝ)^2 * (4*B^2/Descend.penalty d) ≤ 1) :
    (∑ p ∈ S, (density q d B p)^2) ≤ (2^13 * sd F)^2 := by
  have hk : ∀ e, 0 ≤ (net W).kappa (rates W).z (rates W).coeff e :=
    Board.kappa_nonneg _ _ (rates W).curl
  have he := total_charge (rates W) q hk S
  change _ ≤ 2 * marked W q at he
  rw [hq.energy] at he
  have hc : (#S:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Outer.card_sites_le n)
  have hh := (mul_le_mul_of_nonneg_right hc
    (div_nonneg (show 0 ≤ 4*B^2 by positivity) (penalty_pos d).le)).trans hsmall
  simp_rw [density_sq,energyDensity]
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul,mul_pow,sd_sq,
    Fintype.expect_eq_sum_div_card]
  exact (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2^25)) (by positivity)) hh).trans
    (by simp only [div_eq_mul_inv]; linarith only)

theorem Interior.local_site (h : Interior W v d C) (hp : p ∈ Sweep.square v d) :
    p ∈ sites n := h.buffer p hp (by simp [Sweep.mem_square])

theorem Interior.local_sites (h : Interior W v d C) : Sweep.square v d ⊆ sites n :=
  fun _ => h.local_site

theorem Interior.subbuffer (h : Interior W v (d+1) C) (hp : p ∈ Sweep.square v (d+1)) :
    Sweep.square p d ⊆ sites n := by
  apply Finset.Subset.trans _ (h.buffer p hp)
  intro t ht
  rw [Sweep.mem_square] at ht ⊢
  omega

theorem paired_step (h : Interior W v d C) (hB : 0 ≤ B) (hb : ∀ e, |q e| ≤ B)
    (hp : p ∈ Sweep.square v d) (ht : t ∈ Sweep.square v d) (hpt : UnitDir (t-p))
    (T : States W → ℝ) :
    |dual q T t - dual q T p| ≤ factor C T * (density q d B t + density q d B p) := by
  obtain _|d := d
  · exact absurd h.positive (lt_irrefl _)
  have hm := cost_second (h.runs p hp) (h.runs t ht) h.constant.le
  have hh := weighted_schwarz (fun s : States W => weight_pos (d+1) s.val p t) hm
    (fun s => label q s t - label q s p) T
  have he : (𝔼 s, expense q p t (d+1) s) ≤
      (density q (d+1) B t + density q (d+1) B p)^2 := by
    have ha := h.subbuffer hp
    have hd := h.subbuffer ht
    have hc := expense_total (rates W) q ha ha hd hd hpt hB hb
    have hn := mul_nonneg (density_nonneg q (d+1) B t) (density_nonneg q (d+1) B p)
    rw [Fintype.expect_eq_sum_div_card,add_sq,density_sq,density_sq]
    apply (div_le_div_of_nonneg_right hc (by positivity)).trans
    have hz : (Fintype.card (States W):ℝ) ≠ 0 := by positivity
    rw [add_div,mul_div_cancel_left₀ _ hz]
    have hnn := div_nonneg (show 0 ≤ 4*B^2 by positivity) (penalty_pos (d+1)).le
    unfold energyDensity
    simp only [States,div_eq_mul_inv] at hnn ⊢
    linarith only [hn,hnn]
  simp only [mul_sub,expect_sub_distrib] at hh
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _)
    (add_nonneg (density_nonneg ..) (density_nonneg ..)))
  rw [sq_abs,mul_pow,factor,sq_sqrt (sqrt_nonneg _),mul_comm (√_)]
  exact hh.trans (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))

end AlternatingHeight.Point
