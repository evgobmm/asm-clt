module

public import ASMCLT.Heat.Chains

@[expose] public section

/-! Uniform control of a periodic height in a square. A deviation of size
εr at one site persists on a translated square of side ⌊εr/4⌋. -/

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped BigOperators Classical Topology

namespace AlternatingHeight.Heat.Period
open Moves

variable {N r l : ℕ} {p q k : Lattice} {ε δ : ℝ}

private theorem box_card (l : ℕ) : #(Moves.box l) = (l+1)^2 := by
  rw [Moves.box,card_Icc_prod,Int.card_Icc,sq]
  congr 1

private theorem step_bound (u : Period N k) (hq : q ∈ Moves.box l) :
    (u.H q : ℝ) ∈ Set.Icc (0:ℝ) (2*l) := by
  have a := u.valid 0 (Set.mem_univ _) q (Set.mem_univ _)
  have b := u.valid q (Set.mem_univ _) 0 (Set.mem_univ _)
  have h := in_box.mp hq
  simp [distanceCost,u.zero] at a b
  constructor
  · exact_mod_cast (show 0 ≤ u.H q by omega)
  · exact_mod_cast (show u.H q ≤ 2*l by omega)

variable [NeZero N] [Nonempty (Period N k)]

theorem mean_plane (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (p : Lattice) : mean N k p = (k.1:ℝ)/N * p.1 + (k.2:ℝ)/N * p.2 := by
  rw [mean_eq,dotZ]
  push_cast
  ring

def Near (r : ℕ) (ε : ℝ) (u : Period N k) : Prop :=
  ∀ p ∈ Moves.box r, |dev p u| ≤ ε*r

private theorem dev_step (u : Period N k) (p : Lattice) (hq : q ∈ Moves.box l) :
    |dev p u - dev (p+q) u| ≤ 2*l := by
  have h₁ : 0 ≤ mean N k q := expect_nonneg fun v _ => (step_bound v hq).1
  have h₂ : mean N k q ≤ 2*l := expect_le univ_nonempty fun v _ => (step_bound v hq).2
  have h := step_bound (shift p u) hq
  rw [shift_H, Int.cast_sub] at h
  rw [abs_le,dev,dev,mean_add]
  constructor <;> linarith [h.1,h.2]

private theorem persistence (u : Period N k) (he : 0 < ε) (he' : ε ≤ 1) (hn : ¬ Near r ε u) :
    (ε*r/4)^2 * (ε*r/2)^2 ≤ ∑ q ∈ Moves.box (2*r), dev q u ^ 2 := by
  unfold Near at hn
  push Not at hn
  obtain ⟨p,hp,h⟩ := hn
  let l := ⌊ε*r/4⌋₊
  have hl : (l:ℝ) ≤ ε*r/4 := Nat.floor_le (by positivity)
  have hl' : ε*r/4 ≤ l + (1:ℝ) := (Nat.lt_floor_add_one _).le
  have hlr : l ≤ r := by
    have : (l:ℝ) ≤ r := by nlinarith [show 0 ≤ (r:ℝ) by positivity]
    exact_mod_cast this
  calc
    _ ≤ ∑ _q ∈ Moves.box l, (ε*r/2)^2 := by
      rw [sum_const,nsmul_eq_mul,box_card]
      push_cast
      gcongr
    _ ≤ _ := by
      apply sum_le_sum_of_injOn (p + ·)
      · exact fun _ _ _ _ h => add_left_cancel h
      · intro z hz
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
        rw [in_box] at hp hq ⊢
        simp only [Prod.fst_add, Prod.snd_add]
        omega
      · intro q hq
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (by positivity : 0 ≤ ε*r/2)]
        have a := abs_sub_abs_le_abs_sub (dev p u) (dev (p+q) u)
        linarith [dev_step u p hq]
      · intro z _ _
        exact sq_nonneg _

private theorem box_spread (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (hr : 0 < r) :
    (𝔼 u : Period N k, ∑ p ∈ Moves.box (2*r), dev p u ^ 2) ≤ 36 * (r:ℝ)^3 := by
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _p ∈ Moves.box (2*r), 4*(r:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb,hc,hd⟩ := in_box.mp hp
      have h := spread N k p.1.toNat p.2.toNat
      rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,Prod.mk.eta] at h
      apply h.trans
      exact_mod_cast (show p.1.toNat + p.2.toNat ≤ 4*r by omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,box_card]
      push_cast
      have h : (1:ℝ) ≤ r := by exact_mod_cast hr
      calc
        _ ≤ (3*(r:ℝ))^2 * (4*r) := by gcongr; linarith
        _ = _ := by ring

/-- The bound is independent of the period and winding numbers. -/
theorem max_spread (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1) :
    (𝔼 u : Period N k, if Near r ε u then (0:ℝ) else 1) ≤ (2304 / ε^4) / r := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (ε*r/4)^2 * (ε*r/2)^2)
  rw [mul_expect]
  apply le_trans _ ((box_spread N k hr).trans ?_)
  · apply expect_le_expect
    intro u _
    split
    · rw [mul_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · rename_i hn
      rw [mul_one]
      exact persistence u he he' hn
  · field_simp
    ring_nf
    exact le_rfl

theorem near_eventually (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)],
      (𝔼 u : Period N k, if Near r ε u then (0:ℝ) else 1) ≤ δ := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (2304 / (min ε 1)^4)).eventually_lt_const hd]
    with r hr h N i k j
  apply le_trans _ ((max_spread N k hr (lt_min he zero_lt_one) (min_le_right ..)).trans h.le)
  apply expect_le_expect
  intro u _
  by_cases hu : Near r (min ε 1) u
  · have hu' : Near r ε u := fun p hp => (hu p hp).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
    simp [hu,hu']
  simp only [ite_eq_right hu]
  split <;> norm_num

end AlternatingHeight.Heat.Period
