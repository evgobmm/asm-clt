module

public import ASMPoint.CalEnergy
public import ASMPoint.Constitutive

/-! The smoothed sample is the finite response used for calibration. Its
energy and its mass distance to the original sample are controlled by
the same resolvent pairing. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Moves

variable {n : ℕ} {V : ASM n} {t C : ℝ} {f : Plane → ℝ} {ω : Ultrafilter ℕ}

abbrev mass (V : ASM n) := Edge.scaledMass (rates V)
abbrev op (V : ASM n) := Edge.operator (rates V)
abbrev value (V : ASM n) (f : Plane → ℝ) := Edge.sampled (rates V) f
abbrev solve (V : ASM n) (f : Plane → ℝ) (t : ℝ) := res (op V) t (value V f)

def site (f : Plane → ℝ) (n : ℕ) (p : Lattice) := f (meshPoint n p)
def wt (a : Plane → ℝ) (n : ℕ) (p : Lattice) := site a n p / n
def atRoot (V : ASM n) (f : Plane → ℝ) : Labels V := fun e => site f n (root e)

theorem rev (hn : 0 < n) (V : ASM n) : Reversible (mass V) (op V) :=
  ((Edge.bulk_four V).links hn).reversible

theorem pair_action (hn : 0 < n) (q b : Labels V) :
    interaction q b = Heat.pair (mass V) b (op V q) := by
  rw [interaction,mass,Edge.scaledMass,Network.markWeight,op,Edge.operator,
    pair_scale,(net V).pair_K,← mul_assoc,div_mul_cancel₀ _ (by positivity : (n:ℝ)^2 ≠ 0)]
  exact div_eq_inv_mul ..

theorem pair_flip (hn : 0 < n) (q b : Labels V) :
    interaction q b = Heat.pair (mass V) q (op V b) := by
  rw [pair_action hn,(rev hn V).energy_symm]

theorem sample_bound (hn : 0 < n) (V : ASM n) (hf : ∀ x, |f x| ≤ C) :
    Heat.pair (mass V) (value V f) (value V f) ≤ 6 * C^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Edge.bulk_four V).mass_bound (sq_nonneg _))
  rw [Heat.pair,sum_mul]
  apply sum_le_sum
  intro e _
  rw [← sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    (((Edge.bulk_four V).sample_abs hf e).trans (le_abs_self _))) ((rev hn V).mass_pos _).le

theorem solve_bound (hn : 0 < n) (ht : 0 ≤ t) (hf : ∀ x, |f x| ≤ C) :
    ∀ e, |solve V f t e| ≤ C :=
  (rev hn V).res_bound ht ((Edge.bulk_four V).sample_abs hf)

theorem solve_energy (hn : 0 < n) (ht : 0 ≤ t) (V : ASM n) (f : Plane → ℝ) :
    marked V (solve V f t) / Fintype.card (States V) ≤
      interaction (solve V f t) (value V f) := by
  change interaction (solve V f t) (solve V f t) ≤ _
  rw [pair_action hn,pair_action hn]
  let q := solve V f t
  have hr := rev hn V
  have he := hr.diff_eq ht (value V f)
  change value V f - q = t • op V q at he
  rw [← sub_nonneg,← pair_sub_left,he,Heat.pair_comm,pair_smul]
  exact mul_nonneg ht (hr.sq_nonneg _)

local notation "ℓ" => (ω : Filter ℕ)

theorem sample_limit (W : Background) (hl : ℓ ≤ atTop) (hf : Effective.Test liquid f) :
    Tendsto (fun p : ℝ × ℕ => interaction (solve (W p.2) f p.1) (value (W p.2) f))
      (shortTime ℓ) (𝓝 (cost f)) := by
  rw [← form_cost W hl hf]
  apply (Edge.label_res hl (Eventually.of_forall fun n => Edge.bulk_four (W n)) hf hf).congr'
  filter_upwards [shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl)] with p hn
  exact (pair_flip hn _ _).symm

theorem mass_limit (W : Background) (hl : ℓ ≤ atTop) (hf : Effective.Test liquid f) :
    Tendsto (fun p : ℝ × ℕ =>
      let d := solve (W p.2) f p.1 - value (W p.2) f
      Heat.pair (mass (W p.2)) d d) (shortTime ℓ) (𝓝 0) := by
  have hh := Edge.label_bound hl (Eventually.of_forall fun n => Edge.bulk_four (W n))
    (fun _ hx => SmoothGrid.liquid_regular hx) hf
  obtain ⟨D,hD⟩ := hh.energy
  have h₀ := (shortTime.zero (l := ℓ)).mul_const D
  rw [zero_mul] at h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
  · filter_upwards [shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl)] with p hn
    exact (rev hn (W p.2)).sq_nonneg _
  filter_upwards [shortTime.size.eventually ((eventually_gt_atTop 0).filter_mono hl),
    shortTime.size.eventually hD,shortTime.pos] with p hn hd ht
  let g := value (W p.2) f
  let q := solve (W p.2) f p.1
  have hu : Heat.pair (mass (W p.2)) (q-g) (q-g) =
      Heat.pair (mass (W p.2)) (g-q) (g-q) := by
    simp only [pair_sub_left,pair_sub]
    ring
  apply hu.le.trans
  exact ((rev hn (W p.2)).res_close ht.le g).trans (mul_le_mul_of_nonneg_left hd ht.le)

end AlternatingHeight.Point.Cell.Cal
