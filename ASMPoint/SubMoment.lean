module

public import ASMPoint.SubInterior
public import ASMPoint.SubView

/-! A weighted fourth-moment estimate for each local correlation. The estimate applies equally to the difference of a slowly varying weight and a fixed translate. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Real

variable {n : ℕ} {V : ASM n} {A B C H : ℝ}

theorem factor_power (hc : 0 ≤ C) {T : States V → ℝ} (hb : ∀ x, |T x| ≤ A) :
    (factor C T ^ 2)^2 ≤ A^2 * (4*(1+3*C)) * 𝔼 x, (T x)^2 := by
  have h₀ : 0 ≤ 𝔼 x, (T x)^4 := expect_nonneg fun _ _ => by positivity
  have h₁ : (𝔼 x, (T x)^4) ≤ A^2 * 𝔼 x, (T x)^2 := by
    rw [mul_expect]
    refine expect_le_expect fun x _ => ?_
    rw [show T x ^ 4 = T x ^ 2 * T x ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hb x).trans (le_abs_self _))) (sq_nonneg _)
  rw [factor,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 4*(1+3*C))).trans_eq (by ring)

variable {W : Background} {a : Weights} {Q : Field W} {F : Obs W}

def readout (a : Weights) (F : Obs W) (n : ℕ) :=
  ∑ p ∈ sites n, a n p^2 * 𝔼 x, F n (p,x)

def difference (Q : Field W) (t : Lattice) (F : Obs W) (n : ℕ) (p : Lattice) :=
  dual (Q n) (fun x => F n (p,x)) (p+t) - dual (Q n) (fun x => F n (p,x)) p

def correlate (a : Weights) (Q : Field W) (t : Lattice) (F : Obs W) (n : ℕ) :=
  ∑ p ∈ sites n, a n p * difference Q t F n p

theorem readout_sq_nn (a : Weights) (F : Obs W) (n : ℕ) :
    0 ≤ readout a (fun n X => F n X ^ 2) n :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)

theorem sum_factor (hc : 0 ≤ C) (hB : 0 ≤ B) (hf : Bound F A) (ha : Cap (a n) B) :
    (∑ p ∈ sites n, a n p^2 * (factor C fun x => F n (p,x))^2) ≤
      √(B * (4*(1+3*C))) * A * √(readout a (fun n X => F n X ^ 2) n) := by
  have hA := hf.nonneg
  let T := fun (p : Lattice) x => F n (p,x)
  let K := A^2 * (4*(1+3*C))
  let g := fun p => K * (a n p ^ 2 * 𝔼 x, (T p x)^2)
  have hk : 0 ≤ K := by unfold K; positivity
  have hg (p) : 0 ≤ g p :=
    mul_nonneg hk (mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (√_),sq_sqrt (by positivity),sq_sqrt (readout_sq_nn ..)]
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul (sites n) (f:=fun p => a n p^2)
    (g:=g) (r:=fun p => a n p^2 * (factor C (T p))^2) (fun _ _ => sq_nonneg _)
    (fun p _ => hg p) ?_).trans
  · apply (mul_le_mul_of_nonneg_right (ha _) (sum_nonneg fun p _ => hg p)).trans_eq
    simp only [g,← mul_sum,readout,T,K]
    ring
  intro p _
  rw [mul_pow]
  have hm := factor_power hc (T:=T p) (fun x => hf n (p,x))
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg ((a n p)^2))).trans_eq
  unfold g K
  ring

def clusterNorm (r : ℕ) (H B C : ℝ) :=
  (#(Sweep.square 0 r) * H) * multiplier r * √(B * (4*(1+3*C)))

theorem clusterNorm_nn (hH : 0 ≤ H) (B C : ℝ) (r : ℕ) :
    0 ≤ clusterNorm r H B C :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) (multiplier_nn _)) (sqrt_nonneg _)

variable {d : ℕ} {v t : Lattice} {L : ℝ}

theorem finite_moment (h : Interior (W n) v d C)
    (hs : ∀ p, a n p ≠ 0 → Sweep.square p (rad t) ⊆ Sweep.square v d)
    (hL : 0 ≤ L) (hq : ∀ e, |Q n e| ≤ L)
    (hd : ∑ p ∈ sites n, (density (Q n) d L p)^2 ≤ H)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hf : Bound F A) (ha : Cap (a n) B) :
    correlate a Q t F n ^ 2 ≤
      clusterNorm (rad t) H B C * A * √(readout a (fun n X => F n X ^ 2) n) := by
  let b := density (Q n) d L
  let f := fun p => if a n p ≠ 0 then energyAt b (rad t) p else 0
  let g := fun p => multiplier (rad t) * (a n p^2 * (factor C fun x => F n (p,x))^2)
  have h₁ (p) : 0 ≤ f p := by
    unfold f
    split
    · exact energyAt_nn ..
    exact le_rfl
  have h₂ (p) : 0 ≤ g p := mul_nonneg (multiplier_nn _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hm (p) : (a n p * difference Q t F n p)^2 ≤ f p * g p := by
    by_cases hp : a n p = 0
    · rw [hp,zero_mul,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (h₁ p) (h₂ p)
    have hh := segment h hL hq (hs p hp) (fun x => F n (p,x))
    rw [mul_pow,difference]
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq
    simp only [f,g,b,ite_eq_left hp]
    ring
  have he : ∑ p ∈ sites n, f p ≤ #(Sweep.square 0 (rad t)) * H := by
    unfold f
    rw [← sum_filter]
    exact energyAt_sum (fun p hp => (hs p (mem_filter.mp hp).2).trans h.local_sites) hd
  have hg := mul_le_mul_of_nonneg_left
    (sum_factor h.constant.le hB hf ha) (multiplier_nn (rad t))
  rw [correlate]
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => h₁ p)
    (fun p _ => h₂ p) (fun p _ => hm p)).trans
  rw [mul_sum] at hg
  have hu := hg
  refine (mul_le_mul he hu (sum_nonneg fun p _ => h₂ p) (by positivity)).trans_eq ?_
  unfold clusterNorm
  ring

end AlternatingHeight.Point.Cell.Sublinear
