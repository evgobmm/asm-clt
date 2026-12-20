module

public import ASMPoint.FluxTails

/-! Cauchy–Schwarz for comparison with a finite-window pairing. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Charges

variable {n k A r : ℕ} {W : ASM n} {p : Lattice} {x : States W} {e f u : Rises W}
    {B : Background} {z : Plane} {α : Fin k → Weights} {C c : ℝ}
variable {ω : Ultrafilter ℕ} {L : ℕ} {h : Lattice} {b d : Field B} {M : ℝ}
    {Q : Fin k → Field B}

theorem tail_product {s a x y v w t : ℝ}
    (ha : a^2 ≤ s*y) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : v ≤ w) (hy : 0 ≤ y) :
    ((s*x - a) * v * t)^2 ≤ (s * (v*t^2)) * (2 * (s*w*x^2 + w*y)) := by
  have he : (s*x - a)^2 ≤ 2 * (s^2*x^2 + s*y) := by
    linarith only [sq_nonneg (s*x + a),ha]
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul he ((sq v).le.trans (mul_le_mul_of_nonneg_left hw hv)) (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq (by ring)

def rowAction (α : Fin k → Weights) (Q : Fin k → Field B) (d : Field B) (n : ℕ)
    (e f : Rises (B n)) :=
  2 * (sigma α n (root e) * bond e f * (d n e - d n f)^2 +
    bond e f * ∑ i, (Q i n e - Q i n f)^2)

def action (α : Fin k → Weights) (Q : Fin k → Field B) (d : Field B) (n : ℕ) :=
  (∑ e, ∑ f, rowAction α Q d n e f) / (Fintype.card (States (B n)) : ℝ)

theorem action_eq (α : Fin k → Weights) (Q : Fin k → Field B) (d : Field B) (n : ℕ) :
    action α Q d n = 2 * (testEnergy α 0 d n +
      ∑ i, (∑ e, expense (Q i n) e) / (Fintype.card (States (B n)) : ℝ)) := by
  have he (e f : Rises (B n)) :
      bond e f * ∑ i, (Q i n e - Q i n f)^2 =
      ∑ i, bond e f * (Q i n e - Q i n f)^2 := mul_sum ..
  simp only [action,rowAction,testEnergy,expense,zero_test,← mul_sum,sum_add_distrib]
  simp only [he]
  rw [← sum_div,← add_div,← mul_div_assoc]
  refine congrArg (· / _) (congrArg (2 * ·) (congrArg (_ + ·) ?_))
  conv_lhs =>
    arg 2
    ext e
    rw [sum_comm]
  rw [sum_comm]

theorem comparison (L : ℕ) (α : Fin k → Weights) (Q : Fin k → Field B) (h : Lattice)
    (b d : Field B) (n : ℕ) :
    (cross α h b d n - pairing α Q h b n -
      (crossAt L α h b d n - pairingAt L α Q h b n))^2 ≤
    tail L α h b n * action α Q d n := by
  simp only [cross,pairing,crossAt,pairingAt,tail,mean,action,← sub_div,
    ← sum_sub_distrib,mul_sum]
  apply Taylor.divided_square
  have h₁ (e f : Rises (B n)) := mul_nonneg (sigma_nn α n (root e))
    (mul_nonneg (missed_nn L e f) (sq_nonneg (testDiff h (b n) e f)))
  have h₂ (e f : Rises (B n)) : 0 ≤ rowAction α Q d n e f :=
    mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (mul_nonneg (sigma_nn ..) (bond_nn ..)) (sq_nonneg _))
      (mul_nonneg (bond_nn ..) (sum_nonneg fun _ _ => sq_nonneg _)))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    _ (fun e _ => sum_nonneg (fun f _ => h₁ e f)) (fun e _ => sum_nonneg (fun f _ => h₂ e f))
  intro e _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun f _ => h₁ e f) (fun f _ => h₂ e f)
  intro f _
  have ht := tail_product
    (sum_mul_sq_le_sq_mul_sq univ (fun i => α i n (root e)) (fun i => Q i n e-Q i n f))
    (sigma_nn ..) (missed_nn L e f) (missed_le ..) (sum_nonneg fun _ _ => sq_nonneg _)
    (x:=d n e-d n f) (t:=testDiff h (b n) e f)
  apply le_trans _ ht
  rw [seen_mul,missed]
  exact le_of_eq (by unfold sigma; ring)

theorem action_bound (hp : Cluster ω z α Q) (hM : 0 < M) :
    ∃ D > (0:ℝ), ∀ᶠ n in (ω : Filter ℕ), ∀ d,
      testEnergy α 0 d n ≤ M → action α Q d n ≤ D := by
  choose C hc he using fun i => (hp i).modest.energy
  have hg : (0:ℝ) ≤ ∑ i, 2 * C i := sum_nonneg fun _ _ => mul_nonneg (by norm_num) (hc _).le
  refine ⟨2*(M + ∑ i, 2 * C i),by positivity,?_⟩
  filter_upwards [eventually_all.mpr he] with n hn d hd
  rw [action_eq]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hd (sum_le_sum (fun i _ => (Taylor.graph_bounds (hn i)).1))) (by norm_num)

theorem reduce_radius (T : Control B α) (hω : (ω : Filter ℕ) ≤ atTop)
    (hp : Cluster ω z α Q) (hh : h = ex ∨ h = ey) (hb : Local b)
    (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ∀ᶠ n in (ω : Filter ℕ), ∀ d, testEnergy α 0 d n ≤ M →
      |crossAt L α h b d n - pairingAt L α Q h b n| ≤ ε/2 →
      |cross α h b d n - pairing α Q h b n| ≤ ε := by
  obtain ⟨D,hD,hd⟩ := action_bound hp hM
  obtain ⟨L,hl⟩ := tail_small T hh hb (by positivity : 0 < (ε/2)^2/D)
  refine ⟨L,?_⟩
  filter_upwards [hd,hl.filter_mono hω] with n hn h' d he hh'
  have ht := (comparison L α Q h b d n).trans
    ((mul_le_mul_of_nonneg_left (hn d he) (tail_nn ..)).trans ((le_div_iff₀ hD).mp h'))
  have hx := le_of_sq_le_sq (ht.trans' (sq_abs _).le) (half_pos hε).le
  exact (abs_sub_abs_le_abs_sub _ _).trans hx |>.trans_eq rfl |> fun hu => by linarith only [hu,hh']

end Charges
end AlternatingHeight.Point.Cell
