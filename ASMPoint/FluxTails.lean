module

public import ASMPoint.FluxRemote
public import ASMPoint.FluxCriterion

/-! Energy of the omitted part of any fixed local test tends to zero as
the observation radius increases. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Charges

variable {n k A r : ℕ} {W : ASM n} {p : Lattice} {x : States W} {e f u : Rises W}
    {B : Background} {z : Plane} {α : Fin k → Weights} {C c : ℝ}
variable {L : ℕ} {h : Lattice} {b d : Field B} {M : ℝ}

def tail (L : ℕ) (α : Fin k → Weights) (h : Lattice) (b : Field B) (n : ℕ) :=
  mean α (fun e => ∑ f, missed L e f * (testDiff h (b n) e f)^2)

theorem tail_nn (L : ℕ) (α : Fin k → Weights) (h : Lattice) (b : Field B) (n : ℕ) :
    0 ≤ tail L α h b n :=
  mean_nn α fun _ => sum_nonneg fun _ _ => mul_nonneg (missed_nn ..) (sq_nonneg _)

theorem Control.tail_bound (T : Control B α) (hh : h = ex ∨ h = ey) (hb : Local b) :
    ∃ D : ℝ, ∀ᶠ n in atTop, ∀ L : ℕ, L * tail L α h b n ≤ D := by
  obtain ⟨r,M,_,hb⟩ := hb
  let A := 512 * (3 + 2*M)^2
  let G := 2 * (((r:ℝ)+2)*4*(2*M)^2)
  refine ⟨A * T.powerCost 42 + G * (area (r+1) * T.chargeCost 1),?_⟩
  filter_upwards [T.powers 42,T.charges (r+1) 1,T.interior r] with n hn ht hw L
  have hs : Sees r M (b n) := ⟨(hb n).1,(hb n).2.1,(hb n).2.2⟩
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hn (by unfold A; positivity : 0 ≤ A))
    (mul_le_mul_of_nonneg_left ht (by unfold G; positivity : 0 ≤ G)))
  rw [tail,← mean_scale,← mean_scale,← mean_scale,← mean_add]
  apply mean_mono
  intro e he
  rw [mul_sum]
  simp only [← mul_assoc]
  exact tail_sum T.Apos hh hs (Wide.iff.mpr (hw _ he)) L

theorem Control.base (T : Control B α) (hh : h = ex ∨ h = ey) :
    ∃ D, ∀ᶠ n in atTop, testEnergy α h (0 : Field B) n ≤ D := by
  refine ⟨(512 * 3^2) * T.powerCost 40,?_⟩
  filter_upwards [T.powers 40] with n hn
  have he : testEnergy α h (0 : Field B) n =
      mean α (fun e : Rises (B n) => ∑ f, bond e f * (testDiff h 0 e f)^2) := by
    simp only [testEnergy,Pi.zero_apply,mean,mul_sum,mul_assoc]
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 512*3^2))
  rw [← mean_scale]
  exact mean_mono fun e _ => base_row T.Apos hh e

theorem tail_small (T : Control B α) (hh : h = ex ∨ h = ey) (hb : Local b)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℕ, ∀ᶠ n in atTop, tail L α h b n ≤ δ := by
  obtain ⟨D,hd⟩ := T.tail_bound hh hb
  obtain ⟨L,hl⟩ := exists_nat_gt (max 0 (D/δ))
  obtain ⟨hL,h'⟩ := max_lt_iff.mp hl
  exact ⟨L,hd.mono fun n hn => le_of_mul_le_mul_left
    ((hn L).trans ((div_lt_iff₀ hδ).mp h').le) hL⟩

theorem zero_test (b : Labels W) (e f : Rises W) : testDiff 0 b e f = b e - b f :=
  by simp [testDiff,co]

theorem testEnergy_mean (α : Fin k → Weights) (d : Field B) (n : ℕ) :
    testEnergy α 0 d n = mean α (expense (d n)) := by
  simp only [testEnergy,zero_test,mean,expense,mul_sum,mul_assoc]

end Charges
end AlternatingHeight.Point.Cell
