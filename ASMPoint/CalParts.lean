module

public import ASMPoint.CalTaylor

/-! Summation by parts moves the discrete derivative off the mean label.
Only its local mass distance to the sampled function enters the error. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {n A d : ℕ} {V : ASM n} {S : Finset Lattice} {t v : Lattice} {α : Lattice → ℝ}
  {f a : Plane → ℝ} {L C : ℝ} {ω : Ultrafilter ℕ} {z : Plane}

def weighted (n : ℕ) (α g : Lattice → ℝ) (t : Lattice) :=
  ∑ p ∈ sites n, α p * inc t g p

theorem weighted_sub (n : ℕ) (α g w : Lattice → ℝ) (t : Lattice) :
    weighted n α g t - weighted n α w t = weighted n α (g - w) t := by
  rw [weighted,weighted,weighted,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [inc,Pi.sub_apply]
  ring

theorem unit_neg (ht : UnitDir t) : UnitDir (-t) := by
  rcases ht with rfl|rfl|rfl|rfl <;> simp [UnitDir]

theorem parts (hs : S ⊆ sites n) (ha : Covers S α) (ht : UnitDir t) (g : Lattice → ℝ) :
    weighted n α g t = ∑ p ∈ S, inc (-t) α p * g p := by
  have h := ha.mono hs
  let F := fun p => α p * g (p+t)
  have hh (p) (hp : F p ≠ 0) : α p ≠ 0 := left_ne_zero_of_mul hp
  have hr := Medium.reindex (n := n) (f := F) t (fun p hp => h.base (hh p hp))
    (fun p hp => h.step (hh p hp) ht)
  rw [sum_subset hs (by
    intro p _ hp
    have he : inc (-t) α p = 0 := not_ne_iff.mp fun he => hp (ha.delta (unit_neg ht) he)
    rw [he,zero_mul])]
  simp only [weighted,inc,mul_sub,sub_mul,sum_sub_distrib]
  rw [hr]
  simp [F,sub_eq_add_neg]

theorem compare_sq (h : Interior V v d C) (hn : 0 < n)
    (ha : Effective.Regular a L) (hc : Covers (Sweep.square v d) (wt a n))
    (ht : UnitDir t) (q : Labels V) (f : Plane → ℝ) :
    (weighted n (wt a n) (u q) t - weighted n (wt a n) (site f n) t)^2 ≤
      L^2 * deviation q f v d := by
  rw [weighted_sub,parts h.local_sites hc ht]
  have hi := slow_bound hn ha (hc.mono h.local_sites) le_rfl (unit_neg ht)
  apply (sum_mul_sq_le_sq_mul_sq ..).trans
  apply (mul_le_mul_of_nonneg_right (hi (Sweep.square v d))
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  simp only [deviation,Pi.sub_apply,div_pow]
  ring

theorem compare_limit (W : Background) (hl : (ω : Filter ℕ) ≤ atTop) (ha : 0 < A)
    (h : ∀ᶠ n in atTop, Interior (W n) (center z n) (n/A) C)
    (hf : Effective.Test liquid f) (hw : Effective.Test liquid a)
    (hc : ∀ᶠ n in atTop, Covers (Sweep.square (center z n) (n/A)) (wt a n))
    (ht : UnitDir t) :
    Tendsto (fun p : ℝ × ℕ =>
      weighted p.2 (wt a p.2) (u (solve (W p.2) f p.1)) t -
      weighted p.2 (wt a p.2) (site f p.2) t) (shortTime (ω : Filter ℕ)) (𝓝 0) := by
  obtain ⟨L,hL⟩ := hw.regular
  have h₀ := (deviation_limit W hl ha h hf).const_mul (L^2)
  rw [mul_zero] at h₀
  apply zero_of_sq_le h₀
  filter_upwards [shortTime.size.eventually
    (((h.and hc).and (eventually_gt_atTop 0)).filter_mono hl)] with p hp
  exact compare_sq hp.1.1 hp.2 hL hp.1.2 ht _ _

theorem projected {ε c : ℝ} {g : Lattice → ℝ} (he : 0 ≤ ε)
    (hs : Cap α 2)
    (hg : Cap (fun p => inc t g p - c * α p) ((2*ε)^2)) (n : ℕ) :
    |weighted n α g t - c * ∑ p ∈ sites n, α p^2| ≤ 4*ε := by
  have hh : weighted n α g t - c * ∑ p ∈ sites n, α p^2 =
      ∑ p ∈ sites n, α p * (inc t g p - c * α p) := by
    rw [weighted,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (sum_mul_sq_le_sq_mul_sq ..).trans
  apply (mul_le_mul (hs _) (hg _) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans
  linarith only [sq_nonneg ε]

end AlternatingHeight.Point.Cell.Cal
