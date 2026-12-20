module

public import ASMPoint.SubBadness

/-! Pointwise loss of increments after clipping. A jump large enough to cross a clipping level on its own contributes a quadratic term divided by the clipping radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {K : ℝ}

theorem missed_cover (hK : 0 < K) {a v d : ℝ} (h : K ≤ |a| + |v| + |d|) :
    1 ≤ missed K a + missed K v + |d| / K := by
  have hd : 0 ≤ |d| / K := by positivity
  rcases le_total 1 (|a| / K) with ha|ha
  · have he : missed K a = 1 := min_eq_left ha
    linarith only [he,missed_nn hK v,hd]
  rcases le_total 1 (|v| / K) with hv|hv
  · have he : missed K v = 1 := min_eq_left hv
    linarith only [he,missed_nn hK a,hd]
  rw [missed,missed,min_eq_right ha,min_eq_right hv,← add_div,← add_div,one_le_div hK]
  exact h

theorem stop_error (hK : 0 < K) (a b c u : ℝ) :
    |stop K (a-u) - stop K (b-u) - (a-b)| ≤
      2*|a-b| * (missed K (a-c) + missed K (u-c)) + 2*K⁻¹*(a-b)^2 := by
  rcases le_total (|a-c| + |u-c| + |a-b|) K with hi | hi
  · have ha : |a-u| ≤ K := by
      have ht := abs_sub_le a c u
      rw [abs_sub_comm c] at ht
      linarith only [hi,ht,abs_nonneg (a-b)]
    have hb : |b-u| ≤ K := by
      have ht := abs_sub_le a c u
      rw [abs_sub_comm c] at ht
      have hu := abs_sub_le b a u
      rw [abs_sub_comm b a] at hu
      linarith only [hi,ht,hu]
    rw [stop_id ha,stop_id hb,sub_sub_sub_cancel_right,sub_self,_root_.abs_zero]
    have hva := missed_nn hK (a-c)
    have hvu := missed_nn hK (u-c)
    positivity
  have ht := stop_lip K (a-u) (b-u)
  rw [sub_sub_sub_cancel_right] at ht
  refine (abs_sub ..).trans ((add_le_add ht le_rfl).trans ?_)
  have hf := mul_le_mul_of_nonneg_left (missed_cover hK hi)
    (show 0 ≤ 2*|a-b| by positivity)
  rw [mul_one,mul_add,show 2*|a-b| * (|a-b| / K) = 2*K⁻¹*(a-b)^2 by
    rw [← sq_abs (a-b)]; ring] at hf
  rwa [← two_mul]

variable {n : ℕ} {V : ASM n} {P : Plan}

theorem averaged_error (hK : 0 < P.K) (X : Frame V) (q : Labels V) (c a b : ℝ) :
    |sweep P X q a - sweep P X q b - anchorMass X P.R / mass P X * (a-b)| ≤
      2*|a-b| * (missed P.K (a-c) + deficit P.R P.K X q c / mass P X) +
        2*P.K⁻¹*(a-b)^2 := by
  have hm := mass_pos P X
  rw [sweep,sweep,mixing_sub,mixing,div_mul_eq_mul_div]
  change |(_ / mass P X) - _| ≤ _
  rw [← sub_div,abs_div,abs_of_pos hm,div_le_iff₀ hm,anchorMass,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hi (u : Rises V) (_ : u ∈ active X P.R) :
      |(net V).mass u * (stop P.K (a-q u) - stop P.K (b-q u)) -
        (net V).mass u * (a-b)| ≤
      (net V).mass u * (2*|a-b| * missed P.K (a-c) + 2 * P.K⁻¹ * (a-b)^2) +
        2*|a-b| * ((net V).mass u * missed P.K (q u-c)) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (mass_nn u)]
    exact (mul_le_mul_of_nonneg_left (stop_error hK a b c (q u)) (mass_nn u)).trans_eq
      (by ring)
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  have ha := missed_nn hK (a-c)
  apply (add_le_add (mul_le_mul_of_nonneg_right (mass_sum P X) (by positivity)) le_rfl).trans_eq
  unfold deficit
  field_simp
  ring

theorem label_error (hK : 0 < P.K) (X : Frame V) (q : Labels V) (c : ℝ) (e f : Rises V) :
    |label P X q e - label P X q f - (q e - q f)| ≤
      |q e - q f| * badness P X q c e + 2*P.K⁻¹*(q e - q f)^2 := by
  have hh :
      |anchorMass X P.R / mass P X * (q e - q f) - (q e - q f)| =
      (1 - anchorMass X P.R / mass P X) * |q e - q f| := by
    rw [abs_sub_comm,← one_sub_mul]
    rw [abs_mul,abs_of_nonneg (shrink_nn P X)]
  apply (abs_sub_le _ (anchorMass X P.R / mass P X * (q e - q f)) _).trans
  exact (add_le_add (averaged_error hK X q c _ _) hh.le).trans_eq (by unfold badness; ring)

theorem label_young (hK : 0 < P.K) {η : ℝ} (hη : 0 < η)
    (X : Frame V) (q : Labels V) (c : ℝ) (e f : Rises V) :
    |label P X q e - label P X q f - (q e - q f)| ≤
      (η + 2*P.K⁻¹)*(q e - q f)^2 + η⁻¹ * badness P X q c e ^ 2 := by
  have hh := scalar_product (q e - q f) (badness P X q c e) hη
  rw [abs_mul,abs_of_nonneg (badness_nn hK ..)] at hh
  exact (label_error hK X q c e f).trans
    ((add_le_add hh le_rfl).trans_eq (by ring))

end AlternatingHeight.Point.Cell.Sublinear
