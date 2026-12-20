module

public import ASMPoint.Projection

/-! Clipping and changes of the averaging measure when anchors are added or lost. -/

@[expose] public section
noncomputable section
namespace AlternatingHeight.Point.Cell
open Finset
open scoped BigOperators Classical

def stop (K x : ℝ) := max (-K) (min K x)

variable {K a b c : ℝ} {ι : Type*} {s : Finset ι} {w f g : ι → ℝ}

theorem stop_le (hk : 0 ≤ K) (x : ℝ) : |stop K x| ≤ K :=
  abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩

theorem stop_id (h : |a| ≤ K) : stop K a = a := by
  obtain ⟨l,u⟩ := abs_le.mp h
  rw [stop,min_eq_right u,max_eq_right l]

theorem stop_lip (K a b : ℝ) : |stop K a - stop K b| ≤ |a-b| := by
  unfold stop
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)

def massNorm (s : Finset ι) (w : ι → ℝ) (c : ℝ) := max c (∑ i ∈ s, w i)

def mixing (s : Finset ι) (w : ι → ℝ) (c : ℝ) (f : ι → ℝ) :=
  (∑ i ∈ s, w i * f i) / massNorm s w c

theorem massNorm_ge (s : Finset ι) (w : ι → ℝ) (c : ℝ) : c ≤ massNorm s w c := le_max_left ..

theorem massNorm_sum (s : Finset ι) (w : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, w i ≤ massNorm s w c := le_max_right ..

theorem massNorm_pos (s : Finset ι) (w : ι → ℝ) (hc : 0 < c) : 0 < massNorm s w c :=
  hc.trans_le (massNorm_ge ..)

theorem mixing_sub (s : Finset ι) (w : ι → ℝ) (c : ℝ) (f g : ι → ℝ) :
    mixing s w c f - mixing s w c g = mixing s w c (fun i => f i - g i) := by
  simp only [mixing,mul_sub,sum_sub_distrib,sub_div]

theorem mixing_le (hc : 0 < c) (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K)
    (hf : ∀ i ∈ s, |f i| ≤ K) : |mixing s w c f| ≤ K := by
  rw [mixing,abs_div,abs_of_pos (massNorm_pos s w hc),div_le_iff₀ (massNorm_pos s w hc)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (massNorm_sum ..) hK)
  rw [sum_mul]
  exact sum_le_sum fun i hi => (abs_mul ..).le.trans (by
    rw [abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hf i hi) (hw i))

theorem mixing_sq (hc : 0 < c) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (f : ι → ℝ) :
    mixing s w c f ^ 2 ≤ mixing s w c (fun i => f i ^ 2) := by
  let a := mixing s w c f
  have h : ∑ i ∈ s, (2*a*(w i * f i) - w i*a^2) ≤ ∑ i ∈ s, w i*f i^2 :=
    sum_le_sum fun i _ => by linarith only [mul_nonneg (hw i) (sq_nonneg (f i-a))]
  rw [sum_sub_distrib,← mul_sum,← sum_mul] at h
  have he : ∑ i ∈ s, w i*f i = a * massNorm s w c :=
    (div_mul_cancel₀ _ (massNorm_pos s w hc).ne').symm
  rw [he] at h
  change a^2 ≤ _ / _
  rw [le_div_iff₀ (massNorm_pos s w hc)]
  linarith only [h,mul_le_mul_of_nonneg_right (massNorm_sum s w c) (sq_nonneg a)]

section
variable {ι : Type*} {w f g : ι → ℝ} {s t : Finset ι} {K m : ℝ}

theorem sum_abs_bound (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, |f i| ≤ K) (s : Finset ι) :
    |∑ i ∈ s, w i * f i| ≤ K * ∑ i ∈ s, w i := by
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (hw i),mul_comm]
    exact mul_le_mul_of_nonneg_right (hf i) (hw i))

theorem mixing_product (hm : 0 < m) (s : Finset ι) (w f : ι → ℝ) :
    massNorm s w m * mixing s w m f = ∑ i ∈ s, w i * f i :=
  mul_div_cancel₀ _ (massNorm_pos s w hm).ne'

theorem mixing_compare [DecidableEq ι] (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, |f i| ≤ K) (hg : ∀ i, |g i| ≤ K)
    (hm : 0 < m) (hk : 0 ≤ K) {a b : Finset ι}
    (hs : a ⊆ s) (ht : b ⊆ t) (ha : ∑ i ∈ a, w i = ∑ i ∈ b, w i)
    (hb : ∑ i ∈ a, w i * f i = ∑ i ∈ b, w i * g i) :
    massNorm s w m * |mixing s w m f - mixing t w m g| ≤
      2*K * ((∑ i ∈ s \ a, w i) + ∑ i ∈ t \ b, w i) := by
  have hh : |(∑ i ∈ s, w i*f i) - ∑ i ∈ t, w i*g i| ≤
      K * ((∑ i ∈ s \ a, w i) + ∑ i ∈ t \ b, w i) := by
    rw [← sum_sdiff hs,← sum_sdiff ht,hb,add_sub_add_right_eq_sub,mul_add]
    exact (abs_sub ..).trans (add_le_add (sum_abs_bound hw hf _) (sum_abs_bound hw hg _))
  have hd : |massNorm t w m - massNorm s w m| ≤
      (∑ i ∈ s \ a, w i) + ∑ i ∈ t \ b, w i := by
    rw [abs_sub_comm,massNorm,massNorm,← sum_sdiff hs,← sum_sdiff ht,ha]
    refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
    · rw [sub_self,_root_.abs_zero]
      exact add_nonneg (sum_nonneg fun i _ => hw i) (sum_nonneg fun i _ => hw i)
    rw [add_sub_add_right_eq_sub]
    exact (abs_sub ..).trans_eq (congrArg₂ (· + ·)
      (abs_of_nonneg (sum_nonneg fun i _ => hw i)) (abs_of_nonneg (sum_nonneg fun i _ => hw i)))
  have eq := mixing_product hm t w g
  rw [← abs_of_pos (massNorm_pos s w hm),← abs_mul,mul_sub,mixing_product hm]
  rw [show (∑ i ∈ s, w i*f i) - massNorm s w m * mixing t w m g =
    ((∑ i ∈ s, w i*f i) - ∑ i ∈ t, w i*g i) +
    mixing t w m g * (massNorm t w m - massNorm s w m) by rw [← eq]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add hh (mul_le_mul (mixing_le hm hw hk (fun i _ => hg i))
    hd (abs_nonneg _) hk)).trans_eq (by ring)
end

end AlternatingHeight.Point.Cell
