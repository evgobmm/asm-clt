module

public import ASMCLT.Heat.ExteriorRead
public import ASMCLT.Heat.PhysicalEquationMass

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Side
open Moves Contour Edge

section
/-! A bounded second moment exterior observable for the bottom response. -/

variable {n : ℕ} {p : Lattice} {Ω : Set Plane} {f : Plane → ℝ} (W : ∀ n, ASM n)

def B (z : Plane) :=
  ((rule .half).activity z + z.1 * ((rule .row).activity z - (rule .id).activity z) +
    z.2 * ((rule .id).activity z - (rule .col).activity z)) / 2

def Y (n : ℕ) (x : Board (sites n) (W n)) := projected x.val

theorem Y_bounded : ∃ D : ℝ, ∀ᶠ n in atTop, (𝔼 x, (Y W n x)^2) ≤ D := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact le_trans (Fintype.expect_equiv (Board.full (W n)) _
    (fun M => projected M ^ 2) (fun _ => rfl)).le (project_sq hn)

theorem mesh_sum (hn : 0 < n) (p : Lattice) :
    (meshPoint n p).1 + (meshPoint n p).2 < 1 ↔ p.1+p.2 < n := by
  simp only [meshPoint,← add_div,div_lt_iff₀ (by positivity : (0:ℝ)<n),one_mul]
  norm_cast

theorem Y_exterior (hd : ∀ z ∈ Ω, z.1 + z.2 < 1) : Exterior atTop Ω (Y W) := by
  intro K _ hk
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro e he
  apply Cyclic.project_diag bottom_late
  intro p hp h
  have h' : p ∉ e.support := by
    intro hm
    exact (mesh_sum hn p).mp (hd _ (hk (he p hm))) |>.ne h
  rw [e.change hp,ite_eq_right h',add_zero]

theorem B_ae (ho : IsOpen Ω) (hu : Ω ⊆ liquid) :
    AEStronglyMeasurable B (volume.restrict Ω) := by
  have h (R : Reflection) := (rule R).activity_ae ho.measurableSet hu
  change AEStronglyMeasurable (fun z => B z) (volume.restrict Ω)
  simp only [B,div_eq_mul_inv]
  exact (((h .half).add (continuous_fst.aestronglyMeasurable.mul
    ((h .row).sub (h .id)))).add (continuous_snd.aestronglyMeasurable.mul
      ((h .id).sub (h .col)))).mul_const (2:ℝ)⁻¹

theorem B_bounded (hu : Ω ⊆ liquid) (K : Set Plane) (hk : IsCompact K)
    (hK : K ⊆ Ω) : ∃ D : ℝ, ∀ x ∈ K, |B x| ≤ D := by
  have h (R : Reflection) : ∃ D : ℝ, ∀ z ∈ K, |(rule R).activity z| ≤ D := by
    obtain ⟨b,D,hb,hh⟩ := (rule R).bounds hk (hK.trans hu)
    refine ⟨D,fun z hz => ?_⟩
    rw [abs_of_pos (hb.trans_le (hh z hz).1)]
    exact (hh z hz).2
  obtain ⟨a,ha⟩ := h .half
  obtain ⟨b,hb⟩ := h .row
  obtain ⟨c,hc⟩ := h .id
  obtain ⟨d,hd⟩ := h .col
  refine ⟨(a+(b+c)+(c+d))/2,fun z hz => ?_⟩
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := (hu (hK hz)).1
  rw [B,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (ha z hz) ?_)) ?_)
  · rw [abs_mul,abs_of_pos hx]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx'.le).trans
      ((abs_sub ..).trans (add_le_add (hb z hz) (hc z hz)))
  · rw [abs_mul,abs_of_pos hy]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy'.le).trans
      ((abs_sub ..).trans (add_le_add (hc z hz) (hd z hz)))
end

section
/-! Convergence against compact tests in the early half-plane. -/

variable {n : ℕ} {p : Lattice} {Ω : Set Plane} {f : Plane → ℝ} (W : ∀ n, ASM n)

private theorem activity_integrable (R : Reflection) (hu : Ω ⊆ liquid)
    {g : Plane → ℝ} (hg : Effective.Test Ω g) :
    Integrable (fun z => g z * (rule R).activity z) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
  · exact (hg.1.continuous.continuousOn.integrableOn_compact hg.2.1).mul_of_top_left
      ((rule R).mem hg.2.1 (hg.2.2.trans hu))
  intro z hz
  exact subset_tsupport g (left_ne_zero_of_mul hz)

theorem integral_B (hu : Ω ⊆ liquid) (hf : Effective.Test Ω f) :
    (∫ z, f z * B z) =
      ((∫ z, f z * (rule .half).activity z) +
        ((∫ z, (f * Prod.fst : Plane → ℝ) z * (rule .row).activity z) -
          (∫ z, (f * Prod.fst : Plane → ℝ) z * (rule .id).activity z)) +
        ((∫ z, (f * Prod.snd : Plane → ℝ) z * (rule .id).activity z) -
          (∫ z, (f * Prod.snd : Plane → ℝ) z * (rule .col).activity z))) / 2 := by
  have hx := hf.mul contDiff_fst
  have hy := hf.mul contDiff_snd
  have hi := activity_integrable .half hu hf
  have h₁ := activity_integrable .row hu hx
  have h₂ := activity_integrable .id hu hx
  have h₃ := activity_integrable .id hu hy
  have h₄ := activity_integrable .col hu hy
  erw [← integral_sub h₁ h₂,← integral_sub h₃ h₄,← integral_add hi (h₁.sub h₂),
    ← integral_add (hi.add (h₁.sub h₂)) (h₃.sub h₄),← integral_div]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [B,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring

theorem project_tendsto (hu : Ω ⊆ liquid) (hd : ∀ z ∈ Ω, z.1 + z.2 < 1)
    (hf : Effective.Test Ω f) :
    Tendsto (fun n => 𝔼 x, Y W n x * meshScore (W n) f x) atTop (𝓝 (∫ z, f z * B z)) := by
  have h (R : Reflection) {g} (hg : Effective.Test Ω g) :=
    (rule R).sum_diagonal hg.1.continuous hg.2.1 (hg.2.2.trans hu) W
  have hx := hf.mul contDiff_fst
  have hy := hf.mul contDiff_snd
  rw [integral_B hu hf]
  apply ((((h .half hf).add ((h .row hx).sub (h .id hx))).add
    ((h .id hy).sub (h .col hy))).div_const 2).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact (mesh_reading W hn hd hf.2.2).symm
end

end AlternatingHeight.Heat.Side

end

noncomputable section
/-! Positivity of the bottom response. The bottom row and a point
height increase in the same order anchored at the origin. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Side
open Moves Contour

variable {n : ℕ}

theorem bottom_nonneg (V : ASM n) (hn : 1 < n) (p : Lattice) :
    0 ≤ response (n := n) bottom p := by
  let F (x : Board (sites n) V) := bottom x.val
  let G (x : Board (sites n) V) := (table x.val p : ℝ)
  have hz : 𝔼 x, F x = 0 :=
    (Fintype.expect_equiv (Board.full V) F bottom (fun _ => rfl)).trans (bottom_mean hn)
  have ha (x y : Board (sites n) V) (h : Board.anchored 0 x ≤ Board.anchored 0 y)
      (q : Lattice) : (table x.val q:ℝ) ≤ table y.val q := by
    have he (M : ASM n) : table M 0 = 0 := by
      simpa only [H,Nat.cast_zero,Prod.mk_zero_zero] using (wall M (Nat.zero_le n)).1
    exact Int.cast_le.mpr (by simpa only [Board.anchored,he,sub_zero] using h q)
  have hf (x y : Board (sites n) V) (h : Board.anchored 0 x ≤ Board.anchored 0 y) :
      -F y ≤ -F x := by
    apply neg_le_neg
    unfold F bottom
    apply sum_le_sum
    intro q _
    split
    · exact expect_le_expect fun _ _ => sub_le_sub (ha x y h q) le_rfl
    exact le_rfl
  have h := Board.anchored_fkg (f := fun x => -F x) (g := G) 0 hf (fun x y k => ha x y k p)
  have he : (𝔼 x, F x * G x) = response (n := n) bottom p :=
    Fintype.expect_equiv (Board.full V) _ _ (fun _ => rfl)
  simpa only [neg_mul,expect_neg_distrib,he,hz,neg_zero,zero_mul,neg_nonpos] using h

end AlternatingHeight.Heat.Side
