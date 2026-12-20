module

public import ASMCLT.Heat.TiltRampProfile
public import ASMCLT.Heat.JetSigmaStrong
public import ASMCLT.Heat.TiltPullClassical

@[expose] public section

noncomputable section
/-! Uniform first variation of the bias. The shifted indicator is
the exact backward difference, including the four endpoints. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open SmoothGrid (vec)

variable {v : Lattice} {N : ℕ} {p : Plane} {h ε : ℝ}

private def close (A : Plane →L[ℝ] Plane →L[ℝ] ℝ) (ε : ℝ) (z : Plane × Plane) : Prop :=
  ‖fderiv ℝ tension z.1 - fderiv ℝ tension z.2 - A (z.1-z.2)‖ ≤ ε/4 * ‖z.1-z.2‖

private theorem directed_error (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (x : Lattice)
    (A : Plane →L[ℝ] Plane →L[ℝ] ℝ) (he : 0 ≤ ε)
    (hb : close A ε (SmoothGrid.grad (C N p h v) x, SmoothGrid.grad (C N p h v) (x-axis v))) :
    |g N p h v x + 4*h*rampSign N v (x-axis v)*A (vec v) (vec v)| ≤ ε*|h| := by
  let D := SmoothGrid.grad (C N p h v) x - SmoothGrid.grad (C N p h v) (x-axis v)
  let F := t N p h v x - t N p h v (x-axis v) - A D
  have hA : (N:ℝ)*A D (vec v) = 4*h*rampSign N v (x-axis v)*A (vec v) (vec v) := by
    have hh := congrArg (fun y => A y (vec v)) (axis_step (p := p) (h := h) hv hn hd x)
    simpa only [map_smul,smul_apply,smul_eq_mul] using hh
  have hD : ‖D‖ ≤ 4*|h|/(N:ℝ) := by
    simpa only [sub_add_cancel] using
      slope_step_bound (p := p) (h := h) hv hn hd (x-axis v) (axis v) hv.axis_step
  have hF : |F (vec v)| ≤ ε/4 * ‖D‖ := by
    rw [← Real.norm_eq_abs]
    change ‖t N p h v x - t N p h v (x-axis v) - A D‖ ≤ ε/4 * ‖D‖ at hb
    exact (F.le_opNorm (vec v)).trans (by rw [hv.norm,mul_one]; exact hb)
  calc
    _ = (N:ℝ)*|F (vec v)| := by
      have hx : g N p h v x + 4*h*rampSign N v (x-axis v)*A (vec v) (vec v) =
          -((N:ℝ)*F (vec v)) := by
        rw [g_field hv hn,← hA]
        unfold F
        simp only [sub_apply]
        ring
      rw [hx,abs_neg,abs_mul,Nat.abs_cast]
    _ ≤ (N:ℝ)*(ε/4 * (4*|h|/N)) :=
      mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_left hD (by positivity)))
        (by positivity)
    _ = _ := by field_simp

private theorem strict_pair (hp : p ∈ openSquare) (he : 0 < ε) :
    ∀ᶠ z : Plane × Plane in 𝓝 (p,p), close (fderiv ℝ (fderiv ℝ tension) p) ε z :=
  (Tension.strict_gradient hp).isLittleO.bound (by positivity : 0 < ε/4)

private theorem approx (p : Plane) (hv : Dir v) (he : 0 < ε)
    (A : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hs : ∀ᶠ z : Plane × Plane in 𝓝 (p,p), close A ε z) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ᶠ N in large, ∀ x,
      |g N p h v x + 4*h*rampSign N v (x-axis v) * A (vec v) (vec v)| ≤ ε*|h| := by
  have ht := near_pair (P := close A ε) hv p hs
  refine ht.mono fun h hh => ?_
  have hu : ∀ᶠ N in large, 0 < N ∧ 4 ∣ N :=
    ((eventually_gt_atTop 0).filter_mono large_le).and (large_dvd (by decide))
  exact (hh.and hu).mono fun N hN x => directed_error (p := p) (h := h) hv hN.2.1 hN.2.2
    x A he.le (hN.1 x (x-axis v))

theorem g_approx (hp : p ∈ openSquare) (hv : Dir v) (he : 0 < ε) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ᶠ N in large, ∀ x,
      |g N p h v x + 4*h*rampSign N v (x-axis v)*
        fderiv ℝ (fderiv ℝ tension) p (vec v) (vec v)| ≤ ε*|h| :=
  approx p hv he (fderiv ℝ (fderiv ℝ tension) p) (strict_pair hp he)

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! The directional current derivative is the activity times the
directional Hessian of the surface tension. -/

open ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus.Ramp

variable {v : Lattice} {p : Plane}

theorem derivative (hv : Dir v) (hp : p ∈ openSquare) (j m : Plane → ℝ)
    (hj : ∀ q ∈ openSquare, Tendsto (fun K => J K v q) atTop (𝓝 (j q)))
    (hm : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ K : ℕ in atTop,
      ∀ s : Plane, ‖s-p‖ ≤ r → |Embed.localLimit (lengthTile K) s.1 s.2 - m p| ≤ ε) :
    HasDerivAt (fun h : ℝ => j (p + h • SmoothGrid.vec v))
      (m p * fderiv ℝ (fderiv ℝ tension) p (SmoothGrid.vec v) (SmoothGrid.vec v)) 0 := by
  let A := fderiv ℝ (fderiv ℝ tension) p (SmoothGrid.vec v) (SmoothGrid.vec v)
  obtain ⟨a,c,L,D,ha,ha',hc,hL,_,hf⟩ := profile hp hv
  have hq : ∀ᶠ h : ℝ in 𝓝 0, p+h • SmoothGrid.vec v ∈ openSquare := by
    have ht : ContinuousAt (fun h : ℝ => p+h • SmoothGrid.vec v) 0 := by fun_prop
    exact ht.tendsto.eventually ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem (by simpa [openSquare] using hp))
  have hb : ∀ᶠ h : ℝ in 𝓝 0, |h*A| ≤ 1 := by
    have ht : ContinuousAt (fun h : ℝ => |h*A|) 0 := by fun_prop
    exact ht.tendsto.eventually_le_const (by norm_num)
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  let η := ε / (4*(64/a + |A|))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨r,hr,hM⟩ := hm η hη
  filter_upwards [hf,hq,hb,g_approx hp hv hη,Metric.ball_mem_nhds (0:ℝ) (half_pos hr)]
    with h hh hq' hb' hg hs
  simp only [zero_smul,add_zero,sub_zero,smul_eq_mul,Real.norm_eq_abs]
  by_cases hz : h = 0
  · simp [hz]
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
  have had : ∀ᶠ N in large, Admissible a c L p h v (h*A) (η*|h|) N := by
    filter_upwards [hh,hg,(eventually_gt_atTop 0).filter_mono large_le] with N hN hG hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hN
    refine ⟨hn,h₁,h₂,h₃,fun x => ⟨(h₄ x).2,?_⟩⟩
    rw [show 4*(h*A)*rampSign N v (x-axis v) =
      4*h*rampSign N v (x-axis v)*A by ring]
    exact hG x
  have hu := difference ha ha' hc hL hv hp hq' (abs_pos.mpr hz) hb' (by positivity)
    had (hj _ hp) (hj _ hq') (η := η) (m := m p)
      (hM.mono fun K hK s hs' => hK s (hs'.trans (by linarith only [hs])))
  change |j (p+h • SmoothGrid.vec v) - j p - h * (m p * A)| ≤ ε * |h|
  rw [mul_comm (m p),← mul_assoc]
  refine hu.trans_eq ?_
  rw [abs_mul]
  unfold η
  have hpos : 0 < 64/a + |A| := by positivity
  field_simp

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! The equation for the mean length in slope coordinates. The
compatibility operator only differentiates the test function. -/

open ASM.Paper ASM.Paper.Surface Filter MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus

local notation "X" => ((1,0) : Plane)
local notation "Y" => ((0,1) : Plane)
local notation "H" => fderiv ℝ (fderiv ℝ tension)

theorem flux_deriv {v : Lattice} (hv : Ramp.Dir v) {p : Plane} (hp : p ∈ openSquare) :
    HasDerivAt (fun h : ℝ => (flux (p+h • SmoothGrid.vec v)).1 * v.1 +
      (flux (p+h • SmoothGrid.vec v)).2 * v.2)
      (intensity p * H p (SmoothGrid.vec v) (SmoothGrid.vec v)) 0 := by
  have ht : Tendsto (fun h : ℝ => p+h • SmoothGrid.vec v) (𝓝 0) (𝓝 p) := by
    simpa using (show Continuous (fun h : ℝ => p+h • SmoothGrid.vec v) by fun_prop).tendsto 0
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have hd := Ramp.derivative hv hp (component v) intensity
    (fun q hq => component_limit hv hq) (fun _ he => length_cost.near hp he)
  exact hd.congr_of_eventuallyEq ((ht.eventually (ho.mem_nhds hp)).mono
    fun h hh => flux_dir hv hh)

theorem intensity_continuous : ContinuousOn intensity openSquare :=
  fun _ hp => (length_cost.continuous hp).continuousWithinAt

theorem intensity_equation {ψ : Plane → ℝ} (hψ : Effective.Test openSquare ψ) :
    (∫ p, intensity p * (H p X X * fderiv ℝ (fderiv ℝ ψ) p Y Y +
      H p Y Y * fderiv ℝ (fderiv ℝ ψ) p X X -
      2 * H p X Y * fderiv ℝ (fderiv ℝ ψ) p X Y)) = 0 :=
  Ramp.compatibility flux_continuous intensity_continuous (fun _ hv _ hp => flux_deriv hv hp) hψ

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Second derivatives commute with compactly supported mollification.
The estimates are uniform both in the point and in the mollifier. -/

open ASM.Paper ASM.Paper.Surface MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace AlternatingHeight.Heat.Torus

variable {ψ : Plane → ℝ}

namespace CTwo

open Ramp.Weak (d)

private theorem derivative (hg : ContDiff ℝ 1 ψ) (hk : HasCompactSupport ψ)
    (φ : ContDiffBump (0 : Plane)) (a : Plane) :
    d a (smooth φ ψ) = smooth φ (d a ψ) := by
  funext x
  unfold d smooth
  rw [(hk.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    φ.integrable_normed.locallyIntegrable hg x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable
    (hk.fderiv ℝ) (hg.continuous_fderiv one_ne_zero) x a

private theorem commute (hψ : ContDiff ℝ 2 ψ) (hk : HasCompactSupport ψ)
    (a b : Plane) (n : ℕ) :
    d a (d b (smooth (mollifier n) ψ)) = smooth (mollifier n) (d a (d b ψ)) := by
  have hc : ContDiff ℝ 1 (d b ψ) :=
    (hψ.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  rw [derivative (hψ.of_le (by decide)) hk, derivative hc (hk.fderiv_apply ℝ b)]

theorem cont (hψ : ContDiff ℝ 2 ψ) (a b : Plane) : Continuous (d a (d b ψ)) := by
  have hc : ContDiff ℝ 1 (d b ψ) :=
    (hψ.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem dd (hψ : ContDiff ℝ 2 ψ) (a b p : Plane) :
    d a (d b ψ) p = fderiv ℝ (fderiv ℝ ψ) p a b := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by decide)
  unfold d
  rw [fderiv_clm_apply (hd.differentiable one_ne_zero p) (differentiableAt_const b)]
  simp

theorem limit (hψ : ContDiff ℝ 2 ψ) (hk : HasCompactSupport ψ) (a b p : Plane) :
    Tendsto (fun n => d a (d b (smooth (mollifier n) ψ)) p) atTop (𝓝 (d a (d b ψ) p)) := by
  simp only [commute hψ hk]
  exact ContDiffBump.convolution_tendsto_right_of_continuous radius_zero (cont hψ a b) p

theorem bound (hψ : ContDiff ℝ 2 ψ) (hk : HasCompactSupport ψ) (a b : Plane) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ p, ‖d a (d b (smooth (mollifier n) ψ)) p‖ ≤ C := by
  have hc := cont hψ a b
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support
    ((hk.fderiv_apply ℝ b).fderiv_apply ℝ a)
  refine ⟨(C+C)+C,fun n p => ?_⟩
  rw [commute hψ hk]
  have hd := ContDiffBump.dist_normed_convolution_le
    (φ := mollifier n) (x₀ := p) (μ := volume) (ε := C+C) hc.aestronglyMeasurable
    (fun x _ => (dist_le_norm_add_norm _ _).trans (add_le_add (hC x) (hC p)))
  rw [dist_eq_norm] at hd
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hd (hC p))

theorem compact_smooth {u : Plane → ℝ} {Ω : Set Plane} (hu : Continuous u) (hs : HasCompactSupport u)
    (ho : IsOpen Ω) (hi : tsupport u ⊆ Ω) :
    ∃ K, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      ∀ᶠ n in atTop, Effective.Test Ω (smooth (mollifier n) u) ∧ tsupport (smooth (mollifier n) u) ⊆ K := by
  obtain ⟨δ,hδ,h⟩ := IsCompact.exists_cthickening_subset_open hs ho hi
  have hk : IsCompact (cthickening δ (tsupport u)) := IsCompact.cthickening hs
  refine ⟨_,hk,h,self_subset_cthickening _,?_⟩
  filter_upwards [radius_zero.eventually (gt_mem_nhds hδ)] with n hn
  have ht : tsupport (smooth (mollifier n) u) ⊆ cthickening δ (tsupport u) := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hn'
    have hz (y : Plane) (hy : y ∈ ball x (mollifier n).rOut) : u y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h'
      exact hn' (thickening_subset_cthickening _ _
        (mem_thickening_iff.mpr ⟨y,h',by rw [dist_comm]; exact lt_trans hy hn⟩))
    have he : u x = 0 := hz x (mem_ball_self (mollifier n).rOut_pos)
    exact hx ((ContDiffBump.normed_convolution_eq_right
      (φ := mollifier n) (μ := volume) (g := u) (x₀ := x)
      fun y hy => (hz _ hy).trans he.symm).trans he)
  exact ⟨⟨(mollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (mollifier n).contDiff_normed hu.locallyIntegrable,
    hk.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans h⟩,ht⟩

end CTwo
end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The compatibility equation extends to compact C² tests, so it
can be transported along the slope chart, including the joins. -/

open ASM.Paper ASM.Paper.Surface MeasureTheory Set Filter
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Torus

variable {ψ : Plane → ℝ} {K : Set Plane}

local notation "X" => ((1,0) : Plane)
local notation "Y" => ((0,1) : Plane)
local notation "H" => fderiv ℝ (fderiv ℝ tension)

namespace CTwo
open Ramp.Weak (d)

def action (ψ : Plane → ℝ) (p : Plane) :=
  intensity p * (H p X X * d Y (d Y ψ) p + H p Y Y * d X (d X ψ) p -
    2 * H p X Y * d X (d Y ψ) p)

theorem action_set (hψ : ContDiff ℝ 2 ψ) (hK : tsupport ψ ⊆ K) :
    (∫ p in K, action ψ p) = ∫ p, intensity p * (H p X X * fderiv ℝ (fderiv ℝ ψ) p Y Y +
      H p Y Y * fderiv ℝ (fderiv ℝ ψ) p X X -
      2 * H p X Y * fderiv ℝ (fderiv ℝ ψ) p X Y) := by
  simp only [action,dd hψ]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hd : fderiv ℝ (fderiv ℝ ψ) p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hp (hK (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h)))
  simp [hd]

theorem limit_set (hψ : ContDiff ℝ 2 ψ) (hk : HasCompactSupport ψ)
    (hc : IsCompact K) (hi : K ⊆ openSquare) :
    Tendsto (fun n => ∫ p in K, action (smooth (mollifier n) ψ) p)
      atTop (𝓝 (∫ p in K, action ψ p)) := by
  obtain ⟨C,hC⟩ := bound hψ hk Y Y
  obtain ⟨D,hD⟩ := bound hψ hk X X
  obtain ⟨E,hE⟩ := bound hψ hk X Y
  have hH (a b : Plane) : ContinuousOn (fun p => H p a b) K := by
    intro p hp
    exact (((Tension.continuous_hessian (hi hp)).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have hI := intensity_continuous.mono hi
  have h₂ : ContinuousOn (fun p => 2 * H p X Y) K := continuousOn_const.mul (hH X Y)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖intensity p‖ * (‖H p X X‖ * C + ‖H p Y Y‖ * D + ‖2 * H p X Y‖ * E))
    ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hg : ContDiff ℝ 2 (smooth (mollifier n) ψ) :=
      (mollifier n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier n).contDiff_normed
        hψ.continuous.locallyIntegrable
    exact (hI.mul ((((hH X X).mul (cont hg Y Y).continuousOn).add
      ((hH Y Y).mul (cont hg X X).continuousOn)).sub
      (h₂.mul (cont hg X Y).continuousOn))).aestronglyMeasurable hc.measurableSet
  · refine Eventually.of_forall fun n => Eventually.of_forall fun p => ?_
    unfold action
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC n p) (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD n p) (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hE n p) (norm_nonneg _)
  · exact (hI.norm.mul ((((hH X X).norm.mul continuousOn_const).add
      ((hH Y Y).norm.mul continuousOn_const)).add
      (h₂.norm.mul continuousOn_const))).integrableOn_compact hc
  · refine Eventually.of_forall fun p => ?_
    exact ((((limit hψ hk Y Y p).const_mul (H p X X)).add
        ((limit hψ hk X X p).const_mul (H p Y Y))).sub
      ((limit hψ hk X Y p).const_mul (2 * H p X Y))).const_mul (intensity p)

end CTwo

theorem intensity_equation₂ {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openSquare) :
    (∫ p, intensity p * (H p X X * fderiv ℝ (fderiv ℝ ψ) p Y Y +
      H p Y Y * fderiv ℝ (fderiv ℝ ψ) p X X -
      2 * H p X Y * fderiv ℝ (fderiv ℝ ψ) p X Y)) = 0 := by
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨K,hc,hi,hK,hg⟩ := CTwo.compact_smooth hψ.continuous hk ho hs
  rw [← CTwo.action_set hψ hK]
  refine tendsto_nhds_unique (CTwo.limit_set hψ hk hc hi) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hg] with n hn
  exact ((CTwo.action_set (hn.1.1.of_le (by simp)) hn.2).trans
    (intensity_equation hn.1)).symm

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Uniform convergence of the full slope chart to its center. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Bethe
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "O" => ((1/2,1/2) : Plane)

private theorem spin_distance (p : Plane) : dist (spin p) O = dist p O := by
  simp only [spin,Equiv.coe_fn_mk,Prod.dist_eq,Real.dist_eq]
  rw [show 1-p.1-1/2 = -(p.1-1/2) by ring,abs_neg,max_comm]

theorem sigma_bound {q : Plane} (hq : q ∈ cylinder) :
    dist (sigma q) O ≤ 1/2 - filling q.2 0 := by
  refine sweep (P := fun p => dist (sigma p) O ≤ 1/2 - filling p.2 0) ?_ ?_ ?_ hq
  · intro p hp
    rw [sigma_strip hp,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    have h₁ := (slopes_bound (p := p.swap) hp)
    obtain ⟨hx,hy⟩ := angles (p := p.swap) hp
    have h0 : (0:ℝ) ∈ Ico 0 (2*a₀) := left_mem_Ico.mpr (mul_pos two_pos pa)
    have hl := fill_increasing hp.1.le h0 hx hx.1
    have hr := fill_increasing hp.1.le h0 hy hy.1
    simp only [Prod.fst_swap,Prod.snd_swap,neg_zero,neg_sub] at hl hr hy
    rw [filling_even _ (v := a₀+p.1) (by rw [abs_of_nonneg hy.1]; exact hy.2),
      add_comm a₀ p.1] at hr
    change max |slopeX p.swap - 1/2| |slopeY p.swap - 1/2| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr h₁.1.2),abs_of_nonpos (sub_nonpos.mpr h₁.2.2)]
    exact max_le (by unfold slopeX; simp; linarith) (by unfold slopeY; simp; linarith)
  · intro p hp he
    have hl := (filling_interior (v := 0) hp.2 (by rw [abs_zero]; exact pa.le)).2
    rw [sigma_seam hp he,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_self,abs_zero,abs_of_nonpos (sub_nonpos.mpr hl.le)]
    exact max_le (by linarith) (by linarith)
  intro p _
  rw [sigma_next,spin_distance,advance,Prod.snd_add,add_zero]

theorem slope_center {m : Scalar} (hc : ContinuousOn m openSquare) :
    Center (m ∘ sigma) := by
  refine ⟨m O,fun ε he => ?_⟩
  have hO : O ∈ openSquare := by norm_num [openSquare]
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hc O hO) ε he
  have h0 : |(0:ℝ)| ≤ a₀ := by rw [abs_zero]; exact pa.le
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (filling_limit h0).eventually (lt_mem_nhds (show 1/2-δ < (1/2:ℝ) by linarith))]
    with y hy hx t
  have hq : (t,y) ∈ cylinder := hy
  have hh : dist (sigma (t,y)) O < δ :=
    lt_of_le_of_lt (sigma_bound hq) (by change 1/2 - filling y 0 < δ; linarith)
  exact le_of_lt ((Real.dist_eq _ _).symm ▸ hd (sigma_maps hq) hh)

theorem intensity_center : Center (Torus.intensity ∘ sigma) :=
  slope_center Torus.intensity_continuous

theorem slope_period (m : Scalar) : Jet.Period (m ∘ sigma) (8*a₀) :=
  fun q _ => congrArg m (sigma_period q)

theorem intensity_continuous : ContinuousOn (Torus.intensity ∘ sigma) cylinder :=
  Torus.intensity_continuous.comp (fun _ h => (sigma_C2 h).continuousAt.continuousWithinAt)
    sigma_maps

end AlternatingHeight.Heat.Radial

end

noncomputable section
open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Effective.Rigid.Jet

variable {u v ρ : Scalar} {P : ℝ}

theorem Center.shift (h : Center u) (t : ℝ) : Center (fun z => u (z+(t,0))) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun ε he => ?_⟩
  filter_upwards [hm ε he] with y hy x
  simpa using hy (x+t)

theorem Streamed.shift (h : Streamed u ρ P) (t : ℝ) :
    Streamed (fun z => u (z+(t,0))) ρ P := by
  obtain ⟨w,hw⟩ := h
  have hA {f : Scalar} (h : AnalyticOnNhd ℝ f cylinder) :
      AnalyticOnNhd ℝ (fun z => f (z+(t,0))) cylinder := by
    intro z hz
    exact (h _ (shift_mem hz t)).comp (f := fun z => z+(t,0))
      (analyticAt_id.add analyticAt_const)
  have hP {f : Scalar} (h : Period f P) : Period (fun z => f (z+(t,0))) P := by
    intro z hz
    dsimp only
    rw [add_right_comm]
    exact h _ (shift_mem hz t)
  refine ⟨fun z => w (z+(t,0)),hA hw.first,hA hw.second,hw.radial,hw.pos,hw.const,
    hP hw.first_period,hP hw.second_period,?_,hw.center.shift t⟩
  intro z hz
  simpa only [dy,dx,fderiv_comp_add_right,hw.const z hz] using
    hw.equations _ (shift_mem hz t)

end AlternatingHeight.Heat.Effective.Rigid.Jet

end

noncomputable section
/-! Streams from the mean length and from the two slope coordinates. -/

open Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "P" => (8*a₀)

theorem slope_distribution {m : Scalar} (hc : ContinuousOn m ASM.Paper.Surface.openSquare)
    (he : Pull.Equation m (fderiv ℝ (fderiv ℝ tension)) ASM.Paper.Surface.openSquare) :
    Modes.Distribution rho (m ∘ sigma) :=
  Pull.distribution conductivity he hc (fun _ => sigma_C2) (fun _ => sigma_det)
    (fun _ => sigma_metric) (fun _ => sigma_harmonic) sigma_maps (fun _ => sigma_local)

theorem intensity_distribution : Modes.Distribution rho (Torus.intensity ∘ sigma) :=
  slope_distribution Torus.intensity_continuous
    (fun _ hψ hk hs => Torus.intensity_equation₂ hψ hk hs)

private theorem positive : 0 < P := mul_pos (by norm_num) pa

theorem intensity_regular :
    AnalyticOnNhd ℝ (Torus.intensity ∘ sigma) cylinder ∧
    Jet.Harmonic rho (Torus.intensity ∘ sigma) :=
  intensity_distribution.regular conductivity intensity_continuous positive (slope_period _)

theorem intensity_stream : Streamed (Torus.intensity ∘ sigma) rho P :=
  intensity_regular.2.stream conductivity intensity_regular.1
    (slope_period _) positive intensity_center

theorem intensity_shift (t : ℝ) :
    Streamed (fun z => Torus.intensity (sigma (z+(t,0)))) rho P :=
  intensity_stream.shift t

theorem slope_first_center : Center (fun z => (sigma z).1) :=
  slope_center continuous_fst.continuousOn

theorem slope_second_center : Center (fun z => (sigma z).2) :=
  slope_center continuous_snd.continuousOn

theorem slope_first : Streamed (fun z => (sigma z).1) rho P := by
  refine Modes.stream conductivity (fun _ h => (sigma_C2 h).fst) ?_ positive
    (slope_period Prod.fst) slope_first_center
  intro z hz
  simpa [pair,axes] using sigma_harmonic hz 0

theorem slope_second : Streamed (fun z => (sigma z).2) rho P := by
  refine Modes.stream conductivity (fun _ h => (sigma_C2 h).snd) ?_ positive
    (slope_period Prod.snd) slope_second_center
  intro z hz
  simpa [pair,axes] using sigma_harmonic hz 1

theorem sigma_analytic : AnalyticOnNhd ℝ sigma cylinder :=
  fun z hz => (slope_first.analytic z hz).prod (slope_second.analytic z hz)

theorem sigma_center : ∀ ε > (0:ℝ), ∀ᶠ b in atTop, ∀ x : ℝ,
    ‖sigma (x,b) - (1/2,1/2)‖ < ε := by
  intro ε he
  have h0 : |(0:ℝ)| ≤ a₀ := by rw [abs_zero]; exact pa.le
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (ASM.Paper.Bethe.filling_limit h0).eventually
      (lt_mem_nhds (show 1/2-ε < (1/2:ℝ) by linarith))] with y hy hx t
  rw [← dist_eq_norm]
  have hq : (t,y) ∈ cylinder := hy
  apply lt_of_le_of_lt (sigma_bound hq)
  change 1/2 - ASM.Paper.Bethe.filling y 0 < ε
  linarith

variable {a d : ℝ} {L : (ℝ → ℝ) → ℝ}

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The affine intercept of the liquid tangent plane. Centering the
physical coordinates makes the quarter turn act by a sign change. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Bethe ASM.Paper.Resolvent ASM.Paper.Stationary
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

def offset (q : Plane) := ((sigma q).1 + (sigma q).2)/2 - 1/4

def intercept (q : Plane) :=
  (-1 : ℝ) ^ sector q * (offset (phase q) - integratedMoment (phase q).swap) - offset q

variable {q p : Plane}

theorem intercept_next (q : Plane) :
    intercept (advance q) = -intercept q - (sigma q).2 := by
  have h : phase (advance q) = phase q := by
    unfold phase
    rw [sector_next]
    simp [advance]
    ring
  rw [intercept,sector_next,h,zpow_add₀ (by norm_num),zpow_one,intercept]
  unfold offset
  rw [sigma_next]
  simp only [spin,Equiv.coe_fn_mk]
  ring

theorem intercept_period : Effective.Rigid.Jet.Period intercept (8*a₀) := by
  intro q _
  rw [show q+(8*a₀,0) = advance (advance (advance (advance q))) by
    ext <;> simp [advance]; ring]
  simp only [intercept_next,sigma_next,spin,Equiv.coe_fn_mk]
  ring

theorem intercept_first (h : q.1 ∈ Ico 0 (2*a₀)) :
    intercept q = -integratedMoment q.swap := by
  have hp := mul_pos two_pos pa
  have hs : sector q = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg h.1 hp.le,(div_lt_one hp).mpr h.2⟩
  simp [intercept,phase,hs]

theorem intercept_strip (hq : q ∈ strip) : intercept q = -integratedMoment q.swap := by
  obtain ⟨_,hl,hr⟩ := (show 0 < q.2 ∧ -a₀ < q.1 ∧ q.1 < a₀ from hq)
  by_cases h : 0 ≤ q.1
  · exact intercept_first ⟨h,by linarith [pa]⟩
  have he := intercept_first (q := advance q)
    ⟨show 0 ≤ q.1+2*a₀ by linarith [pa],show q.1+2*a₀ < 2*a₀ by linarith⟩
  rw [intercept_next,sigma_strip hq] at he
  have ht : (slopes q.swap).2 =
      integratedMoment q.swap + integratedMoment (advance q).swap := by
    change filling q.2 (q.1+a₀) = _
    simp [filling,advance,Prod.swap,two_mul,add_assoc]
  rw [ht] at he
  linarith

theorem intercept_analytic : AnalyticOnNhd ℝ intercept cylinder := by
  have h (p : Plane) (hp : |p.1| < Real.pi)
      (he : ∀ᶠ q in 𝓝 p, intercept q = -integratedMoment q.swap) :
      AnalyticAt ℝ intercept p :=
    (((analyticAt_integratedMoment (p := p.swap) hp).comp
      (f := Prod.swap) (analyticAt_snd.prod analyticAt_fst)).neg).congr (he.mono fun _ h => h.symm)
  intro z hz
  refine sweep (P := fun p => AnalyticAt ℝ intercept p) ?_ ?_ ?_ hz
  · intro p hp
    have he : |p.1| < a₀ := abs_lt.mpr hp.2
    exact h p (he.trans (by unfold ASM.Paper.alpha; linarith [Real.pi_pos]))
      ((open_strip.eventually_mem hp).mono fun _ hw => intercept_strip hw)
  · intro p hp hs
    refine h p (by rw [hs,abs_of_pos pa]; unfold ASM.Paper.alpha; linarith [Real.pi_pos]) ?_
    filter_upwards [band_open.mem_nhds hp] with q hq
    exact intercept_first (Ioo_subset_Ico_self hq.1)
  intro p hp
  have hv : AnalyticAt ℝ (fun q => (sigma q).2) p := slope_second.analytic _ hp
  have hi : AnalyticAt ℝ (intercept ∘ advance) p ↔ AnalyticAt ℝ intercept (advance p) := by
    constructor
    · intro ha
      have hd : AnalyticAt ℝ (intercept ∘ advance) (advance p-(2*a₀,0)) := by
        simpa [advance] using ha
      refine (hd.comp (f := fun q => q-(2*a₀,0)) (analyticAt_id.sub analyticAt_const)).congr ?_
      filter_upwards with q
      simp [advance]
    exact fun ha => ha.comp (f := advance) (analyticAt_id.add analyticAt_const)
  rw [← hi]
  constructor
  · intro ha
    exact (ha.neg.sub hv).congr (Eventually.of_forall fun q => (intercept_next q).symm)
  intro ha
  apply (ha.neg.sub hv).congr
  filter_upwards with q
  simp [intercept_next]

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The physical chart on the cylinder is recovered from the angular
and radial derivatives of the intercept. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Resolvent ASM.Paper.Stationary
open ASM.Paper.Calibration Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

def physical (q : Plane) : Plane :=
  let T := fderiv ℝ sigma q
  ((dy intercept q * (T e₁).2 - dx intercept q * (T e₂).2)/T.det,
   (dx intercept q * (T e₂).1 - dy intercept q * (T e₁).1)/T.det)

variable {q z : Plane}

theorem physical_analytic : AnalyticOnNhd ℝ physical cylinder := by
  intro p hp
  have h (v : Plane) : AnalyticAt ℝ (fun q => fderiv ℝ sigma q v) p :=
    ((ContinuousLinearMap.apply ℝ Plane v).analyticAt _).comp (sigma_analytic p hp).fderiv
  have a := analyticAt_fst.comp (h e₁)
  have b := analyticAt_snd.comp (h e₁)
  have c := analyticAt_fst.comp (h e₂)
  have d := analyticAt_snd.comp (h e₂)
  have hd : AnalyticAt ℝ (fun q => (fderiv ℝ sigma q).det) p := by
    simp_rw [LiquidRegular.det_formula]
    exact (a.mul d).sub (b.mul c)
  have hx := dx_analytic intercept_analytic _ hp
  have hy := dy_analytic intercept_analytic _ hp
  exact (((hy.mul b).sub (hx.mul d)).div hd (sigma_det hp).ne).prod
    (((hx.mul c).sub (hy.mul a)).div hd (sigma_det hp).ne)

theorem physical_iff (hq : q ∈ cylinder) : physical q = z ↔
    ∀ v, fderiv ℝ intercept q v = -pair z (fderiv ℝ sigma q v) := by
  let T := fderiv ℝ sigma q
  have ht : T.det ≠ 0 := (sigma_det hq).ne
  constructor
  · rintro rfl v
    have hv : T v = v.1 • T e₁ + v.2 • T e₂ := by
      rw [← map_smul,← map_smul,← map_add]
      congr 1
      ext <;> simp
    change fderiv ℝ intercept q v = -pair (physical q) (T v)
    rw [hv,expand,pair]
    simp only [physical,dx,dy,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold T at *
    field_simp
    rw [LiquidRegular.det_formula]
    ring
  intro h
  have hx := h e₁
  have hy := h e₂
  unfold pair at hx hy
  unfold T at *
  apply Prod.ext <;> apply (div_eq_iff ht).mpr <;>
    rw [dx,dy,hx,hy,LiquidRegular.det_formula] <;> ring

theorem intercept_chain (hq : q ∈ cylinder) :
    dx intercept q = -((physical q).1 * dx (fun p => (sigma p).1) q +
      (physical q).2 * dx (fun p => (sigma p).2) q) := by
  have hd := (sigma_C2 hq).differentiableAt (by decide)
  rw [dx,dx,dx,hd.hasFDerivAt.fst.fderiv,hd.hasFDerivAt.snd.fderiv]
  exact (physical_iff hq).mp rfl _

theorem physical_strip (hq : q ∈ strip) : physical q = nw q := by
  have hc := strip_cylinder hq
  have ht : gradient (nw q) q.swap = 0 := (loc_iff hq).mpr rfl
  have h := (smoothPhase_analytic (nw q) (p := q.swap) (abs_lt.mpr hq.2)).differentiableAt
  have hz (v : Plane) : fderiv ℝ (smoothPhase (nw q)) q.swap v = 0 := by
    have a : dB (smoothPhase (nw q)) q.swap = 0 := congrArg Complex.re ht
    have b : -dTheta (smoothPhase (nw q)) q.swap = 0 := congrArg Complex.im ht
    rw [expand,← dB_eq_fderiv h,← dTheta_eq_fderiv h,a,neg_eq_zero.mp b]
    simp
  have hs : HasFDerivAt Prod.swap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hd := ((form (nw q).1 (nw q).2).hasFDerivAt.comp q
    (sigma_analytic _ hc).differentiableAt.hasFDerivAt).add
    (intercept_analytic _ hc).differentiableAt.hasFDerivAt
  have he := hd.congr_of_eventuallyEq (f₁ := smoothPhase (nw q) ∘ Prod.swap) (by
    filter_upwards [open_strip.mem_nhds hq] with p hp
    simp only [Function.comp_apply,Pi.add_apply,sigma_strip hp,intercept_strip hp,
      form_apply,smooth_linear,sub_eq_add_neg]
    rfl)
  apply (physical_iff hc).mpr
  intro v
  have hw : pair (nw q) (fderiv ℝ sigma q v) + fderiv ℝ intercept q v = 0 :=
    (DFunLike.congr_fun (he.unique (h.hasFDerivAt.comp q hs)) v).trans (hz v.swap)
  linarith

theorem physical_next (hq : q ∈ cylinder) :
    physical (advance q) = (1-(physical q).2,(physical q).1) := by
  have hd := (intercept_analytic _ hq).differentiableAt.hasFDerivAt.neg.sub
    (sigma_analytic _ hq).differentiableAt.hasFDerivAt.snd
  have he := hd.congr_of_eventuallyEq (f₁ := fun p => intercept (advance p))
    (Eventually.of_forall intercept_next)
  apply (physical_iff (advance_mem hq)).mpr
  intro v
  rw [sigma_d_next hq,advance,← fderiv_comp_add_right]
  have hw : fderiv ℝ (fun p => intercept (advance p)) q v =
      -fderiv ℝ intercept q v - (fderiv ℝ sigma q v).2 :=
    DFunLike.congr_fun he.fderiv v
  rw [(physical_iff hq).mp rfl v] at hw
  refine hw.trans ?_
  simp only [pair,J]
  ring

end AlternatingHeight.Heat.Radial
