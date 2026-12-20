module

public import ASMCLT.Heat.GridViscosityScale
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section
/-! The trace of a pulled-back Hessian is the ordinary planar Laplacian
in the new coordinates, with inverse square scaling. -/

open ASM.Paper ASM.Paper.Surface Complex InnerProductSpace Laplacian

namespace AlternatingHeight.Heat.SmoothGrid.Ellipse

variable {B H : Plane →L[ℝ] Flux} {J : Plane ≃L[ℝ] ℂ}
  {D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {k : ℝ}

private theorem parts (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L I := by
  have hz : z.re • (1:ℂ) + z.im • I = z := by simp [Complex.real_smul]
  exact (congrArg L hz.symm).trans (by simp only [map_add,map_smul,smul_eq_mul])

private theorem rows (h : ∀ x y, H x y = k * D (J x) (J y)) (x : Plane) :
    coords (H x) = k • (D (J x) 1 • reRow J + D (J x) I • imRow J) := by
  rw [coords,h,h,parts (D (J x)) (J (1,0)),parts (D (J x)) (J (0,1))]
  ext <;> simp [reRow,imRow,mul_comm]

private theorem left_parts (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z w : ℂ) :
    D z w = z.re * D 1 w + z.im * D I w := parts (D.flip w) z

theorem trace_pullback (e : Ellipse B J) (h : ∀ x y, H x y = k * D (J x) (J y)) :
    tracePair B H = k * (D 1 1 + D I I) := by
  rw [tracePair,rows h,rows h]
  simp only [map_smul,map_add,smul_apply,add_apply,smul_eq_mul,
    left_parts D (J (1,0)),left_parts D (J (0,1))]
  have h₁ := (axes (B (reRow J)) (reRow J)).symm.trans e.xx
  have h₂ := (axes (B (reRow J)) (imRow J)).symm.trans e.xy
  have h₃ := (axes (B (imRow J)) (reRow J)).symm.trans e.yx
  have h₄ := (axes (B (imRow J)) (imRow J)).symm.trans e.yy
  simp only [reRow,imRow] at h₁ h₂ h₃ h₄ ⊢
  linear_combination k * D 1 1 * h₁ + k * D I 1 * h₂ + k * D 1 I * h₃ + k * D I I * h₄

private def scaled (J : Plane ≃L[ℝ] ℂ) (ρ : ℝ) : Plane →L[ℝ] ℂ :=
  ρ⁻¹ • J.toContinuousLinearMap

private theorem scaled_apply (J : Plane ≃L[ℝ] ℂ) (ρ : ℝ) (x : Plane) :
    scaled J ρ x = J x / ρ := by
  simp [scaled,Complex.real_smul,div_eq_mul_inv,mul_comm]

private theorem hess_comp {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (T : Plane →L[ℝ] ℂ)
    (x v w : Plane) :
    fderiv ℝ (fderiv ℝ (f ∘ T)) x v w = fderiv ℝ (fderiv ℝ f) (T x) (T v) (T w) := by
  have h := congrArg (fun M => M ![v,w])
    (T.iteratedFDeriv_comp_right hf x (i := 2) (by norm_num))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] using h

theorem trace_laplacian (e : Ellipse B J) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (ρ : ℝ) (x : Plane) :
    tracePair B (fderiv ℝ (fderiv ℝ (fun y => f (J y / ρ))) x) =
      Δ f (J x / ρ) / ρ^2 := by
  simp_rw [← scaled_apply]
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,div_eq_inv_mul]
  refine e.trace_pullback (D := fderiv ℝ (fderiv ℝ f) (scaled J ρ x)) ?_
  intro v w
  rw [show (fun y => f (scaled J ρ y)) = f ∘ scaled J ρ from rfl,hess_comp hf]
  simp only [scaled,smul_apply,map_smul,smul_eq_mul,ContinuousLinearEquiv.coe_coe]
  ring

private theorem harmonic (P : Polynomial ℂ) (z : ℂ) :
    HarmonicAt (fun w => (P.eval w).re) z :=
  ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) z (Set.mem_univ _)).harmonicAt_re

private theorem regular (P : Polynomial ℂ) :
    ContDiff ℝ 2 (fun z => (P.eval z).re) :=
  contDiff_iff_contDiffAt.mpr (fun z => (harmonic P z).1)

private theorem lap_norm (z : ℂ) : Δ (fun w : ℂ => ‖w‖^2) z = 4 := by
  have h : fderiv ℝ (fun w : ℂ => ‖w‖^2) = ⇑(2 • (innerSL ℝ (E := ℂ))) := by
    ext1; simp
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    h,(2 • (innerSL ℝ (E := ℂ))).fderiv]
  have hi (w : ℂ) : innerSL ℝ w w = ‖w‖^2 := real_inner_self_eq_norm_sq w
  norm_num [two_smul,hi]

private theorem lap_shift (u z : ℂ) : Δ (fun w : ℂ => ‖w-u‖^2) z = 4 := by
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_comp_sub (f := fun w : ℂ => ‖w‖^2) 2 u z] using lap_norm (z-u)

private def test (P : Polynomial ℂ) (a b : ℝ) (u : ℂ) : ℂ → ℝ :=
  (fun w => (P.eval w).re) + a • ((fun _ => (1:ℝ)) - (fun w => ‖w‖^2)) +
    b • (fun w => ‖w-u‖^2)

private theorem regular_shift (u : ℂ) : ContDiff ℝ 2 (fun w => ‖w-u‖^2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

private theorem regular_test (P : Polynomial ℂ) (a b : ℝ) (u : ℂ) :
    ContDiff ℝ 2 (test P a b u) :=
  ((regular P).add (contDiff_const.smul (contDiff_const.sub (contDiff_norm_sq ℝ)))).add
    (contDiff_const.smul (regular_shift u))

private theorem lap_test (P : Polynomial ℂ) (a b : ℝ) (u z : ℂ) :
    Δ (test P a b u) z = 4*(b-a) := by
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ => (1:ℝ)) z := contDiffAt_const
  have hn : ContDiffAt ℝ 2 (fun w => ‖w‖^2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hs := (regular_shift u).contDiffAt (x := z)
  have hp := (regular P).contDiffAt (x := z)
  have ha : ContDiffAt ℝ 2 (a • ((fun _ => (1:ℝ)) - (fun w => ‖w‖^2))) z :=
    contDiffAt_const.smul (hc.sub hn)
  have hb : ContDiffAt ℝ 2 (b • (fun w => ‖w-u‖^2)) z := contDiffAt_const.smul hs
  have hpa : ContDiffAt ℝ 2 ((fun w => (P.eval w).re) +
      a • ((fun _ => (1:ℝ)) - (fun w => ‖w‖^2))) z := hp.add ha
  have hcn : ContDiffAt ℝ 2 ((fun _ => (1:ℝ)) - (fun w => ‖w‖^2)) z := hc.sub hn
  rw [test,hpa.laplacian_add hb,hp.laplacian_add ha,laplacian_smul a hcn,
    laplacian_smul b hs,hc.laplacian_sub hn,lap_norm,lap_shift,(harmonic P z).2.eq_of_nhds]
  simp only [laplacian_const,Pi.zero_apply,smul_eq_mul]
  ring

theorem contDiff_barrier (J : Plane ≃L[ℝ] ℂ) (P : Polynomial ℂ) (ρ a b : ℝ) (u : ℂ) :
    ContDiff ℝ 2 (fun y => (P.eval (J y / ρ)).re + a*(1 - ‖J y / ρ‖^2) +
      b*‖J y / ρ - u‖^2) := by
  simp_rw [← scaled_apply]
  exact (regular_test P a b u).comp (scaled J ρ).contDiff

theorem barrier (e : Ellipse B J) (P : Polynomial ℂ) (ρ a b : ℝ) (u : ℂ) (x : Plane) :
    tracePair B (fderiv ℝ (fderiv ℝ (fun y => (P.eval (J y / ρ)).re +
      a*(1 - ‖J y / ρ‖^2) + b*‖J y / ρ - u‖^2)) x) = 4*(b-a)/ρ^2 := by
  exact (e.trace_laplacian (regular_test P a b u) ρ x).trans
    (congrArg (· / ρ^2) (lap_test P a b u _))

end AlternatingHeight.Heat.SmoothGrid.Ellipse

end

noncomputable section
/-! Uniform affine approximation for bounded viscosity solutions of the
constant-coefficient linear elliptic equation. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid
open DiskScale

variable {B : Plane →L[ℝ] Flux} {J : Plane ≃L[ℝ] ℂ} {ρ : ℝ} {F : Plane → ℝ}

theorem Viscosity.diskTests (hF : Viscosity B F) (e : Ellipse B J) (hρ : 0 < ρ)
    (hfit : Set.MapsTo (fromDisk J ρ) (closedBall 0 1) (ball 0 (1/8))) :
    DiskTests (F ∘ fromDisk J ρ) := by
  intro P a b u hu r hr hmax
  let x := fromDisk J ρ u
  have hx : x ∈ ball (0:Plane) (1/8) := hfit (by simpa using hu.le)
  have hxu : toDisk J ρ x = u := right_inv J ρ hρ u
  have hc := hF x hx _ (Ellipse.contDiff_barrier J P ρ a b u) r hr
  have h : 0 ≤ r * (4 * (b - a) / ρ^2) := by
    rw [← e.barrier P ρ a b u x]
    apply hc
    have hy : ∀ᶠ y in 𝓝[≠] x, ‖toDisk J ρ y‖ < 1 := by
      have ht : Tendsto (fun y => ‖toDisk J ρ y‖) (𝓝[≠] x) (𝓝 ‖toDisk J ρ x‖) :=
        (toDisk J ρ).continuous.norm.continuousWithinAt
      exact ht.eventually (gt_mem_nhds (by rwa [hxu]))
    filter_upwards [hy, eventually_mem_nhdsWithin] with y hy hne
    have hn : toDisk J ρ y ≠ u := by
      intro he
      apply hne
      exact (left_inv J ρ hρ y).symm.trans (congrArg (fromDisk J ρ) he)
    have hm := hmax (toDisk J ρ y) hy.le hn
    change r * (F y - diskBarrier P a b u (J y / ρ)) <
      r * (F x - diskBarrier P a b u (J x / ρ))
    rw [← toDisk_apply, ← toDisk_apply, hxu]
    simpa only [Function.comp_apply, left_inv J ρ hρ, x] using hm
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < ρ^2)] at h
  linarith

theorem linear_flatness (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < C ∧ ∀ F : Plane → ℝ,
      ContinuousOn F (closedBall 0 (1/8)) → (∀ x ∈ closedBall (0:Plane) (1/8), |F x| ≤ 1) →
      Viscosity B F → ∃ b : ℝ, ∃ L : Flux, ‖L‖ ≤ C ∧
        ∀ x ∈ closedBall (0:Plane) θ, |F x - (b + L x)| ≤ θ/16 := by
  obtain ⟨J,e⟩ := Ellipse.exists_ellipse hs hp
  obtain ⟨ρ,hρ,hfit⟩ := exists_radius J
  obtain ⟨θ,C,hθ,hθ',hC,ha⟩ := disk_flatness (toDisk J ρ)
  refine ⟨θ,C,hθ,hθ',hC,?_⟩
  intro F hf hb ht
  have hm := hfit.mono_right ball_subset_closedBall
  have hc := hf.comp (continuous_fromDisk J ρ).continuousOn hm
  have hb' (z : ℂ) (hz : ‖z‖ = 1) : |(F ∘ fromDisk J ρ) z| ≤ 1 :=
    hb _ (hm (by simpa using hz.le))
  obtain ⟨b,L,hL,h⟩ := ha _ hc hb' (ht.diskTests e hρ hfit)
  exact ⟨b,L,hL,fun x hx => by simpa only [Function.comp_apply, left_inv J ρ hρ] using h x hx⟩

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! A sequence of counterexamples at vanishing tolerances converges along
an ultrafilter to a profile which has an affine approximation. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {p₀ : Plane}

private def tol (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

private theorem small_limit {f : ℕ → ℝ} (hn : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ tol i) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat hn hf

private theorem scale_of_small {X : ℕ → Scene}
    (hg : ∀ i, (X i).Good)
    (hp : ∀ i, ‖(X i).p-p₀‖ ≤ tol i)
    (hf : ∀ i, (X i).δ ≤ tol i)
    (hs : ∀ i, 1 ≤ tol i * (X i).s)
    (hl : ∀ i, ((X i).m:ℝ) / (X i).D ≤ tol i)
    (he : ∀ i, (X i).E / ((X i).δ^4 * ((X i).s:ℝ)^2) ≤ tol i)
    (hc : ∀ i, 1 / ((X i).δ^4 * (X i).m) ≤ tol i) :
    Scale (Ultrafilter.of (atTop : Filter ℕ)) X p₀ := by
  have hu := Ultrafilter.of_le (atTop : Filter ℕ)
  refine ⟨Eventually.of_forall hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (tendsto_atTop_mono (f := id) ?_ tendsto_id).mono_left hu
    intro i
    have h := hs i
    rw [tol, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
    exact_mod_cast (show (i:ℝ) ≤ (X i).s by linarith)
  · exact (tendsto_iff_norm_sub_tendsto_zero.mpr
      (small_limit (fun _ => norm_nonneg _) hp)).mono_left hu
  · exact (small_limit (fun i => (hg i).pos.le) hf).mono_left hu
  · exact (small_limit (fun i => div_nonneg (Nat.cast_nonneg _) (hg i).D_pos.le) hl).mono_left hu
  · refine (small_limit (fun i => div_nonneg (hg i).nonneg ?_) he).mono_left hu
    positivity
  · refine (small_limit (fun i => ?_) hc).mono_left hu
    positivity

private theorem linear_at_slope (hp : p₀ ∈ openSquare) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < C ∧ ∀ F : Plane → ℝ,
      ContinuousOn F (closedBall 0 (1/8)) → (∀ x ∈ closedBall (0:Plane) (1/8), |F x| ≤ 1) →
      Viscosity (fderiv ℝ (fderiv ℝ tension) p₀) F → ∃ b : ℝ, ∃ L : Flux, ‖L‖ ≤ C ∧
        ∀ x ∈ closedBall (0:Plane) θ, |F x - (b + L x)| ≤ θ/16 := by
  obtain ⟨r,c,C,hr,hc,_,h⟩ := Tension.full_local_bounds hp
  obtain ⟨ht,_,hb⟩ := h p₀ (by simpa using hr)
  apply linear_flatness (ht.isSymmSndFDerivAt (by simp))
  intro x hx
  have hpos := norm_pos_iff.mpr hx
  exact lt_of_lt_of_le (by positivity) (hb x).1

theorem improvement_of_viscosity (hp : p₀ ∈ openSquare)
    (hv : ∀ {l : Ultrafilter ℕ} {X : ℕ → Scene} {G : Plane → ℝ}, Scale l X p₀ →
      ContinuousOn G (closedBall 0 (1/8)) →
      OnGrid l (fun i => (X i).s) (fun i => (X i).F) G →
      Viscosity (fderiv ℝ (fderiv ℝ tension) p₀) G) :
    ∃ θ C a : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < C ∧ 0 < a ∧ ∀ X : Scene, X.Good →
      ‖X.p-p₀‖ ≤ a → X.δ ≤ a → 1 ≤ a*X.s → (X.m:ℝ)/X.D ≤ a →
      X.E/(X.δ^4*(X.s:ℝ)^2) ≤ a → 1/(X.δ^4*X.m) ≤ a → X.Improves θ C := by
  obtain ⟨θ,C,hθ,hθ',hC,h⟩ := linear_at_slope hp
  refine ⟨θ,C,?_⟩
  by_contra! hfail
  have bad (i : ℕ) := hfail (tol i) hθ hθ' hC (by unfold tol; positivity)
  choose X hg hs hd hm hl he hk hbad using bad
  have hX := scale_of_small hg hs hd hm hl he hk
  obtain ⟨G,hg',hb,ho⟩ := grid_compact hX.side (hX.good.mono fun _ hi => hi.bound)
    (hX.equi hp)
  obtain ⟨b,L,hL,ha⟩ := h G hg' hb (hv hX hg' ho)
  obtain ⟨i,hi⟩ := (hX.improves ho hθ hθ' hL ha).exists
  exact hbad i hi

end AlternatingHeight.Heat.SmoothGrid
