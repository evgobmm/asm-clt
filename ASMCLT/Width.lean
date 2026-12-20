module

public import ASMCLT.Statement
public import ASMLimitShape.KernelDeterminant
public import ASMLimitShape.LiquidChart
public import ASMLimitShape.PeriodicTiling
public import ASMLimitShape.LocalEntropy
public import ASMLimitShape.StrictSupport
public import ASMLimitShape.Laminates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import ASMLimitShape.ArcticLimit

@[expose] public section

noncomputable section
/-! Separating the constant coefficient of the limit-shape determinant. -/

open Set MeasureTheory ASM.Paper

namespace AlternatingHeight

theorem kernel_eq : J = negativeKernel := by
  funext t s
  simp only [J, K, negativeKernel, kernel, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_cosh,
    div_div]

theorem shifted_eq (v : ℝ) : shifted v = perturbedKernel v := by
  funext t s
  rw [shifted, kernel_eq, mul_comm Complex.I]
  rfl

private theorem box_eq (B : ℝ) (n : ℕ) :
    box B n = pi univ (fun _ => Icc (-B) B) := by
  ext t
  exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩

theorem series_eq {B : ℝ} (hb : 0 ≤ B) {R : Kernel}
    (hc : Continuous (fun z : Plane => R z.1 z.2)) :
    SeriesDefined B R ∧ fredholm B R = fredholmSeries B R := by
  have hs := (summable_fredholmCoefficient_of_continuous hb hc).of_norm
  have he : coefficient B R = fun n => fredholmCoefficient B R (n + 1) := by
    funext n
    rw [coefficient, box_eq]
    rfl
  refine ⟨⟨?_, he.symm ▸ (summable_nat_add_iff 1).mpr hs⟩, ?_⟩
  · intro m
    rw [box_eq, pi_univ_Icc]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((continuous_matrix fun i j : Fin (m + 1) =>
      hc.comp ((continuous_apply i).prodMk (continuous_apply j))).matrix_det).continuousOn
  · have h0 : fredholmCoefficient B R 0 = 1 := by
      have det (t : Fin 0 → ℝ) :
          Matrix.det (fun i j : Fin 0 => R (t i) (t j)) = 1 := Matrix.det_isEmpty
      simp only [fredholmCoefficient, det, Nat.factorial_zero, Nat.cast_one, div_one,
        setIntegral_const, Measure.real, volume_pi_pi, Finset.univ_eq_empty,
        Finset.prod_empty, ENNReal.toReal_one, one_smul]
    rw [fredholm, he, fredholmSeries, hs.tsum_eq_zero_add, h0]

theorem fredholmDefined : FredholmDefined := by
  intro B hB
  obtain ⟨A, hA, hu⟩ := exists_kernel_operator hB.le
  have hn := (kernel_spectral_properties hB.le hA hu).2.2
  obtain ⟨hs, he⟩ := series_eq hB.le continuous_negativeKernel
  rw [kernel_eq]
  refine ⟨hs, ?_, fun v hv => ?_⟩
  · rw [he]
    change tau B ≠ 0
    rwa [tau_eq_operatorDet hB hA]
  · rw [shifted_eq]
    exact (series_eq hB.le (continuous_perturbedKernel hv)).1

theorem response_eq_moment {B v : ℝ} (hB : 0 < B) (hv : |v| < Real.pi) :
    response B v = (determinantMoment B v).re := by
  rw [response, kernel_eq, shifted_eq, (series_eq hB.le continuous_negativeKernel).2,
    (series_eq hB.le (continuous_perturbedKernel hv)).2]
  rfl

end AlternatingHeight

end

noncomputable section
/-! The two scalar stationary equations determine a zero Fréchet derivative. -/

open ASM.Paper ASM.Paper.Stationary Filter
open scoped Topology

namespace AlternatingHeight

theorem phase_eq (z : Plane) {q : Plane} (hq : parameterStrip q) :
    phase z q = firstPhase z q := by
  obtain ⟨hl, hr, hm⟩ := shift_bounds (abs_lt.mpr hq.2)
  change z.1 * response q.1 (q.2 - 2 * ASM.Paper.alpha) +
    z.2 * response q.1 (q.2 + 2 * ASM.Paper.alpha) +
    (z.1 + z.2 - 1) * response q.1 q.2 = _
  rw [response_eq_moment hq.1 hl, response_eq_moment hq.1 hr,
    response_eq_moment hq.1 hm]
  rfl

theorem stationary_iff (z q : Plane) :
    stationary z q ↔ parameterStrip q ∧
      dB (firstPhase z) q = 0 ∧ dTheta (firstPhase z) q = 0 := by
  by_cases h : parameterStrip q
  · have eq : phase z =ᶠ[𝓝 q] firstPhase z :=
      eventually_of_mem (isOpen_parameter.mem_nhds h) fun _ hr => phase_eq z hr
    have ha : DifferentiableAt ℝ (firstPhase z) q :=
      ((smoothPhase_analytic z (abs_lt.mpr h.2)).congr
        (eventually_of_mem (isOpen_parameter.mem_nhds h) fun _ hp => (smoothPhase_eq hp z).symm)).differentiableAt
    rw [stationary, eq.hasFDerivAt_iff, dB_eq_fderiv ha, dTheta_eq_fderiv ha]
    constructor
    · rintro ⟨_, _, hd⟩
      rw [hd.fderiv]
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨_, hx, hy⟩
      refine ⟨h.1, abs_lt.mpr h.2, ha.hasFDerivAt.congr_fderiv ?_⟩
      apply ContinuousLinearMap.ext
      intro w
      have hw : w = w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane) := by ext <;> simp
      rw [hw, map_add, map_smul, map_smul, hx, hy]
      simp
  · exact iff_of_false (fun hs => h ⟨hs.1, abs_lt.mp hs.2.1⟩) (fun hs => h hs.1)

theorem lowerShape : IsLowerShape quarterValue := by
  intro z
  have he : z ∈ lowerLiquid ↔ quarterLiquid z := by
    change ((_ ∧ _) ∧ (_ ∧ _)) ∧ _ ↔ _
    unfold quarterLiquid arctic
    tauto
  split
  · rename_i h
    have hz := he.mp h
    let q := (unique_stationary_point hz).exists.choose
    have hq : parameterStrip q ∧ dB (firstPhase z) q = 0 ∧ dTheta (firstPhase z) q = 0 :=
      (unique_stationary_point hz).exists.choose_spec
    refine ⟨q, (stationary_iff z q).mpr hq, fun r hr =>
      (unique_stationary_point hz).unique ((stationary_iff z r).mp hr) hq, ?_⟩
    rw [quarterValue, dite_eq_left hz, phase_eq z hq.1]
    rfl
  · rename_i h
    exact dite_eq_right (mt he.mpr h)

theorem surface_eq : surface quarterValue = candidate := by
  have orient (t : ℝ) :
      sigma t = if t < 1 / 2 then 1 else if t = 1 / 2 then 0 else -1 := by
    unfold sigma
    split_ifs <;> grind
  funext z
  rw [surface, orient, orient]
  rfl

end AlternatingHeight

end

noncomputable section
open Set ASM.Paper.Surface
open scoped Classical
namespace AlternatingHeight

section
/-! A legal patch can equivalently be read on an integer rectangle. -/

variable {r k : ℕ}

theorem finCoord {a : ℤ} (ha : a ∈ Icc (0 : ℤ) r) :
    ∃ i : Fin (r + 1), (i.val : ℤ) = a :=
  ⟨⟨a.toNat, by obtain ⟨_, _⟩ := ha; omega⟩, Int.toNat_of_nonneg ha.1⟩

private theorem nextCoord {a : ℤ} (ha : 0 ≤ a) (hb : a + 1 ≤ (r : ℤ)) :
    ∃ i : Fin r, (i.castSucc.val : ℤ) = a ∧ (i.succ.val : ℤ) = a + 1 := by
  refine ⟨⟨a.toNat, by omega⟩, Int.toNat_of_nonneg ha, ?_⟩
  simp [Int.toNat_of_nonneg ha]

private theorem step_iff {m : ℕ} (a b : Fin m) :
    step a b ↔ unitStep a.val b.val := by
  unfold step unitStep
  omega

theorem legal_iff (T : AlternatingHeight.Patch r k) :
    legalPatch T ↔ readHeight T (0,0) = 0 ∧ compatible (latticeBox r k) (readHeight T) := by
  have z : readHeight T (0,0) = (T 0 0).val := by
    simpa only [Fin.val_zero, Nat.cast_zero] using read_fin T 0 0
  rw [z, legalPatch]
  refine and_congr ?_ ?_
  · rw [Nat.cast_eq_zero]
    exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  constructor
  · rintro ⟨hx, hy⟩
    apply of_box_steps
    · rintro ⟨x, y⟩ hp hq
      obtain ⟨i, hi, hi'⟩ := nextCoord (r := r) hp.1.1 hq.2.1
      obtain ⟨j, hj⟩ := finCoord (r := k) ⟨hp.1.2, hp.2.2⟩
      change (i.castSucc.val : ℤ) = x at hi
      change (j.val : ℤ) = y at hj
      simp only [Xstep]
      rw [← hi', ← hi, ← hj, read_fin, read_fin]
      exact (step_iff _ _).mp (hx i j)
    · rintro ⟨x, y⟩ hp hq
      obtain ⟨i, hi⟩ := finCoord (r := r) ⟨hp.1.1, hp.2.1⟩
      obtain ⟨j, hj, hj'⟩ := nextCoord (r := k) hp.1.2 hq.2.2
      change (i.val : ℤ) = x at hi
      change (j.castSucc.val : ℤ) = y at hj
      simp only [Ystep]
      rw [← hj', ← hi, ← hj, read_fin, read_fin]
      exact (step_iff _ _).mp (hy i j)
  · intro h
    have one {i i' : Fin (r + 1)} {j j' : Fin (k + 1)}
        (hi : i.val ≤ i'.val) (hj : j.val ≤ j'.val)
        (hs : i'.val + j'.val = i.val + j.val + 1) : step (T i j) (T i' j') := by
      have l := h _ (box_fin i j) _ (box_fin i' j')
      have u := h _ (box_fin i' j') _ (box_fin i j)
      simp only [read_fin, distanceCost] at l u
      unfold step
      omega
    exact ⟨fun i j => one (by simp) le_rfl (by simp; omega),
      fun i j => one le_rfl (by simp) (by simp [add_assoc])⟩

def asPatch {T : AlternatingHeight.Patch r k} (h : legalPatch T) :
    ASM.Paper.Surface.Patch r k := ⟨T, (legal_iff T).mp h⟩

private theorem onSide (U T : AlternatingHeight.Patch r k)
    (i : Fin (r + 1)) (j : Fin (k + 1)) :
    readHeight U (i.val, j.val) = readHeight T (i.val, j.val) ↔ U i j = T i j := by
  rw [read_fin, read_fin, Nat.cast_inj, ← Fin.ext_iff]

theorem same_iff (U T : AlternatingHeight.Patch r k) :
    sameBoundary U T ↔ EqOn (readHeight U) (readHeight T) (latticeBoundary r k) := by
  constructor
  · intro h
    rintro ⟨x,y⟩ ⟨hp, he⟩
    obtain ⟨i, rfl⟩ := finCoord (r := r) ⟨hp.1.1, hp.2.1⟩
    obtain ⟨j, rfl⟩ := finCoord (r := k) ⟨hp.1.2, hp.2.2⟩
    apply (onSide U T i j).mpr
    simp only [Nat.cast_eq_zero, Nat.cast_inj] at he
    rcases he with e | e | e | e
    · rw [show i = 0 from Fin.ext e]; exact (h.1 j).1
    · rw [show i = Fin.last r from Fin.ext e]; exact (h.1 j).2
    · rw [show j = 0 from Fin.ext e]; exact (h.2 i).1
    · rw [show j = Fin.last k from Fin.ext e]; exact (h.2 i).2
  · intro h
    constructor <;> intro i <;> constructor <;>
      exact (onSide U T _ _).mp (h ⟨box_fin _ _, by simp⟩)

def boundaryEquiv {T : AlternatingHeight.Patch r k} (h : legalPatch T) :
    {U // legalPatch U ∧ sameBoundary U T} ≃ boundaryClass (asPatch h) where
  toFun U := ⟨asPatch U.property.1, (same_iff _ _).mp U.property.2⟩
  invFun U := ⟨U.val.val, (legal_iff _).mpr U.val.property, (same_iff _ _).mpr U.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
end

section
/-! Equality of the rectangular counting hypographs before taking closure. -/

variable {r k : ℕ}

theorem count_eq {T : AlternatingHeight.Patch r k} (h : legalPatch T) :
    boundaryCount T = classCount (asPatch h) :=
  Fintype.card_congr (boundaryEquiv h)

private theorem side_x (T : ASM.Paper.Surface.Patch r k) (j : Fin (k + 1)) (a : ℕ) :
    T.valAt (r, j.val) = (a : ℤ) + T.valAt (0, j.val) ↔
      (T.val (Fin.last r) j).val = (T.val 0 j).val + a := by
  have e := read_fin T.val (Fin.last r) j
  have z := read_fin T.val 0 j
  simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero] at e z
  rw [ASM.Paper.Surface.Patch.valAt, e, z]
  omega

private theorem side_y (T : ASM.Paper.Surface.Patch r k) (i : Fin (r + 1)) (b : ℕ) :
    T.valAt (i.val, k) = (b : ℤ) + T.valAt (i.val, 0) ↔
      (T.val i (Fin.last k)).val = (T.val i 0).val + b := by
  have e := read_fin T.val i (Fin.last k)
  have z := read_fin T.val i 0
  simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero] at e z
  rw [ASM.Paper.Surface.Patch.valAt, e, z]
  omega

theorem hypograph_eq : patchHypograph = blockHypograph := by
  ext w
  constructor
  · rintro ⟨r, k, hr, hk, T, a, b, ht, hx, hy, hw, hh⟩
    have per : Periodic (asPatch ht) a b := by
      constructor
      · intro y h
        obtain ⟨j, rfl⟩ := finCoord h
        exact (side_x _ j a).mpr (hx j)
      · intro x h
        obtain ⟨i, rfl⟩ := finCoord h
        exact (side_y _ i b).mpr (hy i)
    refine ⟨⟨r, k, a, b, hr, hk, asPatch ht, per⟩, ?_, ?_⟩
    · simpa only [Block.s, Block.t, Int.cast_natCast] using hw
    · rw [count_eq ht] at hh
      exact hh
  · rintro ⟨⟨r, k, a, d, hr, hk, T, per⟩, hw, hh⟩
    have hd := (periodic_slopes per).2.1
    have ht := (legal_iff T.val).mpr T.property
    refine ⟨r, k, hr, hk, T.val, a, d.toNat, ht, ?_, ?_, ?_, ?_⟩
    · intro j
      exact (side_x T j a).mp (per.1 _ ⟨(box_fin (0 : Fin (r + 1)) j).1.2, (box_fin (0 : Fin (r + 1)) j).2.2⟩)
    · intro i
      apply (side_y T i d.toNat).mp
      rw [Int.toNat_of_nonneg hd]
      exact per.2 _ ⟨(box_fin i (0 : Fin (k + 1))).1.1, (box_fin i (0 : Fin (k + 1))).2.1⟩
    · have hcast : (d.toNat : ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd
      rw [hcast]
      exact hw
    · rw [count_eq ht]
      exact hh

theorem entropy_spec : IsEntropy entropy := by
  intro p hp
  rw [hypograph_eq]
  have h : p ∈ ASM.Paper.square := ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
  exact IsGreatest.isLUB ⟨entropy_mem h, fun _ hh => entropy_ge hh⟩
end

end AlternatingHeight

end

noncomputable section
/-! Local inversion of the slope map and differentiation of its supporting planes. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Bethe
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace AlternatingHeight

theorem interior_square : interior ASM.Paper.square = openSquare := by
  have he : ASM.Paper.square = square := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  rw [he, square, interior_prod_eq, interior_Icc]
  rfl

/-- A continuous choice of supporting forms is the derivative. -/
theorem derivative_of_support {U : Plane → Plane →L[ℝ] ℝ} {x : Plane}
    (hc : ContinuousAt U x)
    (h : ∀ᶠ p in 𝓝 x, p ∈ ASM.Paper.square ∧
      ∀ q ∈ ASM.Paper.square, entropy q ≤ entropy p + U p (q - p)) :
    HasFDerivAt entropy (U x) x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [h, hc.preimage_mem_nhds (Metric.ball_mem_nhds (U x) hε)] with y hy hb
  have hx := h.self_of_nhds
  have h₁ := hx.2 y hy.1
  have h₂ := hy.2 x hx.1
  rw [← neg_sub y x, map_neg] at h₂
  have hu : ‖U y - U x‖ < ε := by rwa [← dist_eq_norm]
  have h₃ := ((U y - U x).le_opNorm (y - x)).trans
    (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  simp only [sub_apply, Real.norm_eq_abs, abs_le] at h₃ ⊢
  constructor <;> linarith

def slopeDet (p : Plane) :=
  dB slopeX p * dTheta slopeY p - dB slopeY p * dTheta slopeX p

theorem invertible_slopes {p : Plane} (hp : parameterStrip p) (h : slopeDet p ≠ 0) :
    (fderiv ℝ slopes p).IsInvertible := by
  have ha := slope_analytic (abs_lt.mpr hp.2)
  have he (v : Plane) : fderiv ℝ slopes p v =
      (dB slopeX p * v.1 + dTheta slopeX p * v.2,
       dB slopeY p * v.1 + dTheta slopeY p * v.2) := by
    rw [show fderiv ℝ slopes p = _ from
      (ha.1.differentiableAt.hasFDerivAt.prodMk ha.2.differentiableAt.hasFDerivAt).fderiv]
    change (fderiv ℝ slopeX p v, fderiv ℝ slopeY p v) = _
    rw [matrix_direction, matrix_direction (f := slopeY), dB_eq_fderiv ha.1.differentiableAt,
      dTheta_eq_fderiv ha.1.differentiableAt, dB_eq_fderiv ha.2.differentiableAt,
      dTheta_eq_fderiv ha.2.differentiableAt]
    rfl
  have hi : Function.Injective (fderiv ℝ slopes p) := by
    intro x y e
    rw [he, he, Prod.mk.injEq] at e
    apply Prod.ext <;> apply mul_left_cancel₀ h <;> unfold slopeDet
    · linear_combination dTheta slopeY p * e.1 - dTheta slopeX p * e.2
    · linear_combination dB slopeX p * e.2 - dB slopeY p * e.1
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ slopes p).toLinearMap
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv, rfl⟩

theorem entropy_at_slopes {p : Plane} (hp : parameterStrip p) (h : slopeDet p ≠ 0) :
    slopes p ∈ openSquare ∧ ContDiffAt ℝ 2 entropy (slopes p) ∧
      fderiv ℝ entropy (slopes p) = dotCL (flux p) := by
  obtain ⟨L, hL⟩ := invertible_slopes hp h
  have ha := slopes_analytic (abs_lt.mpr hp.2)
  have hd : HasFDerivAt slopes (L : Plane →L[ℝ] Plane) p := by
    rw [hL]
    exact ha.differentiableAt.hasFDerivAt
  have hA : ContDiffAt ℝ ω slopes p := ha.contDiffAt
  have hs := hA.hasStrictFDerivAt' hd (by simp)
  let g := hs.localInverse slopes L p
  have eg : g (slopes p) = p := hs.localInverse_apply_image
  have hg : AnalyticAt ℝ g (slopes p) :=
    (hA.to_localInverse hd (by simp)).analyticAt
  have hf : AnalyticAt ℝ flux (g (slopes p)) := by
    rw [eg]
    exact flux_analytic hp.1.le (abs_lt.mpr hp.2)
  let U := fun q => dotCL (flux (g q))
  have hu : ContDiffAt ℝ 1 U (slopes p) := by
    have hc : ContDiffAt ℝ 1 (fun q => flux (g q)) (slopes p) :=
      (hf.comp (f := g) hg).contDiffAt
    exact (hc.fst.smul contDiffAt_const).add (hc.snd.smul contDiffAt_const)
  have H : ∀ᶠ x in 𝓝 (slopes p), x ∈ ASM.Paper.square ∧
      ∀ q ∈ ASM.Paper.square, entropy q ≤ entropy x + U x (q - x) := by
    have hn : ∀ᶠ x in 𝓝 (slopes p), parameterStrip (g x) :=
      hg.continuousAt.preimage_mem_nhds (isOpen_parameter.mem_nhds (eg.symm ▸ hp))
    filter_upwards [hn, hs.eventually_right_inverse] with x hx ex
    change slopes (g x) = x at ex
    exact ⟨ex ▸ slope_square hx, fun q hq => by
      have hh := supports_liquid hx q hq
      rw [ex] at hh
      exact hh⟩
  have D : ∀ᶠ x in 𝓝 (slopes p), HasFDerivAt entropy (U x) x := by
    filter_upwards [H.eventually_nhds, hu.eventually (by simp)] with x hx hh
    exact derivative_of_support hh.continuousAt hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← interior_square, mem_interior_iff_mem_nhds]
    exact H.mono fun _ hx => hx.1
  · exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨U, ⟨_, D, fun _ h => h⟩, hu⟩
  · rw [D.self_of_nhds.fderiv]
    simp only [U, eg]

end AlternatingHeight

end

noncomputable section
/-! Estimates for the two coordinates of the endpoint resolvent.
The projection estimate uses the discarded part of the full-line solution. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Filter Set MeasureTheory Real
open scoped Topology

namespace AlternatingHeight

abbrev endpoint (B v : ℝ) := rapidField B (-v) atOne

theorem right_end (B : ℝ) : parameterX B atOne = B := by
  simp [parameterX, grid, atOne]
  ring

theorem projected_bound (P : ℂ →L[ℝ] ℝ) {v B C : ℝ}
    (hv : |v| < 2 * ASM.Paper.alpha) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : ∀ s : ℝ, B ≤ |s| → |P (sea (complexShift s v))| ≤ C) :
    |P (rapidField B v atOne) - P (sea (complexShift B v))| ≤ C / 3 := by
  have hs : Continuous (fun t => sea (complexShift t v)) := by
    exact Continuous.div continuous_const (by unfold complexShift; fun_prop)
      (fun t => sea_den (by rwa [complexShift_im]))
  have hk : Continuous (fun t => kernel (complexShift t v)) := by
    have e : (fun t => kernel (complexShift t v)) = fun t => rapidSource t v atOne := by
      funext t
      rw [rapidSource_apply hv, right_end]
    rw [e]
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : ContinuousAt (fun t => rapidSource t v) t :=
      (analytic_rapidSource (p := (t,v)) hv).continuousAt.comp (f := fun t => (t,v)) (by fun_prop)
    exact (continuous_eval_const atOne).continuousAt.comp h
  let g : C(ℝ,ℝ) := ⟨_, P.continuous.comp hs⟩
  let k : C(ℝ,ℝ) := ⟨_, P.continuous.comp hk⟩
  have eq (t : ℝ) : Integrable (fun s => realKernel (t-s) * g s) ∧
      g t - (∫ s, realKernel (t-s) * g s) = k t := by
    let z := complexShift t v
    have h := sea_integral_equation (z := z) (by rwa [complexShift_im])
    let f (s : ℝ) := realKernel s • sea (z-s)
    have hi : Integrable f := h.1
    have he (s : ℝ) : P (f (t-s)) = realKernel (t-s) * g s := by
      have e : z - ((t-s : ℝ) : ℂ) = complexShift s v := by
        dsimp [z, complexShift]; push_cast; ring
      simp only [f, e, map_smul, smul_eq_mul]
      rfl
    have hu := (P.integrable_comp hi).comp_sub_left t
    have hr := integral_sub_left_eq_self (fun s => P (f s)) volume t
    change Integrable (fun s => P (f (t-s))) at hu
    simp_rw [he] at hr hu
    refine ⟨hu, ?_⟩
    rw [hr, P.integral_comp_comm hi]
    exact (map_sub P _ _).symm.trans (congrArg P h.2)
  have he : k.comp (grid (-B) (2*B)) = scalarPart P (rapidSource B v) := by
    ext t
    change P _ = P _
    rw [rapidSource_apply hv]
    rfl
  have ht := truncation_bound (g := g) (h := k) (fun t => (eq t).1) (fun t => (eq t).2)
    (a := -B) (L := 2*B) (by linarith) hC (fun s hs => hc s (by
      rw [le_abs]; by_contra! h; exact hs ⟨by linarith [h.2], by linarith [h.1]⟩)) atOne
  rw [he, show grid (-B) (2*B) atOne = B from right_end B] at ht
  rw [part_rapid]
  exact ht

theorem denom_im (t v : ℝ) :
    (kernelD (complexShift t (-v))).im = -(2 * (sinh t * sin v)) := by
  simp [kernelD, Complex.mul_im, cosh_im_formula, complexShift]

theorem imag_source {v B : ℝ} (hv : v ∈ Icc 0 (2 * ASM.Paper.alpha)) (hb : 0 ≤ B) :
    0 ≤ (kernel (complexShift B (-v))).im := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by unfold ASM.Paper.alpha at hv; linarith [hv.2,pi_pos])
  change 0 ≤ ((kernelFactor : ℂ) / kernelD _).im
  rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    add_zero, Complex.inv_im, denom_im, neg_neg]
  exact mul_nonneg kernelFactor_pos.le (div_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg (sinh_nonneg_iff.mpr hb) hs)) (Complex.normSq_nonneg _))

theorem imag_compare {B v : ℝ} (hB : 0 ≤ B) (hv : v ∈ Ico 0 (2 * ASM.Paper.alpha)) :
    0 ≤ (endpoint B v).im ∧ (kernel (complexShift B (-v))).im ≤ (endpoint B v).im := by
  have h : |-v| < 2 * ASM.Paper.alpha := by rw [abs_neg, abs_of_nonneg hv.1]; exact hv.2
  let f := scalarPart Complex.imCLM (rapidSource B (-v))
  have hf : rightPositive f := by
    constructor
    · ext u
      change (rapidSource B (-v) (unitInterval.symm u)).im = _
      rw [rapidSource_mirror h]
      rfl
    · intro u hu
      change 0 ≤ (rapidSource B (-v) u).im
      rw [rapidSource_apply h]
      apply imag_source ⟨hv.1, hv.2.le⟩
      change 0 ≤ -B + 2*B*u.val
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hu)]
  have hL : 0 ≤ 2*B := by linarith
  have hi := inverse_rightPositive hL hf
  have hu : 1/2 ≤ atOne.val := by norm_num [atOne]
  refine ⟨hi.2 atOne hu, ?_⟩
  have e := DFunLike.congr_fun (sub_scaled_inverse (2*B) f) atOne
  rw [ContinuousMap.sub_apply] at e
  have hh : f atOne = (kernel (complexShift B (-v))).im := by
    change (rapidSource B (-v) atOne).im = _
    rw [rapidSource_apply h, right_end]
  rw [← hh, ← e]
  exact sub_le_self _ ((scaled_rightPositive hL hi).2 atOne hu)

end AlternatingHeight

end

noncomputable section
/-! The two real projections have different lower bounds on the two halves
of the angular interval. The constants are uniform even as B tends to infinity. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Filter Set Real

namespace AlternatingHeight

local notation "a₀" => ASM.Paper.alpha
local notation "k₀" => (3 / (8 * π) : ℝ)
local notation "Ch" t:max => Real.cosh (3 * t / 4)
local notation "S" t:max => Real.sinh (3 * t / 4)

private def D (B v : ℝ) := Complex.cosh (3 * complexShift B (-v) / 4)

private theorem D_eq (B v : ℝ) :
    (D B v).re = Ch B * cos (3*v/4) ∧ (D B v).im = -(S B * sin (3*v/4)) ∧
    Complex.normSq (D B v) = (Ch B)^2 - (sin (3*v/4))^2 := by
  simp [D, cosh_re_formula, cosh_im_formula, Complex.normSq_eq_norm_sq, norm_cosh_sq,
    complexShift, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im,
    neg_div]

private theorem angle_bound {v : ℝ} (hv : v ∈ Ico 0 (2*a₀)) :
    0 < cos (3*v/4) := by
  obtain ⟨hl,hu⟩ := hv
  unfold ASM.Paper.alpha at hu
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

private theorem sea_real {v : ℝ} (hv : v ∈ Ico 0 (2*a₀)) (B : ℝ) :
    0 < (sea (complexShift B (-v))).re ∧
    (sea (complexShift B (-v))).re =
      k₀ * ((Ch B * cos (3*v/4)) / ((Ch B)^2 - (sin (3*v/4))^2)) := by
  have hr := (D_eq B v).1
  have h : 0 < (D B v).re := hr.symm ▸ mul_pos (cosh_pos _) (angle_bound hv)
  have hn : D B v ≠ 0 := fun e => h.ne' (by rw [e]; rfl)
  change 0 < ((k₀ : ℂ) / D B v).re ∧ ((k₀ : ℂ) / D B v).re = _
  rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.inv_re]
  exact ⟨mul_pos (by positivity) (div_pos h (Complex.normSq_pos.mpr hn)),
    by rw [hr, (D_eq B v).2.2]⟩

private theorem real_anti {v B t : ℝ} (hv : v ∈ Ico 0 (2*a₀)) (h : |B| ≤ |t|) :
    (sea (complexShift t (-v))).re ≤ (sea (complexShift B (-v))).re := by
  have hc : Ch B ≤ Ch t := by
    apply cosh_le_cosh.mpr
    rw [abs_div, abs_div, abs_mul, abs_mul]
    gcongr
  have hp (s : ℝ) : 0 < (Ch s)^2 - (sin (3*v/4))^2 := by
    rw [← (D_eq s v).2.2]
    exact Complex.normSq_pos.mpr (sea_den (by
      rw [complexShift_im, abs_neg, abs_of_nonneg hv.1]; exact hv.2))
  rw [(sea_real hv t).2, (sea_real hv B).2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (hp t) (hp B)]
  have he := mul_nonneg (sub_nonneg.mpr hc)
    (add_nonneg (mul_pos (cosh_pos (3*B/4)) (cosh_pos (3*t/4))).le (sq_nonneg (sin (3*v/4))))
  nlinarith only [mul_nonneg he (angle_bound hv).le]

theorem real_compare {B v : ℝ} (hb : 0 ≤ B) (hv : v ∈ Ico 0 (2*a₀)) :
    0 < (endpoint B v).re ∧ (v ≤ a₀ → realSea B / 3 ≤ (endpoint B v).re) := by
  have hp := (sea_real hv B).1
  have h := projected_bound Complex.reCLM (v := -v) (by
    rw [abs_neg, abs_of_nonneg hv.1]; exact hv.2) hb hp.le (fun s hs => by
      change |(sea _).re| ≤ _
      rw [abs_of_pos (sea_real hv s).1]
      exact real_anti hv ((abs_of_nonneg hb).le.trans hs))
  simp only [Complex.reCLM_apply, abs_le] at h
  refine ⟨by unfold endpoint; linarith, fun hv' => ?_⟩
  have hu := (sea_bounds (z := complexShift B (-v)) (by
    rw [complexShift_im, abs_neg, abs_of_nonneg hv.1]; exact hv')).1
  rw [show (complexShift B (-v)).re = B by simp [complexShift]] at hu
  have hq : realSea B / 2 ≤ realSea B / √2 :=
    div_le_div_of_nonneg_left (sea_pos _).le (by positivity) (by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  unfold endpoint
  linarith

theorem endpoint_bound {a B v : ℝ} (ha : 0 ≤ a) (hb : a ≤ B)
    (hv : v ∈ Ico 0 (2*a₀)) :
    (endpoint B v).re ≤ 2 * (sea (complexShift a (-v))).re := by
  have hp := (sea_real hv a).1
  have h := projected_bound Complex.reCLM (v := -v) (by
    rw [abs_neg,abs_of_nonneg hv.1]; exact hv.2) (ha.trans hb) hp.le
    (fun s hs => by
      change |(sea _).re| ≤ _
      rw [abs_of_pos (sea_real hv s).1]
      exact real_anti hv ((abs_of_nonneg ha).le.trans (hb.trans hs)))
  simp only [Complex.reCLM_apply,abs_le] at h
  unfold endpoint
  linarith [real_anti (t := B) hv ((abs_of_nonneg ha).le.trans (hb.trans (le_abs_self _)))]

private theorem sea_size {B t : ℝ} (hb : 0 < B) (ht : B ≤ |t|) (v : ℝ) :
    ‖sea (complexShift t (-v))‖ ≤ k₀ / S B := by
  have hc : Ch B ≤ Ch t := by
    apply cosh_le_cosh.mpr
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hb]
    gcongr
  have hs : 0 < S B := Real.sinh_pos_iff.mpr (by positivity)
  have he : S B ≤ ‖D t v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, (D_eq t v).2.2]
    nlinarith [Real.cosh_sq_sub_sinh_sq (3*B/4), sin_sq_add_cos_sq (3*v/4),
      sq_nonneg (Real.cos (3*v/4)), Real.cosh_pos (3*B/4)]
  change ‖(k₀ : ℂ) / D t v‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < k₀)]
  exact div_le_div_of_nonneg_left (by positivity) hs he

theorem projection_size {B v : ℝ} (hb : 0 < B) (hv : v ∈ Ico 0 (2*a₀)) :
    |(endpoint B v).re| ≤ 2 * (k₀ / S B) ∧ |(endpoint B v).im| ≤ 2 * (k₀ / S B) ∧
    (sea (complexShift B (-v))).im - k₀ / S B / 3 ≤ (endpoint B v).im := by
  have hs : 0 < S B := Real.sinh_pos_iff.mpr (by positivity)
  have hw : |-v| < 2 * a₀ := by rw [abs_neg, abs_of_nonneg hv.1]; exact hv.2
  have h (P : ℂ →L[ℝ] ℝ) (hp : ∀ z, |P z| ≤ ‖z‖) :
      |P (endpoint B v)| ≤ 2 * (k₀ / S B) ∧
      P (sea (complexShift B (-v))) - k₀ / S B / 3 ≤ P (endpoint B v) := by
    have e := projected_bound P hw hb.le (C := k₀ / S B) (by positivity)
      (fun t ht => (hp _).trans (sea_size hb ht v))
    have f := (hp _).trans (sea_size hb (le_abs_self _) v)
    rw [abs_le] at e f
    unfold endpoint
    rw [abs_le]
    constructor <;> try constructor
    all_goals linarith
  exact ⟨(h Complex.reCLM Complex.abs_re_le_norm).1, h Complex.imCLM Complex.abs_im_le_norm⟩

theorem large_imag {B v : ℝ} (hb : 4 ≤ B) (hv : v ∈ Ico a₀ (2*a₀)) :
    realSea B / 10 ≤ (endpoint B v).im := by
  have hB : 0 < B := by linarith
  have hs : 3 ≤ S B :=
    le_trans (by linarith : 3 ≤ 3*B/4) (self_le_sinh_iff.mpr (by positivity))
  have hc := cosh_pos (3*B/4)
  have hcs : Ch B ≤ (6/5) * S B := by nlinarith [cosh_sq_sub_sinh_sq (3*B/4)]
  have hw : v ∈ Ico 0 (2*a₀) := ⟨le_trans (by unfold ASM.Paper.alpha; positivity) hv.1, hv.2⟩
  have ht : 2/3 ≤ sin (3*v/4) := by
    obtain ⟨h₁,h₂⟩ := hv
    unfold ASM.Paper.alpha at h₁ h₂
    have hh := Real.strictMonoOn_sin.monotoneOn
      (show π/4 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
      (show 3*v/4 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos], by linarith⟩)
      (by linarith)
    rw [Real.sin_pi_div_four] at hh
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : realSea B / 2 ≤ (sea (complexShift B (-v))).im := by
    have hn : 0 < Complex.normSq (D B v) := Complex.normSq_pos.mpr
      (sea_den (by rw [complexShift_im,abs_neg,abs_of_nonneg hw.1]; exact hv.2))
    have hu : Complex.normSq (D B v) ≤ (Ch B)^2 :=
      (D_eq B v).2.2.le.trans (sub_le_self _ (sq_nonneg _))
    change (k₀ / Ch B) / 2 ≤ ((k₀ : ℂ) / D B v).im
    rw [div_eq_mul_inv (k₀ : ℂ), Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.inv_im, (D_eq B v).2.1, neg_neg, div_div, div_eq_mul_one_div k₀]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hn]
    have h : Ch B ≤ 2 * (S B * sin (3*v/4)) := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ S B)]
    nlinarith [mul_le_mul_of_nonneg_right h hc.le]
  have hu : k₀ / S B ≤ (6/5) * realSea B := by
    rw [realSea, ← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < S B) hc]
    linarith only [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ k₀)]
  linarith only [he, hu, (projection_size hB hw).2.2]

theorem small_imag {b : ℝ} (hb : 0 < b) (hb' : b ≤ 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ Icc b 4, ∀ v ∈ Ico a₀ (2*a₀),
      c * realSea B ≤ (endpoint B v).im := by
  let T := Icc b 4 ×ˢ Icc a₀ (2*a₀)
  let d (p : Plane) := kernelD (complexShift p.1 (-p.2))
  let g (p : Plane) := ((kernelFactor : ℂ) / d p).im / realSea p.1
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have hd {p : Plane} (hp : p ∈ T) : (d p).im < 0 := by
    rw [show (d p).im = _ from denom_im _ _]
    have hs := sin_pos_of_pos_of_lt_pi (ha.trans_le hp.2.1)
      (hp.2.2.trans_lt (by unfold ASM.Paper.alpha; linarith [pi_pos]))
    exact neg_neg_of_pos (mul_pos (by norm_num)
      (mul_pos (sinh_pos_iff.mpr (hb.trans_le hp.1.1)) hs))
  have hn {p : Plane} (hp : p ∈ T) : d p ≠ 0 := fun h => (hd hp).ne (by rw [h]; rfl)
  have hc : ContinuousOn g T := by
    have hc : Continuous d := by unfold d kernelD complexShift; fun_prop
    have hr : Continuous realSea := Continuous.div continuous_const (by fun_prop)
      (fun x => (cosh_pos _).ne')
    exact (Complex.continuous_im.comp_continuousOn (continuous_const.continuousOn.div
      hc.continuousOn (fun _ hp => hn hp))).div
      (hr.comp continuous_fst).continuousOn (fun _ _ => (sea_pos _).ne')
  obtain ⟨p,hp,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show T.Nonempty from ⟨(b,a₀), ⟨le_rfl, hb'⟩, le_rfl, by dsimp; linarith⟩) hc
  refine ⟨g p, ?_, fun B hB v hv => ?_⟩
  · unfold g
    rw [div_eq_mul_inv (kernelFactor:ℂ), Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.inv_im]
    exact div_pos (mul_pos kernelFactor_pos (div_pos (neg_pos.mpr (hd hp))
      (Complex.normSq_pos.mpr (hn hp)))) (sea_pos _)
  · have hm := h (show (B,v) ∈ T from ⟨hB, hv.1, hv.2.le⟩)
    exact ((le_div_iff₀ (sea_pos B)).mp hm).trans
      (imag_compare (hb.le.trans hB.1) ⟨ha.le.trans hv.1, hv.2⟩).2

theorem uniform_projections {b : ℝ} (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ B ≥ b, ∀ v ∈ Ico 0 (2*a₀),
      |(endpoint B v).re| ≤ A * realSea B ∧ |(endpoint B v).im| ≤ A * realSea B ∧
      (v ≤ a₀ → realSea B ≤ A * (endpoint B v).re) ∧
      (a₀ ≤ v → realSea B ≤ A * (endpoint B v).im) := by
  obtain ⟨c,hc,h⟩ := small_imag (lt_min hb (by norm_num : (0:ℝ) < 4)) (min_le_right _ _)
  have hs : 0 < S b := sinh_pos_iff.mpr (by positivity)
  let A := 10 + c⁻¹ + 2 * (1 + (S b)⁻¹)
  have h₁ : 10 ≤ A := by dsimp [A]; exact le_trans (le_add_of_nonneg_right
    (by positivity : 0 ≤ c⁻¹)) (le_add_of_nonneg_right (by positivity))
  have h₂ : c⁻¹ ≤ A := by dsimp [A]; linarith [inv_pos.mpr hs]
  have h₃ : 2 * (1 + (S b)⁻¹) ≤ A := by dsimp [A]; linarith [inv_pos.mpr hc]
  refine ⟨A, by linarith, fun B hB v hv => ?_⟩
  have hB' := hb.trans_le hB
  have hS : S b ≤ S B := sinh_le_sinh.mpr (by linarith)
  have ht : 2 * (k₀ / S B) ≤ A * realSea B := by
    have hcos : Ch B ≤ 1 + S B := by nlinarith [cosh_sq_sub_sinh_sq (3*B/4)]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₃ (sea_pos B).le)
    rw [realSea, ← mul_div_assoc 2 k₀, ← mul_div_assoc _ k₀ (Ch B), div_le_div_iff₀ (hs.trans_le hS) (cosh_pos _)]
    have hi : 1 ≤ (S b)⁻¹ * S B := by
      simpa [hs.ne'] using
        mul_le_mul_of_nonneg_left hS (inv_pos.mpr hs).le
    linarith only [mul_le_mul_of_nonneg_left (show Ch B ≤ (1+(S b)⁻¹) * S B by
      linarith) (by positivity : 0 ≤ k₀)]
  obtain ⟨hr,hi,_⟩ := projection_size hB' hv
  obtain ⟨hrp,hl⟩ := real_compare hB'.le hv
  have hip := (imag_compare hB'.le hv).1
  refine ⟨hr.trans ht, hi.trans ht, fun ha => ?_, fun ha => ?_⟩
  · nlinarith [hl ha, mul_le_mul_of_nonneg_right h₁ hrp.le]
  rcases le_total 4 B with h4|h4
  · linarith [large_imag h4 ⟨ha,hv.2⟩, mul_le_mul_of_nonneg_right h₁ hip]
  · apply le_trans _ (mul_le_mul_of_nonneg_right h₂ hip)
    exact (le_inv_mul_iff₀ hc).mpr (h B ⟨(min_le_left _ _).trans hB, h4⟩ v ⟨ha,hv.2⟩)

end AlternatingHeight

end

noncomputable section
/-! Derivative formulas for the two slopes. -/

open ASM.Paper.Resolvent
open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Bethe
open Filter Set
open scoped Topology

namespace AlternatingHeight

local notation "a₀" => ASM.Paper.alpha

theorem angles {p : Plane} (hp : parameterStrip p) :
    a₀ - p.2 ∈ Ico 0 (2*a₀) ∧ a₀ + p.2 ∈ Ico 0 (2*a₀) := by
  obtain ⟨_,h₁,h₂⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem rowX {B t : ℝ} (ht : |t-a₀| < 2*a₀) :
    dB slopeX (B,t) = 2 * charge B * (endpoint B (a₀-t)).re ∧
    dTheta slopeX (B,t) = -(2 * charge B * (endpoint B (a₀-t)).im) := by
  simp only [endpoint, neg_sub]
  refine ⟨(filling_dB ht B).deriv, ?_⟩
  simpa only [slopeX, dTheta, Function.comp_def, id_eq, mul_one] using
    ((filling_dv ht B).comp t ((hasDerivAt_id t).sub_const a₀)).deriv

theorem slope_rows {p : Plane} (hp : parameterStrip p) :
    dB slopeX p = 2 * charge p.1 * (endpoint p.1 (a₀-p.2)).re ∧
    dTheta slopeX p = -(2 * charge p.1 * (endpoint p.1 (a₀-p.2)).im) ∧
    dB slopeY p = 2 * charge p.1 * (endpoint p.1 (a₀+p.2)).re ∧
    dTheta slopeY p = 2 * charge p.1 * (endpoint p.1 (a₀+p.2)).im := by
  obtain ⟨B,t⟩ := p
  have ht : |t| < a₀ := abs_lt.mpr hp.2
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  obtain ⟨hx,hx'⟩ := rowX (B := B) (t := t) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨hy,hy'⟩ := rowX (B := B) (t := -t) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [sub_neg_eq_add] at hy hy'
  have he (b s : ℝ) (hs : |s| < a₀) : slopeY (b,s) = slopeX (b,-s) :=
    (congrArg Prod.fst (reflect_slopes (B := b) hs).1).symm
  have et : (fun s => slopeY (B,s)) =ᶠ[𝓝 t] fun s => slopeX (B,-s) :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono (he B)
  refine ⟨hx,hx',?_,?_⟩
  · rw [dB, show (fun b => slopeY (b,t)) = fun b => slopeX (b,-t) from funext fun b => he b t ht]
    exact hy
  · rw [dTheta, et.deriv_eq, deriv_comp_neg (fun s => slopeX (B,s))]
    exact congrArg Neg.neg hy' |>.trans (neg_neg _)

end AlternatingHeight
