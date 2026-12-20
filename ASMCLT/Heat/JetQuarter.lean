module

public import Mathlib.MeasureTheory.Integral.Average
public import ASMCLT.Heat.LiquidRegularMirror
public import ASMCLT.Heat.JetContact

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Resolvent ASM.Paper.Calibration Set Filter MeasureTheory Metric
open scoped Topology

namespace AlternatingHeight.Heat.LiquidRegular

namespace FlatBox

local notation "G" => grad candidate
local notation "D" => fderiv ℝ (grad candidate)

variable {a b s t : ℝ} {u : ℝ → Plane} {d : Plane}

private theorem variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} {w : ℝ → ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Icc a b))
    (hw : IntegrableOn w (Icc a b)) (hle : ∀ x ∈ Icc a b, ‖g x‖ ≤ w x) :
    ‖f s - f t‖ ≤ ∫ x in Icc a b, w x := by
  have hu := uIcc_subset_Icc ht hs
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (hu hx)) (hg.mono hu).intervalIntegrable]
  have hi : IntegrableOn (fun t => ‖g t‖) (Icc a b) := hg.norm.integrableOn_Icc
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <| le_trans ?_
    (setIntegral_mono_on hi hw measurableSet_Icc hle)
  exact setIntegral_mono_set hi (Eventually.of_forall fun x => norm_nonneg _)
    (Eventually.of_forall fun _ h => hu (Ioc_subset_Icc_self h))

theorem gradient (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hd : ∀ x, HasDerivAt u d x) (hn : ‖d‖ = 1)
    (hu : ∀ x ∈ Icc a b, quarterLiquid (u x)) :
    ‖G (u s) - G (u t)‖ ≤ ∫ x in Icc a b, ‖D (u x)‖ := by
  have hc : ContinuousOn (D ∘ u) (Icc a b) :=
    fun x hx => ((grad_analytic (hu x hx)).fderiv.continuousAt.comp
      (hd x).continuousAt).continuousWithinAt
  apply variation (f := G ∘ u) (g := fun x => D (u x) d) hs ht
  · exact fun x hx => (grad_analytic (hu x hx)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      x (hd x)
  · exact hc.clm_apply continuousOn_const
  · exact hc.norm.integrableOn_Icc
  · intro x _
    simpa [hn] using (D (u x)).le_opNorm d

def error (y z : Plane) := candidate z - fderiv ℝ candidate y z

theorem residual (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hd : ∀ x, HasDerivAt u d x) (he : d = (1,0) ∨ d = (0,1))
    (hu : ∀ x ∈ Icc a b, quarterLiquid (u x)) {y : Plane} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc a b)) (hle : ∀ x ∈ Icc a b, ‖G (u x) - G y‖ ≤ w x) :
    |error y (u s) - error y (u t)| ≤ ∫ x in Icc a b, w x := by
  have hc : ContinuousOn (G ∘ u) (Icc a b) := fun x hx =>
    ((grad_analytic (hu x hx)).continuousAt.comp (hd x).continuousAt).continuousWithinAt
  rw [← Real.norm_eq_abs]
  refine variation (f := error y ∘ u)
    (g := fun x => fderiv ℝ candidate (u x) d - fderiv ℝ candidate y d) hs ht ?_ ?_ hw ?_
  · intro x hx
    exact ((candidate_analytic (hu x hx)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (hd x)).sub ((fderiv ℝ candidate y).hasFDerivAt.comp_hasDerivAt x (hd x))
  · rcases he with rfl|rfl
    · exact hc.fst.sub continuousOn_const
    · exact hc.snd.sub continuousOn_const
  · intro x hx
    rcases he with rfl|rfl
    · exact (norm_fst_le (G (u x)-G y)).trans (hle x hx)
    · exact (norm_snd_le (G (u x)-G y)).trans (hle x hx)

theorem horizontal (b t : ℝ) : HasDerivAt (fun x => (x,b)) (1,0) t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t b)

theorem vertical (a t : ℝ) : HasDerivAt (fun x => (a,x)) (0,1) t :=
  (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)

end FlatBox
end AlternatingHeight.Heat.LiquidRegular

end

noncomputable section
/-! A row and a column with small integrated gradient variation meet at
a point whose tangent plane approximates the whole square. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory Metric
open scoped Topology

namespace AlternatingHeight.Heat.LiquidRegular.FlatBox

local notation "G" => grad candidate

abbrev side (u r : ℝ) := Icc (u-r) (u+r)
abbrev square (x : Plane) (r : ℝ) := side x.1 r ×ˢ side x.2 r
def bend (z : Plane) := ‖fderiv ℝ (grad candidate) z‖

variable {x : Plane} {a r : ℝ}

theorem square_eq (x : Plane) (r : ℝ) : closedBall x r = square x r := by
  ext z
  simp only [square,side,← Real.closedBall_eq_Icc,mem_prod,mem_closedBall,Prod.dist_eq,max_le_iff]

theorem length (a : ℝ) (hr : 0 < r) : volume.real (side a r) = 2*r := by
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

theorem continuous_bend (hq : square x r ⊆ {z | quarterLiquid z}) :
    ContinuousOn bend (square x r) := fun _ hz =>
  (grad_analytic (hq hz)).fderiv.continuousAt.norm.continuousWithinAt

private theorem slice (hr : 0 < r) {f : ℝ → ℝ} (hi : IntegrableOn f (side a r)) :
    ∃ t ∈ side a r, 2*r*f t ≤ ∫ s in side a r, f s := by
  obtain ⟨t,ht,hle⟩ := exists_le_setAverage (by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne') measure_Icc_lt_top.ne hi
  rw [setAverage_eq,length a hr,smul_eq_mul] at hle
  exact ⟨t,ht,(le_inv_mul_iff₀ (by positivity)).mp hle⟩

theorem approximate (hr : 0 < r) (hq : square x r ⊆ {z | quarterLiquid z}) :
    ∃ y ∈ square x r, ∀ z ∈ square x r, |error y z - error y y| ≤
      3 * ∫ v in square x r, bend v := by
  have hi : IntegrableOn bend (square x r) :=
    (continuous_bend hq).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  obtain ⟨u,hu,hl⟩ := slice hr hi.integral_prod_left
  obtain ⟨v,hv,hk⟩ := slice hr hi.integral_prod_right
  rw [← integral_prod _ hi] at hl
  rw [← integral_prod_symm _ hi] at hk
  refine ⟨(u,v),⟨hu,hv⟩,fun z hz => ?_⟩
  let V (t : ℝ) := ∫ s in side x.2 r, bend (t,s)
  let H := ∫ t in side x.1 r, bend (t,v)
  have hV : IntegrableOn V (side x.1 r) := hi.integral_prod_left
  have h₁ : |error (u,v) z - error (u,v) (u,z.2)| ≤
      ∫ t in side x.1 r, V t + H := by
    refine residual hz.1 hu (horizontal z.2) (.inl rfl) (fun _ ht => hq ⟨ht,hz.2⟩)
      (hV.add (integrableOn_const measure_Icc_lt_top.ne)) ?_
    intro t ht
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G (t,v)) _).trans
    exact add_le_add
      (gradient hz.2 hv (vertical t) (by simp [Prod.norm_def]) fun _ hs => hq ⟨ht,hs⟩)
      (gradient ht hu (horizontal v) (by simp [Prod.norm_def]) fun _ hs => hq ⟨hs,hv⟩)
  have h₂ : |error (u,v) (u,z.2) - error (u,v) (u,v)| ≤
      ∫ _ in side x.2 r, V u := by
    refine residual hz.2 hv (vertical u) (.inr rfl) (fun _ ht => hq ⟨hu,ht⟩)
      (integrableOn_const measure_Icc_lt_top.ne) ?_
    exact fun t ht => gradient ht hv (vertical u) (by simp [Prod.norm_def]) fun _ hs => hq ⟨hu,hs⟩
  rw [integral_add hV (integrableOn_const measure_Icc_lt_top.ne),setIntegral_const,
    length _ hr,smul_eq_mul] at h₁
  rw [setIntegral_const,length _ hr,smul_eq_mul] at h₂
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  apply (abs_sub_le _ (error (u,v) (u,z.2)) _).trans
  have hF := integral_prod _ hi
  simp only [V,H] at h₁ h₂
  linarith only [h₁,h₂,hF,hl,hk]

end AlternatingHeight.Heat.LiquidRegular.FlatBox

end

noncomputable section
/-! A tangent plane on a square with small Dirichlet energy of the slope. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter MeasureTheory Metric
open scoped Topology

namespace AlternatingHeight.Heat.LiquidRegular
open FlatBox

private theorem bend_bound {ε r : ℝ} {x : Plane} (he : 0 < ε) (hr : 0 < r)
    (hq : FlatBox.square x r ⊆ {z | quarterLiquid z})
    (h : (∫ z in FlatBox.square x r, bend z ^ 2) ≤ ε^2/144) :
    6 * (∫ z in FlatBox.square x r, bend z) ≤ ε*r := by
  have hk : IsCompact (FlatBox.square x r) := isCompact_Icc.prod isCompact_Icc
  have hv : volume.real (FlatBox.square x r) = (2*r)*(2*r) := by
    rw [Measure.volume_eq_prod,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,
      ← measureReal_def,← measureReal_def,length _ hr,length _ hr]
  have hi := (continuous_bend hq).integrableOn_compact (μ := volume) hk
  have hj : IntegrableOn (fun z => bend z ^ 2) (FlatBox.square x r) :=
    ((continuous_bend hq).pow 2).integrableOn_compact (μ := volume) hk
  have hc : IntegrableOn (fun _ => ε^2/4) (FlatBox.square x r) :=
    integrableOn_const hk.measure_lt_top.ne
  have hl : (∫ z in FlatBox.square x r, (12*ε*r) * bend z) ≤
      ∫ z in FlatBox.square x r, (144*r^2) * bend z ^ 2 + ε^2/4 := by
    apply setIntegral_mono_on (hi.const_mul _) ((hj.const_mul _).add hc) hk.measurableSet
    intro z _
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (12*r*bend z - ε/2)]
  rw [integral_const_mul,integral_add (hj.const_mul _) hc,
    integral_const_mul,setIntegral_const,hv,smul_eq_mul] at hl
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε*r by positivity)
  linarith only [hl,mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem flat {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {x : Plane} {r : ℝ}, 0 < r →
      closedBall x r ⊆ {z | quarterLiquid z} →
      (∫ z in closedBall x r, ‖fderiv ℝ (grad candidate) z‖^2) ≤ δ →
      ∃ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        |candidate z - candidate x - fderiv ℝ candidate y (z-x)| ≤ ε*r := by
  refine ⟨ε^2/144,by positivity,?_⟩
  intro x r hr
  rw [square_eq]
  intro hq he
  obtain ⟨y,hy,h⟩ := approximate hr hq
  refine ⟨y,hy,fun z hz => ?_⟩
  have hx : x ∈ FlatBox.square x r := (square_eq x r) ▸ mem_closedBall_self hr.le
  rw [show candidate z - candidate x - fderiv ℝ candidate y (z-x) =
    error y z - error y x by rw [map_sub,error,error]; ring]
  apply (abs_sub_le _ (error y y) _).trans
  rw [abs_sub_comm (error y y)]
  linarith only [h x hx,h z hz,bend_bound hε hr hq he]

end AlternatingHeight.Heat.LiquidRegular

end

noncomputable section
/-! At a physical midline the translated quarter squares have arbitrarily
small slope energy. Their affine approximations extend through the midlines
by reflection. Flatness improvement then yields a derivative. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Resolvent ASM.Paper.Calibration Set Filter MeasureTheory Real
open scoped Topology

namespace AlternatingHeight.Heat.LiquidRegular

open Metric
variable {z p : Plane} {ε r : ℝ}

private theorem shifted (hx : z.1 ≤ 1/2) (hy : z.2 ≤ 1/2)
    (hr : 0 < r) (hε : 0 < ε)
    (h : closedBall z r ⊆ liquid)
    (hc : closedBall (center z r (ε*r)) r ⊆ liquid)
    (hg : ∀ y ∈ closedBall (center z r (ε*r)) r,
      |candidate y - candidate (center z r (ε*r)) -
        fderiv ℝ candidate p (y-center z r (ε*r))| ≤ ε*r) :
    ∀ y ∈ closedBall z r, |err z (grad candidate p) y| ≤ 54*ε*r := by
  refine fun y hu => le_trans (mirror_bound (E := 6*ε*r) hx hy
    (fun _ hv => (h hv).1) (by positivity) ?_ y hu) (by ring_nf; exact le_rfl)
  intro w hw h₁ h₂
  let a : Plane := (ε*r,ε*r)
  let x := center z r (ε*r)
  let D := fderiv ℝ candidate p
  have hz := mem_closedBall_self (x := z) hr.le
  have hq : z-a ∈ closedBall x r := center_cover hz hx hy
  have hs : w-a ∈ closedBall x r := center_cover hw h₁ h₂
  have hv : err z (grad candidate p) w = candidate w - candidate z - D (w-z) := by
    rw [err,expand]
    rfl
  rw [hv]
  have ha := abs_le.mp (translate (mul_pos hε hr) (h hw) (hc hs))
  have hb := abs_le.mp (translate (mul_pos hε hr) (h hz) (hc hq))
  have hd := abs_le.mp (hg _ hs)
  have he := abs_le.mp (hg _ hq)
  unfold D
  unfold a at hd he
  simp only [map_sub] at hd he ⊢
  rw [abs_le]
  constructor <;> linarith

private theorem tangent_boxes (hz : z ∈ liquid) (hx : z.1 ≤ 1/2) (hy : z.2 ≤ 1/2) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ p ∈ square, d ≤ depth p ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ∀ y ∈ closedBall z r, |err z p y| ≤ ε*r := by
  obtain ⟨R,hR,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (open_liquid.mem_nhds hz)
  have hk := isCompact_closedBall z R
  obtain ⟨d,hd,hm⟩ := compact_depth hk hK
  refine ⟨d,hd,fun ε hε => ?_⟩
  let t := min (ε/54) 1
  have ht : 0 < t := lt_min (by positivity) one_pos
  obtain ⟨δ,hδ,h⟩ := flat ht
  obtain ⟨η,hη,he⟩ := energy_small hk hK z hδ
  let r := min ε (min (η/3) (R/3))
  have hr : 0 < r := by unfold r; positivity
  have ht₁ : t ≤ 1 := min_le_right _ _
  have hr₁ : 3*r ≤ R := by linarith [show r ≤ R/3 from (min_le_right _ _).trans (min_le_right _ _)]
  have hr₂ : 3*r ≤ η := by linarith [show r ≤ η/3 from (min_le_right _ _).trans (min_le_left _ _)]
  have hu := center_subset hx hy (mul_pos ht hr) (mul_le_of_le_one_left hr.le ht₁)
  have hb := hu.trans (closedBall_subset_closedBall hr₁)
  have hc := hb.trans hK
  have hq := center_quarter (mul_pos ht hr) hc
  obtain ⟨p,hp,hw⟩ := h hr hq (he _ hb hq (hu.trans (closedBall_subset_closedBall hr₂)))
  have hg := quarter_regular (hq hp)
  refine ⟨grad candidate p,Tension.mem_square hg.2.1,hm p (hb hp) hg,r,hr,min_le_left _ _,
    fun y hy' => ?_⟩
  have hs : closedBall z r ⊆ liquid :=
    (closedBall_subset_closedBall (by linarith : r ≤ R)).trans hK
  exact (shifted hx hy hr ht hs hc hw y hy').trans
    (mul_le_mul_of_nonneg_right (by linarith [show t ≤ ε/54 from min_le_left _ _]) hr.le)

private theorem error_near {q y : Plane} (h : dist q p < ε) (hy : dist y z < r) :
    |err z p y| ≤ |err z q y| + 2*ε*r := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at h hy
  have h₁ := mul_le_mul h.1.le hy.1.le (abs_nonneg _) ((abs_nonneg _).trans h.1.le)
  have h₂ := mul_le_mul h.2.le hy.2.le (abs_nonneg _) ((abs_nonneg _).trans h.2.le)
  rw [← abs_mul] at h₁ h₂
  have hw : err z p y = err z q y + (q.1-p.1)*(y.1-z.1) + (q.2-p.2)*(y.2-z.2) := by
    unfold err
    ring
  rw [hw]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) h₂).trans
  linarith

theorem lower_regular (hz : z ∈ liquid) (hx : z.1 ≤ 1/2) (hy : z.2 ≤ 1/2) :
    SmoothGrid.Regular z := by
  obtain ⟨d,hd,h⟩ := tangent_boxes hz hx hy
  let t := fun n : ℕ => (1:ℝ)/(n+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp hD hh using (fun n : ℕ => h (t n) (by unfold t; positivity))
  obtain ⟨q,_,φ,hφ,hq⟩ := compact_square.tendsto_subseq hp
  have hi : q ∈ openSquare := Tension.depth_iff.mp (hd.trans_le
    (ge_of_tendsto' (Tension.continuous_depth.continuousAt.tendsto.comp hq)
      (fun n => hD (φ n))))
  apply SmoothGrid.regular_of_flat hz.1 hi
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hp'⟩ := (((ht.comp hφ.tendsto_atTop).eventually_lt_const he).and
    (hq.eventually (ball_mem_nhds q he))).exists
  change t (φ n) < ε/3 at hn
  obtain ⟨r,hr,hu,hg⟩ := hh (φ n)
  refine ⟨r,hr,by linarith,fun y hy' => ?_⟩
  have he' : dist (p (φ n)) q < ε/3 := hp'
  apply (error_near he' hy').trans
  have hb := hg y (mem_closedBall.mpr hy'.le)
  linarith [mul_lt_mul_of_pos_right hn hr]

theorem flip_liquid (v : Bool) (hz : z ∈ liquid) : flipPoint v z ∈ liquid := by
  refine ⟨flip_open v hz.1,?_⟩
  have hf : fold (flipPoint v z) = fold z := by
    cases v <;> simp [fold, flipPoint, min_comm]
  rw [hf]
  exact hz.2

theorem west_regular (hz : z ∈ liquid) (hx : z.1 ≤ 1/2) :
    SmoothGrid.Regular z := by
  rcases le_total z.2 (1/2) with h|h
  · exact lower_regular hz hx h
  apply regular_mirror true hz.1
  exact lower_regular (flip_liquid true hz) hx (by change 1-z.2 ≤ 1/2; linarith)

end AlternatingHeight.Heat.LiquidRegular

namespace AlternatingHeight.Heat.SmoothGrid
open LiquidRegular

theorem liquid_regular {z : Plane} (hz : z ∈ liquid) : Regular z := by
  rcases le_total z.1 (1/2) with h|h
  · exact west_regular hz h
  apply regular_mirror false hz.1
  exact west_regular (flip_liquid false hz) (by change 1-z.1 ≤ 1/2; linarith)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Nearby regular points give slope estimates on a common discrete box. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Calibration Set Filter Metric
open scoped Topology Classical

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {x z p q : Plane}
local notation "G" => AlternatingHeight.grad candidate

theorem MeanNear.compare {n r : ℕ} {S : Finset Lattice} {W : ASM n} {c : Lattice} {α : ℝ}
    (hr : 0 < r) (hp : MeanNear S W c p α r) (hq : MeanNear S W c q α r) :
    dist p q ≤ 2*α := by
  have h (d : Lattice) (hd : UnitDir d) :
      |planeAt p.1 p.2 (r • d) - planeAt q.1 q.2 (r • d)| ≤ (2*α)*r := by
    have a := abs_le.mp (hp.axis hd)
    have b := abs_le.mp (hq.axis hd)
    rw [abs_le]
    constructor <;> linarith
  have hx := h ex (.inl rfl)
  have hy := h ey (.inr (.inl rfl))
  simp [planeAt,ex,ey,← sub_mul,abs_mul] at hx hy
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  exact ⟨le_of_mul_le_mul_right hx (by positivity),le_of_mul_le_mul_right hy (by positivity)⟩

theorem liquid_grad_continuous (hz : z ∈ liquid) : ContinuousAt G z := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let α := ε/3
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨ρ,hρ,r,hr,hz'⟩ := (liquid_regular hz).mean hα
  filter_upwards [open_liquid.mem_nhds hz,ball_mem_nhds z hρ] with x hx hx'
  obtain ⟨σ,hσ,s,_,hx''⟩ := (liquid_regular hx).mean hα
  let R := max r s
  have hg {a : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, R ≤ ⌊a*n⌋₊ := by
    have ht : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ha
    exact (ht.eventually (eventually_ge_atTop (R:ℝ))).mono fun _ hn => Nat.le_floor hn
  obtain ⟨n,hn,hm,hu,hv,ha,hb⟩ := (hz'.and (hx''.and
    (((mesh_locator x).eventually (isOpen_ball.mem_nhds hx')).and
      (((mesh_locator x).eventually (ball_mem_nhds x hσ)).and ((hg hρ).and (hg hσ)))))).exists
  let W := (Classical.ofNonempty : ASM n)
  have a := hn _ hu W R (le_max_left ..) ha
  have b := hm _ hv W R (le_max_right ..) hb
  exact (b.compare (hr.trans_le (le_max_left ..)) a).trans_lt (by unfold α; linarith)

theorem liquid_C1 (hz : z ∈ liquid) : ContDiffAt ℝ 1 candidate z := by
  let F := fun q => form (G q).1 (G q).2
  have he (q) : fderiv ℝ candidate q = F q :=
    ContinuousLinearMap.ext (expand _)
  refine contDiffAt_one_iff.mpr ⟨F,liquid,open_liquid.mem_nhds hz,?_,fun q hq =>
    (liquid_regular hq).2.1.hasFDerivAt.congr_fderiv (he q)⟩
  intro q hq
  have hu := liquid_grad_continuous hq
  exact ((hu.fst.smul continuousAt_const).add (hu.snd.smul continuousAt_const)).continuousWithinAt

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! No finite interior angular parameter is a limit along every
approach to a physical midline, including the endpoints. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial

variable {s t : ℝ} {z q : Plane}

theorem closure_quarter : closure quarter = Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2) := by
  unfold quarter
  rw [closure_prod_eq,closure_Ioo (by norm_num)]

theorem nw_mem (hz : z ∈ quarter) (h : z ∈ liquid) : z ∈ NW := by
  have hf : fold z = z := by
    rw [fold,min_eq_left (by linarith [hz.1.2]),min_eq_left (by linarith [hz.2.2])]
  exact (liquid_iff hz).mpr (by have hh := h.2; rw [hf] at hh; exact hh)

theorem closure_nw (hz : z ∈ closure quarter) (h : z ∈ liquid) : z ∈ closure NW :=
  closure_mono (show quarter ∩ liquid ⊆ NW from fun _ hx => nw_mem hx.1 hx.2)
    (open_liquid.closure_inter ⟨hz,h⟩)

theorem middle_mem (b : Bool) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    linePoint b (1/2) t ∈ closure NW ∧ linePoint b (1/2) t ∈ liquid := by
  have hc : linePoint b (1/2) t ∈ closure quarter := by
    rw [closure_quarter]
    cases b
    · exact ⟨Ioo_subset_Icc_self ht,show (0:ℝ) ≤ 1/2 by norm_num,le_rfl⟩
    exact ⟨⟨show (0:ℝ) ≤ 1/2 by norm_num,le_rfl⟩,Ioo_subset_Icc_self ht⟩
  have h : linePoint b (1/2) t ∈ liquid := by
    have hh : 0 < t := ht.1
    have hl : t < 1/2 := ht.2
    have hx : t ∈ Ioo (0:ℝ) 1 := ⟨hh,by linarith⟩
    have hy : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    constructor
    · cases b
      · exact ⟨hx,hy⟩
      exact ⟨hy,hx⟩
    cases b <;> simp only [linePoint,fold,arctic,Bool.false_eq_true,ite_false,ite_true,
      min_eq_left (show t ≤ 1-t by linarith),min_eq_left (show (1:ℝ)/2 ≤ 1-1/2 by norm_num)] <;> nlinarith
  exact ⟨closure_nw hc h,h⟩

private theorem middle_deriv (b : Bool) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    fderiv ℝ candidate (linePoint b (1/2) t) (axis b) = 1/2 := by
  have hd := (SmoothGrid.liquid_C1 (middle_mem b ht).2).differentiableAt one_ne_zero
  refine (hd.hasFDerivAt.comp_hasDerivAt t (line_deriv b (1/2) t)).unique ?_
  apply ((hasDerivAt_id' t).div_const 2).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  cases b
  · exact candidate_extension.2.1 x (Ioo_subset_Icc_self hx)
  exact candidate_extension.2.2.1 x (Ioo_subset_Icc_self hx)

private theorem near_middle (b : Bool) (ht : t ∈ Icc (0:ℝ) (1/2))
    {a : ℝ} (ha : a < 1/2) :
    ∃ᶠ x in 𝓝[NW] (linePoint b (1/2) t), a < fderiv ℝ candidate x (axis b) := by
  have hf : t ∈ closure (Ioo (0:ℝ) (1/2)) := by rw [closure_Ioo (by norm_num)]; exact ht
  intro he
  obtain ⟨U,hU,hU',hU''⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  have ho := (line_deriv b (1/2) t).continuousAt.eventually (hU'.mem_nhds hU'')
  obtain ⟨s,hs,hu⟩ := ((mem_closure_iff_frequently.mp hf).and_eventually ho).exists
  have hh := middle_mem b hs
  have hd : ContinuousAt (fun x => fderiv ℝ candidate x (axis b)) (linePoint b (1/2) s) := by
    have hc := SmoothGrid.liquid_grad_continuous hh.2
    cases b
    · exact hc.fst
    exact hc.snd
  have ha' := hd.eventually (lt_mem_nhds (show a < fderiv ℝ candidate
    (linePoint b (1/2) s) (axis b) by rw [middle_deriv b hs]; exact ha))
  obtain ⟨x,hx,h₁,h₂⟩ := ((mem_closure_iff_frequently.mp hh.1).and_eventually
    (ha'.and (hU'.eventually_mem hu))).exists
  exact hU h₂ hx h₁

theorem slope_low (hq : q ∈ strip) : slopeX q.swap < 1/2 ∧ slopeY q.swap < 1/2 := by
  have hp : parameterStrip (q.2,-q.1) := ⟨hq.1,neg_lt_neg hq.2.2,neg_lt.mp hq.2.1⟩
  have he : slopeY (q.2,-q.1) = slopeX q.swap :=
    congrArg Prod.snd (reflect_slopes (B := q.2) (abs_lt.mpr hq.2)).1
  exact ⟨he ▸ slope_lt_half hp,slope_lt_half hq⟩

theorem not_middle (b : Bool) (ht : t ∈ Icc (0:ℝ) (1/2)) (hq : q ∈ strip) :
    ¬ Tendsto forward (𝓝[NW] (linePoint b (1/2) t)) (𝓝 q) := by
  intro h
  have he := (slopes_analytic (abs_lt.mpr hq.2)).continuousAt.tendsto.comp
    (continuous_swap.continuousAt.tendsto.comp h)
  have hv : Tendsto (grad candidate) (𝓝[NW] (linePoint b (1/2) t)) (𝓝 (slopes q.swap)) := by
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (LiquidRegular.grad_eq hz).symm
  cases b
  · obtain ⟨a,ha,ha'⟩ := exists_between (slope_low hq).1
    obtain ⟨_,h₁,h₂⟩ := ((near_middle false ht ha').and_eventually
      (hv.fst_nhds.eventually_lt_const ha)).exists
    exact lt_asymm h₁ h₂
  obtain ⟨a,ha,ha'⟩ := exists_between (slope_low hq).2
  obtain ⟨_,h₁,h₂⟩ := ((near_middle true ht ha').and_eventually
    (hv.snd_nhds.eventually_lt_const ha)).exists
  exact lt_asymm h₁ h₂

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The physical quarter liquid maps onto the full open angular sector. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Resolvent
open Filter Set Real
open scoped Topology

namespace AlternatingHeight.Heat.Radial

variable {z q : Plane}

theorem nw_quarter : NW ⊆ quarter :=
  fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1⟩

private theorem mid_excluded (hq : q ∈ strip) (hi : q ∈ closure (forward '' NW))
    (hx : (nw q).1 ∈ Icc (0:ℝ) (1/2)) (hy : (nw q).2 ∈ Icc (0:ℝ) (1/2)) :
    (nw q).1 < 1/2 ∧ (nw q).2 < 1/2 := by
  have he (h : (nw q).1 = 1/2 ∨ (nw q).2 = 1/2) : X (nw q) < 1 := by
    rw [X,div_lt_iff₀ (by positivity)]
    have hs : 3/2 < √(3:ℝ) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg (3:ℝ)]
    rcases h with h|h <;> linarith [hx.1,hy.1]
  constructor
  · apply hx.2.lt_of_ne
    intro h
    have hw := contact_limit hq (he (Or.inl h)) hi
    have hv : nw q = linePoint true (1/2) (nw q).2 := Prod.ext h rfl
    rw [hv] at hw
    exact not_middle true hy hq hw
  apply hy.2.lt_of_ne
  intro h
  have hw := contact_limit hq (he (Or.inr h)) hi
  have hv : nw q = linePoint false (1/2) (nw q).1 := Prod.ext rfl h
  rw [hv] at hw
  exact not_middle false hx hq hw

private theorem interior (hq : q ∈ strip) (hi : q ∈ closure (forward '' NW)) :
    nw q ∈ NW := by
  let l := 𝓝[forward '' NW] q
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hi
  have hl : Tendsto nw l (𝓝 (nw q)) := (nw_analytic hq).continuousAt.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ p in l, nw p ∈ NW ∧ quarterParameter (nw p) = p.swap := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨z,hz,rfl⟩ := hp
    rw [nw_forward hz,quarterParameter,ite_eq_left (show quarterLiquid z from hz)]
    exact ⟨hz,rfl⟩
  have hc := closure_mono nw_quarter (mem_closure_of_tendsto hl (hs.mono fun _ h => h.1))
  rw [closure_quarter] at hc
  obtain ⟨hx,hy⟩ := mid_excluded hq hi hc.1 hc.2
  have hp : arcticPolynomial (nw q) ≤ 0 :=
    le_of_tendsto (arctic_cont.continuousAt.tendsto.comp hl)
      (hs.mono fun _ h => h.1.2.2.2.2.le)
  have hor : nw q ∈ quarter := by
    refine ⟨⟨hc.1.1.lt_of_ne ?_,hx⟩,hc.2.1.lt_of_ne ?_,hy⟩
    · intro he
      rw [arcticPolynomial,← he] at hp
      nlinarith
    intro he
    rw [arcticPolynomial,← he] at hp
    nlinarith
  have ht : Tendsto Prod.swap l (𝓝 q.swap) :=
    continuous_swap.continuousAt.mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique (((quarter_param_cont hor).tendsto.comp hl).congr'
    (hs.mono fun _ h => h.2)) ht
  by_contra hn
  rw [quarterParameter,ite_eq_right (show ¬quarterLiquid (nw q) from hn)] at he
  exact (show 0 < q.2 from hq.1).ne (congrArg Prod.fst he)

theorem NW_nonempty : NW.Nonempty := by
  refine ⟨(1/4,1/4),?_⟩
  norm_num [NW,quarterLiquid,arcticPolynomial]

theorem forward_onto : SurjOn forward NW strip := by
  have hc : IsPreconnected strip := by
    have hs : strip = Ioo (-ASM.Paper.alpha) ASM.Paper.alpha ×ˢ Ioi (0:ℝ) := by
      ext p
      exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
    rw [hs]
    exact ((convex_Ioo ..).prod (convex_Ioi ..)).isPreconnected
  apply hc.subset_of_closure_inter_subset open_forward
  · obtain ⟨x,hx⟩ := NW_nonempty
    exact ⟨_,in_strip hx,x,hx,rfl⟩
  intro q hq
  have hz := interior hq.2 hq.1
  exact ⟨nw q,hz,forward_nw hq.2 hz⟩

theorem nw_maps (hq : q ∈ strip) : nw q ∈ NW := interior hq (subset_closure (forward_onto hq))

theorem nw_inverse (hq : q ∈ strip) : forward (nw q) = q := forward_nw hq (nw_maps hq)

def quarterChart : OpenPartialHomeomorph Plane Plane where
  toFun := nw
  invFun := forward
  source := strip
  target := NW
  map_source' _ := nw_maps
  map_target' _ := in_strip
  left_inv' _ := nw_inverse
  right_inv' _ := nw_forward
  continuousOn_toFun _ hq := (nw_analytic hq).continuousAt.continuousWithinAt
  continuousOn_invFun _ hz := (forward_analytic hz).continuousAt.continuousWithinAt
  open_source := open_strip
  open_target := open_NW

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The conductivity pullback on the actual physical quarter. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial

variable {q : Plane}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem nw_param (hq : q ∈ strip) : liquidParameter (nw q) = q.swap :=
  congrArg Prod.swap (nw_inverse hq)

theorem nw_grad (hq : q ∈ strip) : grad candidate (nw q) = slopes q.swap :=
  (LiquidRegular.grad_eq (nw_maps hq)).trans (congrArg slopes (nw_param hq))

theorem nw_metric (hq : q ∈ strip) :
    Isothermal (stiffness (nw q)) (fderiv ℝ nw q) (rho q) :=
  quarter_metric (nw_maps hq) (nw_analytic hq).differentiableAt
    (mem_of_superset (open_strip.mem_nhds hq) fun _ hp => nw_param hp)

theorem Isothermal.det_nonneg {B : Form} {T : Map} {w : ℝ} (h : Isothermal B T w)
    (hw : 0 ≤ w) (hb : 0 < B e₁ e₁) : 0 ≤ T.det := by
  have h₁ := h e₁ e₁
  have h₂ := h e₂ e₁
  rw [show J e₁ = -e₂ by ext <;> simp [J],map_neg] at h₁
  rw [show J e₂ = e₁ by simp [J]] at h₂
  rw [ASM.Paper.Calibration.expand (B e₁)] at h₁ h₂
  simp only [pair,J,Prod.fst_neg,one_mul,zero_mul,add_zero] at h₁ h₂
  apply nonneg_of_mul_nonneg_left _ hb
  rw [LiquidRegular.det_formula]
  have he : ((T e₁).1*(T e₂).2-(T e₁).2*(T e₂).1) * B e₁ e₁ =
      w * ((T e₁).1^2+(T e₂).1^2) := by
    linear_combination (T e₁).1*h₂-(T e₂).1*h₁
  rw [he]
  positivity

theorem nw_det (hq : q ∈ strip) : 0 ≤ (fderiv ℝ nw q).det := by
  have hp := (LiquidRegular.quarter_regular (nw_maps hq)).2.1
  obtain ⟨a,b,ha,_,h⟩ := Tension.full_bounds (Tension.depth_iff.mpr hp)
  have he := ((h _ le_rfl).2.2 e₁).1
  rw [show ‖e₁‖ = 1 by simp [Prod.norm_def],one_pow,mul_one] at he
  exact (nw_metric hq).det_nonneg (conductivity.pos _ (strip_cylinder hq)).le
    ((show 0 < 2*a by positivity).trans_le he)

open Effective.Rigid

end AlternatingHeight.Heat.Radial
