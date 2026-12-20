module

public import ASMCLT.Heat.GridScene
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import ASMCLT.Heat.TiltPullChain

@[expose] public section

noncomputable section
/-! Orthonormalizing the two rows of a linear change of coordinates. -/

open ASM.Paper ASM.Paper.Surface

namespace AlternatingHeight.Heat.SmoothGrid

def reRow (J : Plane ≃L[ℝ] ℂ) : Plane := ((J (1,0)).re,(J (0,1)).re)
def imRow (J : Plane ≃L[ℝ] ℂ) : Plane := ((J (1,0)).im,(J (0,1)).im)

/-- The rows of the change of variables are orthonormal for the given Hessian. -/
structure Ellipse (B : Plane →L[ℝ] Flux) (J : Plane ≃L[ℝ] ℂ) : Prop where
  xx : B (reRow J) (reRow J) = 1
  xy : B (reRow J) (imRow J) = 0
  yx : B (imRow J) (reRow J) = 0
  yy : B (imRow J) (imRow J) = 1

namespace Ellipse

variable {B : Plane →L[ℝ] Flux} {J : Plane ≃L[ℝ] ℂ}

theorem axes (L : Flux) (x : Plane) : L x = x.1 * L (1,0) + x.2 * L (0,1) := by
  have hx : x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane) = x := by ext <;> simp
  exact (congrArg L hx.symm).trans (by simp only [map_add,map_smul,smul_eq_mul])

private theorem unit {x : Plane} (hx : 0 < B x x) :
    B ((√(B x x))⁻¹ • x) ((√(B x x))⁻¹ • x) = 1 := by
  simp only [map_smul,smul_apply,smul_eq_mul]
  have h := Real.sqrt_pos.mpr hx
  field_simp
  nlinarith only [Real.sq_sqrt hx.le]

private theorem pair (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x) :
    ∃ u v : Plane, B u u = 1 ∧ B u v = 0 ∧ B v u = 0 ∧ B v v = 1 := by
  let a : Plane := (1,0)
  let b : Plane := (0,1)
  let u := (√(B a a))⁻¹ • a
  have hu : B u u = 1 := unit (hp a (by simp [a,Prod.ext_iff]))
  let w := b - B u b • u
  have hw : w ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp [w,b,u,a] at this
  let v := (√(B w w))⁻¹ • w
  have hv : B v v = 1 := unit (hp w hw)
  have hz : B u v = 0 := by simp [v,w,hu]
  exact ⟨u,v,hu,hz,(hs v u).trans hz,hv⟩

theorem exists_ellipse (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x) :
    ∃ J : Plane ≃L[ℝ] ℂ, Ellipse B J := by
  obtain ⟨u,v,hu,h₁,h₂,hv⟩ := pair hs hp
  let T := (dotCL u).prod (dotCL v)
  have ht (x : Plane) : T (coords (B x)) = (B x u,B x v) := by
    rw [axes (B x) u,axes (B x) v]
    rfl
  have hsurj : Function.Surjective T.toLinearMap := by
    intro y
    refine ⟨coords (B (y.1 • u + y.2 • v)),?_⟩
    change T _ = y
    rw [ht]
    simp [hu,h₁,h₂,hv]
  let E := (LinearEquiv.ofBijective T.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩).toContinuousLinearEquiv
  let J := E.trans Complex.equivRealProdCLM.symm
  have hr : reRow J = u := by
    change (dotCL u (1,0),dotCL u (0,1)) = u
    simp [dotCL_apply,linearValue]
  have hi : imRow J = v := by
    change (dotCL v (1,0),dotCL v (0,1)) = v
    simp [dotCL_apply,linearValue]
  exact ⟨J,by constructor <;> simp [hr,hi,hu,h₁,h₂,hv]⟩

end Ellipse
end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology
namespace AlternatingHeight.Heat.SmoothGrid

section
/-! Lifting an affine approximation of the normalized excess back to lattice units. -/

def Scene.Improves (X : Scene) (θ C : ℝ) : Prop :=
  ∃ q : Plane, ‖q-X.p‖ ≤ C*X.δ ∧ ∃ b : ℝ, ∀ z : Lattice, ‖loc X.s z‖ ≤ θ →
    |X.u z - (planeAt q.1 q.2 z + b)| ≤ θ*X.D/8

variable {X : Scene} {θ C b : ℝ} {L : Flux}

private theorem coords_bound (L : Flux) : ‖coords L‖ ≤ ‖L‖ := by
  rw [coords, Prod.norm_def]
  exact max_le (L.unit_le_opNorm (1,0) (by simp [Prod.norm_def]))
    (L.unit_le_opNorm (0,1) (by simp [Prod.norm_def]))

private theorem affine_lift (hX : X.Good) (L : Flux) (b : ℝ) (z : Lattice) :
    let q := X.p + X.δ • coords L
    planeAt q.1 q.2 z + (X.b + X.D * (b - L (1/2,1/2))) =
      X.line z + X.D * (b + L (loc X.s z)) := by
  dsimp only
  rw [loc, map_sub, map_smul, smul_eq_mul, Ellipse.axes L (vec z)]
  have hs : (X.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.side.ne'
  simp only [Scene.line, Scene.D, planeAt, vec, coords, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  ring

theorem Scene.Good.improves (hX : X.Good) (hL : ‖L‖ ≤ C)
    (ha : ∀ z : Lattice, ‖loc X.s z‖ ≤ θ → |X.F z - (b + L (loc X.s z))| ≤ θ/8) :
    X.Improves θ C := by
  refine ⟨X.p + X.δ • coords L, ?_, X.b + X.D * (b - L (1/2,1/2)), ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hX.pos, mul_comm]
    exact mul_le_mul_of_nonneg_right ((coords_bound L).trans hL) hX.pos.le
  intro z hz
  have e : X.u z - (X.line z + X.D * (b + L (loc X.s z))) =
      (X.F z - (b + L (loc X.s z))) * X.D := by
    rw [Scene.F, sub_mul, div_mul_cancel₀ _ hX.D_pos.ne']
    ring
  rw [affine_lift hX, e, abs_mul, abs_of_pos hX.D_pos]
  exact (mul_le_mul_of_nonneg_right (ha z hz) hX.D_pos.le).trans_eq (by ring)

theorem Scale.improves {ι : Type*} {l : Filter ι} {Y : ι → Scene} {p₀ : Plane} {G : Plane → ℝ}
    (h : Scale l Y p₀) (hg : OnGrid l (fun i => (Y i).s) (fun i => (Y i).F) G)
    (hθ : 0 < θ) (hθ' : θ < 1/16) (hL : ‖L‖ ≤ C)
    (ha : ∀ x ∈ closedBall (0:Plane) θ, |G x - (b + L x)| ≤ θ/16) :
    ∀ᶠ i in l, (Y i).Improves θ C := by
  filter_upwards [h.good, hg (θ/16) (by positivity)] with i hi he
  refine hi.improves (b := b) hL ?_
  intro z hz
  have hz' : loc (Y i).s z ∈ closedBall 0 (1/8) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  exact (abs_sub_le _ (G (loc (Y i).s z)) _).trans
    ((add_le_add (he _ hz') (ha _ (by simpa using hz))).trans_eq (by ring))
end

section
/-! The viscosity test for a limiting profile on the ball of radius 1/8. -/

def Viscosity (B : Plane →L[ℝ] Flux) (F : Plane → ℝ) : Prop :=
  ∀ x ∈ ball (0 : Plane) (1/8), ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
    ∀ r : ℝ, r = 1 ∨ r = -1 →
      (∀ᶠ y in 𝓝[≠] x, r * (F y - φ y) < r * (F x - φ x)) →
      0 ≤ r * tracePair B (fderiv ℝ (fderiv ℝ φ) x)
end

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Secants with moving base points. For two differences the ordinary
one-variable mean value theorem removes the first difference. -/

open ASM.Paper ASM.Paper.Surface Filter Asymptotics
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {ι : Type*} {l : Filter ι} {x y : ι → Plane} {x₀ : Plane}
  {h : ι → ℝ} {φ : Plane → ℝ}

theorem scaled_secant {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane → Y} {L : Plane →L[ℝ] Y} (hf : HasStrictFDerivAt f L x₀)
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 x₀)) {r : ι → ℝ} {v : Plane}
    (hv : Tendsto (fun i => r i • (x i - y i)) l (𝓝 v)) :
    Tendsto (fun i => r i • (f (x i) - f (y i))) l (𝓝 (L v)) := by
  have ho := hf.isLittleO.comp_tendsto (hx.prodMk_nhds hy)
  have he := (isBigO_refl r l).smul_isLittleO ho
  have ht := he.norm_right.tendsto_zero_of_tendsto hv.norm
  have ht' := ht.add ((L.continuous.tendsto _).comp hv)
  simpa only [Function.comp_apply,smul_sub,map_smul,map_sub,sub_add_cancel,zero_add] using ht'

def quotient (φ : Plane → ℝ) (x : Plane) (h : ℝ) (v : Plane) :=
  (φ (x + h • v) - φ x) / h

theorem tendsto_quotient (hf : ContDiff ℝ 2 φ) (hx : Tendsto x l (𝓝 x₀))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i) (v : Plane) :
    Tendsto (fun i => quotient φ (x i) (h i) v) l (𝓝 (fderiv ℝ φ x₀ v)) := by
  have ha : Tendsto (fun i => x i + h i • v) l (𝓝 x₀) := by
    simpa using hx.add (hh.smul_const v)
  have hv : Tendsto (fun i => (h i)⁻¹ • (x i + h i • v - x i)) l (𝓝 v) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with i hi
    rw [add_sub_cancel_left,inv_smul_smul₀ hi.ne']
  have he := scaled_secant (hf.hasStrictFDerivAt (by decide)) ha hx hv
  simpa only [quotient,div_eq_inv_mul,smul_eq_mul] using he

private theorem line_deriv (hf : ContDiff ℝ 2 φ) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ (x + t • v) v) t := by
  have he : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact ((hf.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt t he

private theorem strip_mvt (hf : ContDiff ℝ 2 φ) (x y v : Plane) {h : ℝ} (hh : 0 < h) :
    ∃ t ∈ Set.Ioo 0 h,
      quotient φ x h v - quotient φ y h v =
        (fderiv ℝ φ (x+t • v) - fderiv ℝ φ (y+t • v)) v := by
  let g (t : ℝ) := φ (x + t • v) - φ (y + t • v)
  let g' (t : ℝ) := (fderiv ℝ φ (x+t • v) - fderiv ℝ φ (y+t • v)) v
  have hg (t) : HasDerivAt g (g' t) t := (line_deriv hf x v t).sub (line_deriv hf y v t)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g g' hh hc.continuousOn (fun t _ => hg t)
  refine ⟨t,ht,?_⟩
  change _ = g' t
  rw [he]
  simp only [quotient,g,zero_smul,add_zero,sub_zero]
  ring

theorem tendsto_mixed (hf : ContDiff ℝ 2 φ) (hx : Tendsto x l (𝓝 x₀))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i) (u v : Plane) :
    Tendsto (fun i => (quotient φ (x i) (h i) v -
      quotient φ (x i - h i • u) (h i) v) / h i)
      l (𝓝 (fderiv ℝ (fderiv ℝ φ) x₀ u v)) := by
  have hm (i) (hi : 0 < h i) := strip_mvt hf (x i) (x i - h i • u) v hi
  choose! t ht he using hm
  have ht₀ : Tendsto t l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hh (hpos.mono fun i hi => (ht i hi).1.le)
    (hpos.mono fun i hi => (ht i hi).2.le)
  have ha : Tendsto (fun i => x i + t i • v) l (𝓝 x₀) := by
    simpa using hx.add (ht₀.smul_const v)
  have hb : Tendsto (fun i => x i - h i • u + t i • v) l (𝓝 x₀) := by
    simpa using (hx.sub (hh.smul_const u)).add (ht₀.smul_const v)
  have hu : Tendsto (fun i => (h i)⁻¹ • ((x i + t i • v) -
      (x i - h i • u + t i • v))) l (𝓝 u) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with i hi
    rw [add_sub_add_right_eq_sub,sub_sub_cancel,inv_smul_smul₀ hi.ne']
  have hd : ContDiffAt ℝ 1 (fderiv ℝ φ) x₀ :=
    hf.contDiffAt.fderiv_right (by decide)
  have hg := scaled_secant (hd.hasStrictFDerivAt one_ne_zero) ha hb hu
  apply (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hg).congr'
  filter_upwards [hpos] with i hi
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,
    smul_apply,smul_eq_mul,he i hi,div_eq_inv_mul]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! The scaled backward divergence of the nonlinear flux converges to
the elliptic operator with coefficients frozen at the limiting slope. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid
open Moves

variable {ι : Type*} {l : Filter ι} {x p : ι → Plane} {x₀ p₀ : Plane}
  {h δ : ι → ℝ} {φ : Plane → ℝ}

@[simp] theorem vec_zero : vec 0 = 0 := by simp [vec]
@[simp] theorem vec_ex : vec ex = (1,0) := by simp [vec,ex]
@[simp] theorem vec_ey : vec ey = (0,1) := by simp [vec,ey]
@[simp] theorem vec_add (a b : Lattice) : vec (a+b) = vec a + vec b := by ext <;> simp [vec]
@[simp] theorem vec_sub (a b : Lattice) : vec (a-b) = vec a - vec b := by ext <;> simp [vec]

theorem diff_divided (φ : Plane → ℝ) (x : Plane) (h : ℝ) (d z : Lattice) :
    diff (divided φ x h) d z = quotient φ (x + h • vec z) h (vec d) := by
  simp only [diff,divided,vec_add,smul_add,← add_assoc,quotient,sub_div]

theorem grad_divided (φ : Plane → ℝ) (x : Plane) (h : ℝ) (z : Lattice) :
    grad (divided φ x h) z =
      (quotient φ (x+h • vec z) h (1,0),quotient φ (x+h • vec z) h (0,1)) := by
  simp only [grad,diff_divided,vec_ex,vec_ey]

theorem tendsto_grad_divided (hf : ContDiff ℝ 2 φ) (hx : Tendsto x l (𝓝 x₀))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i) (z : Lattice) :
    Tendsto (fun i => grad (divided φ (x i) (h i)) z) l (𝓝 (coords (fderiv ℝ φ x₀))) := by
  have ha : Tendsto (fun i => x i + h i • vec z) l (𝓝 x₀) := by
    simpa using hx.add (hh.smul_const (vec z))
  simp only [grad_divided,coords]
  exact (tendsto_quotient hf ha hh hpos (1,0)).prodMk_nhds
    (tendsto_quotient hf ha hh hpos (0,1))

theorem tendsto_grad_step (hf : ContDiff ℝ 2 φ) (hx : Tendsto x l (𝓝 x₀))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i) (d : Lattice) :
    Tendsto (fun i => (h i)⁻¹ • (grad (divided φ (x i) (h i)) 0 -
      grad (divided φ (x i) (h i)) (0-d))) l (𝓝 (coords (fderiv ℝ (fderiv ℝ φ) x₀ (vec d)))) := by
  have ht := (tendsto_mixed hf hx hh hpos (vec d) (1,0)).prodMk_nhds
    (tendsto_mixed hf hx hh hpos (vec d) (0,1))
  simpa only [grad_divided,vec_zero,smul_zero,add_zero,vec_sub,smul_sub,← add_sub_assoc,
    Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul,div_eq_inv_mul,coords] using ht

def linearFlux (φ : Plane → ℝ) (x p : Plane) (h δ : ℝ) (z : Lattice) : Flux :=
  fderiv ℝ tension (p + δ • grad (divided φ x h) z)

theorem grad_divided_shift (φ : Plane → ℝ) (x : Plane) (h : ℝ) (a z : Lattice) :
    grad (divided φ x h) (a+z) = grad (divided φ (x+h • vec a) h) z := by
  simp only [grad_divided,vec_add,smul_add,add_assoc]

theorem divFlux_linear_shift (φ : Plane → ℝ) (x p : Plane) (h δ : ℝ) (a : Lattice) :
    divFlux (linearFlux φ x p h δ) a = divFlux (linearFlux φ (x+h • vec a) p h δ) 0 := by
  simp only [divFlux,linearFlux,← grad_divided_shift,add_zero,← add_sub_assoc]

theorem tendsto_linearFlux_step (hf : ContDiff ℝ 2 φ) (hx : Tendsto x l (𝓝 x₀))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i)
    (ht : ContDiffAt ℝ 2 tension p₀) (hp : Tendsto p l (𝓝 p₀))
    (hd : Tendsto δ l (𝓝 0)) (dpos : ∀ᶠ i in l, 0 < δ i) (d : Lattice) :
    Tendsto (fun i => (linearFlux φ (x i) (p i) (h i) (δ i) 0 -
      linearFlux φ (x i) (p i) (h i) (δ i) (0-d)) (vec d) / (h i * δ i))
      l (𝓝 (fderiv ℝ (fderiv ℝ tension) p₀
        (coords (fderiv ℝ (fderiv ℝ φ) x₀ (vec d))) (vec d))) := by
  let g (i) := grad (divided φ (x i) (h i))
  let q (z) (i) := p i + δ i • g i z
  have hq (z) : Tendsto (q z) l (𝓝 p₀) := by
    simpa [q,g] using hp.add (hd.smul (tendsto_grad_divided hf hx hh hpos z))
  have hv : Tendsto (fun i => (h i * δ i)⁻¹ • (q 0 i - q (0-d) i)) l
      (𝓝 (coords (fderiv ℝ (fderiv ℝ φ) x₀ (vec d)))) := by
    apply (tendsto_grad_step hf hx hh hpos d).congr'
    filter_upwards [dpos] with i hi
    simp only [q,g,add_sub_add_left_eq_sub,← smul_sub,smul_smul,
      mul_inv, mul_assoc,inv_mul_cancel₀ hi.ne',mul_one]
  have ht' : ContDiffAt ℝ 1 (fderiv ℝ tension) p₀ := ht.fderiv_right (by decide)
  have he := scaled_secant (ht'.hasStrictFDerivAt one_ne_zero) (hq 0) (hq (0-d)) hv
  have hw := ((ContinuousLinearMap.apply ℝ ℝ (vec d)).continuous.tendsto _).comp he
  apply hw.congr'
  filter_upwards with i
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,smul_apply,smul_eq_mul,
    linearFlux,q,g,div_eq_inv_mul]

theorem tendsto_divFlux (hf : ContDiff ℝ 2 φ) (hx : Tendsto x l (𝓝 x₀))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i)
    (ht : ContDiffAt ℝ 2 tension p₀) (hp : Tendsto p l (𝓝 p₀))
    (hd : Tendsto δ l (𝓝 0)) (dpos : ∀ᶠ i in l, 0 < δ i) :
    Tendsto (fun i => divFlux (linearFlux φ (x i) (p i) (h i) (δ i)) 0 / (h i * δ i))
      l (𝓝 (tracePair (fderiv ℝ (fderiv ℝ tension) p₀) (fderiv ℝ (fderiv ℝ φ) x₀))) := by
  have he := tendsto_linearFlux_step hf hx hh hpos ht hp hd dpos
  simpa only [divFlux,tracePair,add_div,vec_ex,vec_ey] using (he ex).add (he ey)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! A strict continuum inequality supplies one neighborhood where all
the discrete barriers have the right divergence sign and slope margin. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {ι : Type*} {l : Filter ι} {p : ι → Plane} {x₀ p₀ : Plane}
  {h δ : ι → ℝ} {φ : Plane → ℝ} {r ρ : ℝ}

theorem local_divFlux (hf : ContDiff ℝ 2 φ)
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i)
    (ht : ContDiffAt ℝ 2 tension p₀) (hp : Tendsto p l (𝓝 p₀))
    (hd : Tendsto δ l (𝓝 0)) (dpos : ∀ᶠ i in l, 0 < δ i)
    (hs : r * tracePair (fderiv ℝ (fderiv ℝ tension) p₀) (fderiv ℝ (fderiv ℝ φ) x₀) < 0)
    (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, ∀ (y : Plane) (z : Lattice), dist (y + h i • vec z) x₀ < ε →
      ‖p i + δ i • grad (divided φ y (h i)) z - p₀‖ < ρ ∧
      r * divFlux (linearFlux φ y (p i) (h i) (δ i)) z ≤ 0 := by
  let L := l ×ˢ 𝓝 x₀
  have ha : Tendsto (@Prod.fst ι Plane) L l := tendsto_fst
  have hb : Tendsto (@Prod.snd ι Plane) L (𝓝 x₀) := tendsto_snd
  have ht₁ := tendsto_grad_divided hf hb (hh.comp ha) (ha.eventually hpos) 0
  have ht₂ := tendsto_divFlux hf hb (hh.comp ha) (ha.eventually hpos)
    ht (hp.comp ha) (hd.comp ha) (ha.eventually dpos)
  have hu : Tendsto (fun a : ι × Plane =>
      p a.1 + δ a.1 • grad (divided φ a.2 (h a.1)) 0) L (𝓝 p₀) := by
    simpa using (hp.comp ha).add ((hd.comp ha).smul ht₁)
  have he : ∀ᶠ a : ι × Plane in L,
      ‖p a.1 + δ a.1 • grad (divided φ a.2 (h a.1)) 0 - p₀‖ < ρ ∧
      r * divFlux (linearFlux φ a.2 (p a.1) (h a.1) (δ a.1)) 0 ≤ 0 := by
    filter_upwards [ha.eventually hpos,ha.eventually dpos,
      hu.eventually (Metric.ball_mem_nhds p₀ hρ),
      (tendsto_const_nhds.mul ht₂).eventually (gt_mem_nhds hs)] with a hh' hd' hu' ht'
    rw [dist_eq_norm] at hu'
    refine ⟨hu',?_⟩
    rw [← mul_div_assoc] at ht'
    have hlt := (div_lt_iff₀ (mul_pos hh' hd')).mp ht'
    rw [zero_mul] at hlt
    exact hlt.le
  obtain ⟨_,hi,_,hy,he'⟩ := eventually_prod_iff.mp he
  obtain ⟨ε,hε,hb'⟩ := Metric.eventually_nhds_iff.mp hy
  refine ⟨ε,hε,?_⟩
  filter_upwards [hi] with i hi'
  intro y z hy'
  have h := he' hi' (hb' hy')
  rw [divFlux_linear_shift]
  simpa only [← grad_divided_shift,add_zero] using h

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Transfer a strict continuum inequality to the sampled surface. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

def Scene.sample (X : Scene) (φ : Plane → ℝ) (z : Lattice) :=
  X.line z + X.D * φ (loc X.s z)

def Scene.field (X : Scene) (φ : Plane → ℝ) (z : Lattice) :=
  fderiv ℝ tension (grad (X.sample φ) z)

def Scene.Test (X : Scene) (φ : Plane → ℝ) (r c C : ℝ) (z : Lattice) : Prop :=
  grad (X.sample φ) z ∈ AlternatingHeight.square ∧
  Tension.Support (grad (X.sample φ) z) (X.field φ z) c C ∧
  r * divFlux (X.field φ) z ≤ 0

theorem Scene.grad_sample (X : Scene) (φ : Plane → ℝ) (z : Lattice) :
    grad (X.sample φ) z =
      X.p + X.δ • grad (divided φ (loc X.s 0) (X.s:ℝ)⁻¹) z := by
  have h (q : Lattice) : X.sample φ q = X.line q +
      X.δ * divided φ (loc X.s 0) (X.s:ℝ)⁻¹ q := by
    rw [sample,D,divided,div_inv_eq_mul,← loc_add,zero_add]; ring
  simp only [grad,diff,h]
  ext <;> simp [line,planeAt,Moves.ex,Moves.ey] <;> ring

theorem Scale.tests {ι : Type*} {l : Filter ι} {X : ι → Scene} {p₀ x : Plane}
    {r : ℝ} {φ : Plane → ℝ} (h : Scale l X p₀) (hp : p₀ ∈ openSquare)
    (hφ : ContDiff ℝ 2 φ)
    (hs : r * tracePair (fderiv ℝ (fderiv ℝ tension) p₀) (fderiv ℝ (fderiv ℝ φ) x) < 0) :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ ∀ᶠ i in l, ∀ z,
      dist (loc (X i).s z) x < ε → (X i).Test φ r c C z := by
  obtain ⟨ρ,c,C,hρ,hc,hC,hb⟩ := Tension.full_local_bounds hp
  have ht := (hb p₀ (by simpa using hρ)).1
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  have hh : Tendsto (fun i => ((X i).s:ℝ)⁻¹) l (𝓝 0) := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h.side).inv_tendsto_atTop
  obtain ⟨ε,hε,he⟩ := local_divFlux hφ hh
    (h.good.mono fun _ hg => inv_pos.mpr (Nat.cast_pos.mpr hg.side))
    ht h.slope h.flat (h.good.mono fun _ hg => hg.pos) hs (lt_min hρ hd)
  refine ⟨c,C,ε,hc,hC,hε,?_⟩
  filter_upwards [he] with i hi
  intro z hz
  have ha := hi (loc (X i).s 0) z (by rw [← loc_add,zero_add]; exact hz)
  have hl : ‖grad ((X i).sample φ) z - p₀‖ < min ρ d := by
    rw [Scene.grad_sample]
    exact ha.1
  have e : (X i).field φ =
      linearFlux φ (loc (X i).s 0) (X i).p ((X i).s:ℝ)⁻¹ (X i).δ := by
    funext w
    rw [Scene.field,Scene.grad_sample,linearFlux]
  refine ⟨Tension.mem_square (hu ?_), (hb _ (lt_min_iff.mp hl).1).2.1,?_⟩
  · rw [mem_ball,dist_eq_norm]
    exact (lt_min_iff.mp hl).2
  rw [e]
  exact ha.2

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology
namespace AlternatingHeight.Heat.SmoothGrid

section
/-! Approximation by grid points. Rounding toward the center ensures
a point of the closed central ball stays in the ball for all s ≥ 8. -/

variable {s : ℕ} {x : Plane}

def snapCoord (s : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊(x+1/2)*s⌋ else ⌈(x+1/2)*s⌉

def snap (s : ℕ) (x : Plane) : Lattice := (snapCoord s x.1, snapCoord s x.2)

private theorem snap_interval (hs : 0 < s) (y : ℝ) :
    ((snapCoord s y:ℝ)/s - 1/2 ∈ Set.Icc (y-1/s) y ∧ 0 ≤ y) ∨
    ((snapCoord s y:ℝ)/s - 1/2 ∈ Set.Icc y (y+1/s) ∧ y ≤ 0) := by
  unfold snapCoord
  set z : ℝ := (y+1/2)*s with hz
  split
  · next h =>
    left
    refine ⟨⟨?_,?_⟩,h⟩ <;> field_simp <;>
      linarith only [hz,Int.floor_le z,Int.lt_floor_add_one z]
  next h =>
    right
    refine ⟨⟨?_,?_⟩,le_of_not_ge h⟩ <;> field_simp <;>
      linarith only [hz,Int.le_ceil z,Int.ceil_lt_add_one z]

theorem loc_snap_dist (hs : 0 < s) (x : Plane) : dist (loc s (snap s x)) x ≤ 1/(s:ℝ) := by
  have h (y : ℝ) : |(snapCoord s y:ℝ)/s - 1/2 - y| ≤ 1/(s:ℝ) := by
    rw [abs_le]
    rcases snap_interval hs y with ⟨⟨h₁,h₂⟩,_⟩ | ⟨⟨h₁,h₂⟩,_⟩ <;>
      constructor <;> linarith [show (0:ℝ) ≤ 1/s by positivity]
  rw [dist_eq_norm,Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,
    loc_fst,loc_snd,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨h _,h _⟩

theorem loc_snap_mem (hs : 8 ≤ s) (hx : x ∈ closedBall 0 (1/8)) :
    loc s (snap s x) ∈ closedBall 0 (1/8) := by
  have h (y : ℝ) (hy : |y| ≤ 1/8) : |(snapCoord s y:ℝ)/s - 1/2| ≤ 1/8 := by
    have ht : (1:ℝ)/s ≤ 1/8 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
    rw [abs_le] at hy ⊢
    rcases snap_interval (show 0 < s by omega) y with ⟨⟨h₁,h₂⟩,h₃⟩ | ⟨⟨h₁,h₂⟩,h₃⟩ <;>
      constructor <;> linarith
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    at hx ⊢
  rw [loc_fst,loc_snd]
  exact ⟨h _ hx.1,h _ hx.2⟩

theorem tendsto_loc_snap {ι : Type*} {l : Filter ι} {s : ι → ℕ}
    (hs : Tendsto s l atTop) (x : Plane) :
    Tendsto (fun i => loc (s i) (snap (s i) x)) l (𝓝 x) := by
  have h : Tendsto (fun i => (1:ℝ)/s i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs.eventually (eventually_gt_atTop 0),h.eventually (gt_mem_nhds hε)]
    with i h₁ h₂
  exact (loc_snap_dist h₁ x).trans_lt h₂
end

section
/-! Compactness for a sequence of uniformly bounded lattice functions
with an eventual common modulus of continuity on the central ball. -/

variable {ι : Type*} {l : Filter ι} {s : ι → ℕ} {F : ι → Lattice → ℝ}
  {G : Plane → ℝ} {x y : Plane} {ε δ : ℝ}

private theorem transfer_modulus [l.NeBot] (hs : Tendsto s l atTop)
    (h : ∀ᶠ i in l, ∀ p, loc (s i) p ∈ closedBall 0 (1/8) →
      ∀ q, loc (s i) q ∈ closedBall 0 (1/8) →
        dist (loc (s i) p) (loc (s i) q) ≤ δ → |F i p - F i q| ≤ ε)
    (hg : ∀ x ∈ closedBall 0 (1/8), Tendsto (fun i => F i (snap (s i) x)) l (𝓝 (G x)))
    (hx : x ∈ closedBall 0 (1/8)) (hy : y ∈ closedBall 0 (1/8)) (hd : dist x y < δ) :
    |G x - G y| ≤ ε := by
  apply le_of_tendsto ((hg x hx).sub (hg y hy)).abs
  have he := (tendsto_loc_snap hs x).dist (tendsto_loc_snap hs y)
  filter_upwards [hs.eventually (eventually_ge_atTop 8),h,he.eventually (gt_mem_nhds hd)]
    with i hi ht hu
  exact ht _ (loc_snap_mem hi hx) _ (loc_snap_mem hi hy) (le_of_lt hu)

theorem EquiGrid.uniform [l.NeBot] (he : EquiGrid l s F) (hs : Tendsto s l atTop)
    (hg : ∀ x ∈ closedBall 0 (1/8), Tendsto (fun i => F i (snap (s i) x)) l (𝓝 (G x))) :
    ContinuousOn G (closedBall 0 (1/8)) ∧ OnGrid l s F G := by
  constructor
  · apply Metric.continuousOn_iff.mpr
    intro x hx ε hε
    obtain ⟨δ,hδ,h⟩ := he (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun y hy hxy => ?_⟩
    rw [Real.dist_eq]
    exact (transfer_modulus hs h hg hy hx hxy).trans_lt (half_lt_self hε)
  intro ε hε
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,h⟩ := he _ h₀
  obtain ⟨T,hT,ht,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0:Plane) (1/8)) (half_pos hδ)
  have ha : ∀ᶠ i in l, ∀ y ∈ T, dist (F i (snap (s i) y)) (G y) < ε/3 ∧
      dist (loc (s i) (snap (s i) y)) y < δ/2 := by
    refine ht.eventually_all.mpr fun y hy => ?_
    exact (Metric.tendsto_nhds.mp (hg y (hT hy)) _ h₀).and
      (Metric.tendsto_nhds.mp (tendsto_loc_snap hs y) _ (half_pos hδ))
  filter_upwards [hs.eventually (eventually_ge_atTop 8),h,ha] with i hi hu hb
  intro p hp
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcover hp)
  obtain ⟨hy,hd⟩ := Set.mem_iUnion.mp hy
  rw [mem_ball] at hd
  obtain ⟨h₁,h₂⟩ := hb y hy
  rw [Real.dist_eq] at h₁
  rw [dist_comm] at h₂
  have h₃ := hu p hp _ (loc_snap_mem hi (hT hy))
    ((dist_triangle _ y _).trans (by linarith only [hd,h₂]))
  have h₄ := transfer_modulus hs h hg (hT hy) hp
    ((dist_comm ..).trans_lt (hd.trans (half_lt_self hδ)))
  exact (abs_sub_le _ (F i (snap (s i) y)) _).trans
    ((add_le_add h₃ ((abs_sub_le _ (G y) _).trans (add_le_add h₁.le h₄))).trans_eq (by ring))

theorem grid_compact {l : Ultrafilter ι}
    (hs : Tendsto s (l : Filter ι) atTop)
    (hb : ∀ᶠ i in (l : Filter ι), ∀ p ∈ latticeBox (s i) (s i), |F i p| ≤ 1)
    (he : EquiGrid l s F) :
    ∃ G : Plane → ℝ, ContinuousOn G (closedBall 0 (1/8)) ∧
      (∀ x ∈ closedBall 0 (1/8), |G x| ≤ 1) ∧ OnGrid l s F G := by
  let f (x : Plane) (i : ι) := F i (snap (s i) x)
  let G (x : Plane) := limUnder (l : Filter ι) (f x)
  have h (x : Plane) (hx : x ∈ closedBall 0 (1/8)) :
      ∀ᶠ i in (l : Filter ι), |f x i| ≤ 1 := by
    filter_upwards [hs.eventually (eventually_ge_atTop 8),hb] with i hi ht
    exact ht _ (loc_box (by omega) (loc_snap_mem hi hx))
  have hg (x : Plane) (hx : x ∈ closedBall 0 (1/8)) :
      Tendsto (f x) (l : Filter ι) (𝓝 (G x)) := by
    apply tendsto_nhds_limUnder
    have hm : Set.Icc (-1:ℝ) 1 ∈ l.map (f x) := (h x hx).mono fun _ h' => abs_le.mp h'
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    exact ⟨y,hy⟩
  obtain ⟨hc,ho⟩ := he.uniform hs (G := G) hg
  exact ⟨G,hc,fun x hx => le_of_tendsto (hg x hx).abs (h x hx),ho⟩
end

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Replacing the interior of a subsquare. Projection of an exterior
point to the square lies on a shortest path to every interior point. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour Embed

variable {s t : ℕ} {u w : Lattice → ℝ} {a p q : Lattice} {E : ℝ}

theorem Valid.translated (h : Valid Set.univ u) (a : Lattice) :
    Valid Set.univ (fun p => u (a+p)) := by
  intro p _ q _
  simpa only [cost_translate] using h (a+p) (Set.mem_univ _) (a+q) (Set.mem_univ _)

private theorem project_path (hp : p ∈ latticeBox t t) (q : Lattice) :
    distanceCost p q = distanceCost p (Embed.project t q) + distanceCost (Embed.project t q) q ∧
    distanceCost q p = distanceCost q (Embed.project t q) + distanceCost (Embed.project t q) p := by
  have := box_membership.mp hp
  simp only [distanceCost,Embed.project]
  omega

private def splice (t : ℕ) (u w : Lattice → ℝ) (p : Lattice) :=
  if p ∈ sites t then w p else u p

private theorem splice_in (he : Set.EqOn w u (latticeBoundary t t))
    (hp : p ∈ latticeBox t t) : splice t u w p = w p := by
  unfold splice
  split
  · rfl
  exact (he (boundary_iff.mpr ⟨box_iff.mpr hp,by assumption⟩)).symm

private theorem splice_valid (hu : Valid Set.univ u) (hw : Valid (latticeBox t t) w)
    (he : Set.EqOn w u (latticeBoundary t t)) : Valid Set.univ (splice t u w) := by
  intro p _ q _
  by_cases hp : p ∈ sites t
  · have ha := box_iff.mp (Moves.subset hp)
    rw [splice_in he ha]
    by_cases hq : q ∈ sites t
    · have hb := box_iff.mp (Moves.subset hq)
      rw [splice_in he hb]
      exact hw p ha q hb
    have h := hw p ha _ (project_mem t q)
    rw [he (project_boundary hq)] at h
    rw [splice,ite_eq_right hq,(project_path ha q).1,Int.cast_add]
    linarith only [h,hu (Embed.project t q) (Set.mem_univ _) q (Set.mem_univ _)]
  rw [splice,ite_eq_right hp]
  by_cases hq : q ∈ sites t
  · have hb := box_iff.mp (Moves.subset hq)
    have h := hw _ (project_mem t p) q hb
    rw [he (project_boundary hp)] at h
    rw [splice_in he hb,(project_path hb p).2,Int.cast_add]
    linarith only [h,hu p (Set.mem_univ _) (Embed.project t p) (Set.mem_univ _)]
  rw [splice,ite_eq_right hq]
  exact hu p (Set.mem_univ _) q (Set.mem_univ _)

theorem subsquare_bounds (ha : ∀ p ∈ latticeBox t t, a+p ∈ latticeBox s s) :
    0 ≤ a.1 ∧ a.1+t ≤ s ∧ 0 ≤ a.2 ∧ a.2+t ≤ s := by
  have h₁ := box_membership.mp (ha 0 (box_origin ..))
  have h₂ := box_membership.mp (ha (t,t) (box_membership.mpr (by simp)))
  change 0 ≤ a.1+0 ∧ a.1+0 ≤ s ∧ 0 ≤ a.2+0 ∧ a.2+0 ≤ s at h₁
  omega

private def replaceAt (t : ℕ) (a : Lattice) (u w : Lattice → ℝ) (p : Lattice) :=
  splice t (fun z => u (a+z)) w (p-a)

private theorem replace_out (hp : p-a ∉ sites t) :
    replaceAt t a u w p = u p := by simp [replaceAt,splice,hp]

private theorem grad_out (hp : p ∉ (cells t).image (a+·)) :
    grad (replaceAt t a u w) p = grad u p := by
  have hn : p-a ∉ cells t := fun h => hp (mem_image.mpr ⟨p-a,h,add_sub_cancel _ _⟩)
  simp only [mem_cells,Prod.fst_sub,Prod.snd_sub] at hn
  have H (d : Lattice) (hd : d = 0 ∨ d = ex ∨ d = ey) :
      replaceAt t a u w (p+d) = u (p+d) := by
    apply replace_out
    rcases hd with rfl|rfl|rfl <;> simp [interior,ex,ey] <;> omega
  have h := H 0 (Or.inl rfl)
  rw [add_zero] at h
  simp only [grad,diff,h,H ex (Or.inr (Or.inl rfl)),H ey (Or.inr (Or.inr rfl))]

private theorem grad_in (he : Set.EqOn w (fun p => u (a+p)) (latticeBoundary t t))
    (hp : p ∈ cells t) : grad (replaceAt t a u w) (a+p) = grad w p := by
  have := mem_cells.mp hp
  have H {z} (hz : z ∈ latticeBox t t) : replaceAt t a u w (a+z) = w z := by
    rw [replaceAt,add_sub_cancel_left,splice_in he hz]
  have hx : p+ex ∈ latticeBox t t := by rw [box_membership]; simp [ex]; omega
  have hy : p+ey ∈ latticeBox t t := by rw [box_membership]; simp [ey]; omega
  simp only [grad,diff,add_assoc,H hx,H hy,H (show p ∈ latticeBox t t from
    box_membership.mpr (by omega))]

theorem grad_translate (u : Lattice → ℝ) (a p : Lattice) :
    grad (fun z => u (a+z)) p = grad u (a+p) := by simp only [grad,diff,add_assoc]

theorem NearMax.subsquare (h : NearMax s u E) (hu : Valid Set.univ u)
    (ha : ∀ p ∈ latticeBox t t, a+p ∈ latticeBox s s) :
    NearMax t (fun p => u (a+p)) E := by
  intro w hw he
  have hb := subsquare_bounds ha
  have hv : Valid Set.univ (replaceAt t a u w) := by
    intro p _ q _
    have hi := splice_valid (hu.translated a) hw he (p-a) (Set.mem_univ _) (q-a) (Set.mem_univ _)
    rw [cost_sub_offset] at hi
    exact hi
  have hg : Set.EqOn (replaceAt t a u w) u (latticeBoundary s s) := by
    intro p hp
    apply replace_out
    have := (boundary_iff.mp hp).2
    simp only [interior,Prod.fst_sub,Prod.snd_sub] at *
    omega
  have hs : (cells t).image (a+·) ⊆ cells s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have := mem_cells.mp hq
    simp only [mem_cells,Prod.fst_add,Prod.snd_add]
    omega
  have hh := h _ (hv.box s) hg
  rw [← sub_le_iff_le_add',← sum_sub_distrib,← sum_subset hs,
    sum_image (add_right_injective a).injOn] at hh
  · rw [← sub_le_iff_le_add',← sum_sub_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) hh
    rw [grad_in he hp,grad_translate]
  intro p _ hp
  rw [grad_out hp,sub_self]

end AlternatingHeight.Heat.SmoothGrid
