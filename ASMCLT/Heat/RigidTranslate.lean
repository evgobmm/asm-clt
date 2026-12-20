module

public import ASMCLT.Heat.RigidFlux
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Topology
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
/-! Proportional corrected Hessians give a constant linear relation.
In the gradient frame the two proportionality equations are identities
between exact differentials. Commuting their derivatives forces the
proportionality factor to have both derivatives zero. -/

open Module Filter Set
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective.Rigid

variable {e : Axes} {Ω : Set Point} {F G u v s : Scalar} {z : Point}

theorem ratio_closed (ho : IsOpen Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) (hs : AnalyticOnNhd ℝ s Ω)
    (he : ∀ x ∈ Ω, ∀ i, d e i v x = s x * d e i u x) (hz : z ∈ Ω) :
    det (grad e s z) (grad e u z) = 0 := by
  have hd (i j : Fin 2) : d e i (d e j v) z =
      s z * d e i (d e j u) z + d e j u z * d e i s z := by
    have h1 : d e j v =ᶠ[𝓝 z] fun x => s x * d e j u x :=
      mem_of_superset (ho.mem_nhds hz) fun _ hx => he _ hx j
    rw [d_congr e h1,d_mul e (hs _ hz) (d_analytic e (hu _ hz) j)]
  have h1 := hd 1 0
  rw [d_comm e (hv _ hz),d_comm e (hu _ hz)] at h1
  change d e 0 s z * d e 1 u z - d e 1 s z * d e 0 u z = 0
  linarith only [h1,hd 0 1]

theorem ratio_const (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) {r : ℝ}
    (he : ∀ x ∈ Ω, ∀ i, d e i v x = r * d e i u x) :
    ∃ a : ℝ, ∀ x ∈ Ω, v x = r * u x + a := by
  have h1 : AnalyticOnNhd ℝ (fun x => v x - r * u x) Ω :=
    fun x hx => (hv _ hx).sub (analyticAt_const.mul (hu _ hx))
  obtain ⟨a,ha⟩ := const_of_d e ho hc h1 (fun x hx i => by
    rw [d_minus e (hv _ hx) (analyticAt_const.fun_mul (hu _ hx)),d_const_mul e (hu _ hx),
      he x hx,sub_self])
  exact ⟨a,fun x hx => by linarith only [show v x - r*u x = a from ha x hx]⟩

def AffineRelation (Ω : Set Point) (F G u v : Scalar) (r : ℝ) :=
  ∃ a b c : ℝ, ∀ x ∈ Ω, v x = r*u x + a*F x + b*G x + c

namespace Frame

variable (h : Frame e Ω F G)

include h

theorem ratio_d (hz : z ∈ Ω) {r : ℝ}
    (hp : ∀ i j, jet e F G v z i j = r * jet e F G u z i j) (i : Fin 2) :
    d e i (first e F G v) z = r * d e i (first e F G u) z ∧
    d e i (second e F G v) z = r * d e i (second e F G u) z := by
  apply And.imp sub_eq_zero.mp sub_eq_zero.mp
  apply independent (h.rank _ hz)
  intro j
  have he := hp i j
  simp only [jet,d] at he ⊢
  linear_combination he

omit h in
theorem det_jet (u : Scalar) (z : Point) :
    basisMat (jet e F G u z) =
      det (grad e (first e F G u) z) (grad e (second e F G u) z) *
        det (grad e F z) (grad e G z) :=
  det_prod (grad e F z) (grad e G z) (grad e (first e F G u) z) (grad e (second e F G u) z)

theorem ratio (hc : IsPreconnected Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) (hs : AnalyticOnNhd ℝ s Ω)
    (hn : ∀ x ∈ Ω, basisMat (jet e F G u x) ≠ 0)
    (hp : ∀ x ∈ Ω, ∀ i j, jet e F G v x i j = s x * jet e F G u x i j) :
    ∃ r, ∀ x ∈ Ω, s x = r := by
  apply const_of_d e h.isOpen hc hs
  intro x hx i
  have h1 := ratio_closed (z := x) h.isOpen (h.fst hu) (h.fst hv) hs
    (fun x hx i => (h.ratio_d hx (hp x hx) i).1)
  have h2 := ratio_closed (z := x) h.isOpen (h.snd hu) (h.snd hv) hs
    (fun x hx i => (h.ratio_d hx (hp x hx) i).2)
  have h0 := hn x hx
  rw [det_jet] at h0
  exact congrFun (parallel_zero (left_ne_zero_of_mul h0) (h1 hx) (h2 hx)) i

theorem affine (hc : IsPreconnected Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) {r : ℝ}
    (hp : ∀ x ∈ Ω, ∀ i j, jet e F G v x i j = r * jet e F G u x i j) :
    AffineRelation Ω F G u v r := by
  obtain ⟨a,ha⟩ := ratio_const h.isOpen hc (h.fst hu) (h.fst hv)
    (fun x hx i => (h.ratio_d hx (hp x hx) i).1)
  obtain ⟨b,hb⟩ := ratio_const h.isOpen hc (h.snd hu) (h.snd hv)
    (fun x hx i => (h.ratio_d hx (hp x hx) i).2)
  let w := fun x => r * u x + a * F x + b * G x
  have hw : AnalyticOnNhd ℝ w Ω := fun x hx =>
    ((analyticAt_const.mul (hu x hx)).add (analyticAt_const.mul (h.left x hx))).add
      (analyticAt_const.mul (h.right x hx))
  have hd (x : Point) (hx : x ∈ Ω) (i : Fin 2) : d e i v x = 1 * d e i w x := by
    have hx₁ : AnalyticAt ℝ (fun z => r * u z) x := analyticAt_const.mul (hu x hx)
    have hx₂ : AnalyticAt ℝ (fun z => a * F z) x := analyticAt_const.mul (h.left x hx)
    have hx₃ : AnalyticAt ℝ (fun z => b * G z) x := analyticAt_const.mul (h.right x hx)
    unfold w
    rw [d_plus e (hx₁.fun_add hx₂) hx₃,d_plus e hx₁ hx₂,d_const_mul e (hu _ hx),
      d_const_mul e (h.left _ hx),d_const_mul e (h.right _ hx),
      h.expand hx v,h.expand hx u,ha x hx,hb x hx]
    ring
  obtain ⟨c,hc'⟩ := ratio_const h.isOpen hc hw hv hd
  exact ⟨a,b,c,fun x hx => by simpa only [w,one_mul] using hc' x hx⟩

end Frame
end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Classical Topology
namespace AlternatingHeight.Heat.Effective.Rigid

section
/-! The planar zero set lemma by slicing a rectangle twice. The
analytic function is only defined on the open region. -/

variable {Ω : Set Point} {f : Scalar}

theorem ae_local {p : Point → Prop}
    (h : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∀ᵐ y, y ∈ U → p y) :
    ∀ᵐ x, x ∈ Ω → p x := by
  choose V hV he using h
  obtain ⟨s,hs,hs'⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_nhds_subcover' V hV
  have := hs.to_subtype
  have h1 : ∀ᵐ y, ∀ i : s, y ∈ V i.val i.val.property → p y :=
    ae_all_iff.mpr fun i => he _ _
  filter_upwards [h1] with y hy hy'
  obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp (hs' hy')
  exact hy ⟨i,hi⟩ hv

theorem ae_ne_line {g : ℝ → ℝ} {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hg : AnalyticOnNhd ℝ g I) {x : ℝ} (hx : x ∈ I) (h : g x ≠ 0) :
    ∀ᵐ y, y ∈ I → g y ≠ 0 := by
  apply (ae_restrict_iff' ho.measurableSet).mp
  exact ae_restrict_le_codiscreteWithin ho.measurableSet
    ((hg.eqOn_zero_or_eventually_ne_zero_of_preconnected hc).resolve_left fun he => h (he hx))

theorem ae_ne_rect {I J : Set ℝ}
    (hi : IsOpen I) (hj : IsOpen J) (ci : IsPreconnected I) (cj : IsPreconnected J)
    (hf : AnalyticOnNhd ℝ f (I ×ˢ J)) {z : Point} (hz : z ∈ I ×ˢ J) (h : f z ≠ 0) :
    ∀ᵐ x, x ∈ I ×ˢ J → f x ≠ 0 := by
  have hm : MeasurableSet {x | x ∈ I ×ˢ J → f x ≠ 0} := by
    have h1 := (hi.prod hj).measurableSet.compl
    have h2 := (hf.continuousOn.isOpen_inter_preimage (hi.prod hj)
      (isClosed_singleton (X := ℝ) (x := 0)).isOpen_compl).measurableSet
    convert h1.union h2 using 1
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_inter_iff,mem_preimage,mem_singleton_iff]
    tauto
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  have h1 : AnalyticOnNhd ℝ (fun x => f (x,z.2)) I :=
    fun x hx => (hf (x,z.2) ⟨hx,hz.2⟩).comp (f := fun t => (t,z.2)) (analyticAt_id.prod analyticAt_const)
  filter_upwards [ae_ne_line hi ci h1 hz.1 h] with x hx
  by_cases hix : x ∈ I
  · have h2 : AnalyticOnNhd ℝ (fun y => f (x,y)) J :=
      fun y hy => (hf (x,y) ⟨hix,hy⟩).comp (analyticAt_const.prod analyticAt_id)
    exact (ae_ne_line hj cj h2 hz.2 (hx hix)).mono fun _ hy hxy => hy hxy.2
  exact Eventually.of_forall fun _ hxy => (hix hxy.1).elim

theorem ae_ne (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (hn : ∀ x ∈ Ω, ∀ r > (0 : ℝ), ball x r ⊆ Ω → ∃ z ∈ ball x r, f z ≠ 0) :
    ∀ᵐ x, x ∈ Ω → f x ≠ 0 := by
  apply ae_local
  intro x hx
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp ho _ hx
  obtain ⟨z,hz,h⟩ := hn x hx r hr hs
  refine ⟨ball x r,ball_mem_nhds _ hr,?_⟩
  rw [← show ball x.1 r ×ˢ ball x.2 r = ball x r from ball_prod_same _ _ _] at hs hz ⊢
  exact ae_ne_rect isOpen_ball isOpen_ball (convex_ball _ _).isPreconnected
    (convex_ball _ _).isPreconnected (hf.mono hs) hz h
end

section
/-! Independence of the five solutions gives two independent
second-order equations at almost every point. The result is local
on the domain of the five functions. -/

variable {e : Axes} {Ω Λ : Set Point} {F G u v : Scalar} {M : Point → Mat}

structure Free (Ω : Set Point) (F G u v : Scalar) : Prop where
  first : ¬ AffineRelation Ω F G u u 0
  last : ∀ r, ¬ AffineRelation Ω F G u v r

theorem AffineRelation.extend {r : ℝ} (h : AffineRelation Λ F G u v r)
    (hc : IsPreconnected Ω) (hs : Λ ⊆ Ω) (ho : IsOpen Λ) (hn : Λ.Nonempty)
    (hf : AnalyticOnNhd ℝ F Ω) (hg : AnalyticOnNhd ℝ G Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) :
    AffineRelation Ω F G u v r := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨a,b,c,h1⟩ := h
  have ha : AnalyticOnNhd ℝ (fun x => r*u x + a*F x + b*G x + c) Ω :=
    fun x hx => (((analyticAt_const.mul (hu x hx)).add (analyticAt_const.mul (hf x hx))).add
      (analyticAt_const.mul (hg x hx))).add analyticAt_const
  exact ⟨a,b,c,fun _ hx => hv.eqOn_of_preconnected_of_eventuallyEq ha hc (hs hz)
    (mem_of_superset (ho.mem_nhds hz) h1) hx⟩

theorem Free.restrict (h : Free Ω F G u v) (hc : IsPreconnected Ω)
    (hs : Λ ⊆ Ω) (ho : IsOpen Λ) (hn : Λ.Nonempty)
    (hf : AnalyticOnNhd ℝ F Ω) (hg : AnalyticOnNhd ℝ G Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) :
    Free Λ F G u v :=
  ⟨fun h1 => h.first (h1.extend hc hs ho hn hf hg hu hu),
   fun r h1 => h.last r (h1.extend hc hs ho hn hf hg hu hv)⟩

def norm2 (a : Vec) := a 0 ^ 2 + a 1 ^ 2
def quotient (a b : Vec) := (a 0 * b 0 + a 1 * b 1) / norm2 a

theorem norm2_pos {a : Vec} : 0 < norm2 a ↔ a 0 ≠ 0 ∨ a 1 ≠ 0 := by
  constructor
  · contrapose!
    rintro ⟨h,k⟩
    simp [norm2,h,k]
  rintro (h | h)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem quotient_eq {a b : Vec} (ha : 0 < norm2 a) (hh : det a b = 0) :
    b 0 = quotient a b * a 0 ∧ b 1 = quotient a b * a 1 := by
  unfold quotient
  have hn := ha.ne'
  unfold det at hh
  constructor
  · field_simp
    unfold norm2
    linear_combination -a 1 * hh
  field_simp
  unfold norm2
  linear_combination a 0 * hh

def minor (e : Axes) (F G u v : Scalar) (x : Point) :=
  det (jet e F G u x 0) (jet e F G v x 0)

namespace Frame
variable (h : Frame e Ω F G) (hc : IsPreconnected Ω) (hu : AnalyticOnNhd ℝ u Ω)
    (hv : AnalyticOnNhd ℝ v Ω) (hi : Free Ω F G u v)
    (hm : ∀ x ∈ Ω, Pos (M x)) (ht : ∀ x ∈ Ω, tr (M x) (jet e F G u x) = 0)
    (hs : ∀ x ∈ Ω, tr (M x) (jet e F G v x) = 0)

include h hc hu hi hm ht

theorem first_nonzero : ∃ x ∈ Ω, 0 < norm2 (jet e F G u x 0) := by
  by_contra! hz
  apply hi.first
  apply h.affine hc hu hu
  intro x hx i j
  have h1 := norm2_pos.not.mp (not_lt.mpr (hz x hx))
  push Not at h1
  rw [(hm x hx).zero (h.sym hu hx) (ht x hx) h1.1 h1.2]
  simp

include hv hs

theorem minor_nonzero : ∃ x ∈ Ω, minor e F G u v x ≠ 0 := by
  by_contra! hz
  obtain ⟨x,hx,hx'⟩ := h.first_nonzero hc hu hi hm ht
  let H := jet e F G u
  let J := jet e F G v
  have hg : AnalyticOnNhd ℝ (fun z => norm2 (H z 0)) Ω :=
    fun z hi => ((h.analytic hu 0 0 _ hi).pow 2).add ((h.analytic hu 0 1 _ hi).pow 2)
  have hb := inter_mem (h.isOpen.mem_nhds hx)
    ((hg x hx).continuousAt.eventually (lt_mem_nhds hx'))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hb
  let S := ball x r
  have hS : S ⊆ Ω := fun _ hz => (hr' hz).1
  have hpos (z) (h : z ∈ S) : 0 < norm2 (H z 0) := (hr' h).2
  let s := fun z => quotient (H z 0) (J z 0)
  have hq : AnalyticOnNhd ℝ s S := by
    intro z hsz
    have hz' := hS hsz
    exact (((h.analytic hu 0 0 _ hz').mul (h.analytic hv 0 0 _ hz')).add
      ((h.analytic hu 0 1 _ hz').mul (h.analytic hv 0 1 _ hz'))).div
      (hg _ hz') (hpos _ hsz).ne'
  have he (z) (h₁ : z ∈ S) : ∀ i j, J z i j = s z * H z i j := by
    have h₂ := hS h₁
    obtain ⟨h0,h1⟩ := quotient_eq (hpos _ h₁) (hz z h₂)
    exact (hm _ h₂).proportional (h.sym hu h₂) (h.sym hv h₂) (ht _ h₂) (hs _ h₂) h0 h1
  have hn (z) (h₁ : z ∈ S) : basisMat (H z) ≠ 0 :=
    (hm _ (hS h₁)).invertible (h.sym hu (hS h₁)) (ht _ (hS h₁)) (norm2_pos.mp (hpos _ h₁))
  have hf := h.mono isOpen_ball hS
  have hc' : IsPreconnected S := (convex_ball x r).isPreconnected
  obtain ⟨t,ht'⟩ := hf.ratio hc' (hu.mono hS) (hv.mono hS) hq hn he
  apply (hi.restrict hc hS isOpen_ball ⟨x,mem_ball_self hr⟩ h.left h.right hu hv).last t
  apply hf.affine hc' (hu.mono hS) (hv.mono hS)
  intro z h₁
  rw [← ht' z h₁]
  exact he _ h₁

theorem minor_ae : ∀ᵐ x, x ∈ Ω → minor e F G u v x ≠ 0 := by
  have ha : AnalyticOnNhd ℝ (minor e F G u v) Ω := fun x hx =>
    ((h.analytic hu 0 0 x hx).mul (h.analytic hv 0 1 x hx)).sub
      ((h.analytic hu 0 1 x hx).mul (h.analytic hv 0 0 x hx))
  apply ae_ne h.isOpen ha
  intro x hx r hr hS
  exact (h.mono isOpen_ball hS).minor_nonzero (convex_ball x r).isPreconnected
    (hu.mono hS) (hv.mono hS)
    (hi.restrict hc hS isOpen_ball ⟨x,mem_ball_self hr⟩ h.left h.right hu hv)
    (fun z hz => hm z (hS hz)) (fun z hz => ht z (hS hz)) (fun z hz => hs z (hS hz))

end Frame
end

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! Divergence-free fluxes determine the trace equations for the
corrected Hessians. This identifies the matrix up to a measurable
factor, without differentiating any rough coefficient. -/

open Filter Finset MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective.Rigid

def flux (e : Axes) (A : Tensor) (u : Scalar) : Vector :=
  fun z i => A z i 0 * d e 0 u z + A z i 1 * d e 1 u z

abbrev Solution (e : Axes) (Ω : Set Point) (A : Tensor) (u : Scalar) :=
  Harmonic e volume Ω A (grad e u)

structure WeakMatrix (Ω : Set Point) (A : Tensor) : Prop where
  symm : ∀ᵐ z, z ∈ Ω → Sym (A z)
  loc : ∀ i j, LocallyIntegrableOn (fun z => A z i j) Ω

structure Model (Ω : Set Point) (M : Tensor) : Prop where
  analytic : ∀ i j, AnalyticOnNhd ℝ (fun z => M z i j) Ω
  pos : ∀ z ∈ Ω, Pos (M z)

structure Coordinates (e : Axes) (Ω : Set Point) (A : Tensor) (F G : Scalar) : Prop where
  left : Solution e Ω A F
  right : Solution e Ω A G

def scale (M N : Tensor) (z : Point) := N z 1 1 / M z 1 1

variable {Ω Λ : Set Point} {M N : Tensor} {F G u v : Scalar} {e : Axes}

theorem Model.weak (h : Model Ω M) (ho : IsOpen Ω) : WeakMatrix Ω M :=
  ⟨Eventually.of_forall fun _ hz => (h.pos _ hz).symm,
   fun i j => (h.analytic i j).continuousOn.locallyIntegrableOn ho.measurableSet⟩

theorem WeakMatrix.mono (h : WeakMatrix Ω M) (hs : Λ ⊆ Ω) : WeakMatrix Λ M :=
  ⟨h.symm.mono fun _ hi hx => hi (hs hx), fun i j => (h.loc i j).mono_set hs⟩

theorem Model.mono (h : Model Ω M) (hs : Λ ⊆ Ω) : Model Λ M :=
  ⟨fun i j => (h.analytic i j).mono hs, fun z hx => h.pos z (hs hx)⟩

theorem Coordinates.mono (h : Coordinates e Ω M F G) (hs : Λ ⊆ Ω) :
    Coordinates e Λ M F G :=
  ⟨fun _ hφ => h.left _ (hφ.mono hs),fun _ hφ => h.right _ (hφ.mono hs)⟩

theorem flux_free (h : Solution e Ω M u) : DivFree e Ω (flux e M u) := by
  intro φ hφ
  rw [← h _ hφ]
  apply integral_congr_ae
  filter_upwards with z
  simp only [action,flux,d,dot,Fin.sum_univ_two]
  ring

theorem WeakMatrix.flux (h : WeakMatrix Ω M) (ho : IsOpen Ω)
    (hu : AnalyticOnNhd ℝ u Ω) : Local Ω (flux e M u) := by
  have hd (j : Fin 2) : ContinuousOn (d e j u) Ω :=
    (show AnalyticOnNhd ℝ (d e j u) Ω from fun _ hx => d_analytic e (hu _ hx) j).continuousOn
  exact fun i => ((h.loc i 0).mul_continuousOn (hd 0) ho.isLocallyClosed).add
    ((h.loc i 1).mul_continuousOn (hd 1) ho.isLocallyClosed)

theorem Model.flux (h : Model Ω M) (hu : AnalyticOnNhd ℝ u Ω) (i : Fin 2) :
    AnalyticOnNhd ℝ (fun z => flux e M u z i) Ω := by
  intro z hz
  exact ((h.analytic i 0 z hz).mul (d_analytic e (hu z hz) 0)).add
    ((h.analytic i 1 z hz).mul (d_analytic e (hu z hz) 1))

theorem Frame.tr_ae (h : Frame e Ω F G) (hw : WeakMatrix Ω M)
    (hc : Coordinates e Ω M F G) (hu : AnalyticOnNhd ℝ u Ω) (hf : Solution e Ω M u) :
    ∀ᵐ z, z ∈ Ω → tr (M z) (jet e F G u z) = 0 := by
  have he : ∀ᵐ z, z ∈ Ω → ∀ i, flux e M u z i =
      combine (flux e M F) (flux e M G) (first e F G u) (second e F G u) z i := by
    filter_upwards with z hz i
    simp only [flux,combine,h.expand hz u]
    ring
  have h1 := combination_zero (hw.flux h.isOpen h.left) (hw.flux h.isOpen h.right)
    (flux_free hc.left) (flux_free hc.right) (flux_free hf) h.isOpen (h.fst hu) (h.snd hu) he
  filter_upwards [h1] with z hz hΩ
  rw [← hz hΩ]
  simp only [tr,Fin.sum_univ_two,jet,action,flux]
  ring

theorem Frame.tr_model (h : Frame e Ω F G) (hw : Model Ω M)
    (hc : Coordinates e Ω M F G) (hu : AnalyticOnNhd ℝ u Ω) (hf : Solution e Ω M u) :
    ∀ z ∈ Ω, tr (M z) (jet e F G u z) = 0 := by
  have ht : ContinuousOn (fun z => tr (M z) (jet e F G u z)) Ω :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hw.analytic i j).continuousOn.mul (h.analytic hu i j).continuousOn
  have he : (fun z => tr (M z) (jet e F G u z)) =ᵐ[volume.restrict Ω] (fun _ => 0) :=
    (ae_restrict_iff' h.isOpen.measurableSet).mpr (h.tr_ae (hw.weak h.isOpen) hc hu hf)
  exact fun _ hx => Measure.eqOn_open_of_ae_eq he h.isOpen ht continuousOn_const hx

theorem Frame.scalar (h : Frame e Ω F G) (hc : IsPreconnected Ω)
    (hm : Model Ω M) (hn : WeakMatrix Ω N)
    (hM : Coordinates e Ω M F G) (hN : Coordinates e Ω N F G)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) (hi : Free Ω F G u v)
    (hum : Solution e Ω M u) (hun : Solution e Ω N u)
    (hvm : Solution e Ω M v) (hvn : Solution e Ω N v) :
    ∀ᵐ z, z ∈ Ω → ∀ i j, N z i j = scale M N z * M z i j := by
  have ht := h.tr_model hm hM hu hum
  have hs := h.tr_model hm hM hv hvm
  filter_upwards [h.minor_ae hc hu hv hi hm.pos ht hs,h.tr_ae hn hN hu hun,
    h.tr_ae hn hN hv hvn,hn.symm] with z hd h1 h2 hw hz
  exact matrix_ratio (hm.pos _ hz) (hw hz) (h.sym hu hz) (h.sym hv hz)
    (ht _ hz) (hs _ hz) (h1 hz) (h2 hz) (hd hz)

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! The two fluxes of the smooth model form a frame as well.
Expanding a constant vector in this second frame shows that the
measurable ratio has zero distributional derivative. -/

open Finset Filter Set MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective.Rigid

variable {Ω : Set Point} {e : Axes} {F G t : Scalar} {X Y X' Y' : Vector} {M N : Tensor}

def direction (e : Axes) (w : Point) : Vec := fun i => e.repr w i

theorem action_direction (e : Axes) (w : Point) (φ : Scalar) (z : Point) :
    action e (fun _ => direction e w) φ z = fderiv ℝ φ z w := by
  have he := congrArg (fderiv ℝ φ z) (e.sum_repr w)
  simpa only [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,action,d,grad,direction,
    mul_comm] using he

theorem constant_free (e : Axes) (Ω : Set Point) (w : Point) :
    DivFree e Ω (fun _ => direction e w) := by
  intro φ hφ
  simp only [action_direction]
  have hi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  have hj := ((hφ.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := w))).integrable_of_hasCompactSupport
      (μ := volume) (hφ.2.1.fderiv_apply ℝ w)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := w) (f := fun _ => (1:ℝ)) (g := φ)
    (by simp) (by simpa using hj) (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hφ.1.differentiable (by simp) _)
  simpa using h

def WeakConst (Ω : Set Point) (t : Scalar) :=
  ∀ φ, Test Ω φ → ∀ w : Point, (∫ z, fderiv ℝ φ z w * t z) = 0

theorem frame_const (ho : IsOpen Ω) (hx : ∀ i, AnalyticOnNhd ℝ (fun z => X z i) Ω)
    (hy : ∀ i, AnalyticOnNhd ℝ (fun z => Y z i) Ω) (hd : ∀ z ∈ Ω, det (X z) (Y z) ≠ 0)
    (hx' : Local Ω X') (hy' : Local Ω Y')
    (hX : DivFree e Ω X) (hY : DivFree e Ω Y) (hX' : DivFree e Ω X') (hY' : DivFree e Ω Y')
    (h1 : ∀ᵐ z, z ∈ Ω → ∀ i, X' z i = t z * X z i)
    (h2 : ∀ᵐ z, z ∈ Ω → ∀ i, Y' z i = t z * Y z i) :
    WeakConst Ω t := by
  intro φ hφ w
  let r := direction e w
  let u := fun z => det r (Y z) / det (X z) (Y z)
  let v := fun z => det (X z) r / det (X z) (Y z)
  have ha (z) (hz : z ∈ Ω) : AnalyticAt ℝ (fun z => det (X z) (Y z)) z :=
    ((hx 0 z hz).mul (hy 1 z hz)).sub ((hx 1 z hz).mul (hy 0 z hz))
  have hu : AnalyticOnNhd ℝ u Ω := fun z hz =>
    ((analyticAt_const.mul (hy 1 z hz)).sub (analyticAt_const.mul (hy 0 z hz))).div
      (ha z hz) (hd z hz)
  have hv : AnalyticOnNhd ℝ v Ω := fun z hz =>
    (((hx 0 z hz).mul analyticAt_const).sub ((hx 1 z hz).mul analyticAt_const)).div
      (ha z hz) (hd z hz)
  have hX₁ : Local Ω X := fun i => (hx i).continuousOn.locallyIntegrableOn ho.measurableSet
  have hY₁ : Local Ω Y := fun i => (hy i).continuousOn.locallyIntegrableOn ho.measurableSet
  have he (z) (hz : z ∈ Ω) (i) : r i = combine X Y u v z i := decompose (hd z hz) r i
  have hz := combination_zero hX₁ hY₁ hX hY (constant_free e Ω w) ho hu hv
    (Eventually.of_forall he)
  let Z : Vector := fun z i => t z * r i
  have he' : ∀ᵐ z, z ∈ Ω → ∀ i, Z z i = combine X' Y' u v z i := by
    filter_upwards [h1,h2] with z h₁ h₂ hzi i
    rw [show Z z i = t z * r i from rfl,he _ hzi]
    simp only [combine,h₁ hzi,h₂ hzi]
    ring
  have hf := parts hx' hy' hX' hY' ho hu hv hφ he'
  have h0 : (∫ z, φ z * (action e X' u z + action e Y' v z)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h1,h2,hz] with z h₁ h₂ h₃
    by_cases hzi : z ∈ Ω
    · have h := h₃ hzi
      simp only [Pi.zero_apply,action,h₁ hzi,h₂ hzi] at h ⊢
      linear_combination φ z * t z * h
    simp [hφ.out hzi]
  rw [h0,neg_zero] at hf
  apply Eq.trans _ hf
  apply integral_congr_ae
  filter_upwards with z
  rw [← action_direction e w]
  unfold Z r action
  ring

theorem Frame.scale_const (h : Frame e Ω F G) (hm : Model Ω M) (hn : WeakMatrix Ω N)
    (hM : Coordinates e Ω M F G) (hN : Coordinates e Ω N F G)
    (he : ∀ᵐ z, z ∈ Ω → ∀ i j, N z i j = scale M N z * M z i j) :
    WeakConst Ω (scale M N) := by
  have hd (z) (hz : z ∈ Ω) : det (flux e M F z) (flux e M G z) ≠ 0 := by
    have h1 : det (flux e M F z) (flux e M G z) =
        basisMat (M z) * det (grad e F z) (grad e G z) := by
      simp only [flux,basisMat,det,d]
      ring
    rw [h1]
    exact mul_ne_zero (hm.pos _ hz).det_pos.ne' (h.rank _ hz)
  have hx (u : Scalar) : ∀ᵐ z, z ∈ Ω → ∀ i, flux e N u z i = scale M N z * flux e M u z i := by
    filter_upwards [he] with z hz hi i
    simp only [flux,hz hi]
    ring
  exact frame_const h.isOpen (hm.flux h.left) (hm.flux h.right) hd
    (hn.flux h.isOpen h.left) (hn.flux h.isOpen h.right)
    (flux_free hM.left) (flux_free hM.right) (flux_free hN.left) (flux_free hN.right)
    (hx F) (hx G)

theorem scale_local (ho : IsOpen Ω) (hm : Model Ω M) (hn : WeakMatrix Ω N) :
    LocallyIntegrableOn (scale M N) Ω := by
  have h : ContinuousOn (fun z => (M z 1 1)⁻¹) Ω :=
    (hm.analytic 1 1).continuousOn.inv₀ (fun _ hz => (hm.pos _ hz).snd.ne')
  unfold scale
  simp only [div_eq_mul_inv]
  exact (hn.loc 1 1).mul_continuousOn h ho.isLocallyClosed

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! Passage to activity ratios. The reference operator transforms
by the square of the denominator. Rank of the two ratio gradients
is equivalent to nonvanishing of a three-by-three first-jet minor. -/

open Filter Set MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective.Rigid

variable {e : Axes} {Ω : Set Point} {M N : Tensor} {m F G f u v : Scalar} {z : Point}

def weighted (m : Scalar) (M : Tensor) : Tensor := fun x i j => m x ^ 2 * M x i j

theorem Model.weighted (h : Model Ω M) (hm : AnalyticOnNhd ℝ m Ω)
    (hp : ∀ x ∈ Ω, 0 < m x) : Model Ω (weighted m M) := by
  refine ⟨fun i j x hx => ((hm x hx).pow 2).mul (h.analytic i j _ hx),?_⟩
  intro x hx
  have hp' := (hp _ hx)
  have hM := h.pos _ hx
  refine ⟨congrArg (m x ^ 2 * ·) hM.symm,mul_pos (by positivity) hM.fst,
    mul_pos (by positivity) hM.snd,?_⟩
  have he : basisMat (Rigid.weighted m M x) = m x ^ 4 * basisMat (M x) := by
    unfold basisMat det Rigid.weighted
    ring
  rw [he]
  exact mul_pos (by positivity) hM.det_pos

theorem quotient_d (e : Axes) (hm : AnalyticAt ℝ m z) (hf : AnalyticAt ℝ f z)
    (hp : m z ≠ 0) (i : Fin 2) :
    m z ^ 2 * d e i (f/m) z = m z * d e i f z - f z * d e i m z := by
  have he : f =ᶠ[𝓝 z] fun x => (f/m) x * m x := by
    filter_upwards [hm.continuousAt.eventually_ne hp] with x hx
    exact (div_mul_cancel₀ _ hx).symm
  rw [d_congr e he,d_mul e (hf.div hm hp) hm,Pi.div_apply]
  field_simp
  ring

theorem solution_of_flux (h : DivFree e Ω (flux e M f)) : Solution e Ω M f := by
  intro φ hφ
  rw [← h _ hφ]
  apply integral_congr_ae
  filter_upwards with x
  simp only [action,flux,d,dot,Fin.sum_univ_two]
  ring

theorem ratio_solution (ho : IsOpen Ω) (h : Model Ω M)
    (hm : AnalyticOnNhd ℝ m Ω) (hp : ∀ x ∈ Ω, 0 < m x)
    (hf : AnalyticOnNhd ℝ f Ω) (h₁ : Solution e Ω M m) (h₂ : Solution e Ω M f) :
    Solution e Ω (weighted m M) (f/m) := by
  apply solution_of_flux
  intro φ hφ
  let g := fun x => (-1:ℝ) * f x
  have hg : AnalyticOnNhd ℝ g Ω := fun x hx => analyticAt_const.mul (hf _ hx)
  have he : ∀ᵐ z, z ∈ Ω → ∀ i, flux e (weighted m M) (f/m) z i =
      combine (flux e M f) (flux e M m) m g z i := by
    filter_upwards with z hz i
    simp only [flux,combine,g,weighted]
    have hq := quotient_d e (hm _ hz) (hf _ hz) (hp _ hz).ne'
    linear_combination M z i 0 * hq 0 + M z i 1 * hq 1
  have hw := h.weak ho
  rw [parts (hw.flux ho hf) (hw.flux ho hm) (flux_free h₂) (flux_free h₁) ho hm hg hφ he,
    neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : z ∈ Ω
  · have hM : M z 1 0 = M z 0 1 := (h.pos _ hz).symm
    simp only [action,flux,g,d_const_mul e (hf _ hz),hM,Pi.zero_apply]
    ring
  simp [hφ.out hz]

def firstJet (e : Axes) (m F G : Scalar) (x : Point) :=
  m x * det (grad e F x) (grad e G x) - F x * det (grad e m x) (grad e G x) +
    G x * det (grad e m x) (grad e F x)

theorem firstJet_ratio (hm : AnalyticAt ℝ m z) (hp : 0 < m z)
    (hf : AnalyticAt ℝ F z) (hg : AnalyticAt ℝ G z) :
    m z ^ 3 * det (grad e (F/m) z) (grad e (G/m) z) = firstJet e m F G z := by
  apply mul_left_cancel₀ hp.ne'
  have h1 (i) : m z ^ 2 * grad e (F/m) z i =
      m z * grad e F z i - F z * grad e m z i := quotient_d e hm hf hp.ne' i
  have h2 (i) : m z ^ 2 * grad e (G/m) z i =
      m z * grad e G z i - G z * grad e m z i := quotient_d e hm hg hp.ne' i
  have hd (i j) : m z * (m z ^ 3 * (grad e (F/m) z i * grad e (G/m) z j)) =
      (m z ^ 2 * grad e (F/m) z i) * (m z ^ 2 * grad e (G/m) z j) := by ring
  rw [det,mul_sub,mul_sub,hd,hd,h1,h1,h2,h2,firstJet]
  unfold det
  ring

theorem frame_of_jet (ho : IsOpen Ω) (hm : AnalyticOnNhd ℝ m Ω)
    (hp : ∀ x ∈ Ω, 0 < m x) (hf : AnalyticOnNhd ℝ F Ω) (hg : AnalyticOnNhd ℝ G Ω)
    (hj : ∀ x ∈ Ω, firstJet e m F G x ≠ 0) : Frame e Ω (F/m) (G/m) := by
  refine ⟨ho,fun _ hx => (hf _ hx).div (hm _ hx) (hp _ hx).ne',
    fun _ hx => (hg _ hx).div (hm _ hx) (hp _ hx).ne',?_⟩
  intro z hz
  have h1 := hj z hz
  rw [← firstJet_ratio (hm z hz) (hp z hz) (hf z hz) (hg z hz)] at h1
  exact right_ne_zero_of_mul h1

def FreeRatios (Ω : Set Point) (m F G u v : Scalar) :=
  (∀ a b c : ℝ, ¬ ∀ x ∈ Ω, u x = a*F x + b*G x + c*m x) ∧
    ∀ r a b c : ℝ, ¬ ∀ x ∈ Ω, v x = r*u x + a*F x + b*G x + c*m x

theorem Free.ratio (h : FreeRatios Ω m F G u v) (hp : ∀ x ∈ Ω, 0 < m x) :
    Free Ω (F/m) (G/m) (u/m) (v/m) := by
  constructor
  · rintro ⟨a,b,c,h1⟩
    apply h.1 a b c
    intro x hx
    have he := h1 x hx
    simp only [Pi.div_apply,zero_mul,zero_add] at he
    have h0 := hp x hx
    field_simp at he
    linarith only [he]
  rintro r ⟨a,b,c,h1⟩
  apply h.2 r a b c
  intro x hx
  have he := h1 x hx
  simp only [Pi.div_apply] at he
  have h0 := hp x hx
  field_simp at he
  linarith only [he]

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! Testing a weakly constant function against translated test
functions gives an ordinary constant function of the translation.
On a small ball this gives translation invariance almost everywhere. -/

open Filter Set MeasureTheory Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective.Rigid

variable {z : Point} {r : ℝ} {φ g : Scalar}

def average (g φ : Scalar) (a : Point) := ∫ y, g y * φ (y+a)

theorem average_deriv {Ω : Set Point} (hg : Integrable g) (hf : Test Ω φ) (a : Point) :
    DifferentiableAt ℝ (average g φ) a ∧ ∀ w, fderiv ℝ (average g φ) a w =
      ∫ y, g y * fderiv ℝ φ (y+a) w := by
  obtain ⟨C,hC⟩ := hf.regular
  let F := fun a y : Point => g y * φ (y+a)
  let D := fun a y : Point => g y • fderiv ℝ φ (y+a)
  have hφ := hf.1.continuous
  have hi (a : Point) : Integrable (F a) := by
    obtain ⟨M,hM⟩ := hφ.bounded_above_of_compact_support hf.2.1
    apply (hg.norm.mul_const M).mono'
    · exact hg.aestronglyMeasurable.mul (hφ.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    filter_upwards with y
    rw [show F a y = g y * φ (y+a) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hb (y a : Point) : ‖D a y‖ ≤ ‖g y‖ * C := by
    rw [show D a y = g y • fderiv ℝ φ (y+a) from rfl,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC.bound _) (norm_nonneg _)
  have hj : Integrable (D a) := (hg.norm.mul_const C).mono'
    (hg.aestronglyMeasurable.smul
      ((hf.1.continuous_fderiv (by simp)).comp
        (continuous_id.add continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun y => hb y a)
  have h1 : HasFDerivAt (average g φ) (∫ y, D a y) a := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      (s := univ) univ_mem (Eventually.of_forall fun b => (hi b).aestronglyMeasurable)
      (hi a) hj.aestronglyMeasurable ?_ (hg.norm.mul_const C) ?_
    · exact Eventually.of_forall fun y b _ => hb y b
    filter_upwards with y b _
    exact ((hasFDerivAt_comp_add_left y).mpr
      ((hf.1.differentiable (by simp) (y+b)).hasFDerivAt)).const_mul (g y)
  exact ⟨h1.differentiableAt,fun w => by
    rw [h1.fderiv,ContinuousLinearMap.integral_apply hj]; rfl⟩

theorem translated_test (hφ : Test (ball z r) φ) {a : Point} (ha : a ∈ ball 0 (2*r)) :
    Test (ball z (3*r)) (fun x => φ (x+a)) := by
  have hs : tsupport (fun x => φ (x+a)) ⊆ (fun x => x+a) ⁻¹' tsupport φ :=
    closure_minimal (fun _ hx => subset_tsupport φ hx)
      ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))
  have he : tsupport (fun x => φ (x+a)) ⊆ ball z (3*r) := by
    intro x hx
    have h1 : dist (x+a) z < r := hφ.2.2 (hs hx)
    have h2 : dist x (x+a) < 2*r := by simpa [mem_ball,dist_eq_norm] using ha
    exact (dist_triangle x (x+a) z).trans_lt (by linarith)
  exact ⟨hφ.1.comp (contDiff_id.add contDiff_const),
    (isCompact_closedBall z (3*r)).of_isClosed_subset (isClosed_tsupport _)
      (he.trans ball_subset_closedBall),he⟩

theorem average_same (hg : Integrable g) (hw : WeakConst (ball z (3*r)) g)
    (hφ : Test (ball z r) φ) {a : Point} (ha : a ∈ ball 0 (2*r)) :
    average g φ a = average g φ 0 := by
  apply isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball 0 (2*r)).isPreconnected
    (fun x _ => (average_deriv hg hφ x).1.differentiableWithinAt) _ ha
    (mem_ball_self (lt_of_le_of_lt dist_nonneg ha))
  intro x hx
  apply ContinuousLinearMap.ext
  intro w
  have h := hw _ (translated_test hφ hx) w
  rw [(average_deriv hg hφ x).2]
  simpa only [fderiv_comp_add_right,mul_comm,Pi.zero_apply,zero_apply] using h

theorem translation (hg : Integrable g) (hw : WeakConst (ball z (3*r)) g)
    {a : Point} (ha : a ∈ ball 0 (2*r)) : ∀ᵐ x, x ∈ ball z r → g (x+a) = g x := by
  have hi : Integrable (fun x => g (x+a)) := hg.comp_add_right a
  have he : ∀ᵐ x, x ∈ ball z r → g (x+a) - g x = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.sub hg).integrableOn.locallyIntegrableOn)
    intro φ h h1 h2
    have hφ : Test (ball z r) φ := ⟨h,h1,h2⟩
    have ha' : -a ∈ ball 0 (2*r) := by simpa [mem_ball] using ha
    have h₁ := average_same hg hw hφ ha'
    unfold average at h₁
    rw [← integral_add_right_eq_self (μ := volume)
      (fun y => g y * φ (y + -a)) a] at h₁
    simp only [add_neg_cancel_right,add_zero] at h₁
    simp only [smul_eq_mul,Pi.sub_apply,mul_sub,
      integral_sub (integ_test hφ hi.integrableOn.locallyIntegrableOn)
        (integ_test hφ hg.integrableOn.locallyIntegrableOn)]
    exact sub_eq_zero.mpr (by simpa only [mul_comm] using h₁)
  exact he.mono fun _ h hx => sub_eq_zero.mp (h hx)

end AlternatingHeight.Heat.Effective.Rigid
