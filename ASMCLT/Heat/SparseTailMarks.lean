module

public import ASMCLT.Heat.ExteriorLong
public import ASMCLT.Heat.JetRimDecay

@[expose] public section

noncomputable section
/-! Continuum inequalities used for the sparse normalization. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Calibration
open Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Sparse

def region (r : ℝ) := {z ∈ liquid |
  1-(grad candidate z).1 ∈ Ioo r (2*r) ∧ 1-(grad candidate z).2 ∈ Ioo r (2*r)}

def m (z : Plane) := (Side.rule .id).activity z

def expense (a : ℝ) (f : Plane → ℝ) :=
  ∫ z, a * (m z)^2 * Radial.stiffness z (grad f z) (grad f z)

def Upper (a C r : ℝ) := ∀ f, Effective.Test (region r) f →
  expense a f ≤ (∫ z, m z * max ((grad f z).1 ^ 2) ((grad f z).2 ^ 2)) +
    C*r^2 * (∫ z, ‖fderiv ℝ f z‖^2)

def Lower (a C r α : ℝ) := ∀ f, Effective.Test (region r) f →
  (∫ z, m z * ((((grad f z).2-(grad f z).1)/2)^2 -
    |((grad f z).2-(grad f z).1)/2| * |(grad f z).1+(grad f z).2|)) -
  C*r^2/α * (∫ z, ((grad f z).1 ^ 2 + (grad f z).2 ^ 2)) ≤
  (1+α) * expense a f

theorem region_open (r : ℝ) : IsOpen (region r) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hg := SmoothGrid.liquid_grad_continuous hz.1
  exact inter_mem (open_liquid.mem_nhds hz.1) (inter_mem
    ((continuousAt_const.sub hg.fst) (isOpen_Ioo.mem_nhds hz.2.1))
    ((continuousAt_const.sub hg.snd) (isOpen_Ioo.mem_nhds hz.2.2)))

theorem region_liquid (r : ℝ) : region r ⊆ liquid := fun _ h => h.1

theorem m_eq {z : Plane} (hz : z ∈ liquid) : m z = Torus.intensity (grad candidate z) :=
  (Torus.intensity_eq (SmoothGrid.liquid_regular hz) rfl).symm

theorem m_cont {z : Plane} (hz : z ∈ liquid) : ContinuousAt m z := by
  have hg := SmoothGrid.liquid_grad_continuous hz
  apply ((Torus.length_cost.continuous (SmoothGrid.liquid_regular hz).2.2).comp hg).congr
  filter_upwards [open_liquid.mem_nhds hz] with t ht
  exact (m_eq ht).symm

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! The four-rule matrix predicted by rigidity, before identifying
the proportionality constant. -/

open ASM.Paper.Surface Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Sparse
open Moves

def Prediction (U : Ultrafilter ℕ) (W : ∀ n, ASM n) (a : ℝ) : Prop :=
  ∃ M : Effective.Rigid.Tensor,
    Effective.Represents Radial.axes (volume.restrict square) liquid M
      (Edge.physicalForm U (fun n => Board.rank (sites n) (W n))) ∧
    ∀ᵐ z ∂volume.restrict (liquid \ {((1/2,1/2) : Plane)}), ∀ i j,
      M z i j = a * MassLaw.four.activity z^2 * Radial.matrix Radial.stiffness z i j

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Calibration transfers the four-rule tensor to every positive
flat mixture. -/

open ASM.Paper ASM.Paper.Surface Set Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Sparse
open Moves Radial

variable {U : Ultrafilter ℕ} {W : ∀ n, ASM n} {a δ : ℝ} {f : Plane → ℝ}

def mixedCost (a δ : ℝ) (f : Plane → ℝ) (z : Plane) :=
  a * (δ * MassLaw.four.activity z + m z)^2 * Radial.stiffness z (grad f z) (grad f z)

private theorem product {N : Fin 2 → Fin 2 → ℝ} (z : Plane) (c : ℝ) (f : Plane → ℝ)
    (h : ∀ i j, N i j = c * matrix Radial.stiffness z i j) :
    Effective.dot N (Effective.grad axes f z) (Effective.grad axes f z) =
      c * Radial.stiffness z (grad f z) (grad f z) := by
  have hv : grad f z = (Effective.grad axes f z 0) • axes 0 +
      (Effective.grad axes f z 1) • axes 1 := by
    ext <;> simp [grad,Effective.grad,axes]
  rw [hv]
  simp only [Effective.dot,Fin.sum_univ_two,h,Radial.matrix,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul]
  ring

theorem mixed_eval (hl : (U : Filter ℕ) ≤ atTop) (h : Prediction U W a)
    (hf : Effective.Test liquid f) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Edge.physicalForm U (fun n => Board.mixRank (sites n) (W n) Reflection.id.allowed hδ)
      f f = ∫ z, mixedCost a δ f z := by
  obtain ⟨M,hM,hA⟩ := h
  obtain ⟨N,hN⟩ := Edge.represents hl hδ
    (Eventually.of_forall fun n => Edge.bulk_mix (W n) .id hδ hδ')
  obtain ⟨Ω,ho,hs,hu,hk⟩ := exists_open_between_and_isCompact_closure hf.2.1 open_liquid hf.2.2
  have hs' : Ω ⊆ liquid := subset_closure.trans hu
  have ht : Effective.Test Ω f := ⟨hf.1,hf.2.1,hs⟩
  have hB := (Edge.calibration W .id hδ hδ' hl hM hN ho hk hu).2.2
  have hz (z : Plane) (hz : z ∉ Ω) : mixedCost a δ f z = 0 := by
    have he : fderiv ℝ f z = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx => hz (hs (tsupport_fderiv_subset ℝ hx)))
    have hg : grad f z = 0 := by ext <;> simp [grad,he]
    simp [mixedCost,hg]
  rw [Edge.eval_on hN ho hs' ht ht,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae
  let O : Plane := (1/2,1/2)
  have he : ∀ᵐ z ∂volume.restrict Ω, z ≠ O := by
    apply ae_iff.mpr
    simp
  have ha := (ae_restrict_iff' (open_liquid.sdiff (isClosed_singleton (x := O))).measurableSet).mp hA
  filter_upwards [ae_restrict_mem ho.measurableSet,hB,he,ae_restrict_of_ae ha] with z hh hb hn ha'
  obtain ⟨b,_,hb',hfour⟩ := MassLaw.four.bounds (isCompact_singleton (x := z))
    (singleton_subset_iff.mpr (hs' hh))
  have hp := hb'.trans_le (hfour z rfl).1
  apply product z (a * (δ * MassLaw.four.activity z + m z)^2)
  intro i j
  rw [hb i j,ha' ⟨hs' hh,hn⟩ i j,MassLaw.mix_activity .id hδ.le (hs' hh),m]
  field_simp

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! At fixed compactly supported test, the positive mixtures converge
to the pure flat stiffness energy. -/

open ASM.Paper ASM.Paper.Surface Set Filter MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Sparse
open Moves

variable {U : Ultrafilter ℕ} {W : ∀ n, ASM n} {a : ℝ} {f : Plane → ℝ}

theorem four_cont {z : Plane} (hz : z ∈ liquid) : ContinuousAt MassLaw.four.activity z := by
  have hc (T : Reflection) : ContinuousAt (Side.rule T).activity z := by
    have hr := SmoothGrid.liquid_regular hz
    have ht : Continuous T.slope := by cases T <;> unfold Reflection.slope <;> fun_prop
    apply ((Torus.length_cost.continuous (T.slope_mem hr.2.2)).comp_of_eq
      (ht.continuousAt.comp (SmoothGrid.liquid_grad_continuous hz)) rfl).congr
    filter_upwards [open_liquid.mem_nhds hz] with y hy
    exact (Torus.side_activity T (SmoothGrid.liquid_regular hy)).symm
  have hh : ContinuousAt (fun z => ∑ T ∈ Reflection.rules, (Side.rule T).activity z) z :=
    tendsto_finsetSum _ fun T _ => (hc T).tendsto
  apply (hh.div_const 2).congr
  filter_upwards [open_liquid.mem_nhds hz] with y hy
  rw [MassLaw.four_activity hy]
  ring

private theorem cost_cont (a δ : ℝ) (hf : Effective.Test liquid f) {z : Plane} (hz : z ∈ liquid) :
    ContinuousAt (Function.uncurry (fun t => mixedCost a t f)) (δ,z) := by
  have hm := m_cont hz
  have hh := four_cont hz
  have hs : ContinuousAt Radial.stiffness z :=
    (Tension.continuous_hessian (SmoothGrid.liquid_regular hz).2.2).comp
      (SmoothGrid.liquid_grad_continuous hz)
  have hd := hf.1.continuous_fderiv (by simp)
  unfold Function.uncurry mixedCost grad
  fun_prop

private theorem cut_cost (a δ : ℝ) (f : Plane → ℝ) :
    (∫ z, mixedCost a δ f z) = ∫ z in tsupport f, mixedCost a δ f z := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have he : fderiv ℝ f z = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => hz (tsupport_fderiv_subset ℝ hx))
  have hg : grad f z = 0 := by ext <;> simp [grad,he]
  simp [mixedCost,hg]

theorem cost_limit (a : ℝ) (hf : Effective.Test liquid f) :
    Tendsto (fun δ : ℝ => ∫ z, mixedCost a δ f z) (𝓝[>] 0) (𝓝 (expense a f)) := by
  have hk : IsCompact (tsupport f) := hf.2.1
  have hc : ContinuousOn (Function.uncurry (fun t => mixedCost a t f))
      (Icc (0:ℝ) 1 ×ˢ tsupport f) :=
    fun p hp => (cost_cont a p.1 hf (hf.2.2 hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hc
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    exact ⟨le_of_lt ht,ht'.le⟩
  rw [show expense a f = (∫ z, mixedCost a 0 f z) by simp [expense,mixedCost]]
  simp_rw [cut_cost]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrableOn_const hk.measure_lt_top.ne) ?_
  · refine Eventually.of_forall fun t => ContinuousOn.aestronglyMeasurable ?_ hk.measurableSet
    intro z hz
    exact ((cost_cont a t hf (hf.2.2 hz)).comp_of_eq
      (f := fun x => (t,x)) (by fun_prop) rfl).continuousWithinAt
  · filter_upwards [ht] with t ht
    exact (ae_restrict_mem hk.measurableSet).mono fun z hz => hC (t,z) ⟨ht,hz⟩
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  have h : ContinuousAt (fun δ => mixedCost a δ f z) 0 :=
    (cost_cont a 0 hf (hf.2.2 hz)).comp_of_eq (f := fun t => (t,z)) (by fun_prop) rfl
  exact h.continuousWithinAt

theorem mixed_limit (hl : (U : Filter ℕ) ≤ atTop) (h : Prediction U W a)
    (hf : Effective.Test liquid f) :
    Tendsto (fun δ : ℝ => if hd : 0 < δ then Edge.physicalForm U
      (fun n => Board.mixRank (sites n) (W n) Reflection.id.allowed hd) f f else 0)
      (𝓝[>] 0) (𝓝 (expense a f)) := by
  apply (cost_limit a hf).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with δ hδ hδ'
  rw [dite_eq_left (show 0 < δ from hδ),mixed_eval hl h hf _ hδ'.le]

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! A sine/cosine localization lemma for continuous, homogeneous
densities. It allows absolute values and maxima directly. -/

open ASM.Paper.Surface Filter Set MeasureTheory Metric
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Sparse
open SmoothGrid (Flux)

structure Density (Ω : Set Plane) (F : Plane → Flux → ℝ) : Prop where
  cont : ∀ x ∈ Ω, ∀ L, ContinuousAt (Function.uncurry F) (x,L)
  scale : ∀ x t L, F x (t • L) = (t:ℝ)^2 * F x L

namespace Density

variable {Ω : Set Plane} {F G : Plane → Flux → ℝ} {η : Plane → ℝ}

theorem zero (h : Density Ω F) (x : Plane) : F x 0 = 0 := by
  simpa using h.scale x 0 0

theorem add (h : Density Ω F) (g : Density Ω G) :
    Density Ω (fun x v => F x v + G x v) :=
  ⟨fun x hx L => (h.cont x hx L).add (g.cont x hx L),
    fun x t L => by rw [h.scale,g.scale,mul_add]⟩

theorem sub (h : Density Ω F) (g : Density Ω G) :
    Density Ω (fun x v => F x v - G x v) :=
  ⟨fun x hx L => (h.cont x hx L).sub (g.cont x hx L),
    fun x t L => by rw [h.scale,g.scale,mul_sub]⟩

theorem const_mul (h : Density Ω F) (c : ℝ) :
    Density Ω (fun x v => c * F x v) :=
  ⟨fun x hx L => continuousAt_const.mul (h.cont x hx L),
    fun x t L => by rw [h.scale,mul_left_comm]⟩

private theorem extend {K : Set Plane} {f : Plane → ℝ} (hk : IsCompact K)
    (hc : ∀ x ∈ K, ContinuousAt f x) (hz : ∀ x ∉ K, f x = 0) :
    Continuous f ∧ HasCompactSupport f := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hk.isClosed)⟩
  intro x
  by_cases hx : x ∈ K
  · exact hc x hx
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact (hz y hy).symm

theorem integrable (h : Density Ω F) (he : Effective.Test Ω η) :
    Integrable (fun x => F x (fderiv ℝ η x)) := by
  have hd := he.1.continuous_fderiv (by simp)
  have hx : Continuous (fun x => F x (fderiv ℝ η x)) ∧
      HasCompactSupport (fun x => F x (fderiv ℝ η x)) := by
    apply extend (show IsCompact (tsupport η) from he.2.1)
    · intro x hx
      exact (h.cont x (he.2.2 hx) _).comp_of_eq (continuousAt_id.prodMk hd.continuousAt) rfl
    intro x hx
    rw [show fderiv ℝ η x = 0 from image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_fderiv_subset ℝ h)),h.zero]
  exact hx.1.integrable_of_hasCompactSupport hx.2

private theorem leading (h : Density Ω F) (he : Effective.Test Ω η) (L : Flux) :
    Continuous (fun x => η x ^ 2 * F x L) ∧ HasCompactSupport (fun x => η x ^ 2 * F x L) := by
  apply extend (show IsCompact (tsupport η) from he.2.1)
  · intro x hx
    exact (he.1.continuous.continuousAt.pow 2).mul
      ((h.cont x (he.2.2 hx) L).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl)
  intro x hx
  simp [show η x = 0 from image_eq_zero_of_notMem_tsupport hx]

private theorem uniform (h : Density Ω F) (he : Effective.Test Ω η) (L : Flux)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ tsupport η, ∀ s c : ℝ, |s| ≤ 1 → |c| ≤ 1 →
      F x ((t*s) • fderiv ℝ η x + (η x*c) • L) ≤ c^2 * (η x^2 * F x L) + ε := by
  let K := tsupport η ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hk : IsCompact K := IsCompact.prod he.2.1 (isCompact_Icc.prod isCompact_Icc)
  let Φ := fun (t : ℝ) (p : Plane × ℝ × ℝ) =>
    F p.1 ((t*p.2.1) • fderiv ℝ η p.1 + (η p.1*p.2.2) • L) -
    p.2.2^2 * (η p.1^2 * F p.1 L)
  have hu : ∀ᶠ t in 𝓝 0, ∀ p ∈ K, Φ t p < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro p hp
    have hd := he.1.continuous_fderiv (by simp)
    have hc := he.1.continuous
    have hf := h.cont p.1 (he.2.2 hp.1)
    have hφ : ContinuousAt (Function.uncurry Φ) (0,p) := by
      unfold Φ Function.uncurry
      apply ContinuousAt.sub
      · refine (hf _).comp_of_eq
          (f := fun y : ℝ × Plane × ℝ × ℝ => (y.2.1,
           (y.1*y.2.2.1) • fderiv ℝ η y.2.1 + (η y.2.1*y.2.2.2) • L)) (by fun_prop) rfl
      apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.mul (by fun_prop)
      exact (hf L).comp_of_eq
        (f := fun y : ℝ × Plane × ℝ × ℝ => (y.2.1,L)) (by fun_prop) rfl
    have hz : Function.uncurry Φ (0,p) = 0 := by
      simp only [Function.uncurry,Φ,zero_mul,zero_smul,zero_add,h.scale]
      ring
    exact hφ.eventually (gt_mem_nhds (hz.trans_lt hε))
  filter_upwards [hu] with t ht x hx s c hs hc
  exact sub_le_iff_le_add'.mp (ht (x,s,c) ⟨hx,abs_le.mp hs,abs_le.mp hc⟩).le

private theorem pair_bound (h : Density Ω F) (he : Effective.Test Ω η) (L : Flux)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℝ) (f g : Plane → ℝ), Effective.Test Ω f ∧ Effective.Test Ω g ∧
    ∀ x, F x (t • fderiv ℝ f x) + F x (t • fderiv ℝ g x) ≤
      η x ^ 2 * F x L + (tsupport η).indicator (fun _ => 2*ε) x := by
  obtain ⟨t,ht,ht'⟩ := (((h.uniform he L hε).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  have ht0 : t ≠ 0 := (show 0 < t from ht').ne'
  let P := t⁻¹ • L
  let s := fun z => Real.sin (P z)
  let c := fun z => Real.cos (P z)
  refine ⟨t,η * s,η * c,he.mul P.contDiff.sin,he.mul P.contDiff.cos,?_⟩
  intro x
  have hd := he.1.differentiable (by simp) x
  have hp := P.differentiableAt (x := x)
  have hs : t • fderiv ℝ (η * s) x =
      (t*s x) • fderiv ℝ η x + (η x*c x) • L := by
    unfold s c
    rw [fderiv_mul hd hp.sin,fderiv_sin hp,P.fderiv,smul_add,smul_smul,smul_smul,smul_smul]
    unfold P
    rw [smul_smul,add_comm]
    congr 2
    field_simp
  have hc : t • fderiv ℝ (η * c) x =
      (t*c x) • fderiv ℝ η x + (η x*(-s x)) • L := by
    unfold s c
    rw [fderiv_mul hd hp.cos,fderiv_cos hp,P.fderiv,smul_add,smul_smul,smul_smul,smul_smul]
    unfold P
    rw [smul_smul,add_comm]
    congr 2
    field_simp
  rw [hs,hc]
  by_cases hx : x ∈ tsupport η
  · rw [indicator_of_mem hx]
    have hs' : |s x| ≤ 1 := Real.abs_sin_le_one _
    have hc' : |c x| ≤ 1 := Real.abs_cos_le_one _
    apply (add_le_add (ht x hx _ _ hs' hc') (ht x hx _ _ hc' (by rw [abs_neg]; exact hs'))).trans
    rw [neg_sq]
    have hh : (s x)^2 + (c x)^2 = 1 := Real.sin_sq_add_cos_sq _
    linarith only [congrArg (fun v => v * (η x ^ 2 * F x L)) hh]
  have hz : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hh => hx (tsupport_fderiv_subset ℝ hh))
  simp [indicator_of_notMem hx,hz,h.zero,show η x = 0 from image_eq_zero_of_notMem_tsupport hx]

private theorem integral_nonneg (h : Density Ω F) (he : Effective.Test Ω η) (L : Flux)
    (hF : ∀ φ, Effective.Test Ω φ → 0 ≤ ∫ x, F x (fderiv ℝ φ x)) :
    0 ≤ ∫ x, η x ^ 2 * F x L := by
  obtain ⟨hc,hk⟩ := h.leading he L
  have hi := hc.integrable_of_hasCompactSupport hk (μ := volume)
  have hs : IsCompact (tsupport η) := he.2.1
  let A := ∫ x, η x ^ 2 * F x L
  have hm : Tendsto (fun ε : ℝ => A + volume.real (tsupport η) * (2*ε)) (𝓝[>] 0) (𝓝 A) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun ε : ℝ => A + volume.real (tsupport η) * (2*ε)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto hm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t,f,g,hf,hg,hb⟩ := h.pair_bound he L (show 0 < ε from hε)
  have hi' : Integrable ((tsupport η).indicator (fun _ => 2*ε)) :=
    (integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne)
  simp only [h.scale] at hb
  have hle := integral_mono
    (((h.integrable hf).const_mul (t^2)).add ((h.integrable hg).const_mul (t^2)))
    (hi.add hi') hb
  simp only [Pi.add_apply] at hle
  rw [integral_add hi hi',integral_indicator hs.measurableSet,setIntegral_const,
    smul_eq_mul,integral_add ((h.integrable hf).const_mul (t^2))
      ((h.integrable hg).const_mul (t^2)),integral_const_mul,integral_const_mul] at hle
  exact le_trans (add_nonneg (mul_nonneg (sq_nonneg _) (hF _ hf))
    (mul_nonneg (sq_nonneg _) (hF _ hg))) hle

theorem point (h : Density Ω F) (ho : IsOpen Ω)
    (hF : ∀ φ, Effective.Test Ω φ → 0 ≤ ∫ x, F x (fderiv ℝ φ x))
    {z : Plane} (hz : z ∈ Ω) (L : Flux) : 0 ≤ F z L := by
  by_contra! hn
  have hl : ContinuousAt (fun y => F y L) z :=
    (h.cont z hz L).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hz) (hl (gt_mem_nhds hn)))
  let φ : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hs : tsupport φ ⊆ Ω := φ.tsupport_eq.subset.trans (hr'.trans inter_subset_left)
  have he : Effective.Test Ω φ := ⟨φ.contDiff,φ.hasCompactSupport,hs⟩
  have hp := h.integral_nonneg he L hF
  obtain ⟨hc,hk⟩ := h.leading he L
  have h₁ : 0 ≤ fun x => -(φ x ^ 2 * F x L) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (show F x L < 0 from (hr' (φ.tsupport_eq.subset hx)).2).le)
    simp [show φ x = 0 from image_eq_zero_of_notMem_tsupport hx]
  have h₂ : -(φ z ^ 2 * F z L) ≠ 0 := by
    simp [φ.eventuallyEq_one.eq_of_nhds,hn.ne]
  have h₃ := hc.neg.integral_pos_of_hasCompactSupport_nonneg_nonzero hk.neg h₁ h₂ (μ := volume)
  change 0 < ∫ x, -(φ x ^ 2 * F x L) at h₃
  rw [integral_neg] at h₃
  exact h₃.not_ge (neg_nonpos.mpr hp)

end Density
end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Realization of sparse slopes by physical interior points. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Bethe
open ASM.Paper.Calibration ASM.Paper.Resolvent Set

namespace AlternatingHeight.Heat.Sparse
open Radial

variable {p : Plane} {r : ℝ}

private theorem half_onto (hp : (1-p.1,1-p.2) ∈ quarter) :
    ∃ z ∈ liquid, grad candidate z = p := by
  obtain ⟨q,hq,h⟩ := slopes_onto hp
  have hs : q.swap ∈ Radial.strip := hq
  let x := nw q.swap
  have hn : x ∈ NW := nw_maps hs
  have hx : x ∈ quarter := nw_quarter hn
  have hf : fold x = x := by
    rw [fold,min_eq_left (by linarith [hx.1.2]),min_eq_left (by linarith [hx.2.2])]
  have hl : x ∈ liquid := by
    refine ⟨⟨⟨hx.1.1,by linarith [hx.1.2]⟩,hx.2.1,by linarith [hx.2.2]⟩,?_⟩
    rw [hf]
    exact (liquid_iff hx).mp hn
  have hg : grad candidate x = (1-p.1,1-p.2) := (nw_grad hs).trans h
  refine ⟨Reflection.half.place x,
    LiquidRegular.flip_liquid true (LiquidRegular.flip_liquid false hl),?_⟩
  rw [Reflection.grad_place _ (SmoothGrid.liquid_regular hl),hg]
  simp [Reflection.slope]

theorem realize (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-p.1 ∈ Ioo r (2*r)) (hy : 1-p.2 ∈ Ioo r (2*r)) :
    ∃ z ∈ region r, grad candidate z = p := by
  have hq : (1-p.1,1-p.2) ∈ quarter :=
    ⟨⟨hr.trans hx.1,by dsimp; linarith [hx.2]⟩,hr.trans hy.1,by dsimp; linarith [hy.2]⟩
  obtain ⟨z,hz,h⟩ := half_onto hq
  exact ⟨z,⟨hz,by rw [h]; exact hx,by rw [h]; exact hy⟩,h⟩

theorem normalize_point (hr : 0 < r) (hs : r ≤ 1/8) :
    ∃ z ∈ region r, r/4 ≤ m z ∧ m z ≤ 3*r ∧
      |m z * Radial.stiffness z (1,-1) (1,-1) - 1| ≤ 64*r := by
  obtain ⟨p,hx,hy,he⟩ := Torus.sparse_point hr hs
  obtain ⟨z,hz,h⟩ := realize hr hs hx hy
  obtain ⟨hl,hu,_⟩ := Torus.sparse_bounds hr hs hx hy
  refine ⟨z,hz,?_⟩
  rw [m_eq hz.1,Radial.stiffness,h]
  exact ⟨hl,hu,he⟩

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Pointwise form of the two sparse estimates. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Calibration Filter Set MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Sparse
open SmoothGrid (Flux)

variable {a C r α : ℝ}

private def V (L : Flux) : Plane := (L (1,0),L (0,1))

private def cost (a : ℝ) (x : Plane) (L : Flux) :=
  a * (m x)^2 * Radial.stiffness x (V L) (V L)

private theorem cost_density (a r : ℝ) : Density (region r) (cost a) := by
  constructor
  · intro x hx L
    have hm := m_cont hx.1
    have hs : ContinuousAt Radial.stiffness x :=
      (Tension.continuous_hessian (SmoothGrid.liquid_regular hx.1).2.2).comp
        (SmoothGrid.liquid_grad_continuous hx.1)
    unfold Function.uncurry cost V
    fun_prop
  intro x t L
  have he : V (t • L) = t • V L := rfl
  rw [cost,cost,he,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

private theorem max_density (r : ℝ) : Density (region r)
    (fun x L => m x * max ((V L).1^2) ((V L).2^2)) := by
  constructor
  · intro x hx L
    have hm := m_cont hx.1
    unfold Function.uncurry V
    fun_prop
  intro x t L
  simp only [V,smul_apply,smul_eq_mul,mul_pow,← mul_max_of_nonneg _ _ (sq_nonneg t)]
  ring

private theorem norm_density (r : ℝ) : Density (region r) (fun _ L => ‖L‖^2) := by
  constructor
  · intro x hx L
    unfold Function.uncurry
    fun_prop
  intro x t L
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

private theorem sum_density (r : ℝ) : Density (region r) (fun _ L => (V L).1^2+(V L).2^2) := by
  constructor
  · intro x hx L
    unfold Function.uncurry V
    fun_prop
  intro x t L
  simp [V,mul_pow,mul_add]

private theorem good_density (r : ℝ) : Density (region r)
    (fun x L => m x * ((((V L).2-(V L).1)/2)^2 -
      |((V L).2-(V L).1)/2| * |(V L).1+(V L).2|)) := by
  constructor
  · intro x hx L
    have hm := m_cont hx.1
    unfold Function.uncurry V
    fun_prop
  intro x t L
  simp only [V,smul_apply,smul_eq_mul,← mul_sub,← mul_add,mul_div_assoc,mul_pow,abs_mul]
  rw [mul_mul_mul_comm |t| _ |t| _, ← sq, sq_abs]
  ring

private def anti : Flux := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem anti_val : V anti = (1,-1) := by simp [V,anti]

private theorem anti_bound : ‖anti‖^2 ≤ 4 := by
  have h : ‖anti‖ ≤ 2 := by
    refine anti.opNorm_le_bound (by norm_num) (fun z => ?_)
    change ‖z.1-z.2‖ ≤ _
    linarith [norm_sub_le z.1 z.2,norm_fst_le z,norm_snd_le z]
  nlinarith [norm_nonneg anti]

local notation "w" => ((1,-1):Plane)

theorem Upper.point (h : Upper a C r) (hc : 0 ≤ C) {x : Plane} (hx : x ∈ region r) :
    a * (m x)^2 * Radial.stiffness x w w ≤ m x + 4*C*r^2 := by
  have D := ((max_density r).add ((norm_density r).const_mul (C*r^2))).sub (cost_density a r)
  have hp : 0 ≤ m x * max ((V anti).1^2) ((V anti).2^2) + C*r^2 * ‖anti‖^2 - cost a x anti := by
    refine D.point (region_open r) ?_ hx anti
    intro φ hφ
    have hm := (max_density r).integrable hφ
    have hn := ((norm_density r).integrable hφ).const_mul (C*r^2)
    have he := (cost_density a r).integrable hφ
    have hi := integral_sub (hm.add hn) he
    simp only [Pi.add_apply] at hi
    rw [hi,integral_add hm hn,integral_const_mul]
    exact sub_nonneg.mpr (h φ hφ)
  norm_num [cost,anti_val] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left anti_bound (mul_nonneg hc (sq_nonneg r))]

theorem Lower.point (h : Lower a C r α) {x : Plane} (hx : x ∈ region r) :
    m x - C*r^2/α * 2 ≤ (1+α) * (a * (m x)^2 * Radial.stiffness x w w) := by
  have D := ((cost_density a r).const_mul (1+α)).sub ((good_density r).sub
    ((sum_density r).const_mul (C*r^2/α)))
  have hp := D.point (region_open r) (by
    intro φ hφ
    have hm := (good_density r).integrable hφ
    have hn := ((sum_density r).integrable hφ).const_mul (C*r^2/α)
    have he := ((cost_density a r).integrable hφ).const_mul (1+α)
    rw [integral_sub he (hm.sub' hn),integral_sub hm hn,integral_const_mul,integral_const_mul]
    exact sub_nonneg.mpr (h φ hφ)) hx anti
  norm_num [cost,anti_val] at hp
  linarith only [hp]

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! The two sparse inequalities force the common normalization. -/

open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Sparse

variable {a C α : ℝ}

theorem upper_normalize (hc : 0 ≤ C) (h : ∀ᶠ r : ℝ in 𝓝[>] 0, Upper a C r) :
    a ≤ 1 := by
  have ht : Tendsto (fun r : ℝ => 1 + (16*C+64*|a|)*r) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => 1+(16*C+64*|a|)*r) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [h,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
    with r hr hr' hs
  change 0 < r at hr'
  obtain ⟨z,hz,hm,_,hb⟩ := normalize_point hr' hs.le
  let H := Radial.stiffness z (1,-1) (1,-1)
  have hp : a * (m z * H) ≤ 1+16*C*r := by
    apply le_of_mul_le_mul_left _ (show 0 < m z by linarith)
    unfold H
    linarith only [hr.point hc hz,mul_le_mul_of_nonneg_right hm
      (show 0 ≤ C*r by positivity)]
  have hh : |a * (m z * H - 1)| ≤ |a| * (64*r) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  linarith only [hp,(abs_le.mp hh).1]

theorem lower_normalize (hc : 0 ≤ C) (hα : 0 < α)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, Lower a C r α) : 1 ≤ (1+α)*a := by
  let b := (1+α)*a
  have ht : Tendsto (fun r : ℝ => b + (8*(C/α)+64*|b|)*r) (𝓝[>] 0) (𝓝 b) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun r : ℝ => b + (8*(C/α)+64*|b|)*r) by
        fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [h,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
    with r hr hr' hs
  change 0 < r at hr'
  obtain ⟨z,hz,hm,_,hb⟩ := normalize_point hr' hs.le
  let H := Radial.stiffness z (1,-1) (1,-1)
  have hp : 1 ≤ b * (m z * H) + 8*(C/α)*r := by
    apply le_of_mul_le_mul_left _ (show 0 < m z by linarith)
    unfold H b
    have hi := hr.point hz
    rw [show C*r^2/α = C/α*r^2 by ring] at hi
    linarith only [hi,mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (C/α)*r by positivity)]
  have hh : |b * (m z * H - 1)| ≤ |b| * (64*r) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  linarith only [hp,(abs_le.mp hh).2]

theorem normalize (hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Upper a C r)
    (hl : ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Lower a C r α) :
    a = 1 := by
  obtain ⟨C,hC,h⟩ := hu
  apply le_antisymm (upper_normalize hC h)
  have ht : Tendsto (fun α : ℝ => (1+α)*a) (𝓝[>] 0) (𝓝 a) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun α : ℝ => (1+α)*a) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with α hα hα'
  obtain ⟨D,hD,h'⟩ := hl α hα hα'.le
  exact lower_normalize hD hα h'

end AlternatingHeight.Heat.Sparse

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Sparse
open Moves Sweep Contour

section
/-! Rare runs in the flat orientation. The cutoff keeps the witness
in the region in which exponential raw-run estimates are available. -/

variable {n j k A : ℕ} {p q d : Lattice} {M : ASM n} {r : ℝ}

def Bad (p : Lattice) (M : ASM n) (k : ℕ) : Prop :=
  ∃ q ∈ Sweep.square p (6*k), ∃ d, (d = -ex ∨ d = -ey) ∧
    table M (q + k • d) = table M q

def badCost (A j : ℕ) (M : ASM n) (p : Lattice) : ℝ :=
  ∑ k ∈ Icc 2 (n/A/6), if Bad p M k then (k:ℝ)^j else 0

theorem badCost_nonneg (A j : ℕ) (M : ASM n) (p : Lattice) : 0 ≤ badCost A j M p :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem Bad.cost (h : Bad p M k) (hk : 2 ≤ k) (ha : k ≤ n/A/6) (j : ℕ) :
    (k:ℝ)^j ≤ badCost A j M p := by
  unfold badCost
  exact (ite_eq_left_iff.mpr (fun hf => (hf h).elim) :
    (if Bad p M k then (k:ℝ)^j else 0) = (k:ℝ)^j).ge.trans
    (single_le_sum (f := fun i => if Bad p M i then (i:ℝ)^j else 0)
      (fun _ _ => by split <;> positivity) (mem_Icc.mpr ⟨hk,ha⟩))
end

section
/-! A plateau contributes one more flat increment at its active end.
Hence even length two requires two successive zeros. -/

variable {n j k A : ℕ} {p q d : Lattice} {M : ASM n} {r : ℝ}

variable {S : Finset Lattice} {W : ASM n} {x : Board S W}

theorem bad_of_flat {e : Edge (Board S W)} (h : FlatRule e)
    (hx : Edge.Incident x e) (hs : e.support ⊆ Sweep.square p (5*k))
    (hk : #e.support = k) : Bad p x.val k := by
  have hl := h.linked
  obtain ⟨d,l,m,hd,he⟩ := straight_of_linked hl
  have hkl : l = k := by rw [Edge.support_eq m,m.dir.card_segment] at hk; exact hk
  subst l
  have hp := m.pos
  have hq := FlatEdge.fall_mem (⟨e,h⟩ : FlatEdge S W)
  have hr := FlatEdge.rise_mem (⟨e,h⟩ : FlatEdge S W)
  have ha := hs hq
  have hs' : e.support = reach e.lo.val h.rise :=
    FlatEdge.support_of_linked ⟨e,h⟩ hl
  change h.fall ∈ e.support at hq
  change h.rise ∈ e.support at hr
  change h.fall ∈ Sweep.square p (5*k) at ha
  have hz : h.fall + k • d = h.rise + d := by
    rw [he,add_assoc,← succ_nsmul,Nat.sub_add_cancel hp]
  rcases hx with rfl|rfl
  · refine ⟨h.fall,?_,d,hd,?_⟩
    · rw [mem_square] at ha ⊢
      omega
    rw [hz]
    rw [hs'] at hq
    apply Eq.trans _ (mem_filter.mp hq).2.2.symm
    rcases hd with rfl|rfl
    · exact hl.up.2.1.1
    exact hl.up.2.1.2
  refine ⟨h.fall + -d,?_,d,hd,?_⟩
  · exact Inside.step (by unfold Inside; rw [mem_square] at ha; omega) m.dir.neg
  rw [add_right_comm,hz,add_neg_cancel_right]
  rw [hs',hl.same] at hr
  apply Eq.trans (mem_filter.mp hr).2.2
  rcases hd with rfl|rfl
  · rw [neg_neg]; exact hl.down.2.1.1.symm
  rw [neg_neg]
  exact hl.down.2.1.2.symm

theorem bad_of_nearby {e : FlatEdge S W} (he : e ∈ FlatEdge.nearby x p k)
    (hk : #e.val.support = k) : Bad p x.val k := by
  obtain ⟨hi,hs⟩ := FlatEdge.mem_nearby.mp he
  apply bad_of_flat e.property (Or.symm hi) _ hk
  intro q hq
  have ha := hs hq
  rw [mem_square] at ha ⊢
  omega
end

end AlternatingHeight.Heat.Sparse
