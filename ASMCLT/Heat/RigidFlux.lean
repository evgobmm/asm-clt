module

public import ASMCLT.Heat.EffectiveNetwork
public import ASMCLT.Heat.RecoveryPatch
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section
/-! Short-time energy and reconstruction on the marked network.
The difference between smoothing one input and smoothing both is
exactly a rescaled inner product of the two marked images. -/

open Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {U : Ultrafilter ι} {l : Filter ι}
    {A : ∀ n, Module.End ℝ (E n → ℝ)} {m f g q χ : ∀ n, E n → ℝ}
    {B K L C : ℝ}

namespace Network

variable {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    (hb : ∀ᶠ n in (U : Filter ι), 0 < b n) (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hr : ∀ᶠ n in (U : Filter ι), Reversible (weights G b c n) (A n))
    (hf : ScoreBound (U : Filter ι) G c f K) (hg : ScoreBound (U : Filter ι) G c g L)

include hb hc hf

theorem Evolves.small (he : Evolves (U : Filter ι) G b A f) :
    Tendsto (fun p : ℝ × ι => p.1 * pair (weights G b c p.2)
      (A p.2 (smoothed A f p)) (A p.2 (smoothed A f p))) (shortTime (U : Filter ι)) (𝓝 0) := by
  have ha := (hb.and hc).mono fun n h => (G n).A_prob h.1 h.2
  have hx := slow_res (μ := boardWeight V c) (A := boardOp G b) (F := source G f)
    ha (effective_limit hb hc hf hf)
  unfold Slow at hx
  apply hx.congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually he,shortTime.size.eventually hb]
    with p ht h h'
  dsimp only [weights,boardOp,boardWeight,smoothed]
  rw [← h _ ht.le,(G p.2).dirichlet_pair _ h'.ne']
  rfl

include hr hg

theorem Evolves.res_pair (he : Evolves (U : Filter ι) G b A f) :
    Tendsto (resPair (weights G b c) A f g) (shortTime (U : Filter ι))
      (𝓝 (effective U G b c f g)) := by
  apply (effective_limit hb hc hf hg).congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually he,shortTime.size.eventually hb,
    shortTime.size.eventually hr] with p ht h h' hA
  rw [resPair,hA.symm,← h _ ht.le]
  unfold scoreGrad weights markWeight
  rw [(G p.2).adjoint_scaled _ h'.ne',pair_comm]
  rfl

theorem Evolves.both (he : Evolves (U : Filter ι) G b A f)
    (he' : Evolves (U : Filter ι) G b A g) :
    Tendsto (fun p : ℝ × ι => pair (weights G b c p.2) (smoothed A f p)
      (A p.2 (smoothed A g p))) (shortTime (U : Filter ι)) (𝓝 (effective U G b c f g)) := by
  have h1 := (he.small hb hc hf).mul (he'.small hb hc hg)
  rw [mul_zero] at h1
  have hz : Tendsto (fun p : ℝ × ι => p.1 * pair (weights G b c p.2)
      (A p.2 (smoothed A f p)) (A p.2 (smoothed A g p))) (shortTime (U : Filter ι)) (𝓝 0) := by
    apply zero_of_sq_le h1
    filter_upwards [shortTime.size.eventually hr] with p h
    rw [mul_pow,mul_mul_mul_comm _ _ p.1,← sq]
    exact mul_le_mul_of_nonneg_left (pair_sq_le (fun x => (h.mass_pos x).le) _ _) (sq_nonneg _)
  have hx := (he.res_pair hb hc hr hf hg).sub hz
  rw [sub_zero] at hx
  apply hx.congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually hr] with p hp h
  dsimp only [resPair,smoothed]
  rw [h.symm,h.symm (res _ _ _) (res _ _ _),h.weak hp.le (g p.2),add_sub_cancel_right]

omit hg in
theorem Evolves.energy (he : Evolves (U : Filter ι) G b A f) :
    Tendsto (fun p : ℝ × ι => resEnergy (weights G b c p.2) (A p.2) (f p.2) p.1)
      (shortTime (U : Filter ι)) (𝓝 (effective U G b c f f)) :=
  he.both hb hc hr hf hf he

end Network

theorem Localized.restore (h : Localized l m A f (1-χ))
    (hr : ∀ᶠ n in l, Reversible (m n) (A n))
    (hq : ∀ᶠ n in l, pair (m n) (q n) (q n) ≤ B)
    (ht : Tendsto (resPair m A f (χ*q)) (shortTime l) (𝓝 C)) :
    Tendsto (resPair m A f q) (shortTime l) (𝓝 C) := by
  have hx := h.test (hr.mono fun _ h x => (h.mass_pos x).le) (fun p => q p.2)
    (shortTime.size.eventually hq)
  have hh := hx.add ht
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [shortTime.size.eventually hr] with p hs
  simp only [resPair,hs.symm,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul,
    pair_sub,sub_add_cancel]

end AlternatingHeight.Heat

end

noncomputable section
/-! The test against an arbitrary marked label. The approximants are
only required to converge in mass and weak reading, and to have
bounded energy. The local product theorem applies at each fixed
approximation. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Network
open Effective

variable {ι α : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {U : Ultrafilter ι} {l : Ultrafilter α}
    {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    {A : ∀ n, Module.End ℝ (E n → ℝ)}
    {L : ∀ n, E n → E n → ℝ} {k f q χ : ∀ n, E n → ℝ} {K M B H Z : ℝ}
    {δ : α → ℝ} {Y : α → ∀ n, E n → ℝ}

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Fintype D] {μ : Measure X} [IsFiniteMeasure μ]
    {e : Basis D ℝ X} {P : X → D → D → ℝ} {C C₀ C₁ : ℝ}
    {Ω : Set X} {u m φ : X → ℝ} {W : X → D → ℝ}
    {v : α → X → ℝ} {R : α → X → D → ℝ}

theorem Evolves.reading (he : Evolves (U : Filter ι) G b A f)
    (hb : ∀ᶠ n in (U : Filter ι), 0 < b n) (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hl : ∀ᶠ n in (U : Filter ι), Links (weights G b c n) (A n) (L n) (k n))
    (hf : ScoreBound (U : Filter ι) G c f K) (hm : 0 ≤ M)
    (hF : ∀ᶠ n in (U : Filter ι), ∀ x, |f n x| ≤ M)
    (hout : Localized (U : Filter ι) (weights G b c) A f (1-χ))
    (hq : ∀ᶠ n in (U : Filter ι), pair (weights G b c n) (q n) (q n) ≤ B)
    (hd : Tendsto δ (l : Filter α) (𝓝 0))
    (hδ : ∀ᶠ j in (l : Filter α), ∀ᶠ n in (U : Filter ι),
      ∑ z, weights G b c n z * |(χ*q) n z - Y j n z| ≤ δ j)
    (hχ : ∀ᶠ n in (U : Filter ι),
      pair (weights G b c n) ((χ*q) n) (A n ((χ*q) n)) ≤ H)
    (hY : ∀ᶠ j in (l : Filter α), ∀ᶠ n in (U : Filter ι),
      pair (weights G b c n) (Y j n) (A n (Y j n)) ≤ Z)
    (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω) (hφ : Effective.Test Ω φ)
    (ha : Coeff μ P C) (hu : Sobolev e μ Ω u W)
    (hv : ∀ i, Sobolev e μ Ω (v i) (R i))
    (h0 : ∀ᶠ i in (l : Filter α), (∫ x, v i x ^ 2 ∂μ) ≤ C₀)
    (h1 : ∀ a, ∀ᶠ i in (l : Filter α), (∫ x, R i x a ^ 2 ∂μ) ≤ C₁)
    (hw : Reads μ Ω (l : Filter α) m v u)
    (hy : ∀ i, Tendsto (resPair (weights G b c) A f (Y i)) (shortTime (U : Filter ι))
      (𝓝 (integralForm μ P (Effective.grad e φ) (R i)))) :
    Tendsto (resPair (weights G b c) A f q) (shortTime (U : Filter ι))
      (𝓝 (integralForm μ P (Effective.grad e φ) W)) := by
  have hr := hl.mono fun _ h => h.reversible
  apply hout.restore hr hq
  apply reconstruction (B := 2 * (H+Z)) hl hF hm (he.energy hb hc hr hf)
    _ hδ hd hy (hw.pairing ho ht hu hv h0 h1 ha hφ)
  filter_upwards [hY] with i hi
  filter_upwards [hr,hχ,hi] with n hn he' hi'
  exact (hn.sub_energy_le _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add he' hi') (by norm_num))

section Linear
variable {I : Type*} [Fintype I] {g : I → ∀ n, E n → ℝ}
    {H : I → ∀ n, V n → ℝ} {a : I → ℝ}

end Linear
end AlternatingHeight.Heat.Network

end

noncomputable section
/-! The full energy bound. Local input estimates can depend on the
patch, while the recovered bound on the union has constant one. -/

open Filter MeasureTheory Module Set
open scoped Topology Classical

namespace AlternatingHeight.Heat.Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X] [Fintype D]
    {μ : Measure X} [IsFiniteMeasure μ] {Ω Λ : Set X} {u a : X → ℝ}
    {e : Basis D ℝ X} {A : X → D → D → ℝ} {V : X → D → ℝ}
    {ι : Type*} {U : Ultrafilter ι} {T : ι → Type*} [∀ n, Fintype (T n)]
    {m b q : ∀ n, T n → ℝ} {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)}
    {K : ∀ n, Module.End ℝ (T n → ℝ)} {w : ∀ n, T n → T n → ℝ}
    {P : (X → ℝ) → (X → ℝ) → ℝ} {B E : ℝ}

/-- Local inputs on a patch. The regularity and mixed equation are
required only on bounded labels. -/
structure Patch (e : Basis D ℝ X) (μ : Measure X) (Λ : Set X)
    (a : X → ℝ) (A : X → D → D → ℝ) (P : (X → ℝ) → (X → ℝ) → ℝ)
    (l : Filter ι) (m : ∀ n, T n → ℝ) (K : ∀ n, Module.End ℝ (T n → ℝ))
    (v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)) : Prop where
  activity : ∃ L, Activity (μ.restrict Λ) Λ a L l m v
  bound : ∀ f, Test Λ f → LabelBound l m K (v f)
  prod : ∀ f g, Test Λ f → Test Λ g → MassClose l m (v f * v g) (v (f*g))
  both : ∀ f g, Test Λ f → Test Λ g →
    Tendsto (fun p : ℝ × ι => pair (m p.2) (smoothed K (v f) p)
      (K p.2 (smoothed K (v g) p))) (shortTime l) (𝓝 (P f g))
  controls : ∃ J, 0 ≤ J ∧ Controls (μ.restrict Λ) A J
  regular : RegularLabels e (μ.restrict Λ) Λ a l m K v
  equation : Equation e (μ.restrict Λ) Λ a A l m K v

omit [FiniteDimensional ℝ X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem Patch.trials (h : Patch e μ Λ a A P (U : Filter ι) m K v)
    (hr : Represents e μ Ω A P) (hs : Λ ⊆ Ω) :
    TrialLabels e (μ.restrict Λ) Λ A (U : Filter ι) m K v := by
  obtain ⟨_,ha⟩ := h.activity
  refine ⟨h.bound,fun _ hf => ha.mass hf,h.prod,?_⟩
  intro f g hf hg
  have he : mixed e (μ.restrict Λ) A f g = mixed e μ A f g := by
    unfold mixed
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [fun i => (hf.grad e i).out hx]
  rw [he,hr.eval _ _ (hf.mono hs) (hg.mono hs)]
  exact h.both _ _ hf hg

theorem Represents.full_energy {s : ℕ → Set X} (hr : Represents e μ Ω A P)
    (ho : ∀ i, IsOpen (s i)) (hm : Monotone s) (hΩ : Ω = ⋃ i, s i)
    (hk : ∀ i, IsCompact (closure (s i))) (hs : ∀ i, closure (s i) ⊆ Ω)
    (hp : ∀ i, Patch e μ (s i) a A P (U : Filter ι) m K v)
    (hl : ∀ᶠ n in (U : Filter ι), Links (m n) (K n) (w n) (b n))
    (hq : ∀ᶠ n in (U : Filter ι), pair (m n) (q n) (q n) ≤ B)
    {d : ι → ℝ} (hd : ∀ᶠ n in (U : Filter ι), pair (m n) (q n) (K n (q n)) ≤ d n)
    (hE : Tendsto d (U : Filter ι) (𝓝 E)) :
    ∃ u V, (∀ i, Recovered e μ (s i) a A (U : Filter ι) m K v q E u V) ∧
      Reading μ Ω a (U : Filter ι) m v q u ∧
      (∀ φ, Test Ω φ → Tendsto (resPair m K (v φ) q) (shortTime (U : Filter ι))
        (𝓝 (integralForm μ A (grad e φ) V))) ∧
      IntegrableOn (fun x => quad (A x) (V x)) Ω μ ∧
      (∫ x in Ω, quad (A x) (V x) ∂μ) ≤ E := by
  have h (i : ℕ) : ∃ u V, Recovered e μ (s i) a A (U : Filter ι) m K v q E u V := by
    obtain ⟨_,ha⟩ := (hp i).activity
    obtain ⟨_,hJ,hc⟩ := (hp i).controls
    obtain ⟨_,hA⟩ := hr.coeff (ho i) (hk i) (hs i)
    have hR := (hp i).trials hr (subset_closure.trans (hs i))
    obtain ⟨u,V,hu,hV,_,hD,_,hEq⟩ := hR.recover hl ha hq (ho i)
      (ae_restrict_mem (ho i).measurableSet) hA hc hJ (hp i).regular (hp i).equation hd hE
    exact ⟨u,V,ha.mem,ha.pos,hu,hV,hD,hEq⟩
  obtain ⟨u,V,hV⟩ := Recovered.glue ho hm h
  refine ⟨u,V,hV,?_,?_,hr.recover ho hm hΩ hk hs (fun i => (hV i).sob.field)
    (fun i => (hV i).dual)⟩
  all_goals
    intro φ hφ
    obtain ⟨i,hi⟩ := IsCompact.elim_directed_cover hφ.2.1 s ho (hΩ ▸ hφ.2.2) hm.directed_le
    have hf : Test (s i) φ := ⟨hφ.1,hφ.2.1,hi⟩
  · have hx := (hV i).read _ hf
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hj => by simp [hf.out hj])] at hx
    exact hx
  have hx := (hV i).equation _ hf
  unfold integralForm at hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hj => by simp [dot,fun j => (hf.grad e j).out hj])] at hx
  exact hx

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! The covariance response of a patch from the finite marked
equation. Together with Response.calibration this identifies the
relative matrices of any two rules with the same covariance. -/

open Filter MeasureTheory Module
open scoped Topology Classical

namespace AlternatingHeight.Heat.Effective

variable {X D I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X] [Fintype D]
    {μ : Measure X} [IsFiniteMeasure μ] {Ω Λ : Set X} {u a f g : X → ℝ}
    {e : Basis D ℝ X} {A : X → D → D → ℝ} {ι : Type*} {U : Ultrafilter ι}
    {T : ι → Type*} [∀ n, Fintype (T n)] {m b q : ∀ n, T n → ℝ}
    {v : (X → ℝ) →ₗ[ℝ] (∀ n, T n → ℝ)}
    {K : ∀ n, Module.End ℝ (T n → ℝ)} {w : ∀ n, T n → T n → ℝ}
    {P : (X → ℝ) → (X → ℝ) → ℝ} {B E L : ℝ}

theorem Activity.reading_bound (ha : Activity μ Ω a L (U : Filter ι) m v)
    (ho : IsOpen Ω) (ht : ∀ᵐ x ∂μ, x ∈ Ω)
    (hm : ∀ᶠ n in (U : Filter ι), ∀ x, 0 ≤ m n x)
    (hr : Reading μ Ω a (U : Filter ι) m v q u) (hu : MemLp u 2 μ)
    {d : ι → ℝ} (hq : ∀ᶠ n in (U : Filter ι), pair (m n) (q n) (q n) ≤ d n)
    (hd : Tendsto d (U : Filter ι) (𝓝 E)) : (∫ x, u x ^ 2 ∂μ) ≤ L * E := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have h1 := (h0.const_add E).const_mul L
  rw [add_zero] at h1
  apply ge_of_tendsto h1
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have h2 := hd.eventually (gt_mem_nhds (lt_add_of_pos_right E (show 0 < t from ht')))
  obtain ⟨z,hz,hz',h3⟩ := ha.reading hm ((hq.and h2).mono fun _ hi => hi.1.trans hi.2.le)
  have he : Reads μ Ω (along : Filter ℕ) a (fun _ => z) u := by
    refine ⟨ha.mem,ha.pos,?_⟩
    intro φ hφ
    rw [tendsto_nhds_unique (hr _ hφ) (hz _ hφ)]
    exact tendsto_const_nhds
  have he' := he.identify ho ht hu hz' (fun _ _ => tendsto_const_nhds)
  rw [integral_congr_ae (he'.symm.mono fun x hx => congrArg (· ^ 2) hx)]
  exact h3

omit [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasure μ] in
theorem TrialLabels.forced (R : TrialLabels e μ Ω A (U : Filter ι) m K v)
    (ha : Activity μ Ω a L (U : Filter ι) m v)
    (hl : ∀ᶠ n in (U : Filter ι), Links (m n) (K n) (w n) (b n))
    (hk : ∀ᶠ n in (U : Filter ι), K n (q n) = v f n)
    (hf : Test Ω f) (hg : Test Ω g) :
    Tendsto (resPair m K (v g) q) (shortTime (U : Filter ι))
      (𝓝 (∫ x, g x * a x * f x ∂μ)) := by
  obtain ⟨C,hC⟩ := ha.mass hf
  have ht := (R.bound _ hg).close hl
  have hx := Tendsto.const_mul C ht
  rw [mul_zero] at hx
  have hz : Tendsto (fun p : ℝ × ι => pair (m p.2) (v f p.2)
      (smoothed K (v g) p - v g p.2)) (shortTime (U : Filter ι)) (𝓝 0) := by
    apply zero_of_sq_le hx
    filter_upwards [shortTime.size.eventually hl,shortTime.size.eventually hC] with p hi hc
    exact (pair_sq_le (fun x => (hi.mass_pos x).le) _ _).trans
      (mul_le_mul_of_nonneg_right hc (hi.reversible.sq_nonneg _))
  have hy := hz.add ((ha.law _ _ hf hg).comp shortTime.size)
  rw [zero_add] at hy
  apply hy.congr'
  filter_upwards [shortTime.size.eventually hk] with p hp
  rw [pair_sub,resPair,hp,pair_comm _ (res _ _ _),Function.comp_apply,sub_add_cancel]

/-- The forcing data are the finite Poisson equations, a uniform
inverse bound on their labels and convergence of the covariances. -/
theorem Patch.response (h : Patch e μ Λ a A P (U : Filter ι) m K v)
    (hr : Represents e μ Ω A P)
    (ho : IsOpen Λ) (hk : IsCompact (closure Λ)) (hs : closure Λ ⊆ Ω)
    (hl : ∀ᶠ n in (U : Filter ι), Links (m n) (K n) (w n) (b n))
    {Q : I → I → ℝ} {F : I → X → ℝ} (hF : ∀ i, Test Λ (F i))
    (Y : I → ∀ n, T n → ℝ)
    (he : ∀ i, ∀ᶠ n in (U : Filter ι), K n (Y i n) = v (F i) n)
    (hb : ∀ i, ∀ᶠ n in (U : Filter ι), pair (m n) (Y i n) (Y i n) ≤
      B * pair (m n) (Y i n) (K n (Y i n)))
    (hq : ∀ i j, Tendsto (fun n => pair (m n) (Y i n) (v (F j) n))
      (U : Filter ι) (𝓝 (Q i j))) :
    Nonempty (Response e (μ.restrict Λ) Λ Q F a A) := by
  obtain ⟨C,hC⟩ := hr.coeff ho hk hs
  obtain ⟨L,ha⟩ := h.activity
  obtain ⟨J,hJ,hk'⟩ := h.controls
  have R := h.trials hr (subset_closure.trans hs)
  have ht := ae_restrict_mem (μ := μ) ho.measurableSet
  have hd (i : I) : EnergyLimit (U : Filter ι) m K (Y i) (Q i i) :=
    (hq i i).congr' ((he i).mono fun n hn => congrArg (pair (m n) (Y i n)) hn.symm)
  have hpos (i : I) : 0 ≤ Q i i :=
    ge_of_tendsto (hd i) (hl.mono fun _ hi => hi.reversible.psd _)
  have h₁ (i : I) := (hb i).and ((hd i).const_mul B |>.eventually
    (gt_mem_nhds (lt_add_one (B * Q i i))))
  choose u G hu hG _ _ hcost heq using fun i =>
    R.recover hl ha ((h₁ i).mono fun _ hi => hi.1.trans hi.2.le) ho ht hC hk' hJ
      h.regular h.equation (Eventually.of_forall fun _ => le_rfl) (hd i)
  let M := max C (max (L*B) J)
  have hM : C ≤ M := le_max_left _ _
  have hM' : Coeff (μ.restrict Λ) A M :=
    ⟨hC.pos.trans hM,hC.meas,hC.bound.mono fun _ hi i j => (hi i j).trans hM,hC.symm⟩
  refine ⟨u,G,M,hM',ae_restrict_of_ae hr.pos,ha.mem,ha.pos,hG,?_,?_,hcost,?_,?_⟩
  · exact fun i j => tendsto_nhds_unique (hq i j) (hu i _ (hF j))
  · have := Network.shortTime_neBot (l := (U : Filter ι))
    exact fun i φ hφ => tendsto_nhds_unique (heq i _ hφ) (R.forced ha hl (he i) (hF i) hφ)
  · intro i
    have hm := hl.mono fun _ hi x => (hi.mass_pos x).le
    have hv := ha.reading_bound ho ht hm (hu i) (hG i).value (hb i) ((hd i).const_mul B)
    rw [← mul_assoc] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ J).trans (le_max_right C _)) (hpos i))
  intro i j
  apply (hk'.gradient hC (hG i).field j).trans
  apply (mul_le_mul_of_nonneg_left (hcost i) hJ).trans
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right C _)) (hpos i)

omit [FiniteDimensional ℝ X] in
/-- A single family of Poisson labels certifies all the covariance
hypotheses in the comparison. The index set here is just the smooth
test functions with support compactly contained in the patch. -/
theorem covariance_of_forcing {Q : Activity.Smooth Λ → Activity.Smooth Λ → ℝ}
    (μ : Measure X) [IsFiniteMeasure μ]
    (hl : ∀ᶠ n in (U : Filter ι), Links (m n) (K n) (w n) (b n))
    (Y : Activity.Smooth Λ → ∀ n, T n → ℝ)
    (he : ∀ i, ∀ᶠ n in (U : Filter ι), K n (Y i n) = v i.val n)
    (hq : ∀ i j, Tendsto (fun n => pair (m n) (Y i n) (v j.val n))
      (U : Filter ι) (𝓝 (Q i j))) :
    Covariance μ Λ Q (fun i => i.val) := by
  have hsym (i j) : Q i j = Q j i := by
    apply tendsto_nhds_unique (hq i j)
    apply (hq j i).congr'
    filter_upwards [hl,he i,he j] with n hn hi hj
    rw [← hi,← hj,hn.reversible.energy_symm]
  refine ⟨?_,hsym,?_,fun i => i.property.mem,fun φ hφ => ⟨⟨φ,hφ⟩,rfl⟩⟩
  · intro i
    apply ge_of_tendsto (hq i i)
    filter_upwards [hl,he i] with n hn hi
    rw [← hi]
    exact hn.reversible.psd _
  intro i j t
  have hj : Test Λ (t • j.val) := by
    rw [show t • j.val = j.val * fun _ => t from funext fun _ => mul_comm _ _]
    exact j.property.mul contDiff_const
  let k : Activity.Smooth Λ := ⟨i.val + t • j.val,i.property.add hj⟩
  have h1 (r) : Q r k = Q r i + t * Q r j := by
    apply tendsto_nhds_unique (hq r k)
    apply ((hq r i).add ((hq r j).const_mul t)).congr
    intro n
    simp only [k,map_add,map_smul,Pi.add_apply,Pi.smul_apply,pair_add,pair_smul]
  refine ⟨k,rfl,?_⟩
  rw [h1 k,hsym k i,hsym k j,h1 i,h1 j,hsym j i]
  ring

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! Linear algebra for the two independent solutions in a harmonic
frame. Gradients are rows of two real entries, and the trace equation
for a symmetric second derivative has three coefficients. -/

open Finset

namespace AlternatingHeight.Heat.Effective.Rigid

abbrev Point := ℝ × ℝ
abbrev Vec := Fin 2 → ℝ
abbrev Mat := Fin 2 → Fin 2 → ℝ

def det (u v : Vec) := u 0 * v 1 - u 1 * v 0
def basisMat (M : Mat) := det (M 0) (M 1)
def tr (M H : Mat) := ∑ i, ∑ j, M i j * H i j
def Sym (M : Mat) := M 1 0 = M 0 1

structure Pos (M : Mat) : Prop where
  symm : Sym M
  fst : 0 < M 0 0
  snd : 0 < M 1 1
  det_pos : 0 < basisMat M

variable {u v a b : Vec} {M N H G : Mat} {x y : ℝ}

theorem decompose (h : det u v ≠ 0) (a : Vec) (i : Fin 2) :
    a i = det a v / det u v * u i + det u a / det u v * v i := by
  field_simp
  unfold det
  fin_cases i <;> simp <;> ring

theorem independent (h : det u v ≠ 0) (he : ∀ i, x * u i + y * v i = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply mul_right_cancel₀ h
    unfold det
    linear_combination v 1 * he 0 - v 0 * he 1
  apply mul_right_cancel₀ h
  unfold det
  linear_combination u 0 * he 1 - u 1 * he 0

theorem parallel_zero (h : det u v ≠ 0) (hu : det a u = 0) (hv : det a v = 0) :
    a = 0 := by
  have h1 : det u a = 0 := by unfold det at *; linarith only [hu]
  exact funext fun i => by rw [decompose h a i,h1,hv]; simp

theorem det_prod (u v a b : Vec) :
    det (fun j => a 0 * u j + b 0 * v j) (fun j => a 1 * u j + b 1 * v j) =
      det a b * det u v := by unfold det; ring

theorem tr_eq (hm : Sym M) (hh : Sym H) :
    tr M H = M 0 0 * H 0 0 + 2*M 0 1 * H 0 1 + M 1 1 * H 1 1 := by
  unfold Sym at *
  simp only [tr,Fin.sum_univ_two,hm,hh]
  ring

theorem Pos.invertible (hm : Pos M) (hh : Sym H) (ht : tr M H = 0)
    (hne : H 0 0 ≠ 0 ∨ H 0 1 ≠ 0) : basisMat H ≠ 0 := by
  rw [tr_eq hm.symm hh] at ht
  have he : -M 0 0 * M 1 1 * basisMat H =
      (M 0 0 * H 0 0 + M 0 1 * H 0 1)^2 + basisMat M * H 0 1 ^ 2 := by
    simp only [basisMat,det,show M 1 0 = M 0 1 from hm.symm,show H 1 0 = H 0 1 from hh]
    linear_combination -M 0 0 * H 0 0 * ht
  intro hz
  rw [hz,mul_zero] at he
  have h₁ : H 0 1 = 0 := by
    by_contra h
    linarith only [he,sq_nonneg (M 0 0 * H 0 0 + M 0 1 * H 0 1),
      mul_pos hm.det_pos (sq_pos_of_ne_zero h)]
  simp only [h₁,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at he
  exact (sq_pos_of_ne_zero (mul_ne_zero hm.fst.ne'
    (hne.resolve_right (not_ne_iff.mpr h₁)))).ne he

theorem Pos.zero (hm : Pos M) (hh : Sym H) (ht : tr M H = 0)
    (h0 : H 0 0 = 0) (h1 : H 0 1 = 0) : H = 0 := by
  rw [tr_eq hm.symm hh,h0,h1,mul_zero,mul_zero,zero_add,zero_add] at ht
  have h2 := (mul_eq_zero.mp ht).resolve_left hm.snd.ne'
  have h3 : H 1 0 = 0 := Eq.trans hh h1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,h3]

theorem Pos.proportional (hm : Pos M) (hh : Sym H) (hg : Sym G)
    (ht : tr M H = 0) (hs : tr M G = 0)
    (h0 : G 0 0 = x * H 0 0) (h1 : G 0 1 = x * H 0 1) :
    ∀ i j, G i j = x * H i j := by
  rw [tr_eq hm.symm hh] at ht
  rw [tr_eq hm.symm hg,h0,h1] at hs
  have h2 : G 1 1 = x * H 1 1 := by
    apply mul_left_cancel₀ hm.snd.ne'
    linear_combination hs - x * ht
  unfold Sym at *
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hh,hg,h0,h1,h2]

/-- The two trace identities determine the matrix up to one scalar. -/
theorem matrix_ratio (hm : Pos M) (hn : Sym N) (hh : Sym H) (hg : Sym G)
    (ht : tr M H = 0) (hs : tr M G = 0)
    (hu : tr N H = 0) (hv : tr N G = 0) (hd : det (H 0) (G 0) ≠ 0) :
    ∀ i j, N i j = N 1 1 / M 1 1 * M i j := by
  rw [tr_eq hm.symm hh] at ht
  rw [tr_eq hm.symm hg] at hs
  rw [tr_eq hn hh] at hu
  rw [tr_eq hn hg] at hv
  let x := M 1 1 * N 0 0 - N 1 1 * M 0 0
  let y := 2 * (M 1 1 * N 0 1 - N 1 1 * M 0 1)
  have h1 : x * H 0 0 + y * H 0 1 = 0 := by
    unfold x y
    linear_combination M 1 1 * hu - N 1 1 * ht
  have h2 : x * G 0 0 + y * G 0 1 = 0 := by
    unfold x y
    linear_combination M 1 1 * hv - N 1 1 * hs
  have he : ![x,y] = (0 : Vec) := by
    apply parallel_zero (u := ![-H 0 1,H 0 0]) (v := ![-G 0 1,G 0 0])
    · simpa [det,sub_eq_add_neg,mul_comm,add_comm] using hd
    · simpa [det,sub_eq_add_neg] using h1
    simpa [det,sub_eq_add_neg] using h2
  have hx : x = 0 := congrFun he 0
  have hy : y = 0 := congrFun he 1
  unfold x at hx
  unfold y at hy
  have h₀ : N 0 0 = N 1 1 / M 1 1 * M 0 0 := by
    have := hm.snd
    field_simp
    linarith only [hx]
  have h₁ : N 0 1 = N 1 1 / M 1 1 * M 0 1 := by
    have := hm.snd
    field_simp
    linarith only [hy]
  intro i j
  have h₂ := hm.symm
  unfold Sym at h₂ hn
  fin_cases i <;> fin_cases j <;> simp [hn,h₂,h₀,h₁,div_mul_cancel₀ _ hm.snd.ne']

end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! A harmonic frame is used only for expanding one-forms. No
coordinate substitution in the weak equation is required. -/

open Module Filter Set
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective.Rigid

abbrev Axes := Basis (Fin 2) ℝ Point
abbrev Scalar := Point → ℝ

variable (e : Axes) {z : Point} {F G u v : Scalar} {Ω : Set Point}

def d (i : Fin 2) (f : Scalar) (x : Point) := grad e f x i

theorem d_analytic (hf : AnalyticAt ℝ u z) (i : Fin 2) : AnalyticAt ℝ (d e i u) z :=
  ((ContinuousLinearMap.apply ℝ ℝ (e i)).analyticAt _).comp hf.fderiv

theorem d_comm (hf : AnalyticAt ℝ u z) (i j : Fin 2) :
    d e i (d e j u) z = d e j (d e i u) z := by
  have h1 : ContDiffAt ℝ ω u z := hf.contDiffAt
  have h2 := h1.isSymmSndFDerivAt (by simp)
  unfold d grad
  rw [fderiv_clm_apply hf.fderiv.differentiableAt (differentiableAt_const (e j)),
    fderiv_clm_apply hf.fderiv.differentiableAt (differentiableAt_const (e i))]
  simpa using h2.eq (e i) (e j)

theorem d_plus (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z)
    (i : Fin 2) : d e i (fun x => u x + v x) z = d e i u z + d e i v z := by
  simp [d,grad,fderiv_fun_add hu.differentiableAt hv.differentiableAt]

theorem d_minus (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z)
    (i : Fin 2) : d e i (fun x => u x - v x) z = d e i u z - d e i v z := by
  simp [d,grad,fderiv_fun_sub hu.differentiableAt hv.differentiableAt]

theorem d_mul (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) (i : Fin 2) :
    d e i (fun x => u x * v x) z = u z * d e i v z + v z * d e i u z := by
  change grad e (u*v) z i = _
  simp [d,grad,fderiv_mul hu.differentiableAt hv.differentiableAt]

theorem d_const_mul (hv : AnalyticAt ℝ v z) (i : Fin 2) (t : ℝ) :
    d e i (fun x => t * v x) z = t * d e i v z := by
  rw [d_mul e analyticAt_const hv]
  simp [d,grad]

theorem d_congr (h : u =ᶠ[𝓝 z] v) (i : Fin 2) : d e i u z = d e i v z := by
  rw [d,grad,h.fderiv_eq]; rfl

theorem const_of_d (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hf : AnalyticOnNhd ℝ u Ω)
    (hz : ∀ x ∈ Ω, ∀ i, d e i u x = 0) :
    ∃ c, ∀ x ∈ Ω, u x = c := by
  apply ho.exists_is_const_of_fderiv_eq_zero hc hf.differentiableOn
  intro x hx
  apply ContinuousLinearMap.coe_injective
  apply e.ext
  intro i
  exact hz x hx i

def first (F G u : Scalar) (z : Point) :=
  det (grad e u z) (grad e G z) / det (grad e F z) (grad e G z)
def second (F G u : Scalar) (z : Point) :=
  det (grad e F z) (grad e u z) / det (grad e F z) (grad e G z)

/-- The Hessian corrected by the two frame functions, in the
original spatial coordinates. -/
def jet (F G u : Scalar) (z : Point) : Mat := fun i j =>
  d e i (first e F G u) z * d e j F z + d e i (second e F G u) z * d e j G z

structure Frame (Ω : Set Point) (F G : Scalar) : Prop where
  isOpen : IsOpen Ω
  left : AnalyticOnNhd ℝ F Ω
  right : AnalyticOnNhd ℝ G Ω
  rank : ∀ z ∈ Ω, det (grad e F z) (grad e G z) ≠ 0

theorem det_analytic (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) :
    AnalyticAt ℝ (fun z => det (grad e u z) (grad e v z)) z :=
  ((d_analytic e hu 0).mul (d_analytic e hv 1)).sub ((d_analytic e hu 1).mul (d_analytic e hv 0))

variable {e}

namespace Frame
variable (h : Frame e Ω F G)
include h

theorem mono {Λ : Set Point} (ho : IsOpen Λ) (hs : Λ ⊆ Ω) : Frame e Λ F G :=
  ⟨ho,h.left.mono hs,h.right.mono hs, fun _ hx => h.rank _ (hs hx)⟩

theorem expand (hz : z ∈ Ω) (u : Scalar) (i : Fin 2) :
    d e i u z = first e F G u z * d e i F z + second e F G u z * d e i G z :=
  decompose (h.rank z hz) (grad e u z) i

theorem fst (hu : AnalyticOnNhd ℝ u Ω) : AnalyticOnNhd ℝ (first e F G u) Ω :=
  fun x hx => (det_analytic e (hu x hx) (h.right x hx)).div
    (det_analytic e (h.left x hx) (h.right x hx)) (h.rank _ hx)

theorem snd (hu : AnalyticOnNhd ℝ u Ω) : AnalyticOnNhd ℝ (second e F G u) Ω :=
  fun x hx => (det_analytic e (h.left x hx) (hu x hx)).div
    (det_analytic e (h.left x hx) (h.right x hx)) (h.rank _ hx)

theorem analytic (hu : AnalyticOnNhd ℝ u Ω) (i j : Fin 2) :
    AnalyticOnNhd ℝ (fun x => jet e F G u x i j) Ω :=
  fun x hx => ((d_analytic e (h.fst hu x hx) i).mul (d_analytic e (h.left x hx) j)).add
    ((d_analytic e (h.snd hu x hx) i).mul (d_analytic e (h.right x hx) j))

theorem jet_eq (hu : AnalyticOnNhd ℝ u Ω) (hz : z ∈ Ω) (i j : Fin 2) :
    jet e F G u z i j = d e i (d e j u) z -
      first e F G u z * d e i (d e j F) z - second e F G u z * d e i (d e j G) z := by
  have he : d e j u =ᶠ[𝓝 z] fun x =>
      first e F G u x * d e j F x + second e F G u x * d e j G x :=
    mem_of_superset (h.isOpen.mem_nhds hz) fun _ hx => h.expand hx u j
  have hf := h.fst hu _ hz
  have hg := h.snd hu _ hz
  have hF := d_analytic e (h.left _ hz) j
  have hG := d_analytic e (h.right _ hz) j
  rw [d_congr e he,d_plus e (hf.fun_mul hF) (hg.fun_mul hG),d_mul e hf hF,d_mul e hg hG,jet]
  ring

theorem sym (hu : AnalyticOnNhd ℝ u Ω) (hz : z ∈ Ω) : Sym (jet e F G u z) := by
  rw [Sym,h.jet_eq hu hz,h.jet_eq hu hz,d_comm e (hu _ hz),
    d_comm e (h.left _ hz),d_comm e (h.right _ hz)]

end Frame
end AlternatingHeight.Heat.Effective.Rigid

end

noncomputable section
/-! Products with a pair of distributionally divergence-free vector
fields. This is used first to identify the second-order equations,
then in reverse to recover a constant scalar factor. -/

open Filter Set MeasureTheory
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective.Rigid

abbrev Vector := Point → Vec
abbrev Tensor := Point → Mat

variable {Ω : Set Point} {u v φ : Scalar} {e : Axes} {X Y Z : Vector}

theorem test_mul (h : Test Ω φ) (hu : AnalyticOnNhd ℝ u Ω) : Test Ω (φ*u) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,h.2.1.mul_right,tsupport_mul_subset_left.trans h.2.2⟩
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact h.1.contDiffAt.mul (hu z (h.2.2 hz)).contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with x hx
  simp [show φ x = 0 from image_eq_zero_of_notMem_tsupport hx]

theorem integ_test (h : Test Ω φ) (hu : LocallyIntegrableOn u Ω) :
    Integrable (fun x => φ x * u x) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hu.integrableOn_compact_subset h.2.2 h.2.1).continuousOn_smul
      h.1.continuous.continuousOn h.2.1
  intro x hx
  exact subset_tsupport φ (left_ne_zero_of_mul hx)

def action (e : Axes) (X : Vector) (u : Scalar) (x : Point) :=
  d e 0 u x * X x 0 + d e 1 u x * X x 1

def DivFree (e : Axes) (Ω : Set Point) (X : Vector) :=
  ∀ φ, Test Ω φ → (∫ x, action e X φ x) = 0

def Local (Ω : Set Point) (X : Vector) :=
  ∀ i, LocallyIntegrableOn (fun x => X x i) Ω

def combine (X Y : Vector) (u v : Scalar) : Vector :=
  fun x i => u x * X x i + v x * Y x i

theorem Local.test (h : Local Ω X) (hφ : Test Ω φ) :
    Integrable (action e X φ) :=
  (integ_test (hφ.grad e 0) (h 0)).add (integ_test (hφ.grad e 1) (h 1))

theorem Local.mul (h : Local Ω X) (ho : IsOpen Ω) (hu : AnalyticOnNhd ℝ u Ω) :
    Local Ω (fun x i => u x * X x i) :=
  fun i => (h i).continuousOn_smul ho.isLocallyClosed hu.continuousOn

theorem Local.action (h : Local Ω X) (ho : IsOpen Ω) (hu : AnalyticOnNhd ℝ u Ω) :
    LocallyIntegrableOn (action e X u) Ω := by
  have h1 (i : Fin 2) : AnalyticOnNhd ℝ (d e i u) Ω := fun _ hx => d_analytic e (hu _ hx) i
  exact (h.mul ho (h1 0) 0).add (h.mul ho (h1 1) 1)

theorem action_test (hφ : Test Ω φ) (h : Local Ω X)
    (ho : IsOpen Ω) (hu : AnalyticOnNhd ℝ u Ω) :
    Integrable (fun x => u x * action e X φ x) := by
  apply ((h.mul ho hu).test (e := e) hφ).congr
  filter_upwards with x
  unfold action
  ring

theorem DivFree.parts (h : DivFree e Ω X) (hX : Local Ω X) (ho : IsOpen Ω)
    (hφ : Test Ω φ) (hu : AnalyticOnNhd ℝ u Ω) :
    (∫ x, u x * action e X φ x) = -(∫ x, φ x * action e X u x) := by
  rw [eq_neg_iff_add_eq_zero,← integral_add (action_test hφ hX ho hu)
    (integ_test hφ (hX.action ho hu)),← h _ (test_mul hφ hu)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · have hf := hφ.1.differentiable (by simp) x
    simp only [action,d,grad,fderiv_mul hf (hu x hx).differentiableAt,
      add_apply,smul_apply,smul_eq_mul]
    ring
  simp [action,d,fun i => (hφ.grad e i).out hx,hφ.out hx,
    fun i => ((test_mul hφ hu).grad e i).out hx]

theorem parts (hX : Local Ω X) (hY : Local Ω Y)
    (hx : DivFree e Ω X) (hy : DivFree e Ω Y) (ho : IsOpen Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω) (hφ : Test Ω φ)
    (he : ∀ᵐ x, x ∈ Ω → ∀ i, Z x i = combine X Y u v x i) :
    (∫ x, action e Z φ x) = -(∫ x, φ x * (action e X u x + action e Y v x)) := by
  have ha : (∫ x, action e Z φ x) =
      (∫ x, u x * action e X φ x) + ∫ x, v x * action e Y φ x := by
    rw [← integral_add (action_test hφ hX ho hu) (action_test hφ hY ho hv)]
    apply integral_congr_ae
    filter_upwards [he] with x hi
    by_cases hn : x ∈ Ω
    · simp only [action,hi hn,combine]
      ring
    simp [action,d,fun i => (hφ.grad e i).out hn]
  simp only [ha,hx.parts hX ho hφ hu,hy.parts hY ho hφ hv,mul_add,
    integral_add (integ_test hφ (hX.action (e := e) ho hu))
      (integ_test hφ (hY.action (e := e) ho hv))]
  ring

theorem combination_zero (hX : Local Ω X) (hY : Local Ω Y)
    (hx : DivFree e Ω X) (hy : DivFree e Ω Y) (hz : DivFree e Ω Z) (ho : IsOpen Ω)
    (hu : AnalyticOnNhd ℝ u Ω) (hv : AnalyticOnNhd ℝ v Ω)
    (he : ∀ᵐ x, x ∈ Ω → ∀ i, Z x i = combine X Y u v x i) :
    ∀ᵐ x, x ∈ Ω → action e X u x + action e Y v x = 0 := by
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hX.action (e := e) ho hu).add (hY.action ho hv))
  intro φ h h1 h2
  have hφ : Test Ω φ := ⟨h,h1,h2⟩
  have h3 := parts hX hY hx hy ho hu hv hφ he
  rw [hz _ hφ] at h3
  exact neg_eq_zero.mp h3.symm

end AlternatingHeight.Heat.Effective.Rigid
