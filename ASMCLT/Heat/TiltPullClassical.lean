module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.PSeries
public import ASMCLT.Heat.TiltPullChart
public import ASMCLT.Heat.WeakODE

@[expose] public section

noncomputable section
open Finset Filter Set Metric
open scoped BoundedContinuousFunction Topology NNReal ENNReal Classical

namespace AlternatingHeight.Heat.Radial.Modes

theorem series_scalar {A : ℝ → ℝ} {y : ℝ} (ha : AnalyticAt ℝ A y) :
    ∃ u : ℕ → ℝ, (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n, |u n| ≤ C * D ^ n) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), HasSum (fun n => s ^ n * u n) (A (y+s)) := by
  obtain ⟨p,r,hp⟩ := ha
  obtain ⟨t,ht,htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨C,hC,hb⟩ := p.norm_mul_pow_le_of_lt_radius (htr.trans_le hp.r_le)
  refine ⟨p.coeff, ⟨C, (t:ℝ)⁻¹, hC, inv_pos.mpr ht', fun n => ?_⟩, ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa only [p.norm_apply_eq_norm_coef, Real.norm_eq_abs] using hb n
  · simpa only [p.apply_eq_pow_smul_coeff,smul_eq_mul] using hp.eventually_hasSum

abbrev Seq := ℤ →ᵇ ℝ

private def fps (b : ℕ → Seq) : FormalMultilinearSeries ℝ ℝ Seq :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (b n)

private theorem fps_coeff (b : ℕ → Seq) (n : ℕ) : (fps b).coeff n = b n := by
  simp [fps, FormalMultilinearSeries.coeff]

theorem series_seq {b : ℕ → Seq} {C D : ℝ} (hd : 0 < D)
    (hb : ∀ n, ‖b n‖ ≤ C * D ^ n) :
    ∃ F : ℝ → Seq, AnalyticAt ℝ F 0 ∧ F 0 = b 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : ℤ,
        HasSum (fun n => s ^ n * b n i) (F s i) ∧
        HasSum (fun n : ℕ => s ^ n * ((n+1:ℝ) * b (n+1) i)) (deriv F s i) ∧
        HasDerivAt (fun t => F t i) (deriv F s i) s := by
  let r : ℝ≥0 := ⟨D⁻¹, by positivity⟩
  have hr : 0 < (r : ℝ≥0∞) := by
    exact_mod_cast (show 0 < r from inv_pos.mpr hd)
  have hp := (fps b).hasFPowerSeriesOnBall (hr.trans_le ((fps b).le_radius_of_bound C fun n => by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, fps_coeff]
    change ‖b n‖ * (D⁻¹)^n ≤ C
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hb n))
  refine ⟨_, hp.analyticAt, ?_, ?_⟩
  · simpa [fps_coeff] using (hp.coeff_zero fun _ => (1:ℝ)).symm
  filter_upwards [hp.eventually_hasSum,hp.fderiv.eventually_hasSum,
    hp.analyticAt.eventually_analyticAt] with s hs ht ha i
  let e : Seq →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ i
  have hu := (ContinuousLinearMap.apply ℝ Seq (1:ℝ)).hasSum ht
  refine ⟨?_, ?_, e.hasFDerivAt.comp_hasDerivAt s ha.differentiableAt.hasDerivAt⟩
  · simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff,fps_coeff,e] using e.hasSum hs

  · simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ContinuousLinearMap.apply_apply,
      smul_apply, FormalMultilinearSeries.derivSeries_coeff_one, fps_coeff,
      zero_add] at hu
    have hv := e.hasSum hu
    simp only [map_smul,e,BoundedContinuousFunction.evalCLM_apply,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hv
    exact hv

theorem cauchy {u b : ℕ → ℝ} {s a c : ℝ}
    (hu : HasSum (fun n => s ^ n * u n) a) (hb : HasSum (fun n => s ^ n * b n) c) :
    HasSum (fun n => s ^ n * ∑ j ∈ range (n+1), u j * b (n-j)) (a*c) := by
  have h := hasSum_sum_range_mul_of_summable_norm hu.summable.norm hb.summable.norm
  rw [hu.tsum_eq,hb.tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [show s^n = s^j * s^(n-j) by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hj |> Nat.le_of_lt_succ)]]
  ring

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Uniform majorization of a linearly growing family of two by two systems. -/

open Finset Filter Set Metric
open scoped Topology Classical

namespace AlternatingHeight.Heat.Radial.Modes

variable (u : Bool → ℕ → ℝ) (k x : Bool → ℤ → ℝ)

def coef : ℕ → Bool → ℤ → ℝ
  | 0, a, i => x a i
  | n+1, a, i =>
    k a i * (∑ j ∈ range (n+1), u a j * coef (n-j) (!a) i) / ((n:ℝ)+1)
termination_by n _ _ => n
decreasing_by omega

private theorem choose_mono (m n j : ℕ) :
    (m + (n-j)).choose (n-j) ≤ (m+n).choose n := by
  have he (l : ℕ) : (m+l).choose l = (m+l).choose m := by
    simpa using (Nat.choose_symm (show m ≤ m+l by omega))
  rw [he,he]
  exact Nat.choose_le_choose _ (by omega)

private theorem scaled_choose (m n : ℕ) {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    q^m * (↑((m+n).choose n) : ℝ) ≤ ((1-q)⁻¹)^n := by
  have hp := sub_pos.mpr h1
  have ht := single_le_sum
    (f := fun j => (1-q)^j*q^(m+n-j)*↑((m+n).choose j))
    (s := range (m+n+1)) (fun _ _ => by positivity)
    (show n ∈ range (m+n+1) from mem_range.mpr (by omega))
  rw [← add_pow, sub_add_cancel, one_pow, Nat.add_sub_cancel] at ht
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  convert ht using 1
  ring

variable {u k x}
private theorem major {A B C D L q : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hd : 0 < D) (hl : 0 < L) (hq : 0 < q)
    (hd₁ : 2 * B ≤ D) (hd₂ : L * A * 2 ≤ D)
    (hu : ∀ a j, |u a j| ≤ A * B^j)
    (hk : ∀ a (i : ℤ), |k a i| ≤ L * ((i.natAbs:ℝ)+1))
    (hx : ∀ a (i : ℤ), |x a i| ≤ C * q^i.natAbs)
    (i : ℤ) (n : ℕ) (a : Bool) :
    |coef u k x n a i| ≤ C * q^i.natAbs * D^n * ↑((i.natAbs + n).choose n) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => simpa [coef] using hx a i
    | succ n =>
      let m := i.natAbs
      let K := C * q^m * D^n * ↑((m+n).choose n)
      have hK : 0 ≤ K := by unfold K; positivity
      have hsum :
          |∑ j ∈ range (n+1), u a j * coef u k x (n-j) (!a) i| ≤ A*K*2 := by
        apply (abs_sum_le_sum_abs _ _).trans
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le (n+1)) (by positivity : 0 ≤ A*K))
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul]
        have ht : B^j * D^(n-j) ≤ (1/2)^j * D^n := by
          have h := pow_le_pow_left₀ hb.le (show B ≤ (1/2:ℝ)*D by linarith) j
          apply (mul_le_mul_of_nonneg_right h (show 0 ≤ D^(n-j) by positivity)).trans
          rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
        apply (mul_le_mul (hu a j) (ih (n-j) (by omega) (!a)) (abs_nonneg _) (by positivity)).trans
        have hh : (↑((m+(n-j)).choose (n-j)) : ℝ) ≤ ↑((m+n).choose n) := by
          exact_mod_cast choose_mono m n j
        have h := mul_le_mul ht hh (by positivity) (by positivity)
        convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A*C*q^m) using 1 <;>
          simp only [K,m] <;> ring

      rw [coef, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)+1),
        div_le_iff₀ (by positivity)]
      apply (mul_le_mul (hk a i) hsum (abs_nonneg _) (by positivity)).trans
      calc
        _ = (L*A*2) * ((m:ℝ)+1) * K := by unfold m; ring
        _ ≤ D * ((m:ℝ)+n+1) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd₂ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by positivity) hd.le) hK
        _ = _ := by
          have he : ((m:ℝ)+n+1) * ↑((m+n).choose n) = ↑((m+n+1).choose (n+1)) * ((n:ℝ)+1) := by
            exact_mod_cast Nat.add_one_mul_choose_eq (m+n) n
          unfold K
          change _ = C*q^m*D^(n+1)*↑((m+n+1).choose (n+1))*((n:ℝ)+1)
          linear_combination (C*q^m*D^(n+1)) * he

def Geom (u : Bool → ℕ → ℝ) := ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ a j, |u a j| ≤ A * B^j
def OrderOne (k : Bool → ℤ → ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ a (i : ℤ), |k a i| ≤ L * ((i.natAbs:ℝ)+1)
def Decays (x : Bool → ℤ → ℝ) :=
  ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ a i, |x a i| ≤ C * q^i.natAbs

theorem coef_series (hu : Geom u) (hk : OrderOne k) (hx : Decays x) (a : Bool) :
    ∃ F : ℝ → Seq, AnalyticAt ℝ F 0 ∧ (∀ i, F 0 i = x a i) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : ℤ,
        HasSum (fun n => s ^ n * coef u k x n a i) (F s i) ∧
        HasSum (fun n : ℕ => s ^ n * ((n+1:ℝ) * coef u k x (n+1) a i)) (deriv F s i) ∧
        HasDerivAt (fun t => F t i) (deriv F s i) s := by
  obtain ⟨A,B,ha,hb,hu⟩ := hu
  obtain ⟨L,hl,hk⟩ := hk
  obtain ⟨C,q,hc,hq,h1,hx⟩ := hx
  let D := max (2 * B) (L * A * 2)
  let E := D * (1-q)⁻¹
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < E := by unfold E; exact mul_pos hd (inv_pos.mpr (sub_pos.mpr h1))
  have h (n : ℕ) (i : ℤ) : ‖coef u k x n a i‖ ≤ C * E^n := by
    rw [Real.norm_eq_abs]
    apply (major ha hb hc hd hl hq (le_max_left _ _) (le_max_right _ _) hu hk hx i n a).trans
    convert mul_le_mul_of_nonneg_left (scaled_choose i.natAbs n hq h1)
      (by positivity : 0 ≤ C * D^n) using 1 <;> (try unfold E) <;> ring
  let b : ℕ → Seq := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (coef u k x n a) continuous_of_discreteTopology _ (h n)
  obtain ⟨F,hF,h0,hs⟩ := series_seq (b := b) he fun n =>
    (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ C * E^n)).mpr (h n)
  refine ⟨F,hF,fun i => ?_,hs⟩
  rw [h0]
  change coef u k x 0 a i = _
  rw [coef]

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Exponential decay at a point yields locally analytic dependence in the sup norm. -/

open Finset Filter Set Metric
open scoped Topology Classical NNReal

namespace AlternatingHeight.Heat.Radial.Modes

private theorem unique {f g : ℝ → Bool → ℝ} {b : Bool → ℝ → ℝ} {c d : ℝ}
    (h0 : 0 ∈ Ioo c d) (he : f 0 = g 0)
    (hb : ∀ t ∈ Ioo c d, ∀ a, ContinuousAt (b a) t)
    (hf : ∀ t ∈ Ioo c d, ∀ a, HasDerivAt (fun s => f s a) (b a t * f t (!a)) t)
    (hg : ∀ t ∈ Ioo c d, ∀ a, HasDerivAt (fun s => g s a) (b a t * g t (!a)) t) :
    EqOn f g (Ioo c d) := by
  intro t ht
  let l := (c + min t 0) / 2
  let r := (d + max t 0) / 2
  have hs : Icc l r ⊆ Ioo c d := by
    have h₁ := lt_min ht.1 h0.1
    have h₂ := max_lt ht.2 h0.2
    intro s h
    unfold l r at h
    constructor <;> linarith [h.1,h.2]
  have hJ := Ioo_subset_Icc_self.trans hs
  have hB : ContinuousOn (fun s a => b a s) (Icc l r) :=
    continuousOn_pi.mpr fun a s h => (hb s (hs h) a).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let v := fun s (x : Bool → ℝ) a => b a s * x (!a)
  have hv (s : ℝ) (h : s ∈ Ioo l r) :
      LipschitzOnWith C.toNNReal (v s) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply dist_pi_le_iff'.mpr
    intro a
    have ha : |b a s| ≤ C.toNNReal := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (fun j => b j s) a).trans
        ((hC s (Ioo_subset_Icc_self h)).trans (Real.le_coe_toNNReal C))
    unfold v
    rw [Real.dist_eq,←mul_sub,abs_mul,←Real.dist_eq]
    exact mul_le_mul ha (dist_le_pi_dist x y (!a)) dist_nonneg (by positivity)
  have h₁ : 0 ∈ Ioo l r := by
    unfold l r
    constructor <;> linarith [min_le_right t (0:ℝ), le_max_right t (0:ℝ), h0.1,h0.2]
  have h₂ : t ∈ Ioo l r := by
    unfold l r
    constructor <;> linarith [min_le_left t (0:ℝ), le_max_left t (0:ℝ), ht.1,ht.2]
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) hv h₁
    (fun s h => ⟨hasDerivAt_pi.mpr (hf s (hJ h)), trivial⟩)
    (fun s h => ⟨hasDerivAt_pi.mpr (hg s (hJ h)), trivial⟩) he h₂

private theorem pair_series {A : Bool → ℝ → ℝ} {y : ℝ} (ha : ∀ a, AnalyticAt ℝ (A a) y) :
    ∃ u, Geom u ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ a, HasSum (fun n => s ^ n * u a n) (A a (y+s)) := by
  choose u h using fun a => series_scalar (ha a)
  choose C D hB using fun a => (h a).1
  have hp a := (hB a).1
  have hq a := (hB a).2.1
  refine ⟨u,⟨max (C true) (C false),max (D true) (D false),
    lt_max_of_lt_left (hp _),lt_max_of_lt_left (hq _), ?_⟩, eventually_all.mpr fun a => (h a).2⟩
  intro a n
  apply (hB a).2.2 n |>.trans
  exact mul_le_mul (by cases a <;> simp) (pow_le_pow_left₀ (hq a).le
    (by cases a <;> simp) _) (pow_nonneg (hq a).le _) ((hp true).le.trans (le_max_left _ _))

variable {A : Bool → ℝ → ℝ} {k : Bool → ℤ → ℝ} {y : ℝ}

private theorem construct {x : Bool → ℤ → ℝ} (ha : ∀ a, AnalyticAt ℝ (A a) y)
    (hk : OrderOne k) (hx : Decays x) :
    ∃ F : Bool → ℝ → Seq, (∀ a, AnalyticAt ℝ (F a) 0) ∧
      (∀ a i, F a 0 i = x a i) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ a i, HasDerivAt (fun t => F a t i)
        (k a i * (A a (y+s) * F (!a) s i)) s := by
  obtain ⟨u,hu,hs⟩ := pair_series ha
  choose F hF using coef_series hu hk hx
  refine ⟨F,fun a => (hF a).1, fun a => (hF a).2.1, ?_⟩
  filter_upwards [hs, eventually_all.mpr (fun a => (hF a).2.2)] with s h₁ h₂ a i
  have h := cauchy (h₁ a) (h₂ (!a) i).1
  have he : deriv (F a) s i = k a i * (A a (y+s) * F (!a) s i) := by
    apply (h₂ a i).2.1.unique
    refine (h.mul_left (k a i)).congr_fun fun n => ?_
    rw [coef,mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    ring
  rw [← he]
  exact (h₂ a i).2.2

theorem lift {Z : Bool → ℤ → ℝ → ℝ}
    (ha : ∀ a, AnalyticAt ℝ (A a) y) (hk : OrderOne k)
    (hx : Decays (fun a i => Z a i y))
    (hz : ∀ᶠ t in 𝓝 y, ∀ a i, HasDerivAt (Z a i) (k a i * (A a t * Z (!a) i t)) t) :
    ∃ F : Bool → ℝ → Seq, (∀ a, AnalyticAt ℝ (F a) y) ∧
      ∀ᶠ t in 𝓝 y, ∀ a i, F a t i = Z a i t := by
  obtain ⟨F,hF,h0,h⟩ := construct ha hk hx
  have ht : Tendsto (fun s : ℝ => y+s) (𝓝 0) (𝓝 y) := by
    simpa using (show Tendsto (fun s : ℝ => y+s) (𝓝 0) (𝓝 (y+0)) from tendsto_const_nhds.add tendsto_id)
  have hA := eventually_all.mpr fun a => (ha a).eventually_analyticAt
  obtain ⟨c,d,⟨hc,hd⟩,hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.and (ht.eventually (hz.and hA)))
  refine ⟨fun a t => F a (t-y), fun a => ?_, ?_⟩
  · have hfa : AnalyticAt ℝ (F a) (y-y) := by simpa using hF a
    exact hfa.comp (f := fun t => t-y) (analyticAt_id.sub analyticAt_const)
  have ht' : Tendsto (fun t : ℝ => t-y) (𝓝 y) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t-y) (𝓝 y) (𝓝 (y-y)) from tendsto_id.sub tendsto_const_nhds)
  filter_upwards [ht'.eventually (Ioo_mem_nhds hc hd)] with t ht a i
  have eq : EqOn (fun s a => F a s i) (fun s a => Z a i (y+s)) (Ioo c d) := by
    refine unique (b := fun a s => k a i * A a (y+s)) ⟨hc,hd⟩
      (funext fun a => by simp [h0]) ?_ ?_ ?_
    · intro s hs a
      exact continuousAt_const.mul (((hJ hs).2.2 a).continuousAt.comp
        (continuousAt_const.add continuousAt_id))
    · intro s hs a
      simpa only [mul_assoc] using (hJ hs).1 a i
    · intro s hs a
      have he := ((hJ hs).2.1 a i).comp s ((hasDerivAt_id' s).const_add y)
      simpa only [Function.comp_def,mul_one,mul_assoc] using he
  simpa only [show y + (t - y) = t by ring] using congrFun (eq ht) a

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
open Real Filter
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Modes

variable {q ω : ℝ}

theorem weight_sum (hq : 0 < q) (h1 : q < 1) :
    Summable (fun i : ℤ => q^i.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using summable_geometric_of_lt_one hq.le h1

theorem weighted_sum (hq : 0 < q) (h1 : q < 1) (f : Seq) :
    Summable (fun i : ℤ => q^i.natAbs * f i) := by
  apply ((weight_sum hq h1).mul_right ‖f‖).of_norm_bounded
  intro i
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < q^i.natAbs)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm i) (by positivity)

theorem functional (hq : 0 < q) (h1 : q < 1) :
    ∃ l : Seq →L[ℝ] ℝ, ∀ f : Seq, l f = ∑' i : ℤ, q^i.natAbs * f i := by
  let l : Seq →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑' i : ℤ, q^i.natAbs * f i
      map_add' := fun f g => by
        simp only [BoundedContinuousFunction.add_apply,mul_add]
        exact (weighted_sum hq h1 f).tsum_add (weighted_sum hq h1 g)
      map_smul' := fun r f => by
        simp only [RingHom.id_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,
          ← tsum_mul_left]
        exact tsum_congr fun _ => by ring }
  have hb (f : Seq) : ‖l f‖ ≤ (∑' i : ℤ, q^i.natAbs) * ‖f‖ := by
    refine (norm_tsum_le_tsum_norm (weighted_sum hq h1 f).norm).trans ?_
    rw [← tsum_mul_right]
    apply (weighted_sum hq h1 f).norm.tsum_le_tsum _ ((weight_sum hq h1).mul_right ‖f‖)
    intro i
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < q^i.natAbs)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm i) (by positivity)
  exact ⟨l.mkContinuous _ hb, fun _ => rfl⟩

def wave (a : Bool) (t : ℝ) := if a then cos t else sin t

theorem horizontal (hω : 0 < ω) (hq : 0 < q) (h1 : q < 1) (x : ℝ) :
    ∃ F : Bool → ℝ → Seq, (∀ a, AnalyticAt ℝ (F a) x) ∧
      ∀ᶠ t in 𝓝 x, ∀ a (i : ℤ), F a t i = q^i.natAbs * wave a (i*ω*t) := by
  let k := fun (a : Bool) (i : ℤ) => if a then -(i*ω) else i*ω
  have hk : OrderOne k := by
    refine ⟨ω,hω,fun a i => ?_⟩
    have hi : |(i:ℝ)| = i.natAbs := by simp
    have h : |i*ω| ≤ ω * ((i.natAbs:ℝ)+1) := by
      rw [abs_mul,abs_of_pos hω,hi]
      linarith
    unfold k
    split <;> simpa using h
  let H := fun (a : Bool) (i : ℤ) (t : ℝ) => q^i.natAbs * wave a (i*ω*t)
  have hx : Decays (fun a i => H a i x) := by
    refine ⟨1,q,one_pos,hq,h1,fun a i => ?_⟩
    unfold H wave
    rw [one_mul,abs_mul, abs_of_pos (by positivity : 0 < q^i.natAbs)]
    apply mul_le_of_le_one_right (by positivity)
    split
    · exact abs_cos_le_one _
    · exact abs_sin_le_one _
  refine lift (A := fun _ _ => 1) (fun _ => analyticAt_const) hk hx
    (Eventually.of_forall fun t a i => ?_)
  have h := (hasDerivAt_id' t).const_mul (i*ω)
  cases a
  · convert h.sin.const_mul (q^i.natAbs) using 1
    · simp [wave]
    simp [k,wave]
    ring
  · convert h.cos.const_mul (q^i.natAbs) using 1
    · simp [wave]
    simp [k,wave]
    ring

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
open Filter
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Modes

variable {ω y : ℝ} {σ : ℝ → ℝ} {Z W : ℤ → ℝ → ℝ}

private theorem order (hω : 0 < ω) :
    OrderOne (fun a => if a then rate ω else freq ω) := by
  refine ⟨ω+1, by positivity, fun a i => ?_⟩
  have h : |freq ω i| ≤ (ω+1) * ((i.natAbs:ℝ)+1) := by
    unfold freq
    rw [abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i.natAbs]
  cases a
  · exact h
  · change |rate ω i| ≤ _
    unfold rate
    split
    · subst i
      simp [hω.le]
    · exact h

theorem Pair.vertical (h : Pair σ ω Z W) (hω : 0 < ω) (hy : 0 < y)
    (ha : AnalyticAt ℝ σ y) (hp : 0 < σ y) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ F : ℝ → Seq, AnalyticAt ℝ F y ∧
      ∀ᶠ t in 𝓝 y, ∀ i : ℤ, F t i = Z i t / (q^2)^i.natAbs := by
  obtain ⟨C,q,hC,hq,h1,hb⟩ := h.decay hω hy ha.continuousAt hp
  let A := fun (a : Bool) => if a then (fun t => (σ t)⁻¹) else σ
  let H := fun (a : Bool) (i : ℤ) (t : ℝ) =>
    (if a then Z i t else W i t) / (q^2)^i.natAbs
  have hA : ∀ a, AnalyticAt ℝ (A a) y := by
    intro a
    cases a
    · exact ha
    · exact ha.inv hp.ne'
  have hx : Decays (fun a i => H a i y) := by
    refine ⟨C,q,hC,hq,h1,fun a i => ?_⟩
    unfold H
    rw [abs_div,abs_of_pos (by positivity : 0 < (q^2)^i.natAbs),
      div_le_iff₀ (by positivity),mul_assoc,← mul_pow,show q*q^2 = q^3 by ring]
    split
    · exact (hb i).1
    · exact (hb i).2
  have hz : ∀ᶠ t in 𝓝 y, ∀ a i, HasDerivAt (H a i)
      ((if a then rate ω else freq ω) i * (A a t * H (!a) i t)) t := by
    filter_upwards [lt_mem_nhds hy] with t ht a i
    cases a
    · convert (h.bot t ht i).div_const ((q^2)^i.natAbs) using 1
      · simp [H]
      simp [A,H]
      ring
    · convert (h.top t ht i).div_const ((q^2)^i.natAbs) using 1
      · simp [H]
      simp [A,H]
      ring
  obtain ⟨F,hF,he⟩ := lift hA (order hω) hx hz
  exact ⟨q,hq,h1,F true,hF true,he.mono fun _ ht => ht true⟩

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Local analytic reconstruction for the separated radial equation. -/

open Filter Real
open scoped Topology

namespace AlternatingHeight.Heat.Radial.Modes
open Effective Effective.Rigid Effective.Rigid.Jet

variable {ω : ℝ} {Z W : ℤ → ℝ → ℝ} {ρ : Plane → ℝ}

private theorem expansion (hρ : Conductivity ρ) (hω : 0 < ω)
    (h : Pair (fun y => ρ (0,y)) ω Z W) (a : Bool) (z : Plane) (hz : z ∈ cylinder) :
    Summable (fun i => Z i z.2) ∧
    Summable (fun i : ℤ => wave a (i*ω*z.1) * Z i z.2) ∧
    AnalyticAt ℝ (fun t : Plane => ∑' i : ℤ, wave a (i*ω*t.1) * Z i t.2) z := by
  have ha : AnalyticAt ℝ (fun y => ρ (0,y)) z.2 :=
    (hρ.analytic (0,z.2) hz).comp (analyticAt_const.prod analyticAt_id)
  have hp := hρ.pos (0,z.2) hz
  obtain ⟨q,hq,h1,F,hF,he⟩ := h.vertical hω hz ha hp
  obtain ⟨G,hG,hg⟩ := horizontal hω hq h1 z.1
  obtain ⟨l,hl⟩ := functional hq h1
  let H := fun t : Plane => G a t.1 * F t.2
  have hH : AnalyticAt ℝ H z :=
    ((hG a).comp (f := Prod.fst) analyticAt_fst).mul (hF.comp (f := Prod.snd) analyticAt_snd)
  have hE : ∀ᶠ t in 𝓝 z, ∀ i : ℤ, q^i.natAbs * H t i = wave a (i*ω*t.1) * Z i t.2 := by
    filter_upwards [(continuousAt_fst (p := z)).eventually hg,
      (continuousAt_snd (p := z)).eventually he] with t ht ht' i
    change q^i.natAbs * (G a t.1 i * F t.2 i) = _
    rw [ht a i,ht' i,pow_right_comm q 2 i.natAbs]
    field_simp
  refine ⟨?_,(weighted_sum hq h1 (H z)).congr hE.self_of_nhds, ?_⟩
  · have hh : q^2 < 1 := pow_lt_one₀ hq.le h1 (by decide)
    apply (weighted_sum (sq_pos_of_pos hq) hh (F z.2)).congr
    intro i
    rw [he.self_of_nhds i, mul_div_cancel₀ _ (by positivity)]
  · refine ((l.analyticAt _).comp hH).congr ?_
    filter_upwards [hE] with t ht
    exact (hl (H t)).trans (tsum_congr ht)

theorem analytic {u : Plane → ℝ} {Zc Wc Zs Ws : ℤ → ℝ → ℝ}
    (hρ : Conductivity ρ) (hω : 0 < ω)
    (hc : Pair (fun y => ρ (0,y)) ω Zc Wc) (hs : Pair (fun y => ρ (0,y)) ω Zs Ws)
    (he : ∀ x y : ℝ, 0 < y → Summable (fun i => Zc i y) → Summable (fun i => Zs i y) →
      u (x,y) = ∑' i : ℤ, (cos (i*ω*x) * Zc i y + sin (i*ω*x) * Zs i y)) :
    AnalyticOnNhd ℝ u cylinder := by
  intro z hz
  have c := expansion hρ hω hc true
  have s := expansion hρ hω hs false
  refine ((c z hz).2.2.add (s z hz).2.2).congr ?_
  filter_upwards [(continuousAt_snd (p := z)).eventually (lt_mem_nhds (show 0 < z.2 from hz))]
    with t ht
  exact ((c t ht).2.1.tsum_add (s t ht).2.1).symm.trans
    (he t.1 t.2 ht (c t ht).1 (s t ht).1).symm

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! From the distributional equation to analytic regularity on a
cylinder. Only continuity and periodicity are required of the initial
solution. -/

open scoped Real

namespace AlternatingHeight.Heat.Radial.Modes
open Effective.Rigid Effective.Rigid.Jet

variable {u ρ : Scalar} {P ω : ℝ}

private theorem family (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (hp : 0 < P) (hper : Period u P) (he : Distribution ρ u)
    (hω : 0 < ω) {w : ℤ → ℝ → ℝ} (hw : ∀ i, Angular P (freq ω i) (w i)) :
    ∃ W, Pair (axial ρ) ω (fun i => moment u P (w i)) W := by
  choose W hW using fun i => Effective.weak_ode
    (axial_analytic hρ) (axial_pos hρ) (moment_cont hu hp (hw i))
    (angular_weak hρ hu hp hper he (hw i))
  refine ⟨_,normalize hω (axial_analytic hρ).continuousOn (axial_pos hρ) hW ?_⟩
  intro a ha b
  obtain ⟨C,hC⟩ := moment_bound hu hp ha b
  exact ⟨C,fun t ht i => hC t ht (hw i)⟩

theorem extract (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (hp : 0 < P) (hper : Period u P) (he : Distribution ρ u) :
    ∃ ω > (0:ℝ), ∃ Zc Wc Zs Ws : ℤ → ℝ → ℝ,
      Pair (fun y => ρ (0,y)) ω Zc Wc ∧ Pair (fun y => ρ (0,y)) ω Zs Ws ∧
      ∀ x y : ℝ, 0 < y → Summable (fun i => Zc i y) → Summable (fun i => Zs i y) →
        u (x,y) = ∑' i : ℤ, (Real.cos (i*ω*x) * Zc i y + Real.sin (i*ω*x) * Zs i y) := by
  have hω : 0 < 2*π/P := by positivity
  obtain ⟨Wc,hc⟩ := family hρ hu hp hper he hω (cosine_angular hp)
  obtain ⟨Ws,hs⟩ := family hρ hu hp hper he hω (sine_angular hp)
  refine ⟨_,hω,_,Wc,_,Ws,hc,hs,?_⟩
  exact fun x _ hy c s => synthesize hp (slice_cont hu hy) (slice_period hper hy) c s x

theorem distribution_analytic (hρ : Conductivity ρ) (hu : ContinuousOn u cylinder)
    (hp : 0 < P) (hper : Period u P) (he : Distribution ρ u) :
    AnalyticOnNhd ℝ u cylinder := by
  obtain ⟨_,hω,_,_,_,_,hc,hs,h⟩ := extract hρ hu hp hper he
  exact analytic hρ hω hc hs h

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! Once analyticity has been proved, a single integration by parts
turns the distributional law into the ordinary conductivity equation. -/

open Filter Set Module
open MeasureTheory

namespace AlternatingHeight.Heat.Radial.Modes
open Effective Effective.Rigid Effective.Rigid.Jet

variable {ρ u : Scalar} {P : ℝ}

theorem Distribution.strong (he : Distribution ρ u) (hρ : Conductivity ρ)
    (hu : AnalyticOnNhd ℝ u cylinder) : Jet.Harmonic ρ u := by
  apply weak_to_strong hρ hu cylinder_open (Subset.refl _) ⟨(0,1),(one_pos : (0:ℝ) < 1)⟩
  intro φ hφ
  let D := fun w (_ : Plane) => direction axes w
  have hl (w : Plane) : Local cylinder (D w) :=
    fun _ => continuousOn_const.locallyIntegrableOn cylinder_open.measurableSet
  have hx : Effective.Test cylinder (ρ * dx φ) := by
    rw [mul_comm]
    simpa only [d,Effective.grad,axes,Basis.finTwoProd_zero] using!
      test_mul (hφ.grad axes 0) hρ.analytic
  have hy : Effective.Test cylinder (ρ * dy φ) := by
    rw [mul_comm]
    simpa only [d,Effective.grad,axes,Basis.finTwoProd_one] using!
      test_mul (hφ.grad axes 1) hρ.analytic
  have h₁ := (constant_free axes cylinder (1,0)).parts (hl _) cylinder_open hx hu
  have h₂ := (constant_free axes cylinder (0,1)).parts (hl _) cylinder_open hy hu
  have h3 := he φ hφ
  have ia := action_test (e := axes) hx (hl (1,0)) cylinder_open hu
  have ib := action_test (e := axes) hy (hl (0,1)) cylinder_open hu
  have ic := integ_test hx ((hl (1,0)).action (e := axes) cylinder_open hu)
  have id := integ_test hy ((hl (0,1)).action (e := axes) cylinder_open hu)
  simp only [D,action_direction] at h₁ h₂ ia ib ic id
  simp only [dx,dy,mul_add] at h3
  rw [integral_add ia ib, h₁, h₂,← neg_add,← integral_add ic id,neg_eq_zero] at h3
  rw [← h3]
  apply integral_congr_ae
  filter_upwards with z
  simp only [action,current,d,Effective.grad,axes,Basis.finTwoProd_zero,Basis.finTwoProd_one,
    Pi.mul_apply,dx,dy]
  ring

theorem Distribution.regular (he : Distribution ρ u) (hρ : Conductivity ρ)
    (hu : ContinuousOn u cylinder) (hp : 0 < P) (hper : Period u P) :
    AnalyticOnNhd ℝ u cylinder ∧ Jet.Harmonic ρ u :=
  let ha := distribution_analytic hρ hu hp hper he
  ⟨ha,he.strong hρ ha⟩

end AlternatingHeight.Heat.Radial.Modes

end

noncomputable section
/-! For C² harmonic coordinates the same mode argument supplies analyticity. -/

open Filter Set
open MeasureTheory
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Radial.Modes
open Effective Effective.Rigid Effective.Rigid.Jet

variable {ρ φ u : Scalar}

private def D (a : Plane) (f : Scalar) (x : Plane) := fderiv ℝ f x a

private theorem testD (a : Plane) (h : Effective.Test cylinder φ) :
    Effective.Test cylinder (D a φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (by simp)
  exact ⟨hd.clm_apply contDiff_const,h.2.1.fderiv_apply ℝ a,
    (tsupport_fderiv_apply_subset ℝ a).trans h.2.2⟩

private theorem parts (a : Plane) (hu : ∀ z ∈ cylinder, ContDiffAt ℝ 1 u z)
    (hφ : Effective.Test cylinder φ) :
    Integrable (fun z => u z * D a φ z) ∧ Integrable (fun z => D a u z * φ z) ∧
    (∫ z, u z * D a φ z) = -(∫ z, D a u z * φ z) := by
  have hl : LocallyIntegrableOn u cylinder :=
    (show ContinuousOn u cylinder from fun z hz =>
      (hu _ hz).continuousAt.continuousWithinAt).locallyIntegrableOn cylinder_open.measurableSet
  have hd : LocallyIntegrableOn (D a u) cylinder := by
    refine ContinuousOn.locallyIntegrableOn ?_ cylinder_open.measurableSet
    exact fun z hz => (((hu z hz).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have h₁ : Integrable (fun z => u z * D a φ z) := by
    simp_rw [mul_comm (u _)]
    exact integ_test (testD a hφ) hl
  have h₂ : Integrable (fun z => D a u z * φ z) := by
    simp_rw [mul_comm (D a u _)]
    exact integ_test hφ hd
  have h₃ : Integrable (fun z => u z * φ z) := by
    simp_rw [mul_comm (u _)]
    exact integ_test hφ hl
  exact ⟨h₁,h₂,integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := u) (g := φ) (f' := D a u) (g' := D a φ)
    (v := a) h₂ h₁ h₃
    (fun z hz => ((hu _ (hφ.2.2 hz)).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt _)
    (fun z _ => (hφ.1.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _)⟩

private theorem exchange (a : Plane) (hρ : Conductivity ρ)
    (hu : ∀ z ∈ cylinder, ContDiffAt ℝ 2 u z) (hφ : Effective.Test cylinder φ) :
    Integrable (fun z => u z * D a (ρ * D a φ) z) ∧
    Integrable (fun z => D a (ρ * D a u) z * φ z) ∧
    (∫ z, u z * D a (ρ * D a φ) z) = ∫ z, D a (ρ * D a u) z * φ z := by
  have ht : Effective.Test cylinder (ρ * D a φ) := by
    rw [mul_comm]
    exact test_mul (testD a hφ) hρ.analytic
  have hg : ∀ z ∈ cylinder, ContDiffAt ℝ 1 (ρ * D a u) z := fun z hz =>
    (hρ.analytic _ hz).contDiffAt.mul
      (((hu z hz).fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := a)))
  obtain ⟨hi,_,he⟩ := parts a (fun z hz => (hu z hz).of_le (by decide)) ht
  obtain ⟨_,hj,hg⟩ := parts a hg hφ
  refine ⟨hi,hj,he.trans ?_⟩
  rw [neg_eq_iff_eq_neg,← hg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.mul_apply]
  ring

theorem of_harmonic (hρ : Conductivity ρ) (hu : ∀ z ∈ cylinder, ContDiffAt ℝ 2 u z)
    (he : Jet.Harmonic ρ u) : Distribution ρ u := by
  intro φ hφ
  obtain ⟨hx,hy,h⟩ := exchange (1,0) hρ hu hφ
  obtain ⟨hx',hy',h'⟩ := exchange (0,1) hρ hu hφ
  change (∫ z, u z * (D (1,0) (ρ * D (1,0) φ) z + D (0,1) (ρ * D (0,1) φ) z)) = 0
  simp only [mul_add]
  rw [integral_add hx hx',h,h',← integral_add hy hy']
  apply integral_eq_zero_of_ae
  filter_upwards with z
  rw [← add_mul]
  by_cases hz : z ∈ cylinder
  · exact mul_eq_zero_of_left (he z hz) _
  exact mul_eq_zero_of_right _ (hφ.out hz)

theorem stream {P : ℝ} (hρ : Conductivity ρ) (hu : ∀ z ∈ cylinder, ContDiffAt ℝ 2 u z)
    (he : Jet.Harmonic ρ u) (hp : 0 < P) (hper : Jet.Period u P) (hc : Center u) :
    Streamed u ρ P := by
  have hd := of_harmonic hρ hu he
  have ha := distribution_analytic hρ (fun _ h => (hu _ h).continuousAt.continuousWithinAt)
    hp hper hd
  exact he.stream hρ ha hper hp hc

end AlternatingHeight.Heat.Radial.Modes
