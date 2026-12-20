module

public import ASMCLT.Heat.TensionParamWeight
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section
/-! Compare a full-line solution with its truncation. A barrier may
be much smaller near the right endpoint than near the left one. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Set MeasureTheory Real

namespace AlternatingHeight.Heat.Tension.Sea

def Solves (g h : C(ℝ,ℝ)) : Prop :=
  ∀ t : ℝ, Integrable (fun s => realKernel (t-s) * g s) ∧
    g t - (∫ s, realKernel (t-s) * g s) = h t

def sample (B : ℝ) (h : C(ℝ,ℝ)) := h.comp (grid (-B) (2*B))

def solveAt (B : ℝ) (h : C(ℝ,ℝ)) := inverse (2*B) (sample B h) atOne

variable {g h g' h' V W : C(ℝ,ℝ)} {B : ℝ}

theorem Solves.sub (hg : Solves g h) (hg' : Solves g' h') : Solves (g-g') (h-h') := by
  intro t
  simp only [ContinuousMap.sub_apply,mul_sub]
  refine ⟨(hg t).1.sub (hg' t).1,?_⟩
  rw [integral_sub (hg t).1 (hg' t).1,← (hg t).2,← (hg' t).2]
  ring

theorem Solves.residual (hg : Solves g h) (hb : 0 ≤ B) (v : Domain) :
    (sample B g - scaledOperator (2*B) (sample B g) - sample B h) v =
    ∫ s in (Icc (-B) (-B+2*B))ᶜ, realKernel (grid (-B) (2*B) v-s) * g s := by
  let t := grid (-B) (2*B) v
  have he := (hg t).2
  have hi := integral_add_compl (s := Icc (-B) (-B+2*B)) measurableSet_Icc (hg t).1
  change g t - scaledOperator (2*B) (g.comp (grid (-B) (2*B))) v - h t = _
  rw [sampled_action, intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  linarith only [he,hi]

theorem Solves.mono (hg : Solves g h) (hb : 0 ≤ B)
    (he : ∀ s, B ≤ |s| → 0 ≤ g s) :
    solveAt B h ≤ g B := by
  have hn (v : Domain) :
      0 ≤ (sample B g - scaledOperator (2*B) (sample B g) - sample B h) v := by
    rw [hg.residual hb]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with s hs
    apply mul_nonneg (real_kernel_nonneg _) (he s _)
    rw [le_abs]
    by_contra! hh
    exact hs ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hh := inverse_nonneg (by linarith : 0 ≤ 2*B) hn atOne
  rw [map_sub,inverse_sub_scaled,ContinuousMap.sub_apply] at hh
  apply sub_nonneg.mp at hh
  change solveAt B h ≤ g (parameterX B atOne) at hh
  rwa [right_end] at hh

theorem Solves.lower (hg : Solves g h) (hv : Solves V W) (hb : 0 ≤ B)
    (hw : ∀ s, 0 ≤ W s) (he : ∀ s, B ≤ |s| → g s ≤ V s) :
    g B - solveAt B h ≤ V B := by
  have hi := (hv.sub hg).mono hb (fun s hs => sub_nonneg.mpr (he s hs))
  have h0 : 0 ≤ solveAt B W := inverse_nonneg (by linarith : 0 ≤ 2*B)
    (f := sample B W) (fun _ => hw _) atOne
  have hs : sample B (W-h) = sample B W - sample B h := rfl
  unfold solveAt at hi
  rw [hs,map_sub,ContinuousMap.sub_apply,ContinuousMap.sub_apply] at hi
  unfold solveAt at h0 ⊢
  linarith only [hi,h0]

theorem Solves.compare (hg : Solves g h) (hg' : Solves g' h') (hv : Solves V W)
    (hb : 0 ≤ B) (hw : ∀ s, 0 ≤ W s) (he : ∀ s, B ≤ |s| → |g s - g' s| ≤ V s) :
    |solveAt B h - solveAt B h'| ≤ 2*V B := by
  have hu := (hg.sub hg').lower hv hb hw (fun s hs => (abs_le.mp (he s hs)).2)
  have hl := (hg'.sub hg).lower hv hb hw (fun s hs => by
    change g' s - g s ≤ _
    linarith only [(abs_le.mp (he s hs)).1])
  have sub (p q : C(ℝ,ℝ)) : solveAt B (p-q) = solveAt B p - solveAt B q := by
    unfold solveAt
    rw [show sample B (p-q) = sample B p - sample B q from rfl,map_sub]
    rfl
  rw [sub,ContinuousMap.sub_apply] at hu hl
  obtain ⟨ha,hb⟩ := abs_le.mp (he B (le_abs_self _))
  exact abs_le.mpr ⟨by linarith only [hu,ha],by linarith only [hl,hb]⟩

local notation "a₀" => ASM.Paper.alpha

theorem projection (P : ℂ →L[ℝ] ℝ) (d : ℝ) {v : ℝ} (hv : |v| < 2*a₀) :
    ∃ g h : C(ℝ,ℝ), Solves g h ∧
      (∀ t, g t = P (sea (complexShift (t+d) v))) ∧
      ∀ t, h t = P (kernel (complexShift (t+d) v)) := by
  have hg : Continuous (fun t => sea (complexShift (t+d) v)) :=
    Continuous.div continuous_const (by unfold complexShift; fun_prop)
      (fun t => sea_den (by rwa [complexShift_im]))
  have hk : Continuous (fun t => kernel (complexShift (t+d) v)) := by
    have e : (fun t => kernel (complexShift (t+d) v)) = fun t => rapidSource (t+d) v atOne := by
      funext t
      rw [rapidSource_apply hv,right_end]
    rw [e]
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : ContinuousAt (fun t => rapidSource (t+d) v) t :=
      (analytic_rapidSource (p := (t+d,v)) hv).continuousAt.comp (f := fun t => (t+d,v))
        (by fun_prop)
    exact (continuous_eval_const atOne).continuousAt.comp h
  refine ⟨⟨_, P.continuous.comp hg⟩,⟨_, P.continuous.comp hk⟩,?_,fun _ => rfl,fun _ => rfl⟩
  intro t
  let z := complexShift (t+d) v
  have h := sea_integral_equation (z := z) (by rwa [complexShift_im])
  let f (s : ℝ) := realKernel s • sea (z-s)
  have hi : Integrable f := h.1
  have he (s : ℝ) : P (f (t-s)) = realKernel (t-s) * P (sea (complexShift (s+d) v)) := by
    have e : z - ((t-s : ℝ) : ℂ) = complexShift (s+d) v := by
      dsimp [z,complexShift]; push_cast; ring
    simp only [f,e,map_smul,smul_eq_mul]
  have hu := (P.integrable_comp hi).comp_sub_left t
  have hr := integral_sub_left_eq_self (fun s => P (f s)) volume t
  change Integrable (fun s => P (f (t-s))) at hu
  simp_rw [he] at hr hu
  refine ⟨hu,?_⟩
  change P (sea z) - (∫ s, realKernel (t-s)*P (sea (complexShift (s+d) v))) = P (kernel z)
  rw [hr,P.integral_comp_comm hi]
  exact (map_sub P _ _).symm.trans (congrArg P h.2)

theorem project_end (P : ℂ →L[ℝ] ℝ) {v : ℝ} (hv : v ∈ Ico 0 (2*a₀)) :
    ∃ g h : C(ℝ,ℝ), Solves g h ∧
      (∀ t, g t = P (sea (complexShift t (-v)))) ∧
      ∀ B, solveAt B h = P (endpoint B v) := by
  have h : |-v| < 2*a₀ := by rw [abs_neg,abs_of_nonneg hv.1]; exact hv.2
  obtain ⟨g,k,hg,he,hk⟩ := projection P 0 h
  simp only [add_zero] at he hk
  refine ⟨g,k,hg,he,?_⟩
  intro B
  have eq : sample B k = scalarPart P (rapidSource B (-v)) := by
    ext t
    change k (parameterX B t) = P _
    rw [hk,rapidSource_apply h]
  rw [solveAt,eq,endpoint,part_rapid]
  rfl

theorem Solves.affine (hg : Solves g h) (a b : ℝ) :
    Solves (a • g + ContinuousMap.const ℝ b) (a • h + ContinuousMap.const ℝ (2/3*b)) := by
  intro t
  have hi := (hg t).1.const_mul a
  have hj := (shifted_kernel_mass t).1.mul_const b
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,
    smul_eq_mul,mul_add,mul_left_comm (realKernel _) a]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_const_mul,integral_mul_const,
    (shifted_kernel_mass t).2,← (hg t).2]
  ring

theorem compare (P Q : ℂ →L[ℝ] ℝ) {v w a b : ℝ} (hb : 0 ≤ B)
    (hv : v ∈ Ico 0 (2*a₀)) (hw : w ∈ Ico 0 (2*a₀)) (ha : 0 ≤ a) (hc : 0 ≤ b)
    (he : ∀ t, B ≤ |t| →
      |P (sea (complexShift t (-v))) - Q (sea (complexShift t (-w)))| ≤
        a * realSea (t+B) + b) :
    |P (endpoint B v) - Q (endpoint B w)| ≤ 2 * (a * realSea (2*B) + b) := by
  obtain ⟨g,h,hg,gg,gh⟩ := project_end P hv
  obtain ⟨f,k,hf,ff,fk⟩ := project_end Q hw
  obtain ⟨V,W,hs,hv',hw'⟩ := projection Complex.reCLM B
    (show |(0:ℝ)| < 2*a₀ by rw [abs_zero]; unfold ASM.Paper.alpha; positivity)
  have hzero (s : ℝ) : complexShift s 0 = (s:ℂ) := by simp [complexShift]
  simp only [hzero,sea_ofReal,kernel_ofReal,Complex.reCLM_apply,Complex.ofReal_re] at hv' hw'
  have hn (s : ℝ) : 0 ≤ (a • W + ContinuousMap.const ℝ (2/3*b)) s := by
    simp [hw']
    exact add_nonneg (mul_nonneg ha (real_kernel_nonneg _)) (by positivity)
  have hu (s : ℝ) (h : B ≤ |s|) :
      |g s - f s| ≤ (a • V + ContinuousMap.const ℝ b) s := by
    simpa [gg,ff,hv'] using he s h
  have hh := hg.compare hf (hs.affine a b) hb hn hu
  simpa [gh,fk,hv',two_mul B] using hh

end AlternatingHeight.Heat.Tension.Sea

end

noncomputable section
open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Real Filter Set
open scoped Topology
namespace AlternatingHeight.Heat.Tension.Sea

section
/-! Uniform angular continuity of the exterior data away from zero width. -/

local notation "a₀" => ASM.Paper.alpha

def c : ℝ := 3/(8*π)
def ch (t : ℝ) := cosh (3*t/4)
def sh (t : ℝ) := sinh (3*t/4)
def D (t v : ℝ) := Complex.cosh (3*complexShift t (-v)/4)
def g (t v : ℝ) := sea (complexShift t (-v))

theorem cpos : 0 < c := by unfold c; positivity
theorem chpos (t : ℝ) : 0 < ch t := cosh_pos _
theorem shpos {t : ℝ} (ht : 0 < t) : 0 < sh t :=
  sinh_pos_iff.mpr (by positivity)

theorem coords (t v : ℝ) :
    (D t v).re = ch t * cos (3*v/4) ∧ (D t v).im = -(sh t * sin (3*v/4)) ∧
    ‖D t v‖^2 = (ch t)^2 - (sin (3*v/4))^2 := by
  simp [D,cosh_re_formula,cosh_im_formula,norm_cosh_sq,complexShift,Complex.div_ofNat_re,
    Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,neg_div,ch,sh]

theorem csub (t : ℝ) : ch t ^ 2 - sh t ^ 2 = 1 := cosh_sq_sub_sinh_sq _

theorem sh_le (t v : ℝ) : |sh t| ≤ ‖D t v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,(coords t v).2.2]
  linarith only [csub t,sin_sq_add_cos_sq (3*v/4),sq_nonneg (cos (3*v/4))]

theorem ch_le (t : ℝ) : ch t ≤ 1 + |sh t| := by
  nlinarith only [csub t,sq_abs (sh t),abs_nonneg (sh t)]

theorem sh_ch (t : ℝ) : |sh t| ≤ ch t := by
  apply le_of_sq_le_sq _ (chpos _).le
  rw [sq_abs]
  linarith only [csub t]

theorem denom {B t : ℝ} (ht : B ≤ |t|) (v : ℝ) : sh B ≤ ‖D t v‖ := by
  refine le_trans ?_ (sh_le t v)
  rw [sh,sh,abs_sinh,sinh_le_sinh,abs_div,abs_mul]
  norm_num
  linarith only [ht]

def ang (v w : ℝ) :=
  |cos (3*v/4) - cos (3*w/4)| + |sin (3*v/4) - sin (3*w/4)|

theorem ang_bound (t v w : ℝ) : ‖D t v - D t w‖ ≤ ch t * ang v w := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,(coords t v).1,(coords t w).1,
    (coords t v).2.1,(coords t w).2.1,← neg_sub',← mul_sub,← mul_sub,abs_neg,
    abs_mul,abs_mul,abs_of_pos (chpos t),ang,mul_add]
  gcongr
  exact sh_ch t

theorem g_eq (t v : ℝ) : g t v = (c:ℂ)/D t v := rfl

theorem g_norm (t v : ℝ) : ‖g t v‖ = c/‖D t v‖ := by
  rw [g_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cpos]

def mod (B v w : ℝ) := c * ang v w * (1 + (sh B)⁻¹) / sh B

theorem ang_pos (v w : ℝ) : 0 ≤ ang v w := by unfold ang; positivity

theorem mod_pos {B : ℝ} (hb : 0 < B) (v w : ℝ) : 0 ≤ mod B v w := by
  have := shpos hb
  have := ang_pos v w
  have := cpos
  unfold mod
  positivity

theorem g_mod {B t : ℝ} (hb : 0 < B) (ht : B ≤ |t|) (v w : ℝ) :
    ‖g t v - g t w‖ ≤ mod B v w := by
  have hs := shpos hb
  have hv := hs.trans_le (denom ht v)
  have hw := hs.trans_le (denom ht w)
  have hh : ch t ≤ (1 + (sh B)⁻¹) * ‖D t w‖ := by
    have hi := mul_le_mul_of_nonneg_left (denom ht w) (inv_pos.mpr hs).le
    rw [inv_mul_cancel₀ hs.ne'] at hi
    linarith only [ch_le t,sh_le t w,hi]
  rw [g_eq,g_eq,div_sub_div _ _ (norm_pos_iff.mp hv) (norm_pos_iff.mp hw),
    mul_comm (D t v),← mul_sub,norm_div,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos cpos,norm_sub_rev]
  rw [div_le_iff₀ (by positivity)]
  have hc := cpos
  calc
    _ ≤ c * (ch t * ang v w) := by gcongr; exact ang_bound t v w
    _ ≤ c * (((1+(sh B)⁻¹)*‖D t w‖) * ang v w) := by
      have := ang_pos v w
      gcongr
    _ = mod B v w * (sh B * ‖D t w‖) := by
      unfold mod
      field_simp
    _ ≤ _ := by have := mod_pos hb v w; gcongr; exact denom ht v

theorem endpoint_mod {b B v w : ℝ} (hb : 0 < b) (ht : b ≤ B)
    (hv : v ∈ Ico 0 (2*a₀)) (hw : w ∈ Ico 0 (2*a₀)) :
    |(endpoint B v).im - (endpoint B w).im| ≤ 2 * mod b v w := by
  have h (t : ℝ) (h : B ≤ |t|) :=
    (Complex.abs_im_le_norm (g t v - g t w)).trans (g_mod hb (ht.trans h) v w)
  simpa using compare Complex.imCLM Complex.imCLM (hb.le.trans ht) hv hw
    le_rfl (mod_pos hb v w) (by simpa [g] using h)

theorem mod_limit (b l : ℝ) :
    Tendsto (fun x : Plane => mod b x.1 x.2) (𝓝 (l,l)) (𝓝 0) := by
  have hc : Continuous (fun x : Plane => mod b x.1 x.2) := by unfold mod ang; fun_prop
  simpa [mod,ang] using hc.tendsto (l,l)
end

section
/-! Endpoint limits at every positive finite width, including the edge pole. -/

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

theorem cont_end {B v : ℝ} (hv : v ∈ Ico 0 (2*a₀)) :
    ContinuousAt (fun p : Plane => endpoint p.1 p.2) (B,v) := by
  have h : |-v| < 2*a₀ := by rw [abs_neg,abs_of_nonneg hv.1]; exact hv.2
  have hc := (analytic_rapidField (p := (B,-v)) h).continuousAt
  have hf : ContinuousAt (fun p : Plane => rapidField p.1 (-p.2)) (B,v) :=
    hc.comp (x := (B,v)) (f := fun p : Plane => (p.1,-p.2)) (by fun_prop)
  exact (continuous_eval_const atOne).continuousAt.comp hf

variable {B : ℝ}

private theorem near (hb : 0 < B) :
    ∀ᶠ x in L B, B/2 ≤ x.1 ∧ x.2 ∈ Ico a₀ (2*a₀) := by
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  filter_upwards [(tendsto_fst : Tendsto Prod.fst (L B) (𝓝 B)).eventually
    (lt_mem_nhds (half_lt_self hb)), (tendsto_snd : Tendsto Prod.snd (L B)
    (𝓝[<] (2*a₀))).eventually (Ioo_mem_nhdsLT (show a₀ < 2*a₀ by linarith))] with x hx hy
  exact ⟨hx.le,hy.1.le,hy.2⟩

theorem low (hb : 0 < B) :
    0 < (endpoint B 0).re ∧ (endpoint B 0).im = 0 := by
  have ha : 0 < 2*a₀ := by unfold ASM.Paper.alpha; positivity
  refine ⟨(real_compare hb.le (show (0:ℝ) ∈ Ico 0 (2*a₀) from ⟨le_rfl,ha⟩)).1,?_⟩
  have h := projected_bound Complex.imCLM (v := 0) (by rwa [abs_zero]) hb.le
    (C := 0) le_rfl (by intro s _; simp [complexShift,sea_ofReal])
  simpa [endpoint,complexShift,sea_ofReal] using h

theorem high_re (hb : 0 < B) :
    Tendsto (fun x : Plane => (endpoint x.1 x.2).re) (L B) (𝓝 0) := by
  have hs : Tendsto Prod.snd (L B) (𝓝[<] (2*a₀)) := tendsto_snd
  have hu := ((terminal_sea (half_pos hb)).comp (hs.mono_right nhdsWithin_le_nhds)).const_mul 2
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [near hb] with x hx
    exact (real_compare ((half_pos hb).le.trans hx.1)
      (v := x.2) ⟨(by unfold ASM.Paper.alpha; positivity : 0 ≤ a₀).trans hx.2.1,hx.2.2⟩).1.le
  · filter_upwards [near hb] with x hx
    exact endpoint_bound (half_pos hb).le hx.1
      ⟨(by unfold ASM.Paper.alpha; positivity : 0 ≤ a₀).trans hx.2.1,hx.2.2⟩

private theorem close_im (hb : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, ∀ᶠ x in L B, dist (endpoint x.1 x.2).im d < ε := by
  have ha : 0 < 2*a₀ := by unfold ASM.Paper.alpha; positivity
  have hm := (mod_limit (B/2) (2*a₀)).eventually (gt_mem_nhds (by positivity : 0 < ε/4))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hm
  have hn : ∀ᶠ v in 𝓝[<] (2*a₀), v ∈ Ico 0 (2*a₀) ∧ dist v (2*a₀) < r := by
    filter_upwards [Ioo_mem_nhdsLT ha,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)] with v hv ht
    exact ⟨Ioo_subset_Ico_self hv,ht⟩
  obtain ⟨w,hw,hw'⟩ := hn.exists
  have hwc : ContinuousAt (fun b => (endpoint b w).im) B :=
    Complex.continuous_im.continuousAt.comp ((cont_end (B := B) hw).comp (x := B)
      (f := fun b => (b,w)) (by fun_prop))
  refine ⟨(endpoint B w).im,?_⟩
  filter_upwards [near hb,tendsto_snd.eventually hn,
    (hwc.tendsto.comp tendsto_fst).eventually
      (Metric.ball_mem_nhds _ (half_pos he))] with x hx hv hg
  apply lt_of_le_of_lt (dist_triangle _ (endpoint x.1 w).im _)
  apply lt_of_lt_of_le (add_lt_add _ (show dist (endpoint x.1 w).im (endpoint B w).im < ε/2 from hg))
    (by rw [add_halves])
  rw [Real.dist_eq]
  refine (endpoint_mod (half_pos hb) hx.1 hv.1 hw).trans_lt ?_
  have hh : mod (B/2) x.2 w < ε/4 := hu (y := (x.2,w))
    (by rw [Prod.dist_eq]; exact max_lt hv.2 hw')
  linarith only [hh]

theorem high_im (hb : 0 < B) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun x : Plane => (endpoint x.1 x.2).im) (L B) (𝓝 d) := by
  have hc : Cauchy (map (fun x : Plane => (endpoint x.1 x.2).im) (L B)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε he
    obtain ⟨d,hd⟩ := close_im hb (half_pos he)
    refine ⟨Metric.ball d (ε/2),hd,?_⟩
    intro x hx y hy
    refine (dist_triangle_right x y d).trans_lt ?_
    exact (add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq
      (add_halves _)
  obtain ⟨d,hd⟩ := cauchy_map_iff_exists_tendsto.mp hc
  obtain ⟨A,hA,h⟩ := uniform_projections (half_pos hb)
  have hs : Continuous realSea := Continuous.div continuous_const (by fun_prop)
    fun _ => (cosh_pos _).ne'
  have hi : realSea B ≤ A * d := by
    apply le_of_tendsto_of_tendsto ((hs.tendsto _).comp tendsto_fst) (hd.const_mul A)
    filter_upwards [near hb] with x hx
    exact (h x.1 hx.1 x.2 ⟨(by unfold ASM.Paper.alpha; positivity : 0 ≤ a₀).trans
      hx.2.1,hx.2.2⟩).2.2.2 hx.2.1
  exact ⟨d,pos_of_mul_pos_right ((sea_pos _).trans_le hi) hA.le,hd⟩

variable {ι : Type*} {l : Filter ι} {b v : ι → ℝ}

theorem low_limit (hb : 0 < B) (hw : Tendsto b l (𝓝 B)) (hv : Tendsto v l (𝓝 0)) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun i => (endpoint (b i) (v i)).re) l (𝓝 a) ∧
      Tendsto (fun i => (endpoint (b i) (v i)).im) l (𝓝 0) := by
  have h := (cont_end (B := B) (show (0:ℝ) ∈ Ico 0 (2*a₀)
    from ⟨le_rfl,by unfold ASM.Paper.alpha; positivity⟩)).tendsto.comp (hw.prodMk_nhds hv)
  refine ⟨_,(low hb).1,Complex.continuous_re.continuousAt.tendsto.comp h,?_⟩
  rw [← (low hb).2]
  exact Complex.continuous_im.continuousAt.tendsto.comp h

theorem high_limit (hb : 0 < B) (hw : Tendsto b l (𝓝 B)) (hv : Tendsto v l (𝓝 (2*a₀)))
    (he : ∀ᶠ i in l, v i < 2*a₀) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun i => (endpoint (b i) (v i)).re) l (𝓝 0) ∧
      Tendsto (fun i => (endpoint (b i) (v i)).im) l (𝓝 d) := by
  obtain ⟨d,hd,hl⟩ := high_im hb
  have hv' : Tendsto v l (𝓝[<] (2*a₀)) := tendsto_nhdsWithin_iff.mpr ⟨hv,he⟩
  have h : Tendsto (fun i => (b i,v i)) l (L B) := hw.prodMk hv'
  refine ⟨d,hd,?_,?_⟩
  · simpa only [Function.comp_def] using (high_re hb).comp h
  · simpa only [Function.comp_def] using hl.comp h
end

end AlternatingHeight.Heat.Tension.Sea

end

noncomputable section
/-! Cancel the common charge in the slope Jacobian, then evaluate the
quadratic forms when exactly one shift reaches the joining line. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Calibration Real Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Tension.Sea

local notation "a₀" => ASM.Paper.alpha

def U (p : Plane) := endpoint p.1 (a₀-p.2)
def V (p : Plane) := endpoint p.1 (a₀+p.2)

theorem exact_metric {p : Plane} (h : parameterStrip p) (v : Plane) :
    energyAt (slopes p) v =
      metric (weight p.1) (U p).re (U p).im (V p).re (V p).im v := by
  have he := metric_formula h v
  have hd := det_pos h
  obtain ⟨hx,hx',hy,hy'⟩ := slope_rows h
  have hp : 0 < (2 * charge p.1)^2 := by have := charge_pos h.1.le; positivity
  simp only [slopeDet,hx,hx',hy,hy'] at hd he
  have hn : 0 < (U p).re * (V p).im + (U p).im * (V p).re := by
    apply pos_of_mul_pos_right (a := (2 * charge p.1)^2) _ hp.le
    unfold U V
    linarith only [hd]
  rw [metric,eq_div_iff hn.ne']
  apply mul_left_cancel₀ hp.ne'
  unfold U V
  linear_combination he

variable {ι : Type*} {l : Filter ι} {p : ι → Plane} {s : ℝ}

theorem finite_limit (hp : ∀ᶠ i in l, parameterStrip (p i)) {B a b c d : ℝ}
    (hB : 0 < B) (hw : Tendsto (fun i => (p i).1) l (𝓝 B))
    (ha : Tendsto (fun i => (U (p i)).re) l (𝓝 a))
    (hb : Tendsto (fun i => (U (p i)).im) l (𝓝 b))
    (hc : Tendsto (fun i => (V (p i)).re) l (𝓝 c))
    (hd : Tendsto (fun i => (V (p i)).im) l (𝓝 d))
    (hn : a*d+b*c ≠ 0) (v : Plane) :
    Tendsto (fun i => energyAt (slopes (p i)) v) l (𝓝 (metric (weight B) a b c d v)) := by
  have hω := (weight_analytic hB.le).continuousAt.tendsto.comp hw
  have h₁ := ((hd.mul_const v.1).add (hb.mul_const v.2)).pow 2
  have h₂ := ((ha.mul_const v.2).sub (hc.mul_const v.1)).pow 2
  have h₃ := (ha.mul hd).add (hb.mul hc)
  exact ((hω.mul (h₁.add h₂)).div h₃ hn).congr'
    (hp.mono fun _ h => (exact_metric h v).symm)

def Diagonal (l : Filter ι) (p : ι → Plane) : Prop :=
  ∃ A C : ℝ, ∀ v : Plane, Tendsto (fun i => energyAt (slopes (p i)) v)
    l (𝓝 (A*v.1^2+C*v.2^2))

private theorem width_pos (hs : s ∈ Ioo (0:ℝ) (1/2)) : 0 < width s 0 :=
  (width_spec hs.1 hs.2 (v := 0) (by rw [abs_zero]; unfold ASM.Paper.alpha; positivity)).1

theorem horizontal (hp : ∀ᶠ i in l, parameterStrip (p i)) (hs : s ∈ Ioo (0:ℝ) (1/2))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 (s,(1:ℝ)/2))) : Diagonal l p := by
  obtain ⟨hw,ht⟩ := param_horizontal hp hs hl
  have h₁ := ht.const_sub a₀
  have h₂ := ht.const_add a₀
  rw [sub_self] at h₁
  rw [← two_mul] at h₂
  have h := width_pos hs
  obtain ⟨a,ha,hr,hi⟩ := low_limit h hw h₁
  obtain ⟨d,hd,hr',hi'⟩ := high_limit h hw h₂ (hp.mono fun _ h => (angles h).2.2)
  refine ⟨weight (width s 0)*d^2/(a*d),weight (width s 0)*a^2/(a*d),fun v => ?_⟩
  have hh := finite_limit hp h hw hr hi hr' hi' (by positivity) v
  convert hh using 2
  simp only [metric,zero_mul,add_zero,sub_zero]
  ring

theorem vertical (hp : ∀ᶠ i in l, parameterStrip (p i)) (hs : s ∈ Ioo (0:ℝ) (1/2))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 ((1:ℝ)/2,s))) : Diagonal l p := by
  obtain ⟨hw,ht⟩ := param_vertical hp hs hl
  have h₁ := ht.const_sub a₀
  have h₂ := ht.const_add a₀
  rw [sub_neg_eq_add,← two_mul] at h₁
  rw [add_neg_cancel] at h₂
  have h := width_pos hs
  obtain ⟨b,hb,hr,hi⟩ := high_limit h hw h₁ (hp.mono fun _ h => (angles h).1.2)
  obtain ⟨c,hc,hr',hi'⟩ := low_limit h hw h₂
  refine ⟨weight (width s 0)*c^2/(b*c),weight (width s 0)*b^2/(b*c),fun v => ?_⟩
  have hh := finite_limit hp h hw hr hi hr' hi' (by positivity) v
  convert hh using 2
  simp only [metric,zero_mul,zero_add,zero_sub]
  ring

end AlternatingHeight.Heat.Tension.Sea

end

noncomputable section
/-! At large width the two endpoint values are related by a quarter turn
and conjugation up to an error small compared to the real sea. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Real Filter Set
open scoped Topology ComplexConjugate

namespace AlternatingHeight.Heat.Tension.Sea

local notation "a₀" => ASM.Paper.alpha

variable {u v t B : ℝ}

theorem turn (ht : 0 ≤ t) (hu : u+v = 2*a₀) :
    ‖conj (D t u) - Complex.I * D t v‖ ≤ 2 := by
  have he : 3*u/4 = π/2 - 3*v/4 := by unfold ASM.Paper.alpha at hu; linarith
  have h : |ch t - sh t| ≤ 1 := by
    have hs : 0 ≤ sh t := sinh_nonneg_iff.mpr (by positivity)
    have hu := ch_le t
    rw [abs_of_nonneg hs] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (sh_ch t)))]
    linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.I_mul_re,Complex.I_mul_im,(coords t u).1,(coords t u).2.1,
    (coords t v).1,(coords t v).2.1,neg_neg,he,Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_sub_comm (sh t)]
  have hh (y : ℝ) (hy : |y| ≤ 1) : |ch t - sh t| * |y| ≤ 1 :=
    (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by simpa using hy)
  linarith only [hh _ (abs_sin_le_one (3*v/4)),hh _ (abs_cos_le_one (3*v/4))]

private theorem right (hb : 0 < B) (ht : B ≤ t) (hu : u+v = 2*a₀) :
    ‖g t v - Complex.I * conj (g t u)‖ ≤ c*2/(sh B)^2 := by
  have hh := ht.trans (le_abs_self _)
  have hv := (shpos hb).trans_le (denom hh v)
  have hw := (shpos hb).trans_le (denom hh u)
  rw [g_eq,g_eq,map_div₀,Complex.conj_ofReal,← mul_div_assoc,
    div_sub_div _ _ (norm_pos_iff.mp hv) (norm_pos_iff.mp (by rwa [Complex.norm_conj]))]
  rw [show (c:ℂ)*conj (D t u) - D t v * (Complex.I * c) =
      c*(conj (D t u) - Complex.I * D t v) by ring, norm_div,norm_mul,norm_mul,
    Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cpos]
  exact div_le_div₀ (mul_nonneg cpos.le (by norm_num))
    (mul_le_mul_of_nonneg_left (turn (hb.le.trans ht) hu) cpos.le) (sq_pos_of_pos (shpos hb))
    (by rw [sq]; exact mul_le_mul (denom hh v) (denom hh u) (shpos hb).le hv.le)

private theorem left (hb : 2 ≤ B) (ht : t ≤ -B) (v : ℝ) :
    ‖g t v‖ ≤ 2*realSea (t+B) := by
  have h : B ≤ |t| := (by linarith : B ≤ -t).trans (neg_le_abs _)
  have hs : 1 ≤ sh B :=
    le_trans (by linarith : 1 ≤ 3*B/4) (self_le_sinh_iff.mpr (by linarith))
  have hd := denom h v
  have hc : ch (t+B) ≤ ch t := by
    rw [ch,ch,cosh_le_cosh,abs_of_nonpos (by linarith : 3*(t+B)/4 ≤ 0),
      abs_of_nonpos (by linarith : 3*t/4 ≤ 0)]
    linarith
  have h' : ch (t+B) ≤ 2 * ‖D t v‖ := by
    linarith only [hc,sh_le t v,ch_le t,hs,hd]
  rw [g_norm,show realSea (t+B) = c / ch (t+B) from rfl,← mul_div_assoc,
    div_le_div_iff₀ (by linarith only [hs,hd]) (chpos _)]
  linarith only [mul_le_mul_of_nonneg_left h' cpos.le]

theorem both (hb : 2 ≤ B) (ht : B ≤ |t|) (hu : u+v = 2*a₀) :
    ‖g t v - Complex.I * conj (g t u)‖ ≤ 4 * realSea (t+B) + c*2/(sh B)^2 := by
  rcases le_abs.mp ht with h|h
  · exact (right (by linarith : 0 < B) h hu).trans
      (le_add_of_nonneg_left (by have := sea_pos (t+B); positivity))
  have h' : t ≤ -B := by linarith
  have hn := norm_sub_le (g t v) (Complex.I * conj (g t u))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_conj] at hn
  refine hn.trans (le_add_of_le_of_nonneg ?_ (by have := cpos; positivity))
  linarith only [left hb h' v,left hb h' u]

def rem (B : ℝ) := 2 * (4 * realSea (2*B) + c*2/(sh B)^2)

theorem rotation (hb : 2 ≤ B) (hu : u ∈ Ico 0 (2*a₀)) (hv : v ∈ Ico 0 (2*a₀))
    (hs : u+v = 2*a₀) :
    |(endpoint B v).im - (endpoint B u).re| ≤ rem B ∧
    |(endpoint B v).re - (endpoint B u).im| ≤ rem B := by
  have hB : 0 ≤ B := by linarith
  constructor
  · apply compare Complex.imCLM Complex.reCLM hB hv hu (by norm_num)
      (show 0 ≤ c*2/(sh B)^2 by have := cpos; positivity)
    intro t ht
    simpa [g] using (Complex.abs_im_le_norm _).trans (both hb ht hs)
  · apply compare Complex.reCLM Complex.imCLM hB hv hu (by norm_num)
      (show 0 ≤ c*2/(sh B)^2 by have := cpos; positivity)
    intro t ht
    simpa [g] using (Complex.abs_re_le_norm _).trans (both hb ht hs)

theorem relative (hb : 2 ≤ B) : rem B / realSea B ≤ 32/B := by
  have hc := cpos
  have hB : 0 < B := by linarith
  have hs : 3*B/4 ≤ sh B := self_le_sinh_iff.mpr (by positivity)
  have hs' := shpos hB
  have h : sh B ^ 2 ≤ ch (2*B) := by
    rw [ch,show 3*(2*B)/4 = 2*(3*B/4) by ring,Real.cosh_two_mul]
    unfold ch sh at *
    nlinarith only [cosh_sq_sub_sinh_sq (3*B/4),sq_nonneg (cosh (3*B/4))]
  have h₁ : realSea (2*B) ≤ c/(sh B)^2 :=
    div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hs') h
  have h₂ : rem B ≤ 12 * (c/(sh B)^2) := by
    unfold rem
    linarith only [h₁, show c*2/(sh B)^2 = 2*(c/(sh B)^2) by ring]
  rw [div_le_iff₀ (sea_pos B)]
  apply h₂.trans
  have hh := ch_le B
  rw [abs_of_pos hs'] at hh
  rw [show realSea B = c / ch B from rfl]
  have hc' := chpos B
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (show ch B ≤ 2 * sh B by linarith) hB.le,
    mul_le_mul_of_nonneg_right hs hs'.le]

theorem high_small {ι : Type*} {l : Filter ι} {B x : ι → ℝ} (h : Tendsto B l atTop)
    (hx : ∀ᶠ i in l, |x i| ≤ rem (B i)) :
    Tendsto (fun i => x i / realSea (B i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => 32/B i) l (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [hx,h.eventually (eventually_ge_atTop 2)] with i hi hb
  rw [abs_div,abs_of_pos (sea_pos _)]
  exact (div_le_div_of_nonneg_right hi (sea_pos _).le).trans (relative hb)

end AlternatingHeight.Heat.Tension.Sea

end

noncomputable section
/-! Uniform control of the normalized endpoint determinant, and
the isotropic quadratic form limit at the center. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open ASM.Paper.Calibration Real Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Tension.Sea

local notation "a₀" => ASM.Paper.alpha

private theorem control :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Plane, parameterStrip p → 1 ≤ p.1 →
      |(U p).re| ≤ K*realSea p.1 ∧ |(U p).im| ≤ K*realSea p.1 ∧
      |(V p).re| ≤ K*realSea p.1 ∧ |(V p).im| ≤ K*realSea p.1 ∧
      (realSea p.1)^2 ≤ K*((U p).re*(V p).im+(U p).im*(V p).re) := by
  obtain ⟨K,hK,h⟩ := uniform_projections one_pos
  refine ⟨max K (K^2),by positivity,fun p hp hB => ?_⟩
  obtain ⟨hu,hv⟩ := angles hp
  obtain ⟨ha,hb,hl,hh⟩ := h _ hB _ hu
  obtain ⟨hc,hd,hl',hh'⟩ := h _ hB _ hv
  have hr := sea_pos p.1
  have hm := mul_le_mul_of_nonneg_right (le_max_left K (K^2)) hr.le
  refine ⟨ha.trans hm,hb.trans hm,hc.trans hm,hd.trans hm,?_⟩
  unfold U V
  have ht := mul_nonneg (real_compare hp.1.le hu).1.le (imag_compare hp.1.le hv).1
  have hs := mul_nonneg (imag_compare hp.1.le hu).1 (real_compare hp.1.le hv).1.le
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg ht hs))
  rw [sq]
  rcases le_total 0 p.2 with h₀|h₀
  · have h₁ := hl (by linarith)
    have h₂ := hh' (by linarith)
    linarith only [mul_le_mul h₁ h₂ hr.le (hr.le.trans h₁),mul_nonneg (sq_nonneg K) hs]
  · have h₁ := hh (by linarith)
    have h₂ := hl' (by linarith)
    linarith only [mul_le_mul h₁ h₂ hr.le (hr.le.trans h₁),mul_nonneg (sq_nonneg K) ht]

theorem center {ι : Type*} {l : Filter ι} {p : ι → Plane}
    (hp : ∀ᶠ i in l, parameterStrip (p i))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 ((1:ℝ)/2,(1:ℝ)/2))) :
    Diagonal l p := by
  have hB := param_center hp hl
  have he : ∀ᶠ i in l, |(V (p i)).im - (U (p i)).re| ≤ rem (p i).1 ∧
      |(V (p i)).re - (U (p i)).im| ≤ rem (p i).1 := by
    filter_upwards [hp,hB.eventually (eventually_ge_atTop 2)] with i hi hbi
    exact rotation hbi (angles hi).1 (angles hi).2 (by ring)
  obtain ⟨ω,hω⟩ := weight_limit
  refine ⟨ω,ω,fun v => ?_⟩
  refine (metric_center (s := fun i => realSea (p i).1) (a := fun i => (U (p i)).re)
    (b := fun i => (U (p i)).im) (c := fun i => (V (p i)).re)
    (d := fun i => (V (p i)).im) (hω.comp hB) ?_
    (high_small hB (he.mono fun _ h => h.1)) (high_small hB (he.mono fun _ h => h.2))
    v).congr' (hp.mono fun _ h => (exact_metric h v).symm)
  obtain ⟨K,hK,h⟩ := control
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,hB.eventually (eventually_ge_atTop 1)] with i hi hbi
  exact ⟨sea_pos _, h (p i) hi hbi⟩

end AlternatingHeight.Heat.Tension.Sea

end

noncomputable section
/-! Control angular differences at the endpoint by the corresponding
differences of the full-line data outside the interval. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Resolvent
open Real Filter Set
open scoped Topology ContDiff

namespace AlternatingHeight.Heat.Tension.Sea

local notation "a₀" => ASM.Paper.alpha
local notation "L" B:max => (𝓝 B ×ˢ 𝓝[<] (2*a₀) : Filter Plane)

variable {B b v w t ε : ℝ}

namespace Angular

variable {P Q : ℂ →L[ℝ] ℝ} {s d : ℝ}

def E (P : ℂ →L[ℝ] ℝ) (p : Plane) := P (endpoint p.1 p.2)

theorem analytic (P : ℂ →L[ℝ] ℝ) {p : Plane} (hp : |p.2| < 2*a₀) :
    AnalyticAt ℝ (E P) p := by
  have h := analytic_rapidField (p := (p.1,-p.2)) (show |-p.2| < 2*a₀ by rwa [abs_neg])
  have h' : AnalyticAt ℝ (fun u : Plane => rapidField u.1 (-u.2)) p :=
    h.comp (f := fun z : Plane => (z.1,-z.2)) (analyticAt_fst.prod analyticAt_snd.neg)
  let A : C(Domain,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ atOne
  have he : AnalyticAt ℝ (fun q : Plane => endpoint q.1 q.2) p :=
    (A.analyticAt _).comp (f := fun u : Plane => rapidField u.1 (-u.2)) h'
  exact (P.analyticAt _).comp he

def delta (P : ℂ →L[ℝ] ℝ) (p : Plane) := fderiv ℝ (E P) p (0,1)

theorem has_delta (P : ℂ →L[ℝ] ℝ) (B : ℝ) (hv : v ∈ Ico 0 (2*a₀)) :
    HasDerivAt (fun v => P (endpoint B v)) (delta P (B,v)) v := by
  have h := analytic P (p := (B,v)) (by simp only [abs_of_nonneg hv.1]; exact hv.2)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v B).prodMk (hasDerivAt_id' v))

private theorem solve_sub (B : ℝ) (f h : C(ℝ,ℝ)) :
    solveAt B (f-h) = solveAt B f - solveAt B h := by
  unfold solveAt
  rw [show sample B (f-h) = sample B f - sample B h from rfl,map_sub]
  rfl

theorem difference (hb : 0 ≤ B) (hv : v ∈ Ico 0 (2*a₀)) (hw : w ∈ Ico 0 (2*a₀))
    (hv' : v+s ∈ Ico 0 (2*a₀)) (hw' : w+s ∈ Ico 0 (2*a₀))
    (h : 0 ≤ d)
    (hg : ∀ t, B ≤ |t| →
      |(P (g t (v+s)) - Q (g t (w+s))) - (P (g t v) - Q (g t w))| ≤ d) :
    |(P (endpoint B (v+s)) - P (endpoint B v)) -
      (Q (endpoint B (w+s)) - Q (endpoint B w))| ≤ 2*d := by
  obtain ⟨g₁,f₁,h₁,hg₁,hf₁⟩ := project_end P hv'
  obtain ⟨g₂,f₂,h₂,hg₂,hf₂⟩ := project_end P hv
  obtain ⟨g₃,f₃,h₃,hg₃,hf₃⟩ := project_end Q hw'
  obtain ⟨g₄,f₄,h₄,hg₄,hf₄⟩ := project_end Q hw
  have hc : Solves (ContinuousMap.const ℝ d) (ContinuousMap.const ℝ (2/3*d)) := by
    simpa using h₁.affine 0 d
  have he := (h₁.sub h₂).compare (h₃.sub h₄) hc hb (fun _ => by simp; positivity)
  simp only [solve_sub,hf₁,hf₂,hf₃,hf₄,ContinuousMap.const_apply,
    ContinuousMap.sub_apply,hg₁,hg₂,hg₃,hg₄] at he
  exact he fun t ht => by rw [sub_sub_sub_comm]; exact hg t ht

theorem derivative (hb : 0 ≤ B) (hv : v ∈ Ico 0 (2*a₀)) (hw : w ∈ Ico 0 (2*a₀))
    (h : 0 ≤ d) (hg : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, B ≤ |t| →
      |(P (g t (v+s)) - Q (g t (w+s))) - (P (g t v) - Q (g t w))| ≤ d*s) :
    |delta P (B,v) - delta Q (B,w)| ≤ 2*d := by
  have h₁ := (has_delta P B hv).tendsto_slope_zero_right
  have h₂ := (has_delta Q B hw).tendsto_slope_zero_right
  apply le_of_tendsto (h₁.sub h₂).abs
  filter_upwards [hg,Ioo_mem_nhdsGT (sub_pos.mpr hv.2),Ioo_mem_nhdsGT
    (sub_pos.mpr hw.2)] with s hs h₃ h₄
  have hp := h₃.1
  have hv' : v+s ∈ Ico 0 (2*a₀) := ⟨add_nonneg hv.1 hp.le,by linarith [h₃.2]⟩
  have hw' : w+s ∈ Ico 0 (2*a₀) := ⟨add_nonneg hw.1 hp.le,by linarith [h₄.2]⟩
  simp only [smul_eq_mul,← mul_sub,abs_mul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
  exact (difference hb hv hw hv' hw' (mul_nonneg h hp.le) hs).trans_eq (by ring)

end Angular
end AlternatingHeight.Heat.Tension.Sea
