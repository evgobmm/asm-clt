module

public import ASMCLT.Depth
public import ASMLimitShape.ProfileMirrors
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

noncomputable section
/-! Tangent errors in the open lower quarter of slope space. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter Real

namespace AlternatingHeight

def gap (p q : Plane) := entropy p + fderiv ℝ entropy p (q-p) - entropy q

theorem gap_taylor {p q : Plane}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 entropy (p + t • (q-p))) :
    ∃ t ∈ Ioo (0:ℝ) 1, 2 * gap p q = energyAt (p + t • (q-p)) (q-p) := by
  let v := q-p
  let z (t : ℝ) := p + t • v
  let f (t : ℝ) := entropy p + t * fderiv ℝ entropy p v - entropy (z t)
  let g (t : ℝ) := fderiv ℝ entropy p v - fderiv ℝ entropy (z t) v
  have hz (t : ℝ) : HasDerivAt z v t := by
    simpa [z] using ((hasDerivAt_id t).smul_const v).const_add p
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have h₀ := ((h t ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hz t)
    simpa [f,g,z,v,Function.comp_def,Pi.sub_def] using ((((hasDerivAt_id t).mul_const
      (fderiv ℝ entropy p v)).const_add (entropy p)).sub h₀)
  have hd' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (energyAt (z t) v) t := by
    have h₁ := ((h t ht).fderiv_right (m := 1) (by decide)).differentiableAt_one
    have h₂ := h₁.hasFDerivAt.comp_hasDerivAt t (hz t)
    simpa [g,Function.comp_def,energyAt] using
      ((h₂.clm_apply (hasDerivAt_const t v)).const_sub (fderiv ℝ entropy p v))
  obtain ⟨s,hs,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (fun t => t*t) (fun t => t+t)
    (by fun_prop) (fun t _ => by simpa [Pi.mul_def] using (hasDerivAt_id t).mul (hasDerivAt_id t))
  have hi : Icc (0:ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2.le
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g (fun r => energyAt (z r) v)
    hs.1 (fun r hr => (hd' r (hi hr)).continuousAt.continuousWithinAt)
    (fun r hr => hd' r (hi (Ioo_subset_Icc_self hr)))
  have e₁ : f 1 = gap p q := by simp [f,z,v,gap]
  rw [e₁,show f 0 = 0 by simp [f,z]] at e
  rw [show g 0 = 0 by simp [g,z],sub_zero,sub_zero,eq_div_iff hs.1.ne'] at he
  refine ⟨t,⟨ht.1,ht.2.trans hs.2⟩,?_⟩
  change _ = energyAt (z t) v
  apply mul_right_cancel₀ hs.1.ne'
  linarith

theorem depth_quarter {q : Plane} (hq : q ∈ quarter) : depth q = min q.1 q.2 := by
  rw [depth,fold,min_eq_left (show q.1 ≤ 1-q.1 by linarith [hq.1.2]),
    min_eq_left (show q.2 ≤ 1-q.2 by linarith [hq.2.2])]

theorem depth_pos {q : Plane} (hq : q ∈ quarter) : 0 < depth q := by
  rw [depth_quarter hq]
  exact lt_min hq.1.1 hq.2.1

theorem path_depth {p q : Plane} (hp : p ∈ quarter) (hq : q ∈ quarter)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    p + t • (q-p) ∈ quarter ∧ min (depth p) (depth q) ≤ depth (p + t • (q-p)) := by
  have h : p + t • (q-p) ∈ quarter := by
    rw [show p + t • (q-p) = (1-t) • p + t • q by module]
    exact ((convex_Ioo _ _).prod (convex_Ioo _ _)) hp hq (sub_nonneg.mpr ht.2) ht.1
      (by ring)
  refine ⟨h,?_⟩
  rw [depth_quarter h,depth_quarter hp,depth_quarter hq]
  let d := min (min p.1 p.2) (min q.1 q.2)
  have ha : (d ≤ p.1 ∧ d ≤ p.2) ∧ d ≤ q.1 ∧ d ≤ q.2 := by simp [d]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul]
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left ha.1.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left ha.2.1 ht.1]
  · nlinarith [mul_le_mul_of_nonneg_left ha.1.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left ha.2.2 ht.1]

def Estimates (A : ℝ) := ∀ p ∈ quarter, ∀ q ∈ quarter,
  min (depth p) (depth q) * ‖q-p‖^2 ≤ A * gap p q ∧
  min (depth p) (depth q) * gap p q ≤ A * ‖q-p‖^2

theorem quarter_estimates : ∃ A : ℝ, 0 < A ∧ Estimates A := by
  obtain ⟨A,hA,h⟩ := depth_estimates
  refine ⟨2*A,by positivity,fun p hp q hq => ?_⟩
  obtain ⟨t,ht,e⟩ := gap_taylor (p := p) (q := q) fun t ht =>
    (h _ (path_depth hp hq ht).1).1
  obtain ⟨hs,hd⟩ := path_depth hp hq (Ioo_subset_Icc_self ht)
  obtain ⟨hl,hu⟩ := (h _ hs).2 (q-p)
  rw [←e] at hl hu
  have h₀ : 0 ≤ gap p q := by
    have hh := mul_nonneg (depth_pos hs).le (sq_nonneg ‖q-p‖)
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (hh.trans hl) hA)
      (by norm_num : (0:ℝ) < 2)
  exact ⟨(mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (by linarith),
    (mul_le_mul_of_nonneg_right hd h₀).trans
      (by nlinarith only [hu,mul_nonneg hA.le (sq_nonneg ‖q-p‖)])⟩

theorem quarter_lower {A : ℝ} (ha : 0 < A) (h : Estimates A) {p q : Plane} (hp : p ∈ quarter)
    (hq : q ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2)) :
    depth p * ‖q-p‖^2 ≤ 4*A*gap p q := by
  let r := (1/2:ℝ) • p + (1/2:ℝ) • q
  have hr : r ∈ quarter := by
    simp only [r,quarter,mem_prod,mem_Ioo,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    obtain ⟨⟨a,b⟩,c,d⟩ := hp
    obtain ⟨⟨e,f⟩,g,i⟩ := hq
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hd : depth p / 2 ≤ min (depth p) (depth r) := by
    refine le_min (half_le_self (depth_pos hp).le) ?_
    rw [depth_quarter hp,depth_quarter hr]
    apply le_min <;> dsimp [r] <;>
      linarith [min_le_left p.1 p.2,min_le_right p.1 p.2,hq.1.1,hq.2.1]
  have he : r-p = (1/2:ℝ) • (q-p) := by unfold r; module
  have hl := (mul_le_mul_of_nonneg_right hd (sq_nonneg ‖r-p‖)).trans (h _ hp _ hr).1
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hl
  have hs : p ∈ ASM.Paper.square := ⟨⟨hp.1.1.le,hp.2.1.le⟩,by linarith [hp.1.2],by linarith [hp.2.2]⟩
  have ht : q ∈ ASM.Paper.square := ⟨⟨hq.1.1,hq.2.1⟩,by linarith [hq.1.2],by linarith [hq.2.2]⟩
  have hc : (1/2:ℝ)*entropy p + (1/2:ℝ)*entropy q ≤ entropy r :=
    entropy_concave.2 hs ht (by norm_num) (by norm_num) (by norm_num)
  have hg : gap p r ≤ gap p q / 2 := by
    rw [gap,gap,he,map_smul,smul_eq_mul]; linarith
  nlinarith only [hl,mul_le_mul_of_nonneg_left hg ha.le]

end AlternatingHeight

end

noncomputable section
/-! Control of the normal derivative at a joining line by reflection. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Resolvent
open Set Filter Real
open scoped Topology

namespace AlternatingHeight

local notation "a₀" => ASM.Paper.alpha

theorem slope_lt_half {p : Plane} (hp : parameterStrip p) : slopeY p < 1/2 := by
  obtain ⟨_,hv⟩ := angles hp
  have hq : parameterStrip (p.1+1,p.2) := ⟨by dsimp; linarith [hp.1],hp.2⟩
  apply lt_of_lt_of_le _ (slopes_bound hq).2.2
  have he (B : ℝ) : slopeY (B,p.2) = filling B (-(a₀+p.2)) := by
    rw [filling_even _ (v := a₀+p.2) (by rw [abs_of_nonneg hv.1]; exact hv.2),add_comm]; rfl
  rw [he,he]
  exact fill_width_increasing hv (mem_Ici.mpr hp.1.le) (mem_Ici.mpr hq.1.le) (by linarith)

def seam (s v : ℝ) : Plane := (width s v,v+a₀)

theorem seam_spec {s : ℝ} (hs : s ∈ Ioo (0:ℝ) (1/2)) :
    (∀ᶠ v in 𝓝[<] 0, parameterStrip (seam s v) ∧ slopeX (seam s v) = s) ∧
    Tendsto (fun v => slopeY (seam s v)) (𝓝[<] 0) (𝓝 (1/2)) ∧
    Tendsto (fun v => (flux (seam s v)).2) (𝓝[<] 0) (𝓝 0) := by
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have h (v : ℝ) (hv : v ∈ Icc (-a₀) 0) := width_spec hs.1 hs.2 (field_band hv)
  have he : ∀ᶠ v in 𝓝[<] 0, parameterStrip (seam s v) ∧ slopeX (seam s v) = s := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ha)] with v hv
    obtain ⟨hb,hw⟩ := h _ (Ioo_subset_Icc_self hv)
    exact ⟨⟨hb,by dsimp [seam]; linarith [hv.1],by dsimp [seam]; linarith [hv.2]⟩,
      by simpa [seam,slopeX] using hw⟩
  refine ⟨he,tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨l,R,hl,hb⟩ := width_bounds hs.1 le_rfl hs.2
    have ht : Tendsto (fun v : ℝ => v+2*a₀) (𝓝[<] 0) (𝓝[<] (2*a₀)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0)).add_const (2*a₀))
      · filter_upwards [self_mem_nhdsWithin] with v hv
        change v + 2*a₀ < 2*a₀
        linarith [show v < 0 from hv]
    filter_upwards [ht.eventually (terminal_fill hl hr),Ioo_mem_nhdsLT (neg_lt_zero.mpr ha)]
      with v hv hi
    have hw : v+2*a₀ ∈ Ico 0 (2*a₀) := ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have hu := (hb _ (left_mem_Icc.mpr le_rfl) v (Ioo_subset_Icc_self hi)).1
    apply hv.trans_le
    have hg := (fill_width_increasing hw).monotoneOn (mem_Ici.mpr hl.le)
      (mem_Ici.mpr (hl.le.trans hu)) hu
    rw [filling_even (width s v) (v := v+2*a₀) (by rw [abs_of_nonneg hw.1]; exact hw.2)] at hg
    dsimp [seam,slopeY]
    rwa [show v+a₀+a₀ = v+2*a₀ by ring]
  · intro r hr
    exact he.mono fun _ hv => (slope_lt_half hv.1).trans hr
  · have hv : |(0:ℝ)| ≤ a₀ := by rw [abs_zero]; exact ha.le
    obtain ⟨hb,hw⟩ := width_spec hs.1 hs.2 hv
    have hc : ContinuousAt (width s) 0 :=
      (width_local (band_strip hv) hb hw).1.continuousAt.comp
        (f := fun v => (s,v)) (continuousAt_const.prodMk_nhds continuousAt_id)
    have ha' : ContinuousAt (fun v => conjugateField (width s v) v) 0 :=
      (analytic_conjugate (p := (width s 0,0)) hb.le
        (by rw [abs_zero]; positivity)).continuousAt.comp (f := fun v => (width s v,v))
        (hc.prodMk_nhds continuousAt_id)
    simpa [flux,seam,Pi.neg_def,conjugate_zero hb.le] using
      (ha'.neg.continuousWithinAt (s := Iio 0)).tendsto

def NormalBound (A d x y : ℝ) :=
  d*(1/2-x) ≤ A*y ∧ d*y ≤ 2*A*(1/2-x)

theorem axis_bound {A : ℝ} (hA : 0 < A) (h : Estimates A)
    {p F : Plane} (hp : p ∈ quarter) (he : fderiv ℝ entropy p = dotCL F) :
    NormalBound A (depth p) p.2 F.2 := by
  obtain ⟨hs,hy,hf⟩ := seam_spec hp.1
  let y (v : ℝ) := slopeY (seam p.1 v)
  let a (v : ℝ) := (flux (seam p.1 v)).2
  have hm : ∀ᶠ v in 𝓝[<] 0,
      depth p * (y v-p.2) ≤ A * (F.2-a v) ∧
      depth p * (F.2-a v) ≤ 2*A*(y v-p.2) := by
    filter_upwards [hs,hy.eventually (lt_mem_nhds hp.2.2)] with v hv hg
    let q := (p.1,y v)
    have hq : q ∈ quarter := ⟨hp.1,hp.2.1.trans hg,slope_lt_half hv.1⟩
    have h₁ : depth p ≤ depth q := by
      rw [depth_quarter hp,depth_quarter hq]
      exact min_le_min le_rfl (le_of_lt hg)
    have hl := h _ hp _ hq
    have hu := h _ hq _ hp
    rw [min_eq_left h₁] at hl
    rw [min_eq_right h₁,norm_sub_rev p q] at hu
    have hd : 0 < y v - p.2 := sub_pos.mpr hg
    have hn : ‖q-p‖ = y v-p.2 := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
      simp [q,abs_of_pos hd,hd.le]
    have h₀ : 0 ≤ gap q p := by
      exact nonneg_of_mul_nonneg_right ((mul_nonneg (depth_pos hp).le
        (sq_nonneg _)).trans hu.1) hA
    have hq' : fderiv ℝ entropy q = dotCL (flux (seam p.1 v)) := by
      have e : slopes (seam p.1 v) = q := Prod.ext hv.2 rfl
      rw [←e]
      exact (entropy_at_slopes hv.1 (det_pos hv.1).ne').2.2
    have ee : gap p q + gap q p = (F.2-a v) * (y v-p.2) := by
      rw [gap,gap,he,hq',dotCL_apply,dotCL_apply]
      simp only [linearValue,Prod.fst_sub,Prod.snd_sub,q,a,y]
      ring
    rw [hn] at hu hl
    constructor <;> apply le_of_mul_le_mul_right _ hd
    · nlinarith only [hl.1,mul_nonneg hA.le h₀,congrArg (A * ·) ee]
    · linear_combination hl.2 + hu.2 - depth p * ee
  have h₁ := hy.sub_const p.2
  have h₂ := hf.const_sub F.2
  rw [sub_zero] at h₂
  exact ⟨le_of_tendsto_of_tendsto (h₁.const_mul (depth p)) (h₂.const_mul A)
    (hm.mono fun _ hv => hv.1),le_of_tendsto_of_tendsto (h₂.const_mul (depth p))
      (h₁.const_mul (2*A)) (hm.mono fun _ hv => hv.2)⟩

theorem normal_bounds {A : ℝ} (hA : 0 < A) (h : Estimates A) {p : Plane} (hp : p ∈ quarter) :
    ∃ F : Plane, fderiv ℝ entropy p = dotCL F ∧ NormalBound A (depth p) p.1 F.1 ∧
      NormalBound A (depth p) p.2 F.2 := by
  obtain ⟨q,hq,e⟩ := slopes_onto hp
  have he : fderiv ℝ entropy p = dotCL (flux q) := e ▸
    (entropy_at_slopes hq (det_pos hq).ne').2.2
  refine ⟨flux q,he,?_,axis_bound hA h hp he⟩
  have h' : parameterStrip (q.1,-q.2) := ⟨hq.1,by dsimp; linarith [hq.2.2],
    by dsimp; linarith [hq.2.1]⟩
  obtain ⟨hx,hy⟩ := reflect_slopes (B := q.1) (abs_lt.mpr hq.2)
  have hd := (entropy_at_slopes h' (det_pos h').ne').2.2
  rw [hx,hy,e] at hd
  have hs : p.swap ∈ quarter := ⟨hp.2,hp.1⟩
  have ht := axis_bound hA h hs hd
  rwa [show depth p.swap = depth p from min_comm _ _] at ht

end AlternatingHeight

end

noncomputable section
/-! Quadratic estimates for the entropy error including steps across joining lines. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open Set Filter Real
open scoped Topology

namespace AlternatingHeight

def closedBox := Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2)

theorem box_depth {q : Plane} (hq : q ∈ closedBox) : depth q = min q.1 q.2 := by
  rw [depth,fold,min_eq_left (show q.1 ≤ 1-q.1 by linarith [hq.1.2]),
    min_eq_left (show q.2 ≤ 1-q.2 by linarith [hq.2.2])]

theorem box_upper {A : ℝ} (hA : 0 < A) (h : Estimates A) {p q : Plane} (hp : p ∈ quarter)
    (hq : q ∈ closedBox) (hd : depth p ≤ 2*depth q) :
    depth p * gap p q ≤ 2*A*‖q-p‖^2 := by
  let z (t : ℝ) := p + t • (q-p)
  have hp' := depth_pos hp
  have ht : Tendsto z (𝓝[<] 1) (𝓝 q) :=
    ((show Continuous z by unfold z; fun_prop).tendsto' _ _ (by simp [z])).mono_left
      nhdsWithin_le_nhds
  have ha : ∀ᶠ t in 𝓝[<] 1, z t ∈ quarter ∧ depth p / 2 ≤ depth (z t) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with t ht
    have step {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) (1/2)) :
        x+t*(y-x) ∈ Ioo (0:ℝ) (1/2) := by
      constructor <;> nlinarith [ht.1,ht.2,hx.1,hx.2,hy.1,hy.2]
    have hz : z t ∈ quarter := ⟨step hp.1 hq.1,step hp.2 hq.2⟩
    refine ⟨hz,?_⟩
    rw [box_depth hq] at hd
    rw [depth_quarter hz]
    have hw : depth p ≤ min p.1 p.2 := (depth_quarter hp).le
    have hh {x y : ℝ} (hx : depth p ≤ x) (hy : depth p ≤ 2*y) :
        depth p / 2 ≤ x+t*(y-x) := by
      nlinarith [mul_pos hp' (sub_pos.mpr ht.2),mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le),
        mul_le_mul_of_nonneg_left hy ht.1.le]
    exact le_min (hh (hw.trans (min_le_left ..)) (by linarith [min_le_left q.1 q.2]))
      (hh (hw.trans (min_le_right ..)) (by linarith [min_le_right q.1 q.2]))
  have hu : Tendsto z (𝓝[<] 1) (𝓝[ASM.Paper.square] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,ha.mono fun t ht =>
      ⟨⟨ht.1.1.1.le,ht.1.2.1.le⟩,by linarith [ht.1.1.2],by linarith [ht.1.2.2]⟩⟩
  let g (x : Plane) := entropy p + fderiv ℝ entropy p (x-p) - 2*A*‖x-p‖^2/depth p
  have hc : Continuous g := by unfold g; fun_prop
  have hs : q ∈ ASM.Paper.square :=
    ⟨⟨hq.1.1,hq.2.1⟩,by linarith [hq.1.2],by linarith [hq.2.2]⟩
  have hg : g q ≤ entropy q := by
    by_contra! hh
    obtain ⟨u,he,hl⟩ := exists_between hh
    obtain ⟨t,⟨hm,hd'⟩,hr,hg⟩ := (ha.and ((hu.eventually (entropy_usc q hs u he)).and
      (((hc.tendsto q).comp ht).eventually (lt_mem_nhds hl)))).exists
    have h₁ := (h p hp (z t) hm).2
    have hd'' := le_min (half_le_self hp'.le) hd'
    have h₂ : 0 < gap p (z t) := by
      change u < g (z t) at hg
      unfold g at hg
      unfold gap
      have hn : 0 ≤ 2*A*‖z t-p‖^2/depth p := by
        positivity
      linarith
    change u < g (z t) at hg
    unfold g at hg
    have hg' := (lt_sub_iff_add_lt.mp hg)
    have h₃ := (div_lt_iff₀ hp').mp (show 2*A*‖z t-p‖^2/depth p < gap p (z t) by
      unfold gap; linarith)
    nlinarith only [h₁,h₃,mul_le_mul_of_nonneg_right hd'' h₂.le]
  unfold g at hg
  rw [mul_comm,← le_div_iff₀ hp']
  unfold gap
  linarith

theorem fold_box {q : Plane} (hq : q ∈ square) :
    fold q ∈ closedBox ∧ entropy (fold q) = entropy q := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : min x (1-x) ∈ Icc (0:ℝ) (1/2) := by
    exact ⟨le_min hx.1 (sub_nonneg.mpr hx.2),min_le_iff.mpr
      (or_iff_not_imp_left.mpr fun h => by linarith)⟩
  refine ⟨⟨h _ hq.1,h _ hq.2⟩,?_⟩
  have hs : q ∈ ASM.Paper.square := ⟨⟨hq.1.1,hq.2.1⟩,hq.1.2,hq.2.2⟩
  have hh : (min q.1 (1-q.1),q.2) ∈ ASM.Paper.square :=
    ⟨⟨(h _ hq.1).1,hq.2.1⟩,(min_le_left ..).trans hq.1.2,hq.2.2⟩
  apply Eq.trans (b := entropy (min q.1 (1-q.1),q.2))
  · unfold fold
    rcases min_choice q.2 (1-q.2) with e|e <;> rw [e]
    · exact entropy_mirror hh
  · rcases min_choice q.1 (1-q.1) with e|e <;> rw [e]
    · exact entropy_mirror_first hs

def sizeSq (p : Plane) := p.1^2 + p.2^2

theorem size_bounds (p : Plane) : ‖p‖^2 ≤ sizeSq p ∧ sizeSq p ≤ 2 * ‖p‖^2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  simp only [Real.norm_eq_abs,sq_abs] at h₁ h₂
  unfold sizeSq
  refine ⟨?_,by linarith⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases max_choice |p.1| |p.2| with h|h <;> rw [h,sq_abs] <;> nlinarith

theorem reflect_error {A d x y : ℝ} (hx : x < 1/2) (h : NormalBound A d x y)
    (q : ℝ) :
    d * ((q-x)^2 - (min q (1-q)-x)^2) ≤ 2*A * (y*(q-min q (1-q))) ∧
    d * (y*(q-min q (1-q))) ≤ A * ((q-x)^2 - (min q (1-q)-x)^2) ∧
    (min q (1-q)-x)^2 ≤ (q-x)^2 := by
  rcases le_total q (1-q) with hu|hu
  · rw [min_eq_left hu]; simp
  rw [min_eq_right hu]
  have ht := sub_nonneg.mpr hu
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h.1 ht]
  · constructor
    · nlinarith only [mul_le_mul_of_nonneg_right h.2 ht]
    · nlinarith only [mul_nonneg (sub_pos.mpr hx).le ht]

theorem gap_fold_bounds {A : ℝ} (ha : 0 < A) (h : Estimates A)
    {p q : Plane} (hp : p ∈ quarter) (hq : q ∈ square) :
    depth p * ‖q-p‖^2 ≤ 8*A*gap p q ∧
    (depth p ≤ 2*depth q → depth p * gap p q ≤ 4*A*‖q-p‖^2) := by
  obtain ⟨hb,he⟩ := fold_box hq
  obtain ⟨F,hF,hx,hy⟩ := normal_bounds ha h hp
  have hl := reflect_error hp.1.2 hx q.1
  have hr := reflect_error hp.2.2 hy q.2
  let X := sizeSq (q-p) - sizeSq (fold q-p)
  let Y := gap p q - gap p (fold q)
  have hd : depth p * X ≤ 2*A*Y ∧ depth p * Y ≤ A*X ∧ 0 ≤ X := by
    dsimp only [X,Y,sizeSq,gap]
    rw [he,hF,dotCL_apply,dotCL_apply]
    simp only [linearValue,Prod.fst_sub,Prod.snd_sub,fold]
    exact ⟨by linarith only [hl.1,hr.1],by linarith only [hl.2.1,hr.2.1],
      by linarith only [hl.2.2,hr.2.2]⟩
  obtain ⟨hs,hs'⟩ := size_bounds (q-p)
  obtain ⟨ht,ht'⟩ := size_bounds (fold q-p)
  have hd₀ := (depth_pos hp).le
  constructor
  · have hg := quarter_lower ha h hp hb
    have h₀ := (mul_nonneg hd₀ hd.2.2).trans hd.1
    unfold Y at h₀
    unfold X Y at hd
    nlinarith only [hd.1,hg,h₀,mul_le_mul_of_nonneg_left hs hd₀,
      mul_le_mul_of_nonneg_left ht' hd₀]
  · intro hu
    have he' : depth (fold q) = depth q := box_depth hb
    rw [← he'] at hu
    have hg := box_upper ha h hp hb hu
    unfold X Y at hd
    nlinarith only [hd.2.1,hg,mul_le_mul_of_nonneg_left ht ha.le,
      mul_le_mul_of_nonneg_left hs' ha.le,mul_nonneg ha.le hd.2.2]

end AlternatingHeight

end

noncomputable section
/-! Compactly supported test functions on the whole liquid region. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open MeasureTheory Set Filter Real
open scoped Topology ContDiff

namespace AlternatingHeight

theorem liquid_subset : liquid ⊆ square :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1.1,Ioo_subset_Icc_self h.1.2⟩

theorem density_eq (u : Plane → ℝ) (z : Plane) :
    density candidate entropy u z = energyAt (grad candidate z) (grad u z) := rfl

theorem measurable_density (u : Plane → ℝ) : Measurable (density candidate entropy u) := by
  have hg (f : Plane → ℝ) : Measurable (grad f) :=
    (measurable_fderiv_apply_const ℝ f (1,0)).prodMk (measurable_fderiv_apply_const ℝ f (0,1))
  simp_rw [funext (density_eq u)]
  unfold energyAt
  have hm := (measurable_fderiv ℝ (fderiv ℝ entropy)).comp (hg candidate)
  have app {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
      [BorelSpace F] [SecondCountableTopology F] [FiniteDimensional ℝ F]
      {f : Plane → Plane →L[ℝ] F} (h : Measurable f) : Measurable (fun z => f z (grad u z)) :=
    (show Continuous (fun p : (Plane →L[ℝ] F) × Plane => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp (h.prodMk (hg u))
  exact (app (app hm)).neg

theorem density_nonnegative (u : Plane → ℝ) :
    ∀ᵐ z ∂volume.restrict liquid, 0 ≤ density candidate entropy u z := by
  filter_upwards [regular_liquid] with z hz
  obtain ⟨_,_,_,hq,_,h⟩ := hz
  obtain ⟨w,_,he⟩ := h (grad u z)
  have hp := (liquid_spec hq).1
  obtain ⟨_,_,hk⟩ := uniform_control hp.1
  rw [density_eq, he]
  exact (metric_bounds hp (hk _ hp le_rfl) _).1

theorem gradient_continuous {u : Plane → ℝ} (hu : admissible u) :
    Continuous (grad u) := by
  have h := hu.1.continuous_fderiv (by simp)
  exact (h.clm_apply continuous_const).prodMk (h.clm_apply continuous_const)

theorem density_integrable (u : Plane → ℝ) (hu : admissible u) :
    IntegrableOn (density (surface quarterValue) entropy u) liquid := by
  rw [surface_eq]
  obtain ⟨b,hb,h⟩ := compact_width hu.2.1 hu.2.2
  obtain ⟨K,hK,hctrl⟩ := uniform_control hb
  have hc : Continuous (fun z => 8 * π * K * ‖grad u z‖^2) :=
    continuous_const.mul ((gradient_continuous hu).norm.pow _)
  have hi := hc.continuousOn.integrableOn_compact
    (μ := volume) (show IsCompact square from isCompact_Icc.prod isCompact_Icc)
  apply (hi.mono_set liquid_subset).mono' (measurable_density u).aestronglyMeasurable
  filter_upwards [regular_liquid, density_nonnegative u] with z hz h₀
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  by_cases hs : z ∈ tsupport u
  · obtain ⟨_,_,_,hq,_,e⟩ := hz
    obtain ⟨w,hw,he⟩ := e (grad u z)
    have hp := (liquid_spec hq).1
    rw [density_eq, he, ← hw]
    exact (metric_bounds hp (hctrl _ hp (h z hs hq)) w).2
  · have hg : grad u z = 0 := by simp [grad, fderiv_of_notMem_tsupport ℝ hs]
    simp [density, hg]

end AlternatingHeight

end

noncomputable section
/-! A uniform tangent estimate along the model profile. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Bethe
open Set Filter Real
open scoped Topology

namespace AlternatingHeight

def ErrorBounds (A : ℝ) (p : Plane) : Prop :=
  ContDiffAt ℝ 2 entropy p ∧ ∀ q ∈ square,
    depth p * ‖q-p‖^2 ≤ 8*A*gap p q ∧
    (depth p ≤ 2*depth q → depth p * gap p q ≤ 4*A*‖q-p‖^2)

theorem reflect_bounds (i : Bool) {p : Plane} (hp : p ∈ openSquare) {A : ℝ}
    (h : ErrorBounds A (flipPoint i p)) : ErrorBounds A p := by
  refine ⟨entropy_reflect i hp h.1,fun q hq => ?_⟩
  have he (x : Plane) (hx : x ∈ ASM.Paper.square) :
      entropy x = entropy (flipPoint i x) := by
    cases i
    · exact (entropy_mirror_first hx).symm
    · exact (entropy_mirror hx).symm
  have hx : entropy =ᶠ[𝓝 p] entropy ∘ flipPoint i :=
    (eventually_mem_set.mpr (square_nhds hp)).mono he
  have hq' : q ∈ ASM.Paper.square := ⟨⟨hq.1.1,hq.2.1⟩,hq.1.2,hq.2.2⟩
  have hf := flip_square i hq'
  have hb := h.2 (flipPoint i q) ⟨⟨hf.1.1,hf.2.1⟩,hf.1.2,hf.2.2⟩
  have hd (x : Plane) : depth (flipPoint i x) = depth x := by
    cases i <;> simp [depth,fold,flipPoint,min_comm]
  have hn : ‖flipPoint i q - flipPoint i p‖ = ‖q-p‖ := by
    cases i <;> simp [flipPoint,Prod.norm_def,abs_sub_comm]
  have hL : ∃ L : Plane →L[ℝ] Plane, HasFDerivAt (flipPoint i) L p ∧
      L (q-p) = flipPoint i q - flipPoint i p := by
    cases i
    · refine ⟨_, ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)), ?_⟩
      change (-(q.1-p.1),q.2-p.2) = _
      simp [flipPoint]
    · refine ⟨_, (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub 1), ?_⟩
      change (q.1-p.1,-(q.2-p.2)) = _
      simp [flipPoint]
  obtain ⟨L,hL,hl⟩ := hL
  have hg : gap p q = gap (flipPoint i p) (flipPoint i q) := by
    rw [gap,gap,hx.fderiv_eq,((h.1.differentiableAt (by decide)).hasFDerivAt.comp p hL).fderiv,
      ContinuousLinearMap.comp_apply,hl,he q hq',he p (mem_of_mem_nhds (square_nhds hp))]
  rwa [hd,hd,hn,←hg] at hb

theorem all_bounds {A : ℝ} (ha : 0 < A) (h : Estimates A) {p : Plane}
    (hp : p ∈ openSquare) (hf : fold p ∈ quarter) : ErrorBounds A p := by
  obtain ⟨B,_,hb⟩ := depth_estimates
  have hg : ErrorBounds A (fold p) := ⟨(hb _ hf).1,fun _ hq => gap_fold_bounds ha h hf hq⟩
  unfold fold at hg
  rcases min_choice p.1 (1-p.1) with hx|hx <;>
    rcases min_choice p.2 (1-p.2) with hy|hy <;> rw [hx,hy] at hg
  · exact hg
  · exact reflect_bounds true hp hg
  · exact reflect_bounds false hp hg
  · exact reflect_bounds false hp (reflect_bounds true (flip_open false hp) hg)

theorem regular_bounds :
    ∃ A : ℝ, 0 < A ∧ ∀ z : Plane, regular z → ErrorBounds A (grad candidate z) := by
  obtain ⟨A,ha,h⟩ := quarter_estimates
  refine ⟨A,ha,fun z hz => all_bounds ha h hz.2.1 ?_⟩
  rw [hz.2.2.2.2.1]
  have hp := (liquid_spec hz.2.2.2.1).1
  let p := liquidParameter (fold z)
  have hi := (entropy_at_slopes hp (det_pos hp).ne').1
  have hq : parameterStrip (p.1,-p.2) :=
    ⟨hp.1,neg_lt_neg hp.2.2,neg_lt.mp hp.2.1⟩
  have hy := slope_lt_half hq
  have he : slopeY (p.1,-p.2) = slopeX p :=
    congrArg Prod.snd (reflect_slopes (B := p.1) (abs_lt.mpr hp.2)).1
  rw [he] at hy
  exact ⟨⟨hi.1.1,hy⟩,hi.2.1,slope_lt_half hp⟩

end AlternatingHeight

end

noncomputable section
/-! Integrating the reciprocal of the ellipticity bound by slicing the ellipse. -/

open Set Real MeasureTheory

namespace AlternatingHeight

theorem measurable_liquid : MeasurableSet liquid := by
  have hc : Continuous (fun z => arctic (fold z)) := by unfold arctic fold; fun_prop
  exact (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
    (isOpen_lt hc continuous_const).measurableSet

theorem continuous_margin : Continuous margin := by
  unfold margin arctic fold
  fun_prop

namespace Boundary

def root (b : ℝ) := (1+b-√(3*b*(2-b))) / 2
def kernel := (Icc (0:ℝ) 1).indicator (fun x => (√x)⁻¹)
def arc (y : ℝ) := root (min y (1-y))

theorem kernel_integrable : Integrable kernel := by
  rw [kernel,integrable_indicator_iff measurableSet_Icc]
  have h : IntegrableOn (fun x : ℝ => x ^ (-(1/2):ℝ)) (Icc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  apply h.congr_fun _ measurableSet_Icc
  intro x hx
  dsimp only
  rw [sqrt_eq_rpow,rpow_neg hx.1]

theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (sqrt_nonneg _)) _

def slice (z : Plane) := kernel (z.1 - arc z.2) + kernel ((1 - arc z.2) - z.1)

theorem slice_integrable : IntegrableOn slice square := by
  have hm : Measurable kernel :=
    (measurable_id.sqrt.inv).indicator measurableSet_Icc
  have ha : Continuous arc := by unfold arc root; fun_prop
  have hs : Measurable slice :=
    (hm.comp (measurable_fst.sub (ha.measurable.comp measurable_snd))).add
      (hm.comp ((measurable_const.sub (ha.measurable.comp measurable_snd)).sub measurable_fst))
  let μ := volume.restrict (Icc (0:ℝ) 1)
  have ht : Integrable slice (volume.prod μ) := by
    apply (integrable_prod_iff' hs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun y => (kernel_integrable.comp_sub_right (arc y)).add
      (kernel_integrable.comp_sub_left (1-arc y))),?_⟩
    have he (y : ℝ) : (∫ x, ‖slice (x,y)‖) = (∫ x, kernel x) + ∫ x, kernel x := by
      simp only [slice,Real.norm_eq_abs,abs_of_nonneg
        (add_nonneg (kernel_nonneg _) (kernel_nonneg _))]
      rw [integral_add (kernel_integrable.comp_sub_right _) (kernel_integrable.comp_sub_left _),
        integral_sub_right_eq_self,integral_sub_left_eq_self]
    simp_rw [he]
    exact integrable_const _
  rw [IntegrableOn,square,Measure.volume_eq_prod,←Measure.prod_restrict]
  exact ht.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

theorem kernel_bound {a b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hab : a ≤ b)
    (h : arctic (a,b) < 0) : (√(-arctic (a,b)))⁻¹ ≤ 2 * kernel (a-root b) := by
  have hd : 0 ≤ 3*b*(2-b) := mul_nonneg (mul_nonneg (by norm_num) hb.1) (by linarith [hb.2])
  let r := (1+b+√(3*b*(2-b))) / 2
  have he : -arctic (a,b) = (a-root b)*(r-a) := by
    simp only [arctic,root,r]
    linear_combination -(sq_sqrt hd)/4
  have hr : 1/4 ≤ r-a := by
    unfold r
    linarith [hb.2,sqrt_nonneg (3*b*(2-b))]
  have ha : 0 < a-root b :=
    pos_of_mul_pos_left (he ▸ neg_pos.mpr h) (by linarith : 0 ≤ r-a)
  have hu : 0 ≤ root b := by
    have h₁ : √(3*b*(2-b)) ≤ 1+b := sqrt_le_iff.mpr
      ⟨by linarith [hb.1],by nlinarith [sq_nonneg (2*b-1)]⟩
    exact div_nonneg (sub_nonneg.mpr h₁) (by norm_num)
  rw [kernel,indicator_of_mem (show a-root b ∈ Icc (0:ℝ) 1 from ⟨ha.le,by linarith [hb.2]⟩),
    ← one_div,← div_eq_mul_inv,div_le_div_iff₀ (sqrt_pos.mpr (neg_pos.mpr h)) (sqrt_pos.mpr ha)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_mul,mul_pow,sq_sqrt ha.le,sq_sqrt (neg_pos.mpr h).le,he]
  nlinarith only [mul_le_mul_of_nonneg_left hr ha.le]

theorem slice_nonneg (z : Plane) : 0 ≤ slice z := add_nonneg (kernel_nonneg _) (kernel_nonneg _)

theorem slice_bound {z : Plane} (hz : z ∈ liquid) (hle : (fold z).1 ≤ (fold z).2) :
    (margin z)⁻¹ ≤ 2*slice z := by
  have hb : (fold z).2 ∈ Icc (0:ℝ) (1/2) :=
    ⟨le_min hz.1.2.1.le (sub_nonneg.mpr hz.1.2.2.le),
      min_le_iff.mpr (by by_cases h : z.2 ≤ 1/2; exact .inl h; exact .inr (by linarith))⟩
  apply (kernel_bound hb hle hz.2).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change kernel (min z.1 (1-z.1) - arc z.2) ≤ slice z
  unfold slice
  rcases le_total z.1 (1-z.1) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (kernel_nonneg _)
  · rw [min_eq_right h,show 1-z.1-arc z.2 = 1-arc z.2-z.1 by ring]
    exact le_add_of_nonneg_left (kernel_nonneg _)

end Boundary

theorem reciprocal_integrable : IntegrableOn (fun z => (margin z)⁻¹) liquid := by
  have hi : IntegrableOn (Boundary.slice ∘ Prod.swap) square := by
    rw [Measure.volume_eq_prod]
    exact (show IntegrableOn Boundary.slice square (volume.prod volume)
      by rw [← Measure.volume_eq_prod]; exact Boundary.slice_integrable).swap
  have hb := ((Boundary.slice_integrable.add hi).mono_set liquid_subset).const_mul 2
  apply hb.mono' continuous_margin.measurable.inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurable_liquid] with z hz
  change ‖(margin z)⁻¹‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (margin z)⁻¹ from inv_nonneg.mpr (sqrt_nonneg _))]
  change _ ≤ 2*(Boundary.slice z + Boundary.slice z.swap)
  rcases le_total (fold z).1 (fold z).2 with h|h
  · rw [mul_add]
    exact (Boundary.slice_bound hz h).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Boundary.slice_nonneg _)))
  · have he : arctic (fold z.swap) = arctic (fold z) := by simp [arctic,fold]; ring
    have h' : z.swap ∈ liquid := ⟨⟨hz.1.2,hz.1.1⟩,he.trans_lt hz.2⟩
    rw [show margin z = margin z.swap by rw [margin,margin,he],mul_add]
    exact (Boundary.slice_bound h' h).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Boundary.slice_nonneg _)))

end AlternatingHeight

end

noncomputable section
/-! A one-dimensional Poincaré estimate for admissible functions. -/

open MeasureTheory Set Filter

namespace AlternatingHeight

theorem compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem zero_outside {u : Plane → ℝ} (hu : admissible u) {z : Plane} (hz : z ∉ liquid) :
    u z = 0 ∧ grad u z = 0 := by
  have h : z ∉ tsupport u := fun h => hz (hu.2.2 h)
  exact ⟨image_eq_zero_of_notMem_tsupport h,by simp [grad,fderiv_of_notMem_tsupport ℝ h]⟩

theorem slice_estimate {u : Plane → ℝ} (hu : admissible u) {x : ℝ} (hx : x ∈ Icc 0 1) (y : ℝ) :
    ‖u (x,y)‖ ≤ ∫ s in Icc (0:ℝ) 1, ‖grad u (s,y)‖ := by
  let g (s : ℝ) := grad u (s,y)
  have hc : Continuous g := (gradient_continuous hu).comp (continuous_id.prodMk continuous_const)
  have hd (s : ℝ) : HasDerivAt (fun t => u (t,y)) (g s).1 s :=
    ((hu.1.differentiable (by simp) (s,y)).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun s _ => hd s) (hc.fst.intervalIntegrable 0 x)
  have hz : (0,y) ∉ liquid := fun h => (lt_irrefl (0:ℝ)) h.1.1.1
  rw [(zero_outside hu hz).1,sub_zero,intervalIntegral.integral_of_le hx.1,
    ← integral_Icc_eq_integral_Ioc] at he
  rw [← he]
  apply (norm_integral_le_integral_norm _).trans
  apply (setIntegral_mono_on (hc.fst.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (hc.norm.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    (fun s _ => norm_fst_le (g s))).trans
  exact setIntegral_mono_set (hc.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (Icc_subset_Icc_right hx.2))

theorem poincare {u : Plane → ℝ} (hu : admissible u) :
    (∫ z in liquid, ‖u z‖) ≤ ∫ z in liquid, ‖grad u z‖ := by
  have he (v : Plane → ℝ) (hv : Continuous v) (h : ∀ z ∉ liquid, v z = 0) :
      (∫ z in liquid, v z) = ∫ y in Icc (0:ℝ) 1, ∫ x in Icc (0:ℝ) 1, v (x,y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (show ∀ z ∉ square, v z = 0 from fun z hz => h z fun h => hz (liquid_subset h))]
    have hi := hv.continuousOn.integrableOn_compact (μ := volume) compact_square
    rw [IntegrableOn,square,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
    rw [square,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hi]
  have h₁ := hu.1.continuous.norm
  have h₂ := (gradient_continuous hu).norm
  rw [he _ h₁ (fun z hz => by simp [(zero_outside hu hz).1]),
    he _ h₂ (fun z hz => by simp [(zero_outside hu hz).2])]
  have hi (v : Plane → ℝ) (hv : Continuous v) :=
    hv.continuousOn.integrableOn_compact (μ := volume) compact_square
  have h (v : Plane → ℝ) (hv : Continuous v) := hi v hv
  simp only [IntegrableOn,square,Measure.volume_eq_prod,← Measure.prod_restrict] at h
  apply integral_mono (h _ h₁).integral_prod_right (h _ h₂).integral_prod_right
  intro y
  have hs := setIntegral_mono_on
    ((h₁.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := 0) (b := 1)))
    (integrableOn_const (by simp)) measurableSet_Icc (fun _ hx => slice_estimate hu hx y)
  simpa [setIntegral_const,Real.volume_real_Icc] using hs

end AlternatingHeight

end

noncomputable section
/-! Existence of the finite variational value for every test. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary
open MeasureTheory Set Filter Real

namespace AlternatingHeight

instance : CompactSpace (↥square) := isCompact_iff_compactSpace.mp compact_square

def values := objectives (surface quarterValue) entropy
def dirichlet (f : Test) := sSup (values f)

theorem values_zero (f : Test) : 0 ∈ values f := by
  refine ⟨0,⟨contDiff_const,?_,?_⟩,?_⟩
  · simp [HasCompactSupport]
  · simp
  · simp [grad,density,show ((0:ℝ),(0:ℝ)) = (0:Plane) from rfl]

theorem pairing_estimate {u : Plane → ℝ} (hu : admissible u) (f : Test) :
    (∫ z in liquid, extend f z * u z) ≤ ‖f‖ * ∫ z in liquid, ‖grad u z‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (poincare hu) (norm_nonneg f))
  rw [← integral_const_mul]
  have h := ((continuousOnExtend f).mul hu.1.continuous.continuousOn).integrableOn_compact
    (μ := volume) compact_square
  apply setIntegral_mono_on (h.mono_set liquid_subset)
    ((hu.1.continuous.norm.continuousOn.integrableOn_compact compact_square).mono_set
      liquid_subset |>.const_mul _) measurable_liquid
  intro z hz
  apply (le_abs_self _).trans
  rw [Pi.mul_apply,abs_mul,extend,dite_eq_left (liquid_subset hz)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (abs_nonneg _)

theorem values_bound :
    ∃ D : ℝ, ∀ f : Test, ∀ r ∈ values f, r ≤ D * ‖f‖^2 := by
  obtain ⟨C,hC,he⟩ := energy_lower
  refine ⟨C * ∫ z in liquid, (margin z)⁻¹,fun f r hr => ?_⟩
  obtain ⟨u,hu,rfl⟩ := hr
  have hg := ((gradient_continuous hu).norm.continuousOn.integrableOn_compact
    (μ := volume) compact_square).mono_set liquid_subset
  have hd := density_integrable u hu
  have hl : ∀ᵐ z ∂volume.restrict liquid,
      2 * ‖f‖ * ‖grad u z‖ ≤ density (surface quarterValue) entropy u z +
        C * ‖f‖^2 * (margin z)⁻¹ := by
    rw [surface_eq]
    filter_upwards [regular_liquid,ae_restrict_mem measurable_liquid] with z hz hli
    have hm : 0 < margin z := sqrt_pos_of_pos (neg_pos.mpr hli.2)
    obtain ⟨_,_,_,hq,_,h⟩ := hz
    obtain ⟨w,hw,hv⟩ := h (grad u z)
    have h₁ := he _ hq w
    rw [hw] at h₁
    change margin z * ‖grad u z‖^2 ≤ _ at h₁
    rw [density_eq,hv,← div_eq_mul_inv]
    apply le_of_mul_le_mul_right _ hm
    rw [add_mul,div_mul_cancel₀ _ hm.ne']
    apply le_of_mul_le_mul_right _ hC
    nlinarith only [sq_nonneg (margin z * ‖grad u z‖ - C * ‖f‖),
      mul_le_mul_of_nonneg_right h₁ hm.le]
  have hi := integral_mono_ae (hg.const_mul (2*‖f‖))
    (hd.add (reciprocal_integrable.const_mul (C*‖f‖^2))) hl
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add hd (reciprocal_integrable.const_mul _),integral_const_mul] at hi
  linarith only [hi,pairing_estimate hu f]

theorem values_lub (f : Test) : IsLUB (values f) (dirichlet f) := by
  obtain ⟨D,h⟩ := values_bound
  exact isLUB_csSup ⟨0,values_zero f⟩ ⟨D * ‖f‖^2, fun _ hr => h f _ hr⟩

theorem dirichlet_nonneg (f : Test) : 0 ≤ dirichlet f :=
  (values_lub f).1 (values_zero f)

end AlternatingHeight
