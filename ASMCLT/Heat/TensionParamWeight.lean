module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import ASMCLT.Depth

@[expose] public section

noncomputable section
/-! In the center limit the two columns need not converge after rescaling.
The deviations from the isotropic form each contain a vanishing difference. -/

open ASM.Paper Filter
open scoped Topology

namespace AlternatingHeight.Heat.Tension

def metric (w a b c d : ℝ) (v : Plane) :=
  w * ((d*v.1+b*v.2)^2+(a*v.2-c*v.1)^2) / (a*d+b*c)

variable {ι : Type*} {l : Filter ι} {w a b c d s : ι → ℝ} {ω : ℝ}

private theorem cross_term {x y D : ι → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ i in l, 0 < s i ∧ (s i)^2 ≤ K*D i) (hy : ∀ᶠ i in l, |y i| ≤ K*s i)
    (hx : Tendsto (fun i => x i / s i) l (𝓝 0)) :
    Tendsto (fun i => x i * y i / D i) l (𝓝 0) := by
  have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ fun i => s i * y i / D i) := by
    refine ⟨K^2,?_⟩
    rw [eventually_map]
    filter_upwards [h,hy] with i hi hi'
    have hs := hi.1
    have hd := pos_of_mul_pos_right ((sq_pos_of_pos hs).trans_le hi.2) hK.le
    rw [Function.comp_apply,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hs,abs_of_pos hd,
      div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hi' hs.le,mul_le_mul_of_nonneg_left hi.2 hK.le]
  apply (hx.zero_mul_isBoundedUnder_le hb).congr'
  filter_upwards [h] with i hi
  have hs := hi.1
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hs.ne']

theorem metric_center (hw : Tendsto w l (𝓝 ω))
    (he : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, 0 < s i ∧
      |a i| ≤ K*s i ∧ |b i| ≤ K*s i ∧ |c i| ≤ K*s i ∧ |d i| ≤ K*s i ∧
      (s i)^2 ≤ K*(a i*d i+b i*c i))
    (h₁ : Tendsto (fun i => (d i-a i)/s i) l (𝓝 0))
    (h₂ : Tendsto (fun i => (c i-b i)/s i) l (𝓝 0)) (v : Plane) :
    Tendsto (fun i => metric (w i) (a i) (b i) (c i) (d i) v) l
      (𝓝 (ω*v.1^2+ω*v.2^2)) := by
  obtain ⟨K,hK,h⟩ := he
  let D (i) := a i*d i+b i*c i
  have hd : ∀ᶠ i in l, 0 < s i ∧ (s i)^2 ≤ K*D i :=
    h.mono fun _ hi => ⟨hi.1,hi.2.2.2.2.2⟩
  have ha : ∀ᶠ i in l, |a i| ≤ K*s i := h.mono fun _ hi => hi.2.1
  have hb : ∀ᶠ i in l, |b i| ≤ K*s i := h.mono fun _ hi => hi.2.2.1
  have hc : ∀ᶠ i in l, |c i| ≤ K*s i := h.mono fun _ hi => hi.2.2.2.1
  have hf : ∀ᶠ i in l, |d i| ≤ K*s i := h.mono fun _ hi => hi.2.2.2.2.1
  have hx := (cross_term hK hd hf h₁).add (cross_term hK hd hc h₂)
  have hy := (cross_term hK hd ha h₁).add (cross_term hK hd hb h₂)
  have hz := (cross_term hK hd hb h₁).sub (cross_term hK hd ha h₂)
  have ht := hw.mul ((((tendsto_const_nhds (x := v.1^2+v.2^2)).add
    (hx.mul_const (v.1^2))).sub (hy.mul_const (v.2^2))).add (hz.mul_const (2*v.1*v.2)))
  simp only [add_zero,zero_mul,sub_zero,mul_add] at ht
  apply ht.congr'
  filter_upwards [hd] with i hi
  have hD := pos_of_mul_pos_right ((sq_pos_of_pos hi.1).trans_le hi.2) hK.le
  unfold D at *
  unfold metric
  linear_combination (w i * (v.1^2 + v.2^2)) * (div_self hD.ne').symm

end AlternatingHeight.Heat.Tension

end

noncomputable section
/-! Inverting the slope chart at the midlines and at their intersection. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Set Real Filter
open scoped Topology

namespace AlternatingHeight.Heat.Tension

local notation "a₀" => ASM.Paper.alpha

variable {ι : Type*} {l : Filter ι} {p : ι → Plane} {s : ℝ}

private theorem y_fill {q : Plane} (hq : parameterStrip q) :
    slopeY q = filling q.1 (-(a₀+q.2)) := by
  have hv := (angles hq).2
  rw [filling_even _ (v := a₀+q.2) (by rw [abs_of_nonneg hv.1]; exact hv.2)]
  rw [add_comm]
  rfl

private theorem y_mono {q w : Plane} (hq : parameterStrip q) (hw : parameterStrip w)
    (hB : q.1 ≤ w.1) (ht : q.2 ≤ w.2) : slopeY q ≤ slopeY w := by
  rw [y_fill hq,y_fill hw]
  exact (fill_increasing hq.1.le (angles hq).2 (angles hw).2 (by gcongr)).trans
    ((fill_width_increasing (angles hw).2).monotoneOn hq.1.le hw.1.le hB)

private theorem y_lt {q : Plane} (hq : parameterStrip q) : slopeY q < 1/2 := by
  have hw : parameterStrip (q.1+1,q.2) := ⟨add_pos hq.1 one_pos,hq.2⟩
  apply lt_of_lt_of_le _ (slopes_bound hw).2.2
  rw [y_fill hq, y_fill hw]
  exact fill_width_increasing (angles hq).2 hq.1.le hw.1.le (lt_add_one _)

private theorem width_bounded (hp : ∀ᶠ i in l, parameterStrip (p i)) (hs : s < 1/2)
    (hx : Tendsto (fun i => slopeX (p i)) l (𝓝 s)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in l, (p i).1 ≤ B := by
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have h0 : |(0:ℝ)| ≤ a₀ := by simpa using ha.le
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((filling_limit h0).eventually (lt_mem_nhds hs))).exists
  refine ⟨B,hB,?_⟩
  filter_upwards [hp,hx.eventually_lt_const hb] with i hi he
  have hv := (angles hi).1
  have h := fill_increasing hi.1.le (left_mem_Ico.mpr (by positivity)) hv hv.1
  simp only [neg_zero,neg_sub] at h
  by_contra! hlt
  exact (h.trans_lt he).not_ge ((filling_strict h0).monotoneOn hB.le hi.1.le hlt.le)

theorem param_horizontal (hp : ∀ᶠ i in l, parameterStrip (p i))
    (hs : s ∈ Ioo (0:ℝ) (1/2))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 (s,(1:ℝ)/2))) :
    Tendsto (fun i => (p i).1) l (𝓝 (width s 0)) ∧
    Tendsto (fun i => (p i).2) l (𝓝 a₀) := by
  have hx : Tendsto (fun i => slopeX (p i)) l (𝓝 s) := hl.fst_nhds
  have hy : Tendsto (fun i => slopeY (p i)) l (𝓝 (1/2)) := hl.snd_nhds
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  obtain ⟨B,hB,hb⟩ := width_bounded hp hs.2 hx
  have ht : Tendsto (fun i => (p i).2) l (𝓝 a₀) := by
    apply tendsto_order.mpr
    constructor
    · intro t h
      have hw : parameterStrip (B,max t 0) :=
        ⟨hB,(neg_neg_of_pos ha).trans_le (le_max_right ..),max_lt h ha⟩
      filter_upwards [hp,hb,hy.eventually_const_lt (y_lt hw)] with i hi hiB hiy
      exact lt_of_not_ge fun h' => hiy.not_ge (y_mono hi hw hiB (h'.trans (le_max_left ..)))
    · exact fun t ht => hp.mono fun _ hi => hi.2.2.trans ht
  refine ⟨?_,ht⟩
  have hv : Tendsto (fun i => (p i).2 - a₀) l (𝓝 0) := by simpa using ht.sub_const a₀
  have h₀ : |(0:ℝ)| < π/2 := by rw [abs_zero]; positivity
  obtain ⟨hw,he⟩ := width_spec hs.1 hs.2 (show |(0:ℝ)| ≤ a₀ by simpa using ha.le)
  refine ((width_local h₀ hw he).1.continuousAt.tendsto.comp (hx.prodMk_nhds hv)).congr' ?_
  filter_upwards [hp,hv.abs.eventually_lt_const h₀] with i hi hv'
  exact width_eq hv' hi.1 rfl

private theorem flipped {q : Plane} (hq : parameterStrip q) : parameterStrip (q.1,-q.2) :=
  ⟨hq.1,neg_lt_neg hq.2.2,neg_lt.mp hq.2.1⟩

theorem param_vertical (hp : ∀ᶠ i in l, parameterStrip (p i))
    (hs : s ∈ Ioo (0:ℝ) (1/2))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 ((1:ℝ)/2,s))) :
    Tendsto (fun i => (p i).1) l (𝓝 (width s 0)) ∧
    Tendsto (fun i => (p i).2) l (𝓝 (-a₀)) := by
  have h : Tendsto (fun i => slopes ((p i).1,-(p i).2)) l (𝓝 (s,(1:ℝ)/2)) := by
    refine (hl.snd_nhds.prodMk_nhds hl.fst_nhds).congr' ?_
    filter_upwards [hp] with i hi
    exact (reflect_slopes (B := (p i).1) (abs_lt.mpr hi.2)).1.symm
  obtain ⟨h₁,h₂⟩ := param_horizontal (hp.mono fun _ hi => flipped hi) hs h
  exact ⟨h₁,by simpa using h₂.neg⟩

theorem param_center (hp : ∀ᶠ i in l, parameterStrip (p i))
    (hl : Tendsto (fun i => slopes (p i)) l (𝓝 ((1:ℝ)/2,(1:ℝ)/2))) :
    Tendsto (fun i => (p i).1) l atTop := by
  refine tendsto_atTop.mpr ?_
  intro B
  have ha : 0 < a₀ := by unfold ASM.Paper.alpha; positivity
  have hw : parameterStrip (max B 1,0) :=
    ⟨zero_lt_one.trans_le (le_max_right ..),neg_neg_of_pos ha,ha⟩
  filter_upwards [hp,hl.fst_nhds.eventually_const_lt (y_lt hw),hl.snd_nhds.eventually_const_lt (y_lt hw)]
    with i hi hx hy
  by_contra! h
  have hb := h.le.trans (le_max_left B 1)
  rcases le_total (p i).2 0 with ht|ht
  · exact hy.not_ge (y_mono hi hw hb ht)
  · have h₁ := y_mono (flipped hi) hw hb (neg_nonpos.mpr ht)
    have he : slopeY ((p i).1,-(p i).2) = slopeX (p i) :=
      congrArg Prod.snd (reflect_slopes (B := (p i).1) (abs_lt.mpr hi.2)).1
    exact hx.not_ge (he.symm.trans_le h₁)

end AlternatingHeight.Heat.Tension

end

noncomputable section
/-! The charge increases with the width and the scalar stiffness has a
positive finite limit at the central slope. -/

open ASM.Paper ASM.Paper.Resolvent ASM.Paper.Bethe ASM.Paper.Stationary
open Set Real Filter
open scoped Topology

namespace AlternatingHeight.Heat.Tension

theorem charge_mono : MonotoneOn charge (Ici 0) := by
  have h : MonotoneOn boundaryWeight (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (boundaryWeight_hasDerivAt x).continuousAt.continuousWithinAt)
      (fun x _ => (boundaryWeight_hasDerivAt x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(boundaryWeight_hasDerivAt x).deriv]
    have h₀ : 0 ≤ x := interior_subset hx
    have hk : 0 ≤ endpointKernel x :=
      inverse_nonneg h₀ (f := column x x) (fun _ => real_kernel_nonneg _) _
    exact mul_nonneg hk (boundaryWeight_pos h₀).le
  intro x hx y hy hxy
  exact h (show 0 ≤ 2*x from mul_nonneg (by norm_num) hx)
    (show 0 ≤ 2*y from mul_nonneg (by norm_num) hy) (by gcongr)

theorem charge_limit : ∃ z : ℝ, 0 < z ∧ Tendsto charge atTop (𝓝 z) := by
  let Z (x : ℝ) := charge (max x 0)
  have hm : Monotone Z := fun _ _ h =>
    charge_mono (mem_Ici.mpr (le_max_right ..)) (mem_Ici.mpr (le_max_right ..)) (max_le_max h le_rfl)
  have hb : BddAbove (range Z) := by
    refine ⟨8,?_⟩
    rintro _ ⟨x,rfl⟩
    exact charge_bound (le_max_right ..)
  refine ⟨⨆ x, Z x, (charge_pos (le_max_right (0:ℝ) 0)).trans_le
    (le_ciSup hb 0), (tendsto_atTop_ciSup hm hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact congrArg charge (max_eq_left hx)

theorem weight_limit_pos : ∃ ω : ℝ, 0 < ω ∧ Tendsto weight atTop (𝓝 ω) := by
  obtain ⟨z,hz,h⟩ := charge_limit
  exact ⟨π/z^2, by positivity, tendsto_const_nhds.div (h.pow 2) (by positivity)⟩

theorem weight_limit : ∃ ω : ℝ, Tendsto weight atTop (𝓝 ω) :=
  let ⟨ω,_,h⟩ := weight_limit_pos
  ⟨ω,h⟩

end AlternatingHeight.Heat.Tension
