module

public import ASMCLT.Heat.SparseReplaceSample

@[expose] public section

noncomputable section
/-! Replacement of a smoothed label by the value of its test at the
slot position, in the first-order signed flow. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Topology Classical BigOperators

namespace AlternatingHeight.Heat.Sparse
open Moves Replacement

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
  {l : Filter ℕ} {δ : ℝ} {f h : Plane → ℝ}

theorem replace_discrepancy (hl : l ≤ atTop) (hd : 0 < δ)
    (hr : ∀ᶠ n in l, Edge.Bulk (R n) δ) (hf : Effective.Test liquid f) :
    Tendsto (fun p : ℝ × ℕ =>
      discrepancy f (fun s : Slot (sites p.2) (W p.2) =>
        smoothed (fun n => Edge.operator (R n)) (Edge.labels R f) p s.e))
      (shortTime l) (𝓝 0) := by
  obtain ⟨L,hL⟩ := hf.regular
  obtain ⟨C,_,hc⟩ := moment hf.2.1 hf.2.2
  have hn := (eventually_gt_atTop 0).filter_mono hl
  have hb := Edge.label_bound hl hr (fun _ hz => SmoothGrid.liquid_regular hz) hf
  have hs := hb.close ((hr.and hn).mono fun _ h => h.1.links h.2)
  unfold MassClose at hs
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat L).mono_left hl).comp shortTime.size
  have he := ((hs.const_mul (1/δ)).add ((ht.pow 2).mul_const C)).const_mul 2
  rw [mul_zero,zero_pow (by decide),zero_mul,zero_add,mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => discrepancy_nonneg _ _
  filter_upwards [shortTime.size.eventually hn,shortTime.size.eventually hr,
    shortTime.size.eventually (hc.filter_mono hl)] with p hp hu hv
  exact discrepancy_bound hp hd hu hf hL _ (hv _)

theorem replace_flow (hl : l ≤ atTop) (hd : 0 < δ)
    (hr : ∀ᶠ n in l, Edge.Bulk (R n) δ)
    (hf : Effective.Test liquid f) (hh : Effective.Test liquid h) :
    Tendsto (fun p : ℝ × ℕ =>
      flow h (fun s : Slot (sites p.2) (W p.2) =>
        smoothed (fun n => Edge.operator (R n)) (Edge.labels R f) p s.e) -
      flow h (fun s : Slot (sites p.2) (W p.2) => atSlot f s))
      (shortTime l) (𝓝 0) := by
  obtain ⟨D,_,hm⟩ := movement_bound hh
  have hs := (replace_discrepancy hl hd hr hf).const_mul D
  rw [mul_zero] at hs
  apply zero_of_sq_le hs
  have ht := (shortTime.size (l := l)).mono_right hl
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (away_eventually hh),
    ht.eventually hm] with p hn ha hb
  exact (flow_sq hn ha f _).trans (mul_le_mul_of_nonneg_right (hb _) (discrepancy_nonneg _ _))

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! The signed flux on the simple slots uses the derivative in the
direction halfway between the two possible steps. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

namespace AlternatingHeight.Heat.Sparse
open Moves Contour Replacement

namespace LowerBound

variable {f : Plane → ℝ} {Ω : Set Plane} {L : ℝ}

def slope (f : Plane → ℝ) (z : Plane) := ((grad f z).2 - (grad f z).1)/2

def credit (f : Plane → ℝ) (z : Plane) :=
  (slope f z)^2 - |slope f z| * |(grad f z).1 + (grad f z).2|

def power (f : Plane → ℝ) (z : Plane) :=
  (grad f z).1^2 + (grad f z).2^2

theorem slope_test (h : Effective.Test Ω f) : Effective.Test Ω (slope f) := by
  let v := (2:ℝ)⁻¹ • ((0,1) - (1,0) : Plane)
  have he : slope f = fun z => fderiv ℝ f z v := by
    funext z
    dsimp only [slope, grad, v]
    rw [map_smul,map_sub,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he]
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := h.1.fderiv_right (by simp)
  exact ⟨hd.clm_apply contDiff_const,h.2.1.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans h.2.2⟩

theorem credit_cont (hf : Effective.Test Ω f) : Continuous (credit f) := by
  have hd := hf.1.continuous_fderiv (by simp)
  have hs := (slope_test hf).1.continuous
  exact (hs.pow 2).sub (hs.abs.mul
    ((hd.clm_apply continuous_const).add (hd.clm_apply continuous_const)).abs)

theorem power_cont (hf : Effective.Test Ω f) : Continuous (power f) := by
  have hd := hf.1.continuous_fderiv (by simp)
  exact ((hd.clm_apply continuous_const).pow 2).add ((hd.clm_apply continuous_const).pow 2)

theorem credit_supp (f : Plane → ℝ) : tsupport (credit f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [credit,slope,grad,fderiv_of_notMem_tsupport ℝ hn])

theorem power_supp (f : Plane → ℝ) : tsupport (power f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [power,grad,fderiv_of_notMem_tsupport ℝ hn])

theorem power_nonneg (f : Plane → ℝ) (z : Plane) : 0 ≤ power f z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem slope_sq (f : Plane → ℝ) (z : Plane) : (slope f z)^2 ≤ power f z := by
  unfold slope power
  nlinarith only [sq_nonneg ((grad f z).1+(grad f z).2),
    sq_nonneg ((grad f z).1-(grad f z).2)]

theorem credit_single (f : Plane → ℝ) (z : Plane) (v : Plane)
    (hv : v = -(1,0) ∨ v = (0,1)) :
    credit f z ≤ 2 * slope f z * fderiv ℝ f z v - (slope f z)^2 := by
  unfold credit
  rw [← abs_mul]
  let t := slope f z * ((grad f z).1 + (grad f z).2)
  have ha := le_abs_self t
  have hb := neg_le_abs t
  unfold t slope grad at *
  rcases hv with rfl|rfl <;> simp only [map_neg] <;> linarith only [ha,hb]

theorem credit_other (f : Plane → ℝ) (z : Plane) (v : Plane) {k : ℝ}
    (hk : 1 ≤ k) (hv : ‖v‖ ≤ 2*k) :
    credit f z ≤ 2 * slope f z * fderiv ℝ f z v - (slope f z)^2 +
      11 * (k^2 * power f z) := by
  have ha : (fderiv ℝ f z v)^2 ≤ 8 * (k^2 * power f z) := by
    have he : fderiv ℝ f z v = v.1 * (grad f z).1 + v.2 * (grad f z).2 := by
      have hs : v.1 • (1,0) + v.2 • (0,1) = v := by ext <;> simp
      exact (congrArg (fderiv ℝ f z) hs.symm).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; rfl)
    rw [he]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hv
    have hx := sq_le_sq.mpr (hv.1.trans (le_abs_self _))
    have hy := sq_le_sq.mpr (hv.2.trans (le_abs_self _))
    calc
      _ ≤ (v.1^2+v.2^2) * power f z := by
        unfold power
        nlinarith only [sq_nonneg (v.1*(grad f z).2-v.2*(grad f z).1)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add hx hy) (power_nonneg ..)).trans_eq
        (by ring)
  have hb := (slope_sq f z).trans (le_mul_of_one_le_left (power_nonneg f z)
    (one_le_pow₀ hk (n := 2)))
  unfold credit
  linarith only [ha,hb,sq_nonneg (slope f z + fderiv ℝ f z v),
    mul_nonneg (abs_nonneg (slope f z)) (abs_nonneg ((grad f z).1 + (grad f z).2))]

end LowerBound
end AlternatingHeight.Heat.Sparse

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Sparse
open Moves Contour Replacement

section
/-! First-order contribution of an oriented slot step and its error. -/

namespace LowerBound

variable {f : Plane → ℝ} {L H α : ℝ} {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W
variable {s t : Slot (sites n) W}

def penalty (f : Plane → ℝ) (s : Slots) :=
  if Good s then (0:ℝ) else (#s.e.support:ℝ)^2 * atSlot (power f) s

theorem penalty_nonneg (f : Plane → ℝ) (s : Slots) : 0 ≤ penalty f s := by
  unfold penalty
  split
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (power_nonneg ..)

private theorem near (hn : 0 < n) (hp : (s,t) ∈ P) :
    ‖meshPoint n s.u.pos - meshPoint n t.u.pos‖ * n ≤ 2*(#s.e.support:ℝ) := by
  rw [← dist_eq_norm]
  obtain ⟨p,hm,ht⟩ := pair_near hp
  have hx := Edge.mesh_range hn (Edge.small_diam (slot_mem (mem_pairs.mp hp).1) hm).mem
  have hy := Edge.mesh_range hn ht
  rw [Nat.cast_one] at hy
  have h₀ : 1 ≤ (#s.e.support:ℝ) := by exact_mod_cast s.e.support_pos
  refine (mul_le_mul_of_nonneg_right (dist_triangle _ (meshPoint n p) _) (Nat.cast_nonneg n)).trans ?_
  rw [add_mul]
  linarith only [hx,hy,h₀]

def stepVec (s t : Slots) : Plane := (n:ℝ) • (meshPoint n t.u.pos - meshPoint n s.u.pos)

private theorem step_deriv (hn : 0 < n) (hp : (s,t) ∈ P) (f : Plane → ℝ) :
    atSlot (credit f) s ≤ 2 * atSlot (slope f) s *
      fderiv ℝ f (meshPoint n s.u.pos) (stepVec s t) - (atSlot (slope f) s)^2 +
      11 * penalty f s := by
  unfold penalty
  split
  next hg =>
    rw [mul_zero,add_zero]
    apply credit_single
    rcases (hg.contact hp).2 with hd|hd
    · left
      ext <;> simp [stepVec,hd,meshPoint,ex]; field_simp; ring
    · right
      ext <;> simp [stepVec,hd,meshPoint,ey]; field_simp; ring
  apply credit_other
  · exact_mod_cast s.e.support_pos
  rw [stepVec,norm_smul,Real.norm_eq_abs,Nat.abs_cast,norm_sub_rev,mul_comm]
  exact near hn hp

private theorem step_error (hn : 0 < n) (hp : (s,t) ∈ P)
    (hL : Effective.Regular f L) (hH : ∀ x, |slope f x| ≤ H) :
    2 * atSlot (slope f) s * fderiv ℝ f (meshPoint n s.u.pos) (stepVec s t) ≤
      2 * atSlot (slope f) s * ((n:ℝ)*(atSlot f t-atSlot f s)) +
        (8*H*L/n) * charge (tsupport f) s.e := by
  have h₀ : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hl := hL.pos
  by_cases hs : meshPoint n s.u.pos ∈ tsupport f
  · have hc : charge (tsupport f) s.e = (#s.e.support:ℝ)^2 :=
      ite_eq_left ⟨_,slot_mem (mem_pairs.mp hp).1,hs⟩
    rw [hc,← sub_le_iff_le_add',← mul_sub,stepVec,map_smul,smul_eq_mul,← mul_sub]
    let x := meshPoint n s.u.pos
    let y := meshPoint n t.u.pos
    have he : fderiv ℝ f x (y-x) - (f y - f x) = f x - f y - fderiv ℝ f x (x-y) := by
      rw [← neg_sub x y,map_neg]
      ring
    have hd : ‖x-y‖ ≤ 2*(#s.e.support:ℝ)/n :=
      (le_div_iff₀ (by positivity)).mpr (near hn hp)
    dsimp only [atSlot]
    rw [he]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Nat.abs_cast]
    have ht := (hL.taylor x y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) hl)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hH x) (by norm_num))
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  have hz : atSlot (slope f) s = 0 := by
    simp [atSlot,slope,grad,fderiv_of_notMem_tsupport ℝ hs]
  rw [hz,mul_zero,zero_mul,zero_mul,zero_add]
  exact mul_nonneg (by positivity) (charge_nonneg ..)

theorem flux_le (hn : 0 < n) (hp : (s,t) ∈ P)
    (hL : Effective.Regular f L) (hH : ∀ x, |slope f x| ≤ H) :
    atSlot (credit f) s ≤
      2 * atSlot (slope f) s * ((n:ℝ)*(atSlot f t-atSlot f s)) - (atSlot (slope f) s)^2 +
      11 * penalty f s + (8*H*L/n) * charge (tsupport f) s.e := by
  linarith only [step_deriv hn hp f,step_error hn hp hL hH]

end LowerBound
end

section
/-! Young's inequality with its sharp coefficient on simple slots. -/

namespace LowerBound

variable {f : Plane → ℝ} {L H α : ℝ} {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W
variable {s t : Slot (sites n) W}

private theorem cross_le {x y b : ℝ} (hb : x^2 ≤ b) (hα : 0 < α) (ha : α ≤ 1) :
    2*x*y + 11*b ≤ α/576*y^2 + 587/α*b := by
  have hc : 0 ≤ b := (sq_nonneg _).trans hb
  apply le_of_mul_le_mul_left _ hα
  rw [mul_add α (α/576*y^2),← mul_assoc α (587/α),mul_div_cancel₀ _ hα.ne']
  nlinarith only [sq_nonneg (α*y-576*x),hb,mul_le_mul_of_nonneg_right ha hc]

private theorem pay (hα : 0 < α) (ha : α ≤ 1) (f : Plane → ℝ) (s : Slots) (d : ℝ) :
    2 * atSlot (slope f) s * ((n:ℝ)*d) - (atSlot (slope f) s)^2 + 11 * penalty f s ≤
      (n:ℝ)^2 * ((if Good s then d^2 else 0) + α/576*d^2) + 587/α * penalty f s := by
  by_cases hs : Good s
  · rw [ite_eq_left hs,penalty,ite_eq_left hs]
    linarith only [sq_nonneg (atSlot (slope f) s - (n:ℝ)*d),
      mul_nonneg hα.le (sq_nonneg ((n:ℝ)*d))]
  have h₀ : 1 ≤ (#s.e.support:ℝ) := by exact_mod_cast s.e.support_pos
  have hb : (atSlot (slope f) s)^2 ≤ penalty f s := by
    rw [penalty,ite_eq_right hs]
    exact (slope_sq ..).trans (le_mul_of_one_le_left (power_nonneg ..) (one_le_pow₀ h₀))
  rw [ite_eq_right hs]
  linarith only [cross_le (y := (n:ℝ)*d) hb hα ha,sq_nonneg (atSlot (slope f) s)]

def toll (α : ℝ) (q : Marks → ℝ) (st : Slots × Slots) :=
  (if Good st.1 then (q st.2.e-q st.1.e)^2 else 0) +
  α/576*(q st.2.e-q st.1.e)^2

def flux (h : Plane → ℝ) (q : Slots → ℝ) (st : Slots × Slots) :=
  atSlot h st.1 * ((n:ℝ) * (q st.2-q st.1))

theorem step_bound (hn : 0 < n) (hp : (s,t) ∈ P)
    (hL : Effective.Regular f L) (hH : ∀ x, |slope f x| ≤ H) (hα : 0 < α) (ha : α ≤ 1)
    (q : Marks → ℝ) :
    atSlot (credit f) s ≤
      (n:ℝ)^2 * toll α q (s,t) -
      2 * (flux (slope f) (fun u => q u.e) (s,t) - flux (slope f) (atSlot f) (s,t)) +
      587/α * penalty f s + (8*H*L/n) * charge (tsupport f) s.e := by
  dsimp only [flux,toll]
  linarith only [flux_le hn hp hL hH,pay hα ha f s (q t.e-q s.e)]

theorem toll_total (hα : 0 < α) (q : Marks → ℝ) :
    ∑ st ∈ P, toll α q st ≤ (1+α)*form q := by
  unfold toll
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  linarith only [good_cost q,mul_le_mul_of_nonneg_left (all_cost q (Subset.rfl)) hα.le]

theorem flux_total (hn : 0 < n) (h : Plane → ℝ) (q : Slots → ℝ) :
    unit W * ∑ st ∈ P, flux h q st = flow h q := by
  rw [flow,mul_sum,mul_sum]
  refine sum_congr rfl fun st _ => ?_
  dsimp only [unit,flux]
  field_simp

end LowerBound
end

section
/-! The lower bound on a finite board, with an arbitrary label on its marks. -/

namespace LowerBound

variable {f : Plane → ℝ} {L H α : ℝ} {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W
variable {s t : Slot (sites n) W}

private theorem sources (g : Slots → ℝ) (hg : ∀ s, 0 ≤ g s) :
    (∑ st ∈ P, g st.1) ≤ ∑ s ∈ active n W, g s := by
  rw [← sum_image fst_inj, fst_image]
  exact sum_le_sum_of_subset_of_nonneg
    (fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩)
    (fun s _ _ => hg s)

private theorem credit_sources (hh : Away n (slope f)) :
    (∑ s ∈ active n W, atSlot (credit f) s) = ∑ st ∈ P, atSlot (credit f) st.1 := by
  rw [← sum_image fst_inj, fst_image]
  symm
  apply sum_subset (fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩)
  intro s hs ht
  have hz : slope f (meshPoint n s.u.pos) = 0 := by
    by_contra h0
    exact ht (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,(hh _ h0).1⟩)
  simp [atSlot,credit,hz]

theorem sum_bound (hn : 0 < n) (hh : Away n (slope f))
    (hL : Effective.Regular f L) (hH : ∀ x, |slope f x| ≤ H) (hα : 0 < α) (ha : α ≤ 1)
    (q : Marks → ℝ) :
    unit W * (∑ s ∈ active n W, atSlot (credit f) s) ≤
      (1+α) * (Edge.normalizer (sites n) W * form q) -
      2 * (flow (slope f) (fun s : Slots => q s.e) - flow (slope f) (atSlot f : Slots → ℝ)) +
      587/α * (unit W * ∑ s ∈ active n W, penalty f s) +
      (8*H*L/n) * (unit W * ∑ s ∈ active n W, charge (tsupport f) s.e) := by
  have hs := sum_le_sum (s := P) fun st hp =>
    step_bound (s := st.1) (t := st.2) hn hp hL hH hα ha q
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hs
  have h₀ : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have h₁ := hL.pos
  rw [credit_sources (W := W) hh]
  refine (mul_le_mul_of_nonneg_left hs (unit_nonneg _)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (toll_total hα q) (Edge.normalizer_pos (sites n) W).le
  have he : unit W * (n:ℝ)^2 = Edge.normalizer (sites n) W :=
    div_mul_cancel₀ _ (by positivity)
  rw [mul_add,mul_add,mul_sub,← mul_assoc,he,mul_left_comm _ (2:ℝ),mul_sub,
    flux_total hn,flux_total hn,mul_left_comm _ (587/α),mul_left_comm _ (8*H*L/n)]
  refine add_le_add (add_le_add (sub_le_sub ?_ le_rfl) ?_) ?_
  · exact ht.trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sources _ (penalty_nonneg f)) (unit_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sources _ fun _ => charge_nonneg ..) (unit_nonneg _))
    (by positivity)

end LowerBound
end

section
/-! Spatial mean of the lower bound over source slots. -/

namespace LowerBound

variable {f : Plane → ℝ} {L H α : ℝ} {n : ℕ} {W : ASM n}
local notation "Slots" => Slot (sites n) W
local notation "Marks" => Edge (Board (sites n) W)
local notation "P" => pairs (sites n) W
variable {s t : Slot (sites n) W}

theorem slots_eq (g : Plane → ℝ) :
    unit W * (∑ s ∈ active n W, atSlot g s) = (Side.rule .id).sum n W g := by
  let F (e : Marks) (p : Lattice) := g (meshPoint n p) * (Side.rule .id).val e
  have hv (e : Marks) : (Side.rule .id).val e = if FlatRule e then 1 else 0 := by
    simp only [MassLaw.Rule.val,Side.rule,zero_mul,zero_add]
    exact mult_flat e
  rw [active,sum_filter]
  unfold atSlot
  rw [slot_sum (fun _ p => g (meshPoint n p))]
  have he (e : Marks) :
      (if FlatRule e then ∑ p ∈ e.support, g (meshPoint n p) else 0) =
        ∑ p ∈ e.support, F e p := by
    by_cases h : FlatRule e <;> simp [F,hv,h]
  simp_rw [he]
  rw [MassLaw.by_site,unit,div_mul_eq_mul_div,mul_sum,MassLaw.Rule.sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_left_comm]
  simp only [Edge.normalizer,F,MassLaw.Rule.read,mul_sum,mul_ite,mul_zero,
    Edge.support_bound,and_true]

theorem credit_limit (hf : Effective.Test liquid f) (V : ∀ n, ASM n) :
    Tendsto (fun n => unit (V n) * ∑ s ∈ active n (V n), atSlot (credit f) s)
      atTop (𝓝 (∫ z, m z * credit f z)) := by
  have hc : HasCompactSupport (credit f) :=
    (show IsCompact (tsupport f) from hf.2.1).of_isClosed_subset
      (isClosed_tsupport _) (credit_supp f)
  simp_rw [slots_eq,mul_comm (m _) (credit f _)]
  exact (Side.rule .id).sum_diagonal (credit_cont hf) hc ((credit_supp f).trans hf.2.2) V

end LowerBound
end

section
/-! Pass to the short-time limit with smoothed labels. The discrepancy
is kept signed until we apply the replacement theorem. -/

namespace LowerBound

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {f : Plane → ℝ} {α δ D : ℝ}

theorem mixed_lower (hl : (U : Filter ℕ) ≤ atTop) (hf : Effective.Test liquid f)
    (hα : 0 < α) (ha : α ≤ 1)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ M : ASM n,
      unit M * (∑ s ∈ active n M, penalty f s) ≤ D + ε)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    (∫ z, m z * credit f z) ≤ (1+α) * Edge.physicalForm U
      (fun n => Board.mixRank (sites n) (W n) Reflection.id.allowed hd) f f + 587/α * D := by
  let R n := Board.mixRank (sites n) (W n) Reflection.id.allowed hd
  have hr : ∀ᶠ n in (U : Filter ℕ), Edge.Bulk (R n) δ :=
    Eventually.of_forall fun n => Edge.bulk_mix _ .id hd hd'
  have he := Edge.label_both hl hr (fun _ hz => SmoothGrid.liquid_regular hz) hf hf
  have hs := slope_test hf
  have hx := replace_flow hl hd hr hf hs
  have hb := (he.const_mul (1+α)).sub (hx.const_mul 2)
  rw [mul_zero,sub_zero] at hb
  obtain ⟨L,hL⟩ := hf.regular
  obtain ⟨H,hH,hh⟩ := Edge.test_bound hs
  obtain ⟨B,hB,hm⟩ := moment hf.2.1 hf.2.2
  have ht : Tendsto (fun p : ℝ × ℕ => p.2) (shortTime (U : Filter ℕ)) atTop :=
    shortTime.size.mono_right hl
  have hz := ((tendsto_const_div_atTop_nhds_zero_nat (8*H*L)).comp ht).mul_const B
  rw [zero_mul] at hz
  have hc := (credit_limit hf W).comp ht
  have hq : ∀ ε : ℝ, 0 < ε → (∫ z, m z * credit f z) ≤
      (1+α) * Edge.physicalForm U R f f + 587/α * (D+ε) := by
    intro ε hε
    have hb' := (hb.add_const (587/α * (D+ε))).add hz
    rw [add_zero] at hb'
    have := Network.shortTime_neBot (l := (U : Filter ℕ))
    apply le_of_tendsto_of_tendsto hc hb'
    filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (away_eventually hs),
      ht.eventually (hp _ hε),ht.eventually hm] with p hn hw hu hv
    let q := smoothed (fun n => Edge.operator (R n)) (Edge.labels R f) p
    have hu' : Edge.normalizer (sites p.2) (W p.2) * form q ≤
        pair (Edge.scaledMass (R p.2)) q (Edge.operator (R p.2) q) := by
      rw [Edge.scaledMass,Edge.operator,Network.scaled_form _ _ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left (form_le_mix hd q) (Edge.normalizer_pos _ _).le
    have h₀ := hL.pos
    exact (sum_bound hn hw hL hh hα ha q).trans
      (add_le_add (add_le_add
        (sub_le_sub (mul_le_mul_of_nonneg_left hu' (by positivity)) le_rfl)
        (mul_le_mul_of_nonneg_left (hu _) (by positivity)))
        (mul_le_mul_of_nonneg_left (hv _) (by positivity)))
  have ht' : Tendsto (fun ε : ℝ => (1+α) * Edge.physicalForm U R f f + 587/α * (D+ε))
      (𝓝[>] 0) (𝓝 ((1+α) * Edge.physicalForm U R f f + 587/α * D)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun ε : ℝ =>
      (1+α) * Edge.physicalForm U R f f + 587/α * (D+ε)) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)
  exact ge_of_tendsto ht' (Eventually.mono self_mem_nhdsWithin hq)

end LowerBound
end

end AlternatingHeight.Heat.Sparse

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Heat.Sparse
open Moves Replacement

section
/-! Charge a defective slot to an incident board displaying a flat run.
For a given board and position, retain the longest witness and bound
all other charges by a polynomial in its length. -/

namespace Defect

variable {n A k : ℕ} {W : ASM n} {p : Lattice} {g : Plane → ℝ}
local notation "V" => Board (sites n) W
local notation "Slots" => Slot (sites n) W
variable {x : Board (sites n) W} {s : Slot (sites n) W}

def charged (x : V) (p : Lattice) := (active n W).filter fun s =>
  s.u.pos = p ∧ Edge.Incident x s.e ∧ (2 ≤ #s.e.support ∨ Bad p x.val 2)

def price (x : V) (p : Lattice) := ∑ s ∈ charged x p, (#s.e.support:ℝ)^2

private theorem spec (h : s ∈ charged x p) :
    s.R = Reflection.id ∧ s.u.pos = p ∧ Edge.Incident x s.e ∧
    (2 ≤ #s.e.support ∨ Bad p x.val 2) :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem witness (hs : s ∈ active n W) (h : ¬ Good s) :
    ∃ x : V, s ∈ charged x s.u.pos := by
  by_cases ha : 2 ≤ #s.e.support ∨ Bad s.u.pos s.e.lo.val 2
  · exact ⟨s.e.lo,mem_filter.mpr ⟨hs,rfl,.inl rfl,ha⟩⟩
  refine ⟨s.e.hi,mem_filter.mpr ⟨hs,rfl,.inr rfl,.inr ?_⟩⟩
  by_contra hb
  have h₁ : ¬ 2 ≤ #s.e.support := fun ht => ha (.inl ht)
  have h₂ := s.e.support_pos
  exact h ⟨by omega,fun ht => ha (.inr ht),hb⟩

private theorem near_support (h : s ∈ charged x p) (hl : #s.e.support ≤ k) :
    s.e.support ⊆ Sweep.square p (2*k) := by
  obtain ⟨hr,hp,_,_⟩ := spec h
  intro q hq
  have hu := Edge.small_diam (slot_mem hr) hq
  rw [hp] at hu
  rw [Sweep.mem_square]
  unfold Sweep.Inside at hu
  omega

private theorem nearby (h : s ∈ charged x p) (hl : #s.e.support ≤ k) :
    ∃ e ∈ FlatEdge.nearby x p k, e.val = s.e := by
  obtain ⟨hr,_,hi,_⟩ := spec h
  let e : FlatEdge (sites n) W := ⟨s.e,slot_flat hr⟩
  have hc : FlatEdge.Incident x e := Or.symm hi
  exact ⟨e,FlatEdge.mem_nearby.mpr ⟨hc,near_support h hl⟩,rfl⟩

private theorem card (x : V) (p : Lattice) (hk : 1 ≤ k)
    (hm : ∀ s ∈ charged x p, #s.e.support ≤ k) :
    #(charged x p) ≤ 50*k^2 := by
  have hi : Set.InjOn Slot.e (↑(charged x p) : Set Slots) := by
    intro s hs t ht he
    obtain ⟨ha,hb,_⟩ := spec hs
    obtain ⟨hc,hd,_⟩ := spec ht
    exact Slot.ext_pos he (ha.trans hc.symm) (hb.trans hd.symm)
  have hu : (charged x p).image Slot.e ⊆ (FlatEdge.nearby x p k).image Subtype.val := by
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact mem_image.mpr (nearby hs (hm s hs))
  rw [← card_image_of_injOn hi]
  exact (card_le_card hu).trans (card_image_le.trans (FlatEdge.nearby_card x p hk))

theorem charge_length (h : (charged x p).Nonempty) (hA : 0 < A) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ Edge.budget A x.val p ∧ Bad p x.val k ∧
      price x p ≤ 50*(k:ℝ)^4 := by
  obtain ⟨s,hs,hm⟩ := exists_max_image (charged x p) (fun s => #s.e.support) h
  obtain ⟨hr,hp,hi,hb⟩ := spec hs
  let k := max 2 (#s.e.support)
  have hk := le_max_left 2 (#s.e.support)
  refine ⟨k,hk,?_,?_,?_⟩
  · apply max_le ((show 2 ≤ 128 by decide).trans (Edge.budget_lower hA _ _))
    exact Edge.length_le_budget hA (Edge.mem_through.mpr ⟨hi,hp ▸ slot_mem hr⟩)
  · by_cases hl : 2 ≤ #s.e.support
    · rw [show k = #s.e.support from max_eq_right hl]
      obtain ⟨e,he,hv⟩ := nearby hs le_rfl
      exact bad_of_nearby he (congrArg (fun e => #e.support) hv)
    rw [show k = 2 from max_eq_left (le_of_not_ge hl)]
    exact hb.resolve_left hl
  have h₁ (s) (hs : s ∈ charged x p) : #s.e.support ≤ k := (hm s hs).trans (le_max_right ..)
  have h₂ : (#(charged x p):ℝ) ≤ 50*(k:ℝ)^2 := by
    exact_mod_cast card x p (one_le_two.trans hk) h₁
  calc
    _ ≤ ∑ _s ∈ charged x p, (k:ℝ)^2 :=
      sum_le_sum fun t ht => pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (h₁ t ht)) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq (by ring)

theorem price_bound (hA : 0 < A) (hn : 0 < n) (x : V) (p : Lattice) :
    price x p ≤ 50 * badCost A 4 x.val p +
      300 * (A:ℝ) / n * (Edge.budget A x.val p:ℝ)^5 := by
  have hb := badCost_nonneg A 4 x.val p
  rcases (charged x p).eq_empty_or_nonempty with he|he
  · rw [price,he,sum_empty]
    positivity
  obtain ⟨k,hk,ha,hd,hc⟩ := charge_length he hA
  apply hc.trans
  by_cases hm : k ≤ n/A/6
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hd.cost hk hm 4)
      (by norm_num)) (by positivity)
  have hj : n < k*(A*6) := by
    have ht := lt_of_not_ge hm
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 6),Nat.div_lt_iff_lt_mul hA] at ht
    exact ht.trans_eq (by ring)
  have hj' : (n:ℝ) ≤ k*(A*6:ℝ) := by exact_mod_cast hj.le
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ha) 5) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 50*(k:ℝ)^4)).trans_eq (by ring)

end Defect
end

section
/-! The rescaled cost of the defective slots in a compact sparse
region is at most a constant times the square of the slope deficit. -/

namespace Defect

variable {n A k : ℕ} {W : ASM n} {p : Lattice} {g : Plane → ℝ}
local notation "V" => Board (sites n) W
local notation "Slots" => Slot (sites n) W
variable {x : Board (sites n) W} {s : Slot (sites n) W}
open MeasureTheory

private def fee (g : Plane → ℝ) (p : Lattice) (x : Board (sites n) W) (s : Slot (sites n) W) : ℝ :=
  if s ∈ charged x p then (#s.e.support:ℝ)^2 * g (meshPoint n p) else 0

private theorem sum_fee (g : Plane → ℝ) (p : Lattice) (x : V) :
    ∑ s ∈ active n W, fee g p x s = g (meshPoint n p) * price x p := by
  simp only [fee,← sum_filter,price,← sum_mul]
  have h : charged x p ⊆ active n W := filter_subset ..
  rw [filter_mem_eq_inter,inter_eq_right.mpr h,mul_comm]

private theorem cover (W : ASM n) (hp : ∀ z, 0 ≤ g z) :
    ∑ s ∈ active n W, (if Good s then 0 else (#s.e.support:ℝ)^2 * atSlot g s) ≤
      ∑ p ∈ sites n, ∑ x : Board (sites n) W, g (meshPoint n p) * price x p := by
  have hn (p) (x : Board (sites n) W) (s : Slot (sites n) W) : 0 ≤ fee g p x s := by
    unfold fee
    split
    · exact mul_nonneg (sq_nonneg _) (hp _)
    exact le_rfl
  simp_rw [← sum_fee]
  conv_rhs =>
    arg 2
    ext p
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  have h₀ (p) (_ : p ∈ sites n) := sum_nonneg (s := univ) (fun x _ => hn p x s)
  split
  · exact sum_nonneg h₀
  next h =>
    obtain ⟨x,hx⟩ := witness hs h
    refine le_trans ?_ (single_le_sum h₀ s.u.site)
    refine le_trans ?_ (single_le_sum (s := univ) (fun y _ => hn s.u.pos y s) (mem_univ x))
    rw [fee,ite_eq_left hx,atSlot]

theorem by_site (W : ASM n) (hp : ∀ z, 0 ≤ g z) :
    unit W * (∑ s ∈ active n W, if Good s then 0 else (#s.e.support:ℝ)^2 * atSlot g s) ≤
      (∑ p ∈ sites n, g (meshPoint n p) * 𝔼 x : Board (sites n) W, price x p) / (n:ℝ)^2 := by
  refine (mul_le_mul_of_nonneg_left (cover W hp) (unit_nonneg W)).trans_eq ?_
  rw [unit,div_mul_eq_mul_div,mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,← mul_sum,mul_left_comm]
  rfl

theorem point_mean (hn : 0 < n) {C c B δ : ℝ}
    (ht : meshPoint n p ∈ tsupport g → Edge.RunTail (sites n) W p A C c)
    (hp : 0 ≤ g (meshPoint n p)) (hb : g (meshPoint n p) ≤ B) (hd : 0 ≤ δ)
    (he : B * (300 * (A:ℝ)) * Edge.budgetCost A 5 C c / n ≤ δ) :
    g (meshPoint n p) * (𝔼 x : V, price x p) ≤
      50 * (g (meshPoint n p) * 𝔼 x : V, badCost A 4 x.val p) + δ := by
  by_cases hz : meshPoint n p ∈ tsupport g
  · have h := ht hz
    have ha := expect_le_expect (s := (univ : Finset V)) fun x _ =>
      price_bound h.margin hn x p
    rw [expect_add_distrib,← mul_expect,← mul_expect] at ha
    apply (mul_le_mul_of_nonneg_left ha hp).trans
    rw [mul_add,mul_left_comm (g (meshPoint n p)) 50]
    refine add_le_add le_rfl (le_trans ?_ he)
    have hB := hp.trans hb
    exact (mul_le_mul hb (mul_le_mul_of_nonneg_left (h.moment 5) (by positivity))
      (mul_nonneg (by positivity) (expect_nonneg fun _ _ => by positivity)) hB).trans_eq (by ring)
  simp [image_eq_zero_of_notMem_tsupport hz,hd]

end Defect

open MeasureTheory

theorem bad_slots :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r : ℝ} {g : Plane → ℝ}, 0 < r → r ≤ 1/8 →
      Continuous g → HasCompactSupport g → tsupport g ⊆ region r → (∀ z, 0 ≤ g z) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ W : ASM n,
      Replacement.unit W * (∑ s ∈ Replacement.active n W,
        if Good s then 0 else (#s.e.support:ℝ)^2 * atSlot g s) ≤
          D*r^2*(∫ z, g z) + δ := by
  obtain ⟨D,hD,hm⟩ := badCost_mean 4
  refine ⟨50*D,by positivity,?_⟩
  intro r g hr h hg hc hd hp δ hδ
  have hs := hd.trans (region_liquid r)
  obtain ⟨A,C,c,hA,_,_,ht⟩ := (IsCompact_runs hc
    (fun z hz => SmoothGrid.liquid_regular (hs hz))).interior hc (fun _ hz => (hs hz).1)
  have hu := hm hr h hg hc hs hp (fun z hz => by
    obtain ⟨_,⟨_,ha⟩,⟨_,hb⟩⟩ := hd hz
    constructor <;> linarith) (ht.mono fun n hn p h => (hn p h).2)
    (δ/100) (by positivity)
  obtain ⟨B,hB⟩ := hg.bounded_above_of_compact_support hc
  have he := tendsto_const_div_atTop_nhds_zero_nat
    (B * (300*(A:ℝ)) * Edge.budgetCost A 5 C c)
  filter_upwards [eventually_gt_atTop 0,ht,hu,he.eventually_lt_const (half_pos hδ)]
    with n hn hv hf hb
  intro W
  have hsum := sum_le_sum (s := sites n) fun p _ =>
    Defect.point_mean hn (fun hz => (hv p hz).2 W) (hp _)
      ((Real.le_norm_self _).trans (hB _)) (half_pos hδ).le hb.le
  apply (Defect.by_site W hp).trans
  apply (div_le_div_of_nonneg_right hsum (sq_nonneg (n:ℝ))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,add_div,mul_div_assoc]
  have herr : (#(sites n):ℝ) * (δ/2) / (n:ℝ)^2 ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm (δ/2)]
    exact mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (half_pos hδ).le
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf W) (by norm_num : (0:ℝ) ≤ 50))
    herr).trans_eq (by ring)
end

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Sparse lower bound in the direction of the missing common slope.
The coefficient is independent of the width of the sparse region. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Sparse
open Moves LowerBound

variable {W : ∀ n, ASM n} {U : Ultrafilter ℕ} {a : ℝ}

theorem lower (hl : (U : Filter ℕ) ≤ atTop) (h : Prediction U W a) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Lower a C r α := by
  obtain ⟨D,hD,hd⟩ := bad_slots
  intro α hα ha
  refine ⟨587*D, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with r hr hr'
  intro f hf
  have hc : HasCompactSupport (power f) :=
    (show IsCompact (tsupport f) from hf.2.1).of_isClosed_subset
      (isClosed_tsupport _) (power_supp f)
  have hp := hd hr hr'.le (power_cont hf) hc ((power_supp f).trans hf.2.2) (power_nonneg f)
  have hu := hf.mono (region_liquid r)
  apply ge_of_tendsto ((mixed_limit hl h hu).const_mul (1+α))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with δ hδ hδ'
  rw [dite_eq_left (show 0 < δ from hδ)]
  have ht := mixed_lower (W := W) hl hu hα ha hp hδ hδ'.le
  apply sub_le_iff_le_add.mpr
  exact ht.trans_eq (congrArg (_ + ·) (show
    587/α * (D*r^2*(∫ z, power f z)) = 587*D*r^2/α * (∫ z, power f z) by ring))

end AlternatingHeight.Heat.Sparse
