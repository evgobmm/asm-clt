module

public import ASMCLT.Heat.JetRimDecay
public import ASMCLT.Heat.ExteriorLong

@[expose] public section

noncomputable section
/-! The two bounded slope components have the step traces used
to identify the angular derivatives of the activity potentials. -/

open ASM.Paper Filter Set
open MeasureTheory
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

abbrev border := Icc (0-a₀/2) (0+8*a₀+a₀/2)

private theorem step_limit {u : Scalar} {x y : ℝ} (hu : AnalyticOnNhd ℝ u cylinder)
    (hb : ∀ z ∈ cylinder, |u z| ≤ 1)
    (hx : a₀ ≤ x) (hx' : x ≤ 3*a₀) (hy : y = x+4*a₀)
    (he : ∀ t b, u (t,b) = wave b (t-x+2*a₀)) :
    WeakRim u border (Jet.segment x y) := by
  have hp := pa
  refine weak_step hu isCompact_Icc (by linarith)
    (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩) hb ?_
  have hn (p : ℝ) : ∀ᵐ t ∂(volume.restrict border), t ≠ p := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem (s := border) measurableSet_Icc,hn x,hn y] with t ht hl hr
  simp only [he]
  rcases lt_or_gt_of_ne hl with hx₁|hx₁
  · rw [indicator_of_notMem (show t ∉ Ioc x y from fun h => hx₁.not_ge h.1.le)]
    exact wave_zero (abs_lt.mpr ⟨by linarith [ht.1],by linarith⟩)
  rcases lt_or_gt_of_ne hr with hy₁|hy₁
  · rw [indicator_of_mem (show t ∈ Ioc x y from ⟨hx₁,hy₁.le⟩)]
    have hv : |t-x-2*a₀| < 2*a₀ := abs_lt.mpr ⟨by linarith,by linarith⟩
    simp only [show t-x+2*a₀=t-x-2*a₀+4*a₀ by ring,wave_turn]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (wave_zero hv)
  rw [indicator_of_notMem (show t ∉ Ioc x y from fun h => hy₁.not_ge h.2)]
  simp only [show t-x+2*a₀=t-x-6*a₀+8*a₀ by ring,wave_period]
  exact wave_zero (abs_lt.mpr ⟨by linarith,by linarith [ht.2]⟩)

theorem sigma_rim_x (hu : AnalyticOnNhd ℝ (fun p => (sigma p).1) cylinder) :
    WeakRim (fun p => (sigma p).1) border (Jet.segment (3*a₀) (7*a₀)) := by
  have hp := pa
  refine step_limit hu ?_ (by linarith) le_rfl (by ring) ?_
  · intro z hz
    have h := (sigma_maps hz).1
    rw [abs_of_pos h.1]
    exact h.2.le
  intro t b
  rw [sigma_wave]
  exact congrArg (wave b) (by ring : t-a₀ = t-3*a₀+2*a₀)

theorem sigma_rim_y (hu : AnalyticOnNhd ℝ (fun p => (sigma p).2) cylinder) :
    WeakRim (fun p => (sigma p).2) border (Jet.segment a₀ (5*a₀)) := by
  have hp := pa
  refine step_limit hu ?_ le_rfl (by linarith) (by ring) ?_
  · intro z hz
    have h := (sigma_maps hz).2
    rw [abs_of_pos h.1]
    exact h.2.le
  intro t b
  rw [sigma_wave]
  exact congrArg (wave b) (by ring : t+a₀ = t-a₀+2*a₀)

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Reflection of an angular profile interchanges the two coordinates
and preserves the flat activity. -/

open ASM.Paper ASM.Paper.Stationary ASM.Paper.Surface ASM.Paper.Bethe Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

theorem sigma_reverse {b : ℝ} (hb : 0 < b) (t : ℝ) :
    sigma (-t,b) = (sigma (t,b)).swap := by
  refine sweep (P := fun p => sigma (-p.1,p.2) = (sigma p).swap)
    ?_ ?_ ?_ (q := (t,b)) hb
  · intro p hp
    have hn : (-p.1,p.2) ∈ strip := ⟨hp.1,neg_lt_neg hp.2.2,neg_lt.mp hp.2.1⟩
    rw [sigma_strip hp,sigma_strip hn]
    exact (reflect_slopes (B := p.2) (abs_lt.mpr hp.2)).1
  · intro p hp hs
    have he : p = advance (-p.1,p.2) := by
      ext <;> simp [advance,hs]; ring
    have hh := sigma_next (-p.1,p.2)
    rw [← he,sigma_seam hp hs] at hh
    apply spin.injective
    rw [← hh,sigma_seam hp hs]
    simp [spin]
    ring
  intro p _
  have hs : advance (-(advance p).1,(advance p).2) = (-p.1,p.2) := by
    ext <;> simp [advance]
  have ht : spin (spin (sigma p)).swap = (sigma p).swap := by simp [spin,Prod.swap]
  rw [sigma_next p,← ht,← hs,sigma_next,spin.injective.eq_iff]

theorem flat_reverse {b : ℝ} (hb : 0 < b) (t : ℝ) :
    flatField (-t,b) = flatField (t,b) := by
  rw [flatField,flatField,sigma_reverse hb]
  exact Torus.intensity_swap (sigma_maps (x := (t,b)) hb)

def translated (x : ℝ) (z : Plane) := flatField (z.1-x,z.2)

theorem translated_reverse (x : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    translated x (2*x-t,b) = translated x (t,b) := by
  change flatField (2*x-t-x,b) = flatField (t-x,b)
  rw [show 2*x-t-x = -(t-x) by ring,flat_reverse hb]

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Reflection, the location of the atoms, and the weak slope traces
are all taken on the same expanded period. -/

open ASM.Paper Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

theorem contacts : Locations 0 (8*a₀) (a₀/2) a₀ (3*a₀) (5*a₀) (7*a₀) := by
  have := pa
  constructor <;> linarith

variable {t x y z : ℝ}

theorem decay_shift (h : decay (t+x)) :
    Tendsto (fun z : Plane => flatField (z.2+x,z.1)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 t) (𝓝 0) := by
  have he : Tendsto (fun z : Plane => (z.1,z.2+x)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 t)
      (𝓝[>] (0:ℝ) ×ˢ 𝓝 (t+x)) := tendsto_fst.prodMk (tendsto_snd.add_const _)
  unfold decay at h
  exact (show Tendsto ((fun z : Plane => flatField (z.2,z.1)) ∘
    (fun z : Plane => (z.1,z.2+x))) _ _ from h.comp he)

theorem decay_period : decay (t+8*a₀) ↔ decay t := by
  constructor
  · intro h
    simpa only [flat_period,decay] using decay_shift h
  intro h
  have h' : decay (t+8*a₀+ -(8*a₀)) := by simpa using h
  apply (decay_shift h').congr
  intro p
  simpa using (flat_period p.1 (p.2+ -(8*a₀))).symm

theorem translated_away (hx : 2*a₀ ≤ x) (hx' : x ≤ 6*a₀) (hy : y = x-a₀)
    (hz : z = x+a₀) : Away (translated x) border y z := by
  intro t ht hy' hz'
  have hp := pa
  have h : decay (t+ -x) := by
    rcases lt_or_gt_of_ne (show t+ -x ≠ -a₀ by intro h; apply hy'; linarith) with hl|hl
    · apply decay_period.mp
      apply flat_decay <;> linarith [ht.1]
    apply flat_decay hl (by linarith [ht.2])
    intro h
    apply hz'
    linarith
  exact decay_shift h

theorem flat_away : Away flatField border (7*a₀) a₀ := by
  intro t ht hy hz
  have hp := pa
  change decay t
  rcases lt_or_gt_of_ne hy with hl|hl
  · exact flat_decay (by linarith [ht.1]) hl hz
  rw [← sub_add_cancel t (8*a₀),decay_period]
  exact flat_decay (by linarith) (by linarith [ht.2]) (by linarith [ht.2])

theorem translated_stream (x : ℝ) : Streamed (translated x) rho (8*a₀) := by
  apply (intensity_shift (-x)).congr
  intro p _
  dsimp only
  rw [show p + (-x,0) = (p.1-x,p.2) by ext <;> simp [sub_eq_add_neg]]
  rfl

theorem translated_data (hx : 2*a₀ ≤ x) (hx' : x ≤ 6*a₀)
    (hy : y = x-a₀) (hz : z = x+a₀) :
    PairData (translated x) rho 0 (8*a₀) (a₀/2) y z := by
  refine ⟨translated_stream x,translated_away hx hx' hy hz,fun b hb t => ?_⟩
  rw [show y+z=2*x by linarith]
  exact translated_reverse x hb t

theorem flat_data : PairData flatField rho 0 (8*a₀) (a₀/2) (7*a₀) a₀ := by
  refine ⟨intensity_stream,flat_away,fun b hb t => ?_⟩
  rw [show 7*a₀+a₀-t = -t+8*a₀ by ring,flat_period,flat_reverse hb]

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Cyclic order of the individual side responses. The orientation is
left, bottom, right, top with respect to the physical square. -/

open ASM.Paper ASM.Paper.Surface Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Side
open Radial

def A (z : Plane) := (rule .row).activity z - B z
def C (z : Plane) := (rule .half).activity z - B z
def D (z : Plane) := (rule .id).activity z - A z

theorem AB (z : Plane) : A z + B z = (rule .row).activity z := sub_add_cancel ..
theorem BC (z : Plane) : B z + C z = (rule .half).activity z := add_sub_cancel ..
theorem DA (z : Plane) : D z + A z = (rule .id).activity z := sub_add_cancel ..

variable {z w : Plane}

theorem CD (hz : z ∈ liquid) : C z + D z = (rule .col).activity z := by
  linarith only [AB z,BC z,DA z,balance hz]

theorem identity (hz : z ∈ liquid) :
    B z - C z = z.1 * (B z-D z) + z.2 * (A z-C z) := by
  have he : 2*B z = (rule .half).activity z +
      z.1*((rule .row).activity z - (rule .id).activity z) +
      z.2*((rule .id).activity z - (rule .col).activity z) := by unfold B; ring
  rw [← AB,← BC,← DA,← CD hz] at he
  linarith only [he]

theorem sides_spin (hz : z ∈ liquid) :
    let p := AlternatingHeight.grad candidate z
    D z + A z = Torus.intensity p ∧
    C z + D z = Torus.intensity (spin p) ∧
    B z + C z = Torus.intensity (spin (spin p)) ∧
    A z + B z = Torus.intensity (spin (spin (spin p))) := by
  rw [DA,CD hz,BC,AB]
  exact Torus.activity_spin (SmoothGrid.liquid_regular hz)

theorem sides_next (hz : z ∈ liquid) (hw : w ∈ liquid)
    (hw' : w = (1-z.2,z.1))
    (he : AlternatingHeight.grad candidate w = spin (AlternatingHeight.grad candidate z)) :
    A w = D z ∧ B w = A z ∧ C w = B z ∧ D w = C z := by
  obtain ⟨ha,hb,hc,hd⟩ := sides_spin hz
  obtain ⟨ha',hb',hc',hd'⟩ := sides_spin hw
  rw [he,← hb] at ha'
  rw [he,← hc] at hb'
  rw [he,← hd] at hc'
  have h (p : Plane) : spin (spin (spin (spin p))) = p := by simp [spin]
  rw [he,h,← ha] at hd'
  have hs := identity hw
  have ht := identity hz
  rw [show w.1 = 1-z.2 by rw [hw'],show w.2 = z.1 by rw [hw']] at hs
  have hu : B w-D w = A z-C z := by linarith only [hd',ha']
  have hv : A w-C w = D z-B z := by linarith only [hd',hc']
  rw [hu,hv] at hs
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hs,ht,ha',hb',hc',hd']

theorem activity_pos (R : Reflection) (hz : z ∈ liquid) : 0 < (rule R).activity z := by
  obtain ⟨_,_,h,h'⟩ := (rule R).bounds (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)
  exact h.trans_le (h' z (mem_singleton z)).1

end AlternatingHeight.Heat.Side

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Filter Set
open scoped Topology
namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

section
/-! From physical side readings to the analytic frame on the
cylinder. All four readings use the same phase convention. -/

local notation "a₀" => ASM.Paper.alpha

def chartValues : Prop :=
  ∀ p ∈ cylinder, physical p ∈ liquid ∧ AlternatingHeight.grad candidate (physical p) = sigma p

abbrev west := Heat.Side.A ∘ physical
abbrev south := Heat.Side.B ∘ physical
abbrev east := Heat.Side.C ∘ physical
abbrev north := Heat.Side.D ∘ physical

variable {p : Plane} (hv : chartValues)

include hv

theorem readings (hp : p ∈ cylinder) :
    north p + west p = flatField p ∧
    east p + north p = translated (6*a₀) p ∧
    south p + east p = translated (4*a₀) p ∧
    west p + south p = translated (2*a₀) p := by
  obtain ⟨hz,he⟩ := hv p hp
  have hr := Heat.Side.sides_spin hz
  dsimp only at hr
  rw [he] at hr
  have h (t : ℝ) : translated t p = Torus.intensity (sigma (p.1-t+8*a₀,p.2)) :=
    (flat_period p.2 (p.1-t)).symm
  rw [h,h,h,show (p.1-6*a₀+8*a₀,p.2) = advance p by ext <;> simp [advance]; ring,
    show (p.1-4*a₀+8*a₀,p.2) = advance (advance p) by ext <;> simp [advance]; ring,
    show (p.1-2*a₀+8*a₀,p.2) = advance (advance (advance p)) by ext <;> simp [advance]; ring]
  simp only [sigma_next]
  exact hr

theorem readings_next (hp : p ∈ cylinder) :
    west (advance p) = north p ∧ south (advance p) = west p ∧
    east (advance p) = south p ∧ north (advance p) = east p := by
  obtain ⟨hz,he⟩ := hv p hp
  obtain ⟨hw,h⟩ := hv (advance p) (advance_mem hp)
  rw [sigma_next,← he] at h
  exact Heat.Side.sides_next hz hw (physical_next hp) h

theorem readings_nonneg (p : Plane) (hp : p ∈ cylinder) :
    0 ≤ west p ∧ 0 ≤ south p ∧ 0 ≤ east p ∧ 0 ≤ north p := by
  have hs (q) (h : q ∈ cylinder) : 0 ≤ south q := Heat.Side.B_nonneg (hv q h).1
  have hw (q) (h : q ∈ cylinder) : 0 ≤ west q :=
    (hs _ (advance_mem h)).trans_eq (readings_next hv h).2.1
  have hn (q) (h : q ∈ cylinder) : 0 ≤ north q :=
    (hw _ (advance_mem h)).trans_eq (readings_next hv h).1
  exact ⟨hw _ hp,hs _ hp,(hn _ (advance_mem hp)).trans_eq (readings_next hv hp).2.2.2,hn _ hp⟩

theorem readings_shift :
    Shift (-(2*a₀)) west south ∧ Shift (-(2*a₀)) south east ∧
    Shift (-(2*a₀)) east north ∧ Shift (-(2*a₀)) north west := by
  have h (p : Plane) (hp : p ∈ cylinder) :
      west p = north (p+(-(2*a₀),0)) ∧ south p = west (p+(-(2*a₀),0)) ∧
      east p = south (p+(-(2*a₀),0)) ∧ north p = east (p+(-(2*a₀),0)) := by
    have hw : p+(-(2*a₀),0) ∈ cylinder := by
      change 0 < p.2+0
      simpa using (show 0 < p.2 from hp)
    have he := readings_next hv hw
    rwa [show advance (p+(-(2*a₀),0)) = p by ext <;> simp [advance]] at he
  exact ⟨fun p hp => (h p hp).2.1,fun p hp => (h p hp).2.2.1,
    fun p hp => (h p hp).2.2.2,fun p hp => (h p hp).1⟩
end

section
/-! The bounded coordinate coefficients in the side interpolation
law allow passage to the center without a limit of the chart itself. -/

local notation "a₀" => ASM.Paper.alpha

private theorem control {m a b c d x y ε : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (ha : |a+b-m| ≤ ε/3) (hb : |b+c-m| ≤ ε/3)
    (hc : |c+d-m| ≤ ε/3) (hd : |d+a-m| ≤ ε/3)
    (he : b - c = x*(b-d)+y*(a-c)) : |b-m/2| ≤ ε := by
  have h (s u v : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
      (hu : |u| ≤ ε/3) (hv : |v| ≤ ε/3) : |s*(u-v)| ≤ ε/3+ε/3 := by
    rw [abs_mul,abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans
      ((abs_sub ..).trans (add_le_add hu hv))
  have hx' := abs_le.mp (h _ _ _ hx ha hd)
  have hy' := abs_le.mp (h _ _ _ hy hd hc)
  rw [abs_le] at hb ⊢
  constructor <;> linarith

theorem south_center (hv : chartValues) : Center south := by
  obtain ⟨m,hm⟩ := intensity_center
  refine ⟨m/2,fun ε he => ?_⟩
  filter_upwards [hm (ε/3) (by positivity),eventually_gt_atTop 0] with b hb hb' x
  have hz : (x,b) ∈ cylinder := hb'
  have ht := (hv _ hz).1
  obtain ⟨u,v,w,s⟩ := readings hv hz
  refine control (a := west (x,b)) (b := south (x,b)) (c := east (x,b))
    (d := north (x,b)) ht.1.1 ht.1.2 ?_ ?_ ?_ ?_ (Heat.Side.identity ht)
  · rw [s]
    exact hb _
  · rw [w]
    exact hb _
  · rw [v]
    exact hb _
  rw [u]
  exact hb _
end

section
/-! Single-atom traces for the individual side responses. The
geometric input is the identification of the physical slope on
the cylinder. -/

local notation "a₀" => ASM.Paper.alpha

private theorem pair_congr {f g : Scalar} {x y : ℝ}
    (h : PairData f rho 0 (8*a₀) (a₀/2) x y) (he : EqOn f g cylinder) :
    PairData g rho 0 (8*a₀) (a₀/2) x y := by
  refine ⟨h.stream.congr he,?_,?_⟩
  · intro t ht hx hy
    apply (h.away t ht hx hy).congr'
    have h₁ : Tendsto Prod.fst (𝓝[>] (0:ℝ) ×ˢ 𝓝 t) (𝓝[>] (0:ℝ)) := tendsto_fst
    filter_upwards [h₁.eventually self_mem_nhdsWithin] with z hz
    exact he (show (z.2,z.1) ∈ cylinder from hz)
  intro b hb t
  exact (he (show (x+y-t,b) ∈ cylinder from hb)).symm.trans
    ((h.flip b hb t).trans (he (show (t,b) ∈ cylinder from hb)))

variable (hv : chartValues)

include hv

theorem reading_square :
    ∃ m, Square west south east north rho 0 (8*a₀) (a₀/2) m a₀ (3*a₀) (5*a₀) (7*a₀) := by
  have hp := pa
  have hj : SlopeData west south east north rho
      (fun q => (sigma q).1) (fun q => (sigma q).2)
      (fun q => (physical q).1) (fun q => (physical q).2) intercept
      0 (8*a₀) (a₀/2) a₀ (3*a₀) (5*a₀) (7*a₀) :=
    ⟨⟨slope_first,sigma_rim_x slope_first.analytic⟩,
      ⟨slope_second,sigma_rim_y slope_second.analytic⟩,intercept_stream,south_center hv,
      fun q hq => Heat.Side.identity (hv q hq).1,fun _ h => intercept_chain h⟩
  obtain ⟨hab,hbc,hcd,hda⟩ := readings_shift hv
  refine pair_square conductivity contacts ?_ ?_ ?_ ?_ hab hbc hcd hda hj (readings_nonneg hv) ?_
  · apply pair_congr (translated_data (x := 2*a₀) (y := a₀) (z := 3*a₀)
      le_rfl (by linarith) (by ring) (by ring))
    exact fun _ h => (readings hv h).2.2.2.symm
  · apply pair_congr (translated_data (x := 4*a₀) (y := 3*a₀) (z := 5*a₀)
      (by linarith) (by linarith) (by ring) (by ring))
    exact fun _ h => (readings hv h).2.2.1.symm
  · apply pair_congr (translated_data (x := 6*a₀) (y := 5*a₀) (z := 7*a₀)
      (by linarith) le_rfl (by ring) (by ring))
    exact fun _ h => (readings hv h).2.1.symm
  · exact pair_congr flat_data fun _ h => (readings hv h).1.symm
  change 0 < Heat.Side.A (physical (0,1)) + Heat.Side.B (physical (0,1))
  rw [Heat.Side.AB]
  exact Heat.Side.activity_pos .row (hv (0,1) (zero_lt_one : (0:ℝ) < 1)).1

theorem readings_cyclic : Cyclic west south east north (-(2*a₀)) := by
  obtain ⟨_,h⟩ := reading_square hv
  obtain ⟨ha,hb,hc,hd⟩ := readings_shift hv
  exact h.cyclic ha hb hc hd
end

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The angular first-jet and independence statements in the
physical square. -/

open ASM.Paper ASM.Paper.Surface Set

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

def punctured := liquid \ {((1/2,1/2) : Plane)}

def full := MassLaw.four.activity
def firstPair := (Heat.Side.rule .row).activity
def secondPair := (Heat.Side.rule .half).activity
def vertical (z : Plane) := (AlternatingHeight.grad candidate z).2

theorem full_eq {z : Plane} (hz : z ∈ liquid) :
    full z = firstPair z + (Heat.Side.rule .col).activity z := by
  have h := MassLaw.four_activity hz
  rw [Reflection.rules_sum] at h
  unfold full firstPair
  linarith only [h,Heat.Side.balance hz]

theorem full_pos {z : Plane} (hz : z ∈ liquid) : 0 < full z := by
  rw [full_eq hz]
  exact add_pos (Heat.Side.activity_pos .row hz) (Heat.Side.activity_pos .col hz)

structure Atlas : Prop where
  value : chartValues
  into : MapsTo physical cylinder punctured
  onto : SurjOn physical cylinder punctured
  det : ∀ p ∈ cylinder, 0 < (fderiv ℝ physical p).det

variable (h : Atlas)
include h

theorem Atlas.chart : Chart punctured physical west south east north
    full firstPair secondPair (1/2) := by
  refine ⟨h.into,h.onto,fun p hp => (physical_analytic p hp).differentiableAt,
    by norm_num,?_,?_,?_⟩
  · intro q hq
    have hz := (h.value q hq).1
    rw [full_eq hz,firstPair,← Heat.Side.AB,← Heat.Side.CD hz]
    simp only [reference,Jet.mix,Pi.add_apply,west,south,east,north,Function.comp_apply]
    ring
  · exact fun q _ => (Heat.Side.AB (physical q)).symm
  exact fun q _ => (Heat.Side.BC (physical q)).symm

theorem Atlas.free : FreeRatios punctured full firstPair secondPair Heat.Side.B vertical := by
  obtain ⟨m,hm⟩ := reading_square h.value
  have hf := hm.free hm.bottom (.inr (.inl rfl)) (sigma_rim_y slope_second.analytic)
    (by linarith [pa]) le_rfl
  apply h.chart.free hf (a := 1) (b := 1) _ _ one_ne_zero one_ne_zero
  · intro q _
    rw [one_mul]
    rfl
  intro q hq
  rw [vertical,(h.value _ hq).2,one_mul]

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! A periodic stream in cylinder coordinates gives a local stream
for the physical flux by composition with any local inverse. -/

open ASM.Paper Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem atlas : Atlas :=
  ⟨fun _ h => ⟨(physical_maps h).1,physical_grad h⟩,physical_maps,physical_onto,
    fun _ h => physical_det h⟩

theorem open_punctured : IsOpen punctured := open_liquid.sdiff isClosed_singleton

theorem connected_punctured : IsConnected punctured := by
  have he : punctured = physical '' cylinder := Set.Subset.antisymm physical_onto
    (image_subset_iff.mpr physical_maps)
  rw [he]
  exact (cylinder_convex.isConnected ⟨(0,1),(zero_lt_one : (0:ℝ) < 1)⟩).image _
    physical_analytic.continuousOn

variable {q : Plane} {X : Vector} {u v g : Scalar}

private theorem recover (a b c d U V x y : ℝ) (hd : a*d-b*c ≠ 0)
    (h₁ : d*U-c*V = x*c+y*d) (h₂ : a*V-b*U = -(x*a+y*b)) :
    U = y ∧ V = -x := by
  constructor <;> apply mul_left_cancel₀ hd
  · linear_combination a*h₁ + c*h₂
  linear_combination b*h₁ + d*h₂

private theorem stream_physical (hq : q ∈ cylinder)
    (hg : DifferentiableAt ℝ g (physical q)) (he : g ∘ physical =ᶠ[𝓝 q] v)
    (ha : pull physical X q 0 = dy v q)
    (hb : pull physical X q 1 = -dx v q) :
    X (physical q) 0 = dy g (physical q) ∧ X (physical q) 1 = -dx g (physical q) := by
  have hd := (physical_det hq).ne'
  rw [LiquidRegular.det_formula] at hd
  have ht (w : Plane) : fderiv ℝ v q w =
      dx g (physical q) * (fderiv ℝ physical q w).1 +
      dy g (physical q) * (fderiv ℝ physical q w).2 := by
    rw [← he.fderiv_eq,fderiv_comp q hg (physical_analytic _ hq).differentiableAt,
      ContinuousLinearMap.comp_apply]
    exact ASM.Paper.Calibration.expand _ _
  rw [dy,ht] at ha
  rw [dx,ht] at hb
  exact recover _ _ _ _ _ _ _ _ hd ha hb

theorem source_analytic (ha : AnalyticOnNhd ℝ (u ∘ physical) cylinder) :
    AnalyticOnNhd ℝ u punctured := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  obtain ⟨f,hf,hs,he,hi⟩ := physical_local hp
  have ht : physical p ∈ f.target := he hf ▸ f.map_source hf
  apply ((ha _ (hs (f.map_target ht))).comp (hi _ ht)).congr
  filter_upwards [f.open_target.mem_nhds ht] with x hx
  exact congrArg u ((he (f.map_target hx)).symm.trans (f.right_inv hx))

private theorem local_stream (ha : AnalyticOnNhd ℝ v cylinder)
    (he : ∀ q ∈ cylinder, pull physical X q 0 = dy v q ∧
      pull physical X q 1 = -dx v q) : Flow punctured X := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  obtain ⟨f,hf,hs,hf',hi⟩ := physical_local hp
  have ht : physical p ∈ f.target := hf' hf ▸ f.map_source hf
  let g := v ∘ f.symm
  have hg (x) (hx : x ∈ f.target) : AnalyticAt ℝ g x :=
    (ha _ (hs (f.map_target hx))).comp (hi x hx)
  refine ⟨g,hg _ ht,?_⟩
  filter_upwards [f.open_target.mem_nhds ht] with x hx
  have hh : physical (f.symm x) = x := (hf' (f.map_target hx)).symm.trans (f.right_inv hx)
  have hq := hs (f.map_target hx)
  have hd : DifferentiableAt ℝ g (physical (f.symm x)) := hh.symm ▸ (hg x hx).differentiableAt
  have he' : g ∘ physical =ᶠ[𝓝 (f.symm x)] v := by
    filter_upwards [f.open_source.mem_nhds (f.map_target hx)] with y hy
    simp [g,← hf' hy,f.left_inv hy]
  exact hh ▸ stream_physical hq hd he' (he _ hq).1 (he _ hq).2

theorem physical_field {L : ℝ} (hs : Streamed (u ∘ physical) rho L) :
    Field axes punctured (matrix stiffness) u := by
  obtain ⟨v,hv⟩ := hs
  have hu := source_analytic hv.first
  refine ⟨hu,Flow.solution (local_stream hv.second ?_) open_punctured⟩
  intro q hq
  have ht : Isothermal (stiffness (physical q)) (fderiv ℝ physical q) (rho q) := by
    rw [stiffness,physical_grad hq]
    exact physical_metric hq
  have he := pull_flux (B := stiffness) (Φ := physical) (ρ := rho) ht
    (physical_analytic _ hq).differentiableAt (hu _ (physical_maps hq)).differentiableAt
    (EventuallyEq.rfl : u ∘ physical =ᶠ[𝓝 q] u ∘ physical)
  rw [he]
  obtain ⟨h₁,h₂⟩ := hv.equations q hq
  rw [h₁,h₂,neg_neg]
  simp only [current,d,axes,Effective.grad,Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one,dx,dy,and_self]

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! The reference activity, the two adjacent pairs, the bottom
response and the vertical slope solve the physical equation. -/

open ASM.Paper ASM.Paper.Surface Set

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "P₀" => (8*ASM.Paper.alpha)

theorem square_fields :
    ∃ m, Square west south east north rho 0 P₀ (ASM.Paper.alpha/2) m
      ASM.Paper.alpha (3*ASM.Paper.alpha) (5*ASM.Paper.alpha) (7*ASM.Paper.alpha) :=
  reading_square atlas.value

theorem adjacent_streams : Streamed (firstPair ∘ physical) rho P₀ ∧
    Streamed (secondPair ∘ physical) rho P₀ ∧ Streamed (full ∘ physical) rho P₀ := by
  have h (u v : Scalar) (hu : Streamed u rho P₀) (hv : Streamed v rho P₀) :
      Streamed (u+v) rho P₀ := by
    obtain ⟨_,h₁⟩ := hu
    obtain ⟨_,h₂⟩ := hv
    have he : u+v = Jet.mix 1 1 u v := by funext z; simp [Jet.mix]
    exact he.symm ▸ (show Streamed (Jet.mix 1 1 u v) rho P₀ from ⟨_,h₁.mix h₂ 1 1⟩)
  obtain ⟨_,hh⟩ := square_fields
  have ha := hh.left.stream
  have hb := hh.bottom.stream
  have hc := hh.right.stream
  have hd := hh.top.stream
  refine ⟨(h _ _ ha hb).congr atlas.chart.left.symm,(h _ _ hb hc).congr atlas.chart.right.symm,
    (h _ _ (h _ _ ha hb) (h _ _ hc hd)).congr ?_⟩
  intro z hz
  rw [Function.comp_apply,atlas.chart.normal _ hz]
  simp only [reference,Jet.mix,Pi.add_apply]
  ring

theorem full_field : Field axes punctured (matrix stiffness) full :=
  physical_field adjacent_streams.2.2

theorem first_field : Field axes punctured (matrix stiffness) firstPair :=
  physical_field adjacent_streams.1

theorem second_field : Field axes punctured (matrix stiffness) secondPair :=
  physical_field adjacent_streams.2.1

theorem flat_field : Field axes punctured (matrix stiffness) (Heat.Side.rule .id).activity := by
  apply physical_field (L := P₀)
  apply intensity_stream.congr
  intro z hz
  rw [Function.comp_apply,Function.comp_apply,← Heat.Side.DA]
  exact (readings atlas.value hz).1.symm

theorem activity_jet (z) (hz : z ∈ punctured) :
    firstJet axes full firstPair secondPair z ≠ 0 :=
  atlas.chart.rank (readings_cyclic atlas.value) axes full_field.analytic first_field.analytic
    second_field.analytic z hz

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! In isothermal coordinates the physical stiffness is the normalized
Gram matrix of the chart derivative. This proves analyticity through
the seams as well as strict positivity. -/

open ASM.Paper ASM.Paper.Calibration Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem Isothermal.gram {B : Form} {T : Map} {w : ℝ} (h : Isothermal B T w)
    (hd : T.det ≠ 0) (v u : Plane) :
    B v u = w * (pair v (T e₁) * pair u (T e₁) + pair v (T e₂) * pair u (T e₂)) / T.det := by
  have h₁ := h e₁ v
  have h₂ := h e₂ v
  rw [show J e₁ = -e₂ by ext <;> simp [J],map_neg,expand (B v)] at h₁
  rw [show J e₂ = e₁ by simp [J],expand (B v)] at h₂
  rw [eq_div_iff hd,LiquidRegular.det_formula,expand (B v)]
  simp only [pair,J,Prod.fst_neg,Prod.snd_neg] at h₁ h₂ ⊢
  linear_combination (u.1*(T e₁).1+u.2*(T e₁).2)*h₂ - (u.1*(T e₂).1+u.2*(T e₂).2)*h₁

private theorem physical_form {p : Plane} (hp : p ∈ cylinder) :
    Isothermal (stiffness (physical p)) (fderiv ℝ physical p) (rho p) := by
  rw [stiffness,physical_grad hp]
  exact physical_metric hp

private theorem analytic_gram (x y : Plane) :
    AnalyticOnNhd ℝ (fun p => stiffness (physical p) x y) cylinder := by
  intro p hp
  have h (u : Plane) : AnalyticAt ℝ (fun q => fderiv ℝ physical q u) p :=
    ((ContinuousLinearMap.apply ℝ Plane u).analyticAt _).comp (physical_analytic p hp).fderiv
  have hd : AnalyticAt ℝ (fun q => (fderiv ℝ physical q).det) p := by
    simp_rw [LiquidRegular.det_formula]
    exact ((analyticAt_fst.comp (h e₁)).mul (analyticAt_snd.comp (h e₂))).sub
      ((analyticAt_snd.comp (h e₁)).mul (analyticAt_fst.comp (h e₂)))
  have g (v u : Plane) : AnalyticAt ℝ (fun q => pair v (fderiv ℝ physical q u)) p :=
    (analyticAt_const.mul (analyticAt_fst.comp (h u))).add
      (analyticAt_const.mul (analyticAt_snd.comp (h u)))
  apply (((conductivity.analytic p hp).mul (((g x e₁).mul (g y e₁)).add
    ((g x e₂).mul (g y e₂)))).div hd (physical_det hp).ne').congr
  filter_upwards [cylinder_open.mem_nhds hp] with q hq
  exact ((physical_form hq).gram (physical_det hq).ne' x y).symm

theorem physical_basisMat {p : Plane} (hp : p ∈ cylinder) :
    basisMat (matrix stiffness (physical p)) = rho p ^ 2 := by
  have hd := (physical_det hp).ne'
  simp only [basisMat,det,matrix,axes,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one,
    (physical_form hp).gram hd,pair,one_mul,zero_mul,add_zero,zero_add]
  field_simp
  rw [LiquidRegular.det_formula]
  ring

theorem physical_pos {p : Plane} (hp : p ∈ cylinder) :
    Pos (matrix stiffness (physical p)) := by
  have hd := physical_det hp
  have hr := conductivity.pos _ hp
  have h : Sym (matrix stiffness (physical p)) := by
    simp only [Effective.Rigid.Sym,matrix,(physical_form hp).gram hd.ne']
    ring
  have h₀ : 0 ≤ matrix stiffness (physical p) 0 0 := by
    rw [matrix,(physical_form hp).gram hd.ne',← sq,← sq]
    positivity
  have h₁ : 0 < basisMat (matrix stiffness (physical p)) := by rw [physical_basisMat hp]; exact sq_pos_of_pos hr
  refine ⟨h,?_,?_,h₁⟩
  all_goals
    unfold basisMat det at h₁
    unfold Effective.Rigid.Sym at h
    rw [h] at h₁
    have h₂ := lt_of_le_of_lt (mul_self_nonneg _) (sub_pos.mp h₁)
  · exact lt_of_le_of_ne h₀ (by intro he; rw [← he,zero_mul] at h₂; exact h₂.false)
  exact pos_of_mul_pos_right h₂ h₀

theorem physical_model : Model punctured (matrix stiffness) := by
  refine ⟨fun i j => source_analytic (analytic_gram (axes j) (axes i)),?_⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := physical_onto hz
  exact physical_pos hp

end AlternatingHeight.Heat.Radial
