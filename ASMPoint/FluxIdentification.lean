module

public import ASMPoint.FluxMatrix
public import ASMPoint.FluxSymmetric
public import ASMPoint.FluxTaylor
public import ASMPoint.FluxProbe
public import ASMPoint.FluxRoot

/-! The moving Green test, Proposition 13.3. Universal identification of
the weighted responses and the three macroscopic calibrations suffice. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {v : Centers}
    {M : Matrix2} {x : ℕ → Plane} {Q : Field B} {X : ℝ}
    {P D : ℝ → ℝ} {K : ℝ}

theorem identified_pair (hω : (ω : Filter ℕ) ≤ atTop)
    (hu : Universal ω B z) (hc : Calibrated ω B z M)
    (hs : ∀ᶠ n in atTop, Green.box n (v n) ⊆ sites n)
    (he : ∀ᶠ n in atTop, LocalEnergy n (v n) (u (Q n)) X)
    (ha : Probe ω z (logWeight M v ex) Q) (hb : Probe ω z (logWeight M v ey) Q) :
    Tendsto (fun n => (flux (logWeight M v ex) Q ex n + flux (logWeight M v ey) Q ey n) -
      M.pairing n (v n) (u (Q n))) (ω : Filter ℕ) (𝓝 0) := by
  have ix : UnitDir ex := .inl rfl
  have iy : UnitDir ey := .inr (.inl rfl)
  obtain ⟨r,hr⟩ := slope_limit hω hs he M ix ix
  obtain ⟨s,hs'⟩ := slope_limit hω hs he M ix iy
  obtain ⟨t,ht⟩ := slope_limit hω hs he M iy iy
  have hmix : Tendsto (slope (logWeight M v ey) Q ex) (ω : Filter ℕ) (𝓝 s) := by
    simpa only [sub_zero,sub_sub_cancel] using
      hs'.sub ((slope_symmetric hs he M).mono_left hω)
  let A : Directional ω B z r s := ⟨_,Q,ha,hr,hs'⟩
  let T : Directional ω B z s t := ⟨_,Q,hb,hmix,ht⟩
  have hl := symmetric_limit hu hc A T
  have hp := (((hr.const_mul M.a).add (hs'.const_mul M.b)).add
    (hmix.const_mul M.b)).add (ht.const_mul M.d)
  have hh := hl.sub hp
  rw [show M.a*r + 2*M.b*s + M.d*t - (M.a*r + M.b*s + M.b*s + M.d*t) = 0 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [hs.filter_mono hω] with n hn
  rw [pairing_slopes M Q hn]
  rfl

theorem weak_on_ultrafilter (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (hω : (ω : Filter ℕ) ≤ atTop) (hu : Universal ω B z) (hc : Calibrated ω B z M)
    (hp : SmoothProbe P D K) :
    Tendsto (fun n => interaction (current B (location x) P n) (M.probe B (location x) n) -
      M.pairing n (location x n) (readings B (location x) P n))
    (ω : Filter ℕ) (𝓝 0) := by
  have ix : UnitDir ex := .inl rfl
  have iy : UnitDir ey := .inr (.inl rfl)
  have ha := Medium.log_weight hz hx M ix
  have hb := Medium.log_weight hz hx M iy
  obtain ⟨X,he⟩ := regular_mean hz hx B hp
  have hi := identified_pair hω hu hc (box_in_sites hz hx)
    (Q:=current B (location x) P) he (current_probe hω hz hx B hp ha)
    (current_probe hω hz hx B hp hb)
  have ht := flux_taylor hω (current_modest hω hz hx B hp) (log_focus hx M) ha hb
    (M.taylor _ ix) (M.taylor _ iy)
  have hd := (shift_zero hz hx B M hp).mono_left hω
  unfold logWeight at hi
  simpa only [sub_add_sub_cancel,zero_add,readings] using (hd.add ht).add hi

theorem weak_of_calibrated (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (h : ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ atTop →
      Universal ω B z ∧ Calibrated ω B z M) :
    WeakFlux B (location x) M := by
  intro P D K hp
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro ω hω
  obtain ⟨hu,hc⟩ := h ω hω
  exact weak_on_ultrafilter hz hx hω hu hc hp

theorem point_of_calibrated (B : Background)
    (h : ∀ z, ∀ hz : z ∈ liquid, ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ atTop →
      Universal ω B z ∧ Calibrated ω B z (effective hz)) :
    OnePointFluctuations :=
  point_of_weak B fun z hz _ hx => weak_of_calibrated hz hx (h z hz)

end AlternatingHeight.Point.Cell
