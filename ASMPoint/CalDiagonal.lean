module

public import ASMPoint.CalSelection

/-! Choose the largest available accuracy index up to n. Since each fixed
index is available eventually, the chosen tolerances tend to zero without
passing to a subsequence. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {W : Background} {z ξ : Plane}
  {P : ∀ n, Packet (W n)} {δ : ℕ → ℝ} {ω : Ultrafilter ℕ}

structure Selected (z ξ : Plane) (P : ∀ n, Packet (W n)) (δ : ℕ → ℝ) : Prop where
  wet : z ∈ liquid
  zero : Tendsto δ atTop (𝓝 0)
  fits : ∀ᶠ n in atTop, Fits z ξ (δ n) (P n)

theorem diagonal (W : Background) (hz : z ∈ liquid) (ξ : Plane) :
    ∃ (P : ∀ n, Packet (W n)) (δ : ℕ → ℝ), Selected z ξ P δ := by
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  let ok (n i : ℕ) := ∃ T : Packet (W n), Fits z ξ (e i) T
  have h (i : ℕ) : ∀ᶠ n in atTop, ok n i :=
    fits_eventually W hz ξ (by unfold e; positivity)
      (div_le_self zero_le_one (le_add_of_nonneg_left (by positivity)))
  let j := fun n => Nat.findGreatest (ok n) n
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [h k,eventually_ge_atTop k] with n hn hk
    exact Nat.le_findGreatest (P := ok n) hk hn
  let P (n : ℕ) : Packet (W n) :=
    if hh : ok n (j n) then hh.choose else ⟨0,0,0⟩
  refine ⟨P,e ∘ j,hz,tendsto_one_div_add_atTop_nhds_zero_nat.comp hj,?_⟩
  filter_upwards [h 0] with n hn
  have hh : ok n (j n) := Nat.findGreatest_spec (P := ok n) (Nat.zero_le _) hn
  rw [show P n = hh.choose by unfold P; rw [dite_eq_left hh]]
  exact hh.choose_spec

namespace Selected

def weights (P : ∀ n, Packet (W n)) : Weights := fun n => (P n).weight
def tests (P : ∀ n, Packet (W n)) : Weights := fun n => (P n).test
def responses (P : ∀ n, Packet (W n)) : Field W := fun n => (P n).response

variable (h : Selected z ξ P δ)
include h

theorem focus {g : Weights} (hg : ∀ᶠ n in atTop, Focused z (δ n) (g n) n) :
    Medium.Focus z g := by
  intro V hV
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hg,h.zero.eventually_le_const hr] with n hn hh p hp
  exact hv ((hn p hp).trans_le hh)

theorem tests_focus : Medium.Focus z (tests P) :=
  h.focus (h.fits.mono fun _ hn => hn.ready.atTest)

theorem good : Medium.Weight z (weights P) := by
  refine ⟨h.wet,h.focus (h.fits.mono fun _ hn => hn.ready.atWeight),
    ⟨2,by norm_num,h.fits.mono fun _ hn => hn.ready.bound⟩,?_⟩
  apply slow_of_step
  intro t ht
  have h₀ := h.zero.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h₀
  exact tiny_of_bound h₀ (h.fits.mono fun _ hn => hn.ready.shift t ht)

theorem modest (hl : (ω : Filter ℕ) ≤ atTop) : Modest ω (responses P) :=
  ⟨⟨|rate z ξ| + 2,by positivity,(h.fits.filter_mono hl).mono fun _ hn => hn.energy⟩,
    ⟨1,(h.fits.filter_mono hl).mono fun _ hn e => by rw [pow_one]; exact hn.small e⟩⟩

theorem probe (hl : (ω : Filter ℕ) ≤ atTop) : Probe ω z (weights P) (responses P) := by
  refine ⟨h.good,h.modest hl,?_⟩
  intro b C hb
  have h₀ := (h.zero.mono_left hl).mul_const |C|
  rw [zero_mul] at h₀
  apply squeeze_zero_norm' _ h₀
  filter_upwards [h.fits.filter_mono hl,hb] with n hn hb'
  rw [Real.norm_eq_abs]
  exact hn.flat |C| (abs_nonneg C) (b n) fun e => (hb' e).trans (le_abs_self _)

end Selected
end AlternatingHeight.Point.Cell.Cal
