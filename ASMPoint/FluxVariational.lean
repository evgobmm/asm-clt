module

public import ASMPoint.FluxLocal
public import ASMPoint.FluxDuality

/-! The local approximation criterion for a balanced superposition. The
energy bound is chosen before fixing the radius of the weak test. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {k : ℕ} {B : Background} {ω : Ultrafilter ℕ} {z : Plane}
    {α : Fin k → Weights} {Q : Fin k → Field B}

def BoundedTrials (ω : Ultrafilter ℕ) (α : Fin k → Weights) (Q : Fin k → Field B) :=
  ∃ C > (0:ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop,
    ∀ P : Plan, Tuned P κ → P.R=R → ∀ J : ℕ, 0<J → P.K^2 ≤ (J:ℝ) →
      ∀ᶠ n in (ω : Filter ℕ), testEnergy α 0 (dtest α Q P J) n ≤ C

def WeakTrials (ω : Ultrafilter ℕ) (α : Fin k → Weights) (Q : Fin k → Field B) :=
  ∀ (L : ℕ) (h : Lattice) (b : Field B), Local b → ∀ ε > (0:ℝ),
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℕ in atTop, ∀ P : Plan, Tuned P κ → P.R=R →
      ∀ J : ℕ, 0<J → ∀ᶠ n in (ω : Filter ℕ),
        |crossAt L α h b (dtest α Q P J) n - pairingAt L α Q h b n| ≤ ε

theorem flux_balanced (hz : z ∈ liquid) (hω : (ω : Filter ℕ) ≤ atTop)
    (hp : Cluster ω z α Q) (hc : BoundedTrials ω α Q) (hw : WeakTrials ω α Q)
    (h : Lattice) (hh : h = ex ∨ h = ey) :
    Tendsto (fun n => ∑ i, flux (α i) (Q i) h n) (ω : Filter ℕ) (𝓝 0) := by
  obtain ⟨T⟩ := Charges.control hz (fun i => (hp i).weight) B
  obtain ⟨D,hd⟩ := T.base hh
  apply flux_criterion hω hp h ⟨D,hd.filter_mono hω⟩
  obtain ⟨C,hC,hc⟩ := hc
  refine ⟨C,hC,fun b hb ε hε => ?_⟩
  obtain ⟨L,hl⟩ := Charges.reduce_radius T hω hp hh hb hC hε
  have hg : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧ κ ≤ 1 :=
    Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)
  obtain ⟨κ,⟨hκ,hκ'⟩,hc',hw'⟩ := (hg.and (hc.and (hw L h b hb _ (half_pos hε)))).exists
  obtain ⟨R,hc'',hw''⟩ := (hc'.and hw').exists
  obtain ⟨P,hR,hP⟩ := exists_tuned hκ hκ' R
  obtain ⟨J,hJ⟩ := exists_nat_gt (P.K^2)
  have hj : 0 < J := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hJ)
  refine ⟨dtest α Q P J,dtest_local ..,?_⟩
  filter_upwards [hc'' P hP hR J hj hJ.le,hw'' P hP hR J hj,hl] with n hn hv ht
  exact ⟨hn,ht _ hn hv⟩

end AlternatingHeight.Point.Cell
