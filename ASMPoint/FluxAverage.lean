module

public import ASMPoint.SubPrimitive
public import ASMPoint.FluxFinite

/-! Stability of a finite link test under averaging over conditioning radii. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {k J : ℕ} {W : Background} {ω : Ultrafilter ℕ}
    {α : Fin k → Weights} {Q : Fin k → Field W} {P : Plan}

theorem crossAt_average {ι : Type} (S : Finset ι) (L : ℕ)
    (α : Fin k → Weights) (h : Lattice) (b : Field W) (d : ι → Field W) (n : ℕ) :
    crossAt L α h b (fun n e => 𝔼 i ∈ S, d i n e) n =
      𝔼 i ∈ S, crossAt L α h b (d i) n := by
  simp only [crossAt,div_eq_mul_inv,← expect_mul,← mul_expect,expect_sum_comm,
    expect_sub_distrib]

theorem averaged_trial {ι : Type} {S : Finset ι} (hS : S.Nonempty)
    (L : ℕ) (h : Lattice) (b : Field W)
    (d : ι → Field W) {ε : ℝ}
    (hd : ∀ i ∈ S, ∀ᶠ n in (ω : Filter ℕ),
      |crossAt L α h b (d i) n - pairingAt L α Q h b n| ≤ ε) :
    ∀ᶠ n in (ω : Filter ℕ),
      |crossAt L α h b (fun n e => 𝔼 i ∈ S, d i n e) n - pairingAt L α Q h b n| ≤ ε := by
  filter_upwards [S.eventually_all.mpr hd] with n hn
  rw [crossAt_average S L α h b d n,← expect_const hS (pairingAt L α Q h b n),
    ← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le hS hn)

theorem average_cross (L : ℕ) (α : Fin k → Weights) (Q : Fin k → Field W)
    (h : Lattice) (b : Field W) (P : Plan) {J : ℕ} (hJ : 0 < J) {ε : ℝ}
    (hh : ∀ D r : ℕ, 4*P.R+1 ≤ r → r ≤ D → ∀ᶠ n in (ω : Filter ℕ),
      |crossAt L α h b (fun n => dbox P (mixture W α D n) r (joint α Q n)) n -
        pairingAt L α Q h b n| ≤ ε) :
    ∀ᶠ n in (ω : Filter ℕ),
      |crossAt L α h b (dtest α Q P J) n - pairingAt L α Q h b n| ≤ ε := by
  refine averaged_trial (S:=range J) ⟨0,mem_range.mpr hJ⟩ L h b
    (fun j n => dshell P (mixture W α (2*shellScale P.R j) n)
      (shellScale P.R j) (joint α Q n)) ?_
  intro j _
  refine averaged_trial (spanRadii_ne (shellScale_pos P.R j)) L h b
    (fun r n => dbox P (mixture W α (2*shellScale P.R j) n) r (joint α Q n)) ?_
  intro r hr
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
  exact hh (2*shellScale P.R j) r ((shellScale_ge P.R j).trans h₁) h₂.le

end AlternatingHeight.Point.Cell
