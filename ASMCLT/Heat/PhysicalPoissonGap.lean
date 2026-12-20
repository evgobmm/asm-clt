module

public import ASMCLT.Heat.ResolventLocal

@[expose] public section

/-! Poisson bounds for any physical rank bounded below by a positive rate.
It suffices to transfer the spectral gap on board functions. -/

noncomputable section
open ASM.Paper.Surface Filter Finset
open scoped Classical

namespace AlternatingHeight.Heat

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

theorem inv_energy (hc : G.Connected) {C : ℝ} (hC : 0 ≤ C)
    (hgap : ∀ F, ∑ x, F x = 0 → ∑ x, (F x)^2 ≤ C * G.energy F)
    (H : V → ℝ) (hs : ∑ x, H x = 0) :
    ∃ u, G.lap u = H ∧ G.energy u ≤ C * ∑ x, (H x)^2 := by
  obtain ⟨u,hu,hz⟩ := G.poisson_centered hc H hs
  refine ⟨u,hu,?_⟩
  have hh : 0 ≤ ∑ x, (H x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ha := hgap u hz
  have h₁ := sum_mul_sq_le_sq_mul_sq univ u H
  rw [← hu,G.energy_eq,hu] at h₁
  rcases (G.energy_nonneg u).eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg hC hh)
  apply le_of_mul_le_mul_left _ h
  exact (sq (G.energy u)).symm.le.trans
    ((h₁.trans (mul_le_mul_of_nonneg_right ha hh)).trans_eq (by ring))

end Network

namespace Edge
open Network Moves

variable {n : ℕ} {δ : ℝ} {W : ASM n} {R : Rank (Board (sites n) W)}

theorem Bulk.gap (h : Bulk R δ) (hδ : 0 < δ) (F : Board (sites n) W → ℝ)
    (hF : ∑ x, F x = 0) :
    ∑ x, (F x)^2 ≤ 36864/δ * (n:ℝ)^2 * R.graph.energy F := by
  let A := Board.rank (sites n) W
  have ha : LocalRule A := (bulk_four W).toLocalRule
  have hE : δ * A.graph.energy F ≤ 4 * R.graph.energy F := by
    simp only [Network.energy,mul_sum]
    refine sum_le_sum fun e _ => ?_
    have he : A.graph.len e = R.graph.len e := (ha.len e).trans (h.len e).symm
    have hd : A.graph.d F e = R.graph.d F e := by rw [Network.d,Network.d,he]; rfl
    simp only [hd,Network.mass,he,← mul_assoc]
    have hm : δ * A.graph.mult e ≤ 4 * R.graph.mult e :=
      (mul_le_mul_of_nonneg_left (ha.mult e) hδ.le).trans
        ((mul_comm δ _).le.trans (mul_le_mul_of_nonneg_left (h.lower e) (by norm_num)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (R.graph.len_pos e).le)
      (sq_nonneg _)
  apply (Board.gap F hF).trans
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' hδ).mpr hE)
    (show 0 ≤ 9216 * (n:ℝ)^2 by positivity)).trans_eq (by ring)

theorem Bulk.inverse (h : Bulk R δ) (hδ : 0 < δ) (hn : 0 < n)
    (H : Board (sites n) W → ℝ) (hs : ∑ x, H x = 0) {c : ℝ} (hc : 0 < c) :
    ∃ q, R.graph.div q = H ∧
      pair (R.graph.markWeight ((n:ℝ)^2) c) q (R.graph.K R.z R.coeff ((n:ℝ)^2) q) =
        pair (fun _ => c) H H ∧
      pair (R.graph.markWeight ((n:ℝ)^2) c) q q ≤ 36864/δ * pair (fun _ => c) H H := by
  obtain ⟨u,hu,he⟩ := R.graph.inv_energy R.connected (C := 36864/δ * (n:ℝ)^2)
    (by positivity) (h.gap hδ) H hs
  refine ⟨R.graph.d u,hu,?_,?_⟩
  · rw [R.graph.scaled_form R.z R.coeff (by positivity),R.graph.form_d R.z R.coeff R.curl,hu]
    simp only [pair,sq,mul_sum]
  · rw [markWeight,pair_scale,pair,pair,← mul_sum]
    simp_rw [← sq]
    exact (mul_le_mul_of_nonneg_left he (show 0 ≤ c/(n:ℝ)^2 by positivity)).trans_eq
      (by field_simp)

end Edge

end AlternatingHeight.Heat
