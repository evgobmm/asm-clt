module

public import ASMCLT.Heat.MassLaw
public import ASMCLT.Heat.PhysicalPoissonGap
public import ASMCLT.Heat.SideProject

@[expose] public section

noncomputable section
/-! On a fixed regular compact, the limiting marked energy of a smooth
label is bounded by its Dirichlet integral times a constant independent
of the test. No zero-order term survives. -/

open ASM.Paper.Surface MeasureTheory Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {K U : Set Plane} {φ : Plane → ℝ} {W : ∀ n, ASM n}
    {R : ∀ n, Rank (Board (sites n) (W n))} {l : Filter ℕ} {δ : ℝ}

theorem slope_limit (hf : Effective.Test K φ) (hk : K ⊆ openSquare) :
    Tendsto (slopeSum φ) atTop (𝓝 (∫ x, ‖fderiv ℝ φ x‖^2)) := by
  let g (x : Plane) := ‖fderiv ℝ φ x‖^2
  have hc : Continuous g := (hf.1.continuous_fderiv (by simp)).norm.pow _
  have hs : tsupport g ⊆ tsupport φ :=
    (tsupport_comp_subset (g := fun z : Plane →L[ℝ] ℝ => ‖z‖^2) (by simp) _).trans
      (tsupport_fderiv_subset ℝ)
  have ht := Embed.quadrature hc (hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans (hf.2.2.trans hk)) (fun _ _ => 1) one_pos (by simp)
  rw [← tendsto_sub_nhds_zero_iff]
  simpa only [mul_one,g,slopeSum] using ht

theorem sharp_bound (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hk : IsCompact K) (hr : ∀ x ∈ K, SmoothGrid.Regular x) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ φ, Effective.Test K φ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, pair (scaledMass (R n)) (labels R φ n)
        (operator (R n) (labels R φ n)) ≤ J * (∫ x, ‖fderiv ℝ φ x‖^2) + ε := by
  have hu : K ⊆ openSquare := fun x hx => (hr x hx).1
  obtain ⟨A,C,c,hA,hC,_,ht⟩ := (IsCompact_runs hk hr).interior hk hu
  let J := 8 * budgetCost A (60+2) C c * 4096
  have hp : 0 ≤ J := by have := budgetCost_nonneg A (60+2) hC.le c; unfold J; positivity
  refine ⟨J,hp,?_⟩
  intro f hf ε hε
  obtain ⟨B,_,hB⟩ := test_bound hf
  obtain ⟨L,hL⟩ := hf.regular
  let d := L^2+(A:ℝ)^4*B^2
  have hs : Tendsto (fun n : ℕ => d / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hx := ((slope_limit hf hu).add hs).const_mul J
  rw [add_zero] at hx
  filter_upwards [h,ht.filter_mono hl,(eventually_ge_atTop A).filter_mono hl,
    ((hx.mono_left hl).eventually_lt_const (lt_add_of_pos_right _ hε))] with n hn ht' hn' hx'
  exact (sample_energy hn.toLocalRule hA hn' hC.le
    (fun p hp => ⟨(ht' p hp).1,(ht' p hp).2 _⟩) hf hL hB).trans hx'.le

theorem label_bound (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hr : ∀ x ∈ U, SmoothGrid.Regular x) (hf : Effective.Test U φ) :
    LabelBound l (fun n => scaledMass (R n)) (fun n => operator (R n)) (labels R φ) := by
  obtain ⟨B,_,hB⟩ := test_bound hf
  obtain ⟨J,_,hJ⟩ := sharp_bound hl h hf.2.1 (fun x hx => hr x (hf.2.2 hx))
  exact ⟨⟨B,h.mono fun _ hn => hn.sample_abs hB⟩,
    ⟨_,hJ φ ⟨hf.1,hf.2.1,Set.Subset.rfl⟩ 1 one_pos⟩⟩

end AlternatingHeight.Heat.Edge

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat.Edge
open Moves

section
/-! Physical specializations of the evolution and the two-test limit. -/

abbrev diffusive (n : ℕ) := (n:ℝ)^2
abbrev scale (W : ∀ n, ASM n) (n : ℕ) := normalizer (sites n) (W n)

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {U : Ultrafilter ℕ} {δ : ℝ} {K : Set Plane} {f g : Plane → ℝ}

abbrev physicalForm (U : Ultrafilter ℕ) (R : ∀ n, Rank (Board (sites n) (W n))) :=
  Network.limitForm U (fun n => (R n).graph) diffusive (scale W) (labels R)

theorem diffusion_pos (hl : l ≤ atTop) : ∀ᶠ n in l, 0 < diffusive n := by
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  unfold diffusive
  positivity

theorem scale_pos (W : ∀ n, ASM n) : ∀ᶠ n in l, 0 < scale W n :=
  Eventually.of_forall fun _ => normalizer_pos _ _

theorem scale_one_mass (W : ∀ n, ASM n) (n : ℕ) :
    (Fintype.card (Board (sites n) (W n)) : ℝ) * scale W n = 1 :=
  mul_inv_cancel₀ (by positivity)

theorem labels_D (R : ∀ n, Rank (Board (sites n) (W n))) (f : Plane → ℝ)
    (n : ℕ) (hn : 0 < diffusive n) :
    ∃ X, labels R f n = (R n).graph.D (diffusive n) X := by
  refine ⟨(diffusive n)⁻¹ • Board.linear (f ∘ meshPoint n),?_⟩
  funext e
  simp only [labels_apply,sampled,Network.D_apply,Network.d,Pi.smul_apply,smul_eq_mul,
    ← mul_sub,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]

theorem label_evolves (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ) (f : Plane → ℝ) :
    Network.Evolves l (fun n => (R n).graph) diffusive (fun n => operator (R n)) (labels R f) :=
  Network.evolves_gradient (z := fun n => (R n).z) (a := fun n => (R n).coeff)
    (diffusion_pos hl) (Eventually.of_forall fun _ => Rank.curl _)
    (Eventually.of_forall fun _ => Rank.M_nonpos _) (h.mono fun _ hn => hn.kill)
    ((diffusion_pos hl).mono (labels_D R f))

theorem score_energy (R : ∀ n, Rank (Board (sites n) (W n))) (f : Plane → ℝ)
    (n : ℕ) (hn : 0 < diffusive n) :
    pair (fun _ => scale W n) ((R n).graph.div (labels R f n)) ((R n).graph.div (labels R f n)) =
      pair (scaledMass (R n)) (labels R f n) (operator (R n) (labels R f n)) := by
  unfold diffusive at hn
  rw [scaledMass,operator,(R n).graph.scaled_form _ _ hn,labels_apply,sampled,
    (R n).graph.form_d _ _ (R n).curl]
  simp only [pair,Network.lap,sq,scale,mul_sum]

theorem score_bound (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hr : ∀ x ∈ K, SmoothGrid.Regular x) (hf : Effective.Test K f) :
    ∃ B, Network.ScoreBound l (fun n => (R n).graph) (scale W) (labels R f) B := by
  obtain ⟨B,hB⟩ := (label_bound hl h hr hf).energy
  exact ⟨B,((diffusion_pos hl).and hB).mono fun n hn => (score_energy R f n hn.1).trans_le hn.2⟩
end

section
variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {U : Ultrafilter ℕ} {δ : ℝ} {K : Set Plane} {f g : Plane → ℝ}

theorem label_both (hl : (U : Filter ℕ) ≤ atTop) (h : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) δ)
    (hr : ∀ x ∈ K, SmoothGrid.Regular x) (hf : Effective.Test K f) (hg : Effective.Test K g) :
    Tendsto (fun p : ℝ × ℕ => pair (Network.weights (fun n => (R n).graph) diffusive (scale W) p.2)
      (smoothed (fun n => operator (R n)) (labels R f) p)
      (operator (R p.2) (smoothed (fun n => operator (R n)) (labels R g) p)))
      (shortTime (U : Filter ℕ)) (𝓝 (physicalForm U R f g)) := by
  obtain ⟨_,hf'⟩ := score_bound hl h hr hf
  obtain ⟨_,hg'⟩ := score_bound hl h hr hg
  have hr' : ∀ᶠ n in (U : Filter ℕ), Reversible (Network.weights (fun n => (R n).graph) diffusive (scale W) n) (operator (R n)) := by
    filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with _ hn hn'
    exact (hn.links hn').reversible
  exact (label_evolves hl h f).both (diffusion_pos hl) (scale_pos W) hr' hf' hg'
    (label_evolves hl h g)
end

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Uniformly bounded solutions of the centered divergence equation. -/

open ASM.Paper.Surface Filter Finset
open scoped Classical

namespace AlternatingHeight.Heat

namespace Network

variable {ι : Type*} {V E : ι → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {G : ∀ i, Network (V i) (E i)} {l : Filter ι} {b c : ι → ℝ}
    {H : ∀ i, V i → ℝ} {q : ∀ i, E i → ℝ} {C B : ℝ}

omit [∀ i, Fintype (V i)] in
theorem PoissonControl.mono (h : PoissonControl l G b c H q C) (hle : C ≤ B) :
    PoissonControl l G b c H q B :=
  ⟨h.pos,h.weight,h.bound.mono fun _ ht x => (ht x).trans hle,
    h.div,h.norm.mono fun _ ht => ht.trans hle⟩

theorem BoardControl.mono (h : BoardControl l G b c H C) (hle : C ≤ B) :
    BoardControl l G b c H B :=
  ⟨h.pos,h.weight,h.energy.mono fun _ ht => ht.trans hle,h.fourth.mono fun _ ht => ht.trans hle⟩

end Network

namespace Edge
open Network Moves

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))} {l : Filter ℕ}
    {H : ∀ n, Board (sites n) (W n) → ℝ} {δ B : ℝ}

theorem physical_poisson (hl : l ≤ atTop) (hδ : 0 < δ) (hR : ∀ᶠ n in l, Bulk (R n) δ)
    (hB : 0 ≤ B) (hb : ∀ᶠ n in l, ∀ x, |H n x| ≤ B) (hs : ∀ᶠ n in l, ∑ x, H n x = 0) :
    ∃ q, PoissonControl l (fun n => (R n).graph) diffusive (scale W) H q
      (B + 36864/δ * B^2) ∧ ∀ᶠ n in l, pair ((R n).graph.markWeight (diffusive n) (scale W n))
        (q n) ((R n).graph.K (R n).z (R n).coeff (diffusive n) (q n)) ≤ B^2 := by
  let ok (n : ℕ) := Bulk (R n) δ ∧ 0 < n ∧ (∑ x, H n x = 0)
  have ho : ∀ᶠ n in l, ok n :=
    hR.and (((eventually_gt_atTop 0).filter_mono hl).and hs)
  let solve (n : ℕ) (h : ok n) := h.1.inverse hδ h.2.1 (H n) h.2.2
    (normalizer_pos (sites n) (W n))
  let q (n : ℕ) := if h : ok n then (solve n h).choose else 0
  have hq : ∀ᶠ n in l, (R n).graph.div (q n) = H n ∧
      pair ((R n).graph.markWeight (diffusive n) (scale W n)) (q n) (q n) ≤ 36864/δ * B^2 ∧
      pair ((R n).graph.markWeight (diffusive n) (scale W n)) (q n)
        ((R n).graph.K (R n).z (R n).coeff (diffusive n) (q n)) ≤ B^2 := by
    filter_upwards [ho,hb,scale_pos W] with n hn he hp
    have hm : pair (fun _ => scale W n) (H n) (H n) ≤ B^2 := by
      refine (sum_le_sum (g := fun _ => scale W n * B^2) fun x _ => ?_).trans_eq ?_
      · apply mul_le_mul_of_nonneg_left _ hp.le
        simpa [sq_abs,← sq] using pow_le_pow_left₀ (abs_nonneg _) (he x) 2
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,scale_one_mass,one_mul]
    obtain ⟨hd,he',hl'⟩ := (solve n hn).choose_spec
    simp only [q,dite_eq_left hn]
    exact ⟨hd,hl'.trans (mul_le_mul_of_nonneg_left hm (by positivity)),he'.trans_le hm⟩
  exact ⟨q,⟨diffusion_pos hl,scale_pos W,hb.mono fun _ hh x =>
    (hh x).trans (le_add_of_nonneg_right (by positivity)),hq.mono fun _ h => h.1,
    hq.mono fun _ h => h.2.1.trans (le_add_of_nonneg_left hB)⟩,hq.mono fun _ h => h.2.2⟩

end Edge

end AlternatingHeight.Heat

end

noncomputable section
/-! Centered mesh scores. Their covariance is independent of the rank
used to solve the marked equation. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {δ B : ℝ}
    {f g : Plane → ℝ}

def meshScore (W : ASM n) (f : Plane → ℝ) (x : Board (sites n) W) :=
  let F : Board (sites n) W → ℝ := Board.linear (f ∘ meshPoint n)
  (F x - 𝔼 y, F y) / diffusive n

def meshCov (W : ASM n) (f g : Plane → ℝ) :=
  pair (fun _ => normalizer (sites n) W) (meshScore W f) (meshScore W g)

theorem meshScore_sum (W : ASM n) (f : Plane → ℝ) :
    ∑ x, meshScore W f x = 0 := by
  simp only [meshScore,← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    expect_eq_sum_div_card]
  rw [mul_div_assoc,mul_div_cancel₀ _ (by positivity),sub_self,zero_div]

theorem meshScore_D (R : Rank (Board (sites n) W)) (f : Plane → ℝ) (hn : 0 < n) :
    R.graph.D (diffusive n) (meshScore W f) = sampled R f := by
  have h : diffusive n ≠ 0 := by unfold diffusive; positivity
  funext e
  simp only [Network.D_apply,Network.d,meshScore,sampled,← sub_div,sub_sub_sub_cancel_right,
    div_right_comm _ (diffusive n),mul_div_cancel₀ _ h]

theorem meshCov_eq (hn : 0 < n) {q : Edge (Board (sites n) W) → ℝ}
    (hq : R.graph.div q = meshScore W f) (g : Plane → ℝ) :
    meshCov W f g = pair (scaledMass R) q (sampled R g) := by
  have h : diffusive n ≠ 0 := by unfold diffusive; positivity
  rw [pair_comm _ q,← meshScore_D R g hn]
  exact (pair_comm _ _ _).trans ((R.graph.adjoint_scaled _ h _ q).trans
    (congrArg (pair _ (meshScore W g)) hq)).symm

theorem Bulk.solve (h : Bulk R δ) (hδ : 0 < δ) (hn : 0 < n) (f : Plane → ℝ) :
    ∃ q, R.graph.div q = meshScore W f ∧ operator R q = sampled R f ∧
      pair (scaledMass R) q q ≤ 36864/δ * pair (scaledMass R) q (operator R q) := by
  obtain ⟨u,hu,he⟩ := R.graph.inv_energy R.connected (C := 36864/δ * (n:ℝ)^2)
    (by positivity) (h.gap hδ) _ (meshScore_sum W f)
  have hq : operator R (R.graph.d u) = sampled R f := by
    rw [← meshScore_D R f hn,← hu]
    funext e
    rw [operator,Network.K_apply,Network.Mmul_d _ _ _ R.curl,Network.D_apply]
    have := R.graph.mass_pos e
    unfold diffusive
    field_simp
  refine ⟨R.graph.d u,hu,hq,?_⟩
  rw [hq,← meshCov_eq (R := R) hn hu f,scaledMass,Network.markWeight,pair_scale,meshCov,
    pair,pair,← mul_sum]
  simp_rw [← sq]
  exact (mul_le_mul_of_nonneg_left he
    (show 0 ≤ normalizer (sites n) W / (n:ℝ)^2 from div_nonneg (normalizer_pos _ _).le
      (sq_nonneg _))).trans_eq (by field_simp)

theorem meshCov_nonneg (W : ASM n) (f : Plane → ℝ) : 0 ≤ meshCov W f f :=
  Heat.pair_nonneg (fun _ => (normalizer_pos _ _).le) _

theorem meshCov_le (W : ASM n) (hn : 0 < n) (hb : ∀ x, |f x| ≤ B) :
    meshCov W f f ≤ 36864 * (6 * B^2) := by
  let R := Board.rank (sites n) W
  have h : Bulk R 1 := bulk_four W
  have hm := fun e => ((h.links hn).mass_pos e).le
  have hs : pair (scaledMass R) (sampled R f) (sampled R f) ≤ 6 * B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.mass_bound (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (by rw [← sq]; exact sq_le_sq.mpr ((h.sample_abs hb e).trans (le_abs_self B))) (hm e)
  obtain ⟨q,hq,he,hi⟩ := h.solve one_pos hn f
  rw [div_one,he,← meshCov_eq hn hq] at hi
  rcases (meshCov_nonneg W f).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_left _ hz
  have hx := pair_sq_le hm q (sampled R f)
  rw [← meshCov_eq hn hq] at hx
  rw [← sq]
  exact hx.trans ((mul_le_mul hi hs (Heat.pair_nonneg hm _)
    (by positivity)).trans_eq (by ring))

section Limits

variable {U : Ultrafilter ℕ} {Ω : Set Plane}

def covLimit (U : Ultrafilter ℕ) (W : ∀ n, ASM n) (f g : Plane → ℝ) :=
  limUnder (U : Filter ℕ) (fun n => meshCov (W n) f g)

theorem meshCov_limit (W : ∀ n, ASM n) (hl : (U : Filter ℕ) ≤ atTop)
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    Tendsto (fun n => meshCov (W n) f g) (U : Filter ℕ) (𝓝 (covLimit U W f g)) := by
  obtain ⟨A,_,ha⟩ := test_bound hf
  obtain ⟨B,_,hb⟩ := test_bound hg
  let C := Real.sqrt ((36864 * (6 * A^2)) * (36864 * (6 * B^2)))
  apply bounded_ultralimit (a := -C) (b := C)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  apply abs_le.mp
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (pair_sq_le (fun _ => (normalizer_pos _ _).le) _ _).trans
    (mul_le_mul (meshCov_le _ hn ha) (meshCov_le _ hn hb) (meshCov_nonneg _ _) (by positivity))

end Limits

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Centering and comparison with the four-direction board energy. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

theorem const_pair_A (b c : ℝ) (F : V → ℝ) :
    pair (fun _ => c) F (G.A b F) = c * (b * ∑ e, G.mass e * (G.d F e)^2) := by
  simp_rw [sq,← mul_assoc (G.mass _)]
  rw [← G.pair_A]
  simp [pair,mul_sum]

theorem shift_pair_A (b c : ℝ) (F : V → ℝ) (t : ℝ) :
    pair (fun _ => c) (fun x => F x - t) (G.A b (fun x => F x - t)) =
      pair (fun _ => c) F (G.A b F) := by
  simp only [G.const_pair_A,d,sub_sub_sub_cancel_right]

end Network

namespace Edge
open Moves Network

theorem Bulk.four_compare {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {ε : ℝ}
    (h : Bulk R ε) (H : Board (sites n) W → ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    pair (fun _ => c) H (R.graph.A b H) ≤
      4 * pair (fun _ => c) H ((Board.rank (sites n) W).graph.A b H) := by
  rw [R.graph.const_pair_A,Network.const_pair_A,mul_left_comm 4 c,mul_left_comm 4 b]
  apply mul_le_mul_of_nonneg_left _ hc
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  have h0 := bulk_four W
  have hm := (h.mult e).trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4) (h0.lower e))
  rw [← mul_assoc,Network.mass,Network.mass,← mul_assoc]
  have hlen := (h.len e).trans (h0.len e).symm
  have hd : R.graph.d H e = (Board.rank (sites n) W).graph.d H e := by
    unfold Network.d
    rw [hlen]
    rfl
  rw [hd,hlen]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    ((Board.rank (sites n) W).graph.len_pos e).le) (sq_nonneg _)

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε B : ℝ} {H : ∀ n, Board (sites n) (W n) → ℝ}

theorem centered_bounds (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hb : ∀ᶠ n in l, ∀ x, |H n x| ≤ B)
    (he : ∀ᶠ n in l, pair (fun _ => scale W n) (H n)
      ((Board.rank (sites n) (W n)).graph.A (diffusive n) (H n)) ≤ B) :
    let F := subtract H (fun n => 𝔼 x, H n x)
    (∀ᶠ n in l, ∀ x, |F n x| ≤ 2*B) ∧ (∀ᶠ n in l, ∑ x, F n x = 0) ∧
      BoardControl l (fun n => (R n).graph) diffusive (scale W) F (max (4*B) ((2*B)^4)) := by
  let F := subtract H (fun n => 𝔼 x, H n x)
  have hf : ∀ᶠ n in l, ∀ x, |F n x| ≤ 2*B := by
    filter_upwards [hb] with n hn x
    have hm : |𝔼 y, H n y| ≤ B :=
      (abs_expect_le ..).trans (expect_le univ_nonempty fun y _ => hn y)
    exact (abs_sub _ _).trans ((add_le_add (hn x) hm).trans_eq (two_mul _).symm)
  refine ⟨hf,?_,diffusion_pos hl,scale_pos W,?_,?_⟩
  · apply Eventually.of_forall
    intro n
    simp only [subtract,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity :
        (Fintype.card (Board (sites n) (W n)) : ℝ) ≠ 0),sub_self]
  · filter_upwards [h,he,diffusion_pos hl,scale_pos W] with n hn hE hD hS
    unfold boardOp boardWeight subtract
    rw [Network.shift_pair_A]
    exact (hn.four_compare _ hD.le hS.le).trans ((mul_le_mul_of_nonneg_left hE
      (by norm_num)).trans (le_max_left _ _))
  · filter_upwards [hf,scale_pos W] with n hn hS
    refine le_trans (b := ∑ _x : Board (sites n) (W n), scale W n * (2*B)^4)
      (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ hS.le) ?_
    · simpa only [Even.pow_abs (by decide : Even 4)] using
        pow_le_pow_left₀ (abs_nonneg _) (hn x) 4
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,scale_one_mass,one_mul]
    exact le_max_right _ _

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! The mesh correlation reads the four one-sided activities with
explicit weights. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Side
open Moves Contour Edge

variable {n : ℕ} {p : Lattice} {Ω : Set Plane} {f : Plane → ℝ} (W : ∀ n, ASM n)

theorem mesh_response (V : ASM n) (S : ASM n → ℝ) (g : Plane → ℝ)
    (hs : (𝔼 X, S X) = 0) :
    (𝔼 x : Board (sites n) V, S x.val * meshScore V g x) =
      (∑ p ∈ sites n, g (meshPoint n p) * response S p) / (n:ℝ)^2 := by
  have hz : (𝔼 x : Board (sites n) V, S x.val) = 0 :=
    (Fintype.expect_equiv (Board.full V) _ S (fun _ => rfl)).trans hs
  simp only [meshScore,← mul_div_assoc,← expect_div,mul_sub,expect_sub_distrib,
    ← expect_mul,hz,zero_mul,sub_zero,diffusive]
  apply congrArg (· / (n:ℝ)^2)
  simp only [Board.linear,mul_sum,expect_sum_comm,Function.comp_apply]
  apply sum_congr rfl
  intro p _
  rw [response,mul_expect]
  apply Fintype.expect_equiv (Board.full V)
  intro x
  change S x.val * (g (meshPoint n p) * (table x.val p : ℝ)) =
    g (meshPoint n p) * (S x.val * (table x.val p : ℝ))
  ring

theorem bottom_response (V : ASM n) (hp : p ∈ sites n) :
    response (n := n) bottom p =
      ((𝔼 x : Board (sites n) V, (rule .half).read n x p) +
        (meshPoint n p).1 * ((𝔼 x : Board (sites n) V, (rule .row).read n x p) -
          (𝔼 x : Board (sites n) V, (rule .id).read n x p)) +
        (meshPoint n p).2 * ((𝔼 x : Board (sites n) V, (rule .id).read n x p) -
          (𝔼 x : Board (sites n) V, (rule .col).read n x p))) / 2 := by
  rw [← response_nw V hp,← response_ne V hp,← response_sw V hp,← response_se V hp]
  linear_combination (interpolate hp) / 2

theorem mesh_reading (hn : 1 < n) (hd : ∀ z ∈ Ω, z.1 + z.2 < 1)
    (hf : tsupport f ⊆ Ω) :
    (𝔼 x : Board (sites n) (W n), projected x.val * meshScore (W n) f x) =
      ((rule .half).sum n (W n) f +
        ((rule .row).sum n (W n) (f * Prod.fst) - (rule .id).sum n (W n) (f * Prod.fst)) +
        ((rule .id).sum n (W n) (f * Prod.snd) - (rule .col).sum n (W n) (f * Prod.snd))) / 2 := by
  rw [mesh_response _ _ _ (project_mean hn)]
  simp only [MassLaw.Rule.sum,← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  rw [div_right_comm _ _ (2:ℝ)]
  apply congrArg (· / (n:ℝ)^2)
  rw [sum_div]
  refine sum_congr rfl fun p hp => ?_
  simp only [Pi.mul_apply]
  by_cases hx : meshPoint n p ∈ Ω
  · have h : p.1+p.2 < (n:ℤ) := by
      have hh := hd _ hx
      simp only [meshPoint,← add_div,div_lt_iff₀ (by positivity : (0:ℝ)<n),one_mul] at hh
      exact_mod_cast hh
    rw [project_pair hp h.le,bottom_response (W n) hp]
    ring
  rw [image_eq_zero_of_notMem_tsupport (mt (@hf _) hx)]
  ring

end AlternatingHeight.Heat.Side

end

noncomputable section
/-! Solve the Poisson problem for a centered board observable and
identify its marked pairings with the original mesh correlations. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

section Single
variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
    {q : Edge (Board (sites n) W) → ℝ}

local notation "V" => Board (sites n) W

def fluct (Y : V → ℝ) (x : V) := Y x - 𝔼 y, Y y

theorem fluct_sum (Y : V → ℝ) : ∑ x, fluct Y x = 0 := by
  simp only [fluct,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    expect_eq_sum_div_card]
  rw [mul_div_cancel₀ _ (by positivity),sub_self]

private theorem board_pair (F G : V → ℝ) :
    pair (fun _ => normalizer (sites n) W) F G = 𝔼 x, F x * G x := by
  rw [pair,← mul_sum,normalizer,← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card]

theorem fluct_le (Y : V → ℝ) :
    pair (fun _ => normalizer (sites n) W) (fluct Y) (fluct Y) ≤ 𝔼 x, Y x ^ 2 := by
  rw [board_pair]
  let m := 𝔼 y, Y y
  have he (x) : fluct Y x * fluct Y x = Y x ^ 2 - (2*m) * Y x + m^2 := by
    change (Y x - m) * (Y x - m) = _
    ring
  simp_rw [he]
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect]
  change _ - 2*m*m + m^2 ≤ _
  nlinarith only [sq_nonneg m]

theorem fluct_mesh (hn : 0 < n) {Y : V → ℝ} (hq : R.graph.div q = fluct Y)
    (f : Plane → ℝ) :
    pair (scaledMass R) q (sampled R f) = 𝔼 x, Y x * meshScore W f x := by
  have h : diffusive n ≠ 0 := by unfold diffusive; positivity
  rw [pair_comm,← meshScore_D R f hn]
  have he := R.graph.adjoint_scaled (normalizer (sites n) W) h (meshScore W f) q
  refine he.trans ?_
  rw [hq,pair_comm,board_pair]
  simp only [fluct,sub_mul,expect_sub_distrib,← mul_expect]
  simp [Fintype.expect_eq_sum_div_card,meshScore_sum]

end Single

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {O : Set Plane} {l : Filter ℕ} {δ B : ℝ}
    {Y : ∀ n, Board (sites n) (W n) → ℝ}

theorem Exterior.fluct (hY : Exterior l O Y) : Exterior l O (fun n => Edge.fluct (Y n)) := by
  intro K hk hu
  filter_upwards [hY K hk hu] with n hn e he
  simp only [Edge.fluct,hn e he]

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)

theorem fluct_poisson (hl : l ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hb : ∀ᶠ n in l, 𝔼 x, Y n x ^ 2 ≤ B) :
    ∃ q : ∀ n, Edge (Board (sites n) (W n)) → ℝ,
      (∀ᶠ n in l, (R n).graph.div (q n) = fluct (Y n)) ∧
      (∀ᶠ n in l, pair (m₀ n) (q n) (q n) ≤ 36864/δ * B) ∧
      (∀ᶠ n in l, pair (m₀ n) (q n) (A₀ n (q n)) ≤ B) := by
  let ok (n : ℕ) := Bulk (R n) δ ∧ 0 < n
  have ho : ∀ᶠ n in l, ok n := h.and ((eventually_gt_atTop 0).filter_mono hl)
  let q (n : ℕ) := if hi : ok n then (hi.1.inverse hδ hi.2 _ (fluct_sum (Y n))
    (normalizer_pos (sites n) (W n))).choose else 0
  have hx : ∀ᶠ n in l, (R n).graph.div (q n) = fluct (Y n) ∧
      pair (m₀ n) (q n) (q n) ≤ 36864/δ * B ∧
      pair (m₀ n) (q n) (A₀ n (q n)) ≤ B := by
    filter_upwards [ho,hb] with n hn hy
    simp only [q,dite_eq_left hn]
    obtain ⟨hd,he,hm⟩ := (hn.1.inverse hδ hn.2 _ (fluct_sum (Y n))
      (normalizer_pos (sites n) (W n))).choose_spec
    have hv := (fluct_le (Y n)).trans hy
    exact ⟨hd,hm.trans (mul_le_mul_of_nonneg_left hv (by positivity)),he.trans_le hv⟩
  exact ⟨q,hx.mono fun _ i => i.1,hx.mono fun _ i => i.2.1,hx.mono fun _ i => i.2.2⟩

end AlternatingHeight.Heat.Edge
