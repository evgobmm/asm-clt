module

public import ASMPoint.CalPacket

/-! All fixed-tolerance tests work eventually. Applying the short-time
argument to each cofinal ultrafilter before taking the diagonal keeps
the weight bounds valid along the full sequence of board sizes. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {A : ℕ} {z ξ : Plane} {ε C : ℝ} {f a : Plane → ℝ} {ω : Ultrafilter ℕ}
local notation "ℓ" => (ω : Filter ℕ)

theorem short_fits (W : Background) (hl : ℓ ≤ atTop) (hA : 0 < A)
    (h : ∀ᶠ n in atTop, Interior (W n) (center z n) (n/A) C)
    (hf : Effective.Test liquid f) (ha : Effective.Test liquid a)
    (hc : ∀ᶠ n in atTop, Covers (Sweep.square (center z n) (n/A)) (wt a n))
    (he : 0 < ε) (h₁ : ε ≤ 1) (hr : ∀ᶠ n in atTop, Ready z ξ ε n (site f n) (wt a n))
    (hu : |cost f - rate z ξ| ≤ ε) :
    ∀ᶠ p in shortTime ℓ, Fits z ξ ε (packet (W p.2) f a p.1) := by
  obtain ⟨B,_,hB⟩ := Edge.test_bound hf
  have hs : ∀ᶠ n : ℕ in atTop, B ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)
  have hb := ((((eventually_gt_atTop 0).and hs).and hr).filter_mono hl)
  have hx := compare_limit W hl hA h hf ha hc (t := ex) (Or.inl rfl)
  have hy := compare_limit W hl hA h hf ha hc (t := ey) (Or.inr (Or.inl rfl))
  have hk : cost f ≤ |rate z ξ| + 1 :=
    by linarith only [(abs_le.mp hu).2,h₁,le_abs_self (rate z ξ)]
  filter_upwards [shortTime.size.eventually hb,shortTime.pos,flat_eventually W hl ha hf he,
    Metric.tendsto_nhds.mp hx ε he,Metric.tendsto_nhds.mp hy ε he,
    (sample_limit W hl hf).eventually_le_const (lt_add_one (cost f)),
    Metric.tendsto_nhds.mp (root_limit W hl hf) ε he] with p hp ht hF hx' hy' hm ht'
  obtain ⟨⟨hn,hB'⟩,hh⟩ := hp
  rw [Real.dist_eq,sub_zero] at hx' hy'
  rw [Real.dist_eq] at ht'
  refine ⟨hh,?_,fun e => (solve_bound hn ht.le hB e).trans hB',hF,?_,?_⟩
  · rw [← div_le_iff₀ (by positivity)]
    exact (solve_energy hn ht.le (W p.2) f).trans (hm.trans (by linarith only [hk]))
  · intro t ht
    apply reading_bound hh he _ ht
    rcases ht with rfl|rfl
    · exact hx'.le
    exact hy'.le
  exact (abs_sub_le _ (cost f) _).trans ((add_le_add ht'.le hu).trans_eq (two_mul _).symm)

theorem fits_eventually (W : Background) (hz : z ∈ liquid) (ξ : Plane)
    (he : 0 < ε) (h₁ : ε ≤ 1) :
    ∀ᶠ n in atTop, ∃ P : Packet (W n), Fits z ξ ε P := by
  obtain ⟨A,hA,C,_,h⟩ := Point.interior hz (x := fun _ => z) tendsto_const_nhds
  have hi : ∀ᶠ n in atTop, Interior (W n) (center z n) (n/A) C := h.mono fun n hn => hn (W n)
  obtain ⟨V,hV,hW⟩ := window hA z
  obtain ⟨f,a,hf,ha,hs,hg,hu⟩ :=
    localized hz ξ (inter_mem hV (Metric.ball_mem_nhds _ he)) he
  have ha' := ha.mono (show (V ∩ Metric.ball z ε) ∩ liquid ⊆ V from fun _ hx => hx.1.1)
  have hf' := hf.mono (show (V ∩ Metric.ball z ε) ∩ liquid ⊆ V from fun _ hx => hx.1.1)
  have hc := hW.mono fun n hn => (hn a ha').wt
  have hm : (V ∩ Metric.ball z ε) ∩ liquid ⊆ Metric.ball z ε ∩ liquid :=
    fun _ hx => ⟨hx.1.2,hx.2⟩
  have hr := ready_eventually he h₁ (hf.mono hm) (ha.mono hm) hs hg
    ((hW.and hi).mono fun n hn => ⟨(hn.1 f hf').mono hn.2.local_sites,
      (hn.1 a ha').wt.mono hn.2.local_sites⟩)
  apply mem_iff_ultrafilter.mpr
  intro U hl
  have ht := short_fits W hl hA hi (hf.mono Set.inter_subset_right)
    (ha.mono Set.inter_subset_right) hc he h₁ hr hu
  obtain ⟨t,ht⟩ := (eventually_curry_iff.mp ht).exists
  exact ht.mono fun n hn => ⟨packet (W n) f a t,hn⟩

end AlternatingHeight.Point.Cell.Cal
