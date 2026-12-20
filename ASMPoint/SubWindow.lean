module

public import ASMPoint.SubMeasure

/-! At a fixed radius there are finitely many tiles. Every uniformly bounded local observation therefore has a fixed tile representative up to an error tending uniformly to zero along the ultrafilter. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Medium

variable {W : Background} {ω : Ultrafilter ℕ} {z : Plane} {k n r : ℕ}
  {α : Fin k → Weights} {F G : Obs W} {ε : ℝ}

theorem fixed_tile (ω : Ultrafilter ℕ) (hf : Local F) (hb : Bdd F) :
    ∃ k : ℕ, ∃ T : Tile (2*k) → ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in (ω : Filter ℕ),
      ∀ X : Frame (W n), |F n X - T (localTile X k)| ≤ ε := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨A,hA⟩ := hb
  have : Finite (Tile (2*k)) := Finite.of_injective board
    (Function.LeftInverse.injective (restrict_board (r := 2*k)))
  let g (t : Tile (2*k)) (n : ℕ) :=
    if h : ∃ X : Frame (W n), localTile X k = t then F n h.choose else 0
  have he (n : ℕ) (X : Frame (W n)) : F n X = g (localTile X k) n := by
    unfold g
    split
    · next h => exact hk n _ _ h.choose_spec.symm
    · next h => exact False.elim (h ⟨X,rfl⟩)
  let T (t) := limUnder (ω : Filter ℕ) (g t)
  have hg (t) : Tendsto (g t) (ω : Filter ℕ) (𝓝 (T t)) := by
    apply bounded_ultralimit (a:=-A) (b:=A)
    refine Eventually.of_forall fun n => abs_le.mp ?_
    unfold g
    split
    · exact hA n _
    · rw [_root_.abs_zero]
      exact hA.nonneg
  refine ⟨k,T,fun ε hε => ?_⟩
  filter_upwards [eventually_all.mpr fun t => Metric.tendsto_nhds.mp (hg t) ε hε] with n hn X
  rw [he n X,← Real.dist_eq]
  exact (hn _).le

def block (r : ℕ) (F : Obs W) : Obs W :=
  fun n X => 𝔼 t ∈ Sweep.square 0 r, shift t F n X

theorem moving_window (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hf : Local F) (hb : Bdd F) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∃ c : ℝ, ∃ V ∈ 𝓝 z, ∀ᶠ n in (ω : Filter ℕ),
      ∀ p, meshPoint n p ∈ V → (𝔼 x, |block r F n (p,x) - c|) ≤ ε := by
  obtain ⟨k,T,hT⟩ := fixed_tile ω hf hb
  filter_upwards [local_window T hz (half_pos he)] with r hr
  obtain ⟨V,hV,hl⟩ := hr
  refine ⟨spatialLimit T z,V,hV,?_⟩
  filter_upwards [hl.filter_mono hω,hT _ (half_pos he)] with n hn ht p hp
  have hu (x : States (W n)) :
      |block r F n (p,x) - window T p r x.val| ≤ ε/2 := by
    rw [block,← shifted_window,← expect_sub_distrib]
    exact (abs_expect_le ..).trans (expect_le (square_ne ..) (fun t _ => ht (focus (p,x) t)))
  have ha : (𝔼 x : States (W n), |window T p r x.val - spatialLimit T z|) ≤ ε/2 := by
    have hv := board_integral (W n) (fun M => |window T p r M - spatialLimit T z|)
    rw [← hv,mean_uniform]
    exact hn _ hp
  have hh (x : States (W n)) : |block r F n (p,x) - spatialLimit T z| ≤
      ε/2 + |window T p r x.val - spatialLimit T z| :=
    (abs_sub_le ..).trans (add_le_add (hu x) le_rfl)
  apply (expect_le_expect fun x _ => hh x).trans
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_le_add le_rfl ha).trans_eq (add_halves _)

theorem focus_sigma (ha : ∀ i, Weight z (α i)) {V : Set Plane} (hv : V ∈ 𝓝 z) :
    ∀ᶠ n in atTop, ∀ p, sigma α n p ≠ 0 → meshPoint n p ∈ V := by
  filter_upwards [eventually_all.mpr fun i => (ha i).focus V hv] with n hn p hp
  by_contra hh
  exact hp (sigma_zero.mpr (fun i => not_ne_iff.mp (mt (hn i p) hh)))

end AlternatingHeight.Point.Cell.Sublinear
