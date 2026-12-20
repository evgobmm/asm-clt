module

public import ASMCLT.Heat.GridPinned

@[expose] public section

/-! At a regular macroscopic point, most traces on every sufficiently
large fixed square are near the same plane, uniformly in the center. -/

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Embed Moves

variable {s n r : ℕ} {p z : Plane} {c : Lattice} {W : ASM n}
  {S : Finset Lattice} {η ε : ℝ}

private theorem mean_trace (hm : MeanNear S W c p (η/2) r)
    (x : Board S W) (he : Board.maxError (lowerCorner c r) (2*r) x ≤ η*r) :
    NearTrace (plane p.1 p.2) (Embed.restrict (2*r) (lowerCorner c r) x.val) (η*(2*r:ℕ)) := by
  intro q hq
  let a := lowerCorner c r
  have hx := abs_le.mp ((Board.restrict_error x a hq.1).trans he)
  have hu := abs_le.mp (hm (a+q) (corner_box.mpr hq.1))
  have ha := abs_le.mp (hm a (by
    simpa only [Prod.mk_zero_zero,add_zero] using
      (corner_box (c := c) (r := r)).mpr (box_origin (2*r) (2*r))))
  have hplane : planeAt p.1 p.2 (a+q-c) =
      planeAt p.1 p.2 (a-c) + plane p.1 p.2 q := by simp [planeAt,plane]; ring
  rw [hplane] at hu
  rw [mean_reanchor] at hx
  change |((Embed.restrict (2*r) a x.val).valAt q : ℝ) - plane p.1 p.2 q| ≤ _
  rw [abs_le,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [hx,hu,ha]

theorem mean_bad_trace (hr : 0 < r) (hη : 0 < η) (hm : MeanNear S W c p (η/2) r)
    (he : (𝔼 x : Board S W, Board.maxError (lowerCorner c r) (2*r) x) ≤ ε * (η*r)) :
    (𝔼 x : Board S W, if NearTrace (plane p.1 p.2)
      (Embed.restrict (2*r) (lowerCorner c r) x.val) (η*(2*r:ℕ)) then (0:ℝ) else 1) ≤ ε := by
  apply le_of_mul_le_mul_right _ (show 0 < η*r by positivity)
  rw [expect_mul]
  refine (expect_le_expect ?_).trans he
  intro x _
  split
  · rw [zero_mul]
    exact (abs_nonneg _).trans (Board.restrict_error x _ (box_origin ..))
  next h =>
    rw [one_mul]
    exact le_of_not_ge fun he' => h (mean_trace hm x he')

theorem small_mean_error (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ {n : ℕ} (S : Finset Lattice) (W : ASM n) (a : Lattice),
      (𝔼 x : Board S W, Board.maxError a (2*r) x) ≤ ε*r := by
  have ht : Tendsto (fun k : ℕ => ε*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 144))
  filter_upwards [eventually_gt_atTop (K^3)] with r hr
  intro n S W a
  obtain ⟨k,hk,_,hu,hl⟩ := mesh_exists (show 0 < 2*r by omega)
  have hk' : K ≤ k := le_of_not_gt fun h => by have := Nat.pow_le_pow_left h.le 3; omega
  have hl' : (k:ℝ)^3 ≤ 16*r := by exact_mod_cast (show k^3 ≤ 16*r by omega)
  refine (Board.maxError_cube S W a hk hu).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) by positivity)
  have h := mul_le_mul_of_nonneg_left hl' (mul_nonneg hε.le (Nat.cast_nonneg k))
  linarith only [h, mul_le_mul_of_nonneg_left (hK k hk') (by positivity : 0 ≤ (k:ℝ)^3)]

theorem Regular.bad_trace (hz : Regular z) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ W : ASM n, ∀ c : Lattice, dist (meshPoint n c) z < ρ →
        (𝔼 x : Board (sites n) W, if NearTrace (plane (AlternatingHeight.grad candidate z).1
          (AlternatingHeight.grad candidate z).2)
          (Embed.restrict (2*r) (lowerCorner c r) x.val) (η*(2*r:ℕ)) then (0:ℝ) else 1) ≤ ε := by
  obtain ⟨ρ,hρ,r₀,hr₀,hm⟩ := hz.mean (half_pos hη)
  refine ⟨ρ,hρ,fun ε hε => ?_⟩
  have ht : Tendsto (fun n : ℕ => ρ*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [eventually_ge_atTop r₀,small_mean_error (mul_pos hε hη)] with r hr he
  filter_upwards [hm,ht.eventually (eventually_ge_atTop (r:ℝ))] with n hn hl
  intro W c hc
  refine mean_bad_trace (hr₀.trans_le hr) hη (hn c hc W r hr (Nat.le_floor hl)) ?_
  rw [← mul_assoc]
  exact he _ _ _

end AlternatingHeight.Heat.SmoothGrid
