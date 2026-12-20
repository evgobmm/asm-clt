module

public import ASMPoint.LogEstimate
public import ASMPoint.MeanSquare
public import ASMPoint.Reading

/-! Estimates against a fourth-integrable random variable. The logarithm is confined to evaluation at the observation point. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

variable {n A : ℕ} {v p : Lattice} {W : ASM n} {F : States W → ℝ}
    {q : Rises W → ℝ} {B C : ℝ}

structure Buffered (F : States W → ℝ) (q : Rises W → ℝ) (v : Lattice) (A : ℕ) (B C : ℝ) : Prop where
  resp : Response W F q
  apos : 0 < A
  large : A ≤ n
  log_pos : 1 ≤ log n
  inside : Interior W v (n/A) C
  small : width n ≤ n/A
  cap : 0 ≤ B
  sup : ∀ e, |q e| ≤ B
  cost : (n:ℝ)^2 * (4*B^2/Descend.penalty (n/A)) ≤ 1

theorem factor_nonneg (C : ℝ) (T : States W → ℝ) : 0 ≤ factor C T := sqrt_nonneg _

def costBound (A : ℕ) := logCost * 2^13 + 2 * A * 65536

theorem costBound_nn (A : ℕ) : 0 ≤ costBound A := by
  unfold costBound logCost
  positivity

namespace Buffered

variable (h : Buffered F q v A B C)

include h

theorem controlled (T : States W → ℝ) :
    Controlled (dual q T) (fun p => factor C T * density q (n/A) B p) (Sweep.square v (n/A)) := by
  refine ⟨fun p => mul_nonneg (factor_nonneg ..) (density_nonneg ..),?_⟩
  intro p hp t ht hd
  rw [← mul_add]
  exact paired_step h.inside h.cap h.sup hp ht hd T

theorem energy (T : States W → ℝ) :
    (∑ p ∈ Sweep.square v (n/A), (factor C T * density q (n/A) B p)^2) ≤
      (2^13 * sd F * factor C T)^2 := by
  simp only [mul_pow (factor C T),← mul_sum]
  rw [mul_pow,mul_comm _ ((factor C T)^2)]
  exact mul_le_mul_of_nonneg_left
    (density_total h.resp _ h.inside.local_sites h.cost) (sq_nonneg _)

theorem center (T : States W → ℝ) :
    scale n * |dual q T v| ≤ costBound A * factor C T * sd F := by
  have hn := h.apos.trans_le h.large
  have hx : 0 ≤ 2^13 * sd F * factor C T :=
    mul_nonneg (mul_nonneg (by norm_num) (sd_pos F).le) (factor_nonneg ..)
  have hy : 0 ≤ 65536 * sd F * factor C T :=
    mul_nonneg (mul_nonneg (by norm_num) (sd_pos F).le) (factor_nonneg ..)
  have he := dual_total hn h.inside h.resp h.cap h.sup h.cost T
  rw [show 65536 * (n:ℝ) * sd F * factor C T = n * (65536 * sd F * factor C T) by ring] at he
  have hh := (h.controlled T).log_estimate h.inside.positive (Nat.div_le_self _ _)
    (twice_radius h.apos h.large) h.log_pos hx hy (h.energy T) he
  rw [scale,inv_mul_le_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le h.log_pos))]
  exact hh.trans_eq (by unfold costBound; ring)

theorem near (hp : p ∈ Sweep.square v (width n)) (T : States W → ℝ) :
    |dual q T p - dual q T v| ≤
      4 * √(2*(width n:ℝ)+1) * (2^13 * sd F * factor C T) := by
  apply ((h.controlled T).near (square_sub v h.small) hp (square_center v _)).trans
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨mul_nonneg
    (mul_nonneg (by norm_num) (sd_pos F).le) (factor_nonneg ..), h.energy T⟩) (by positivity)

end Buffered

theorem buffered {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid) (hx : Tendsto x atTop (𝓝 z))
    (W : Background) {P D : ℝ → ℝ} {K : ℝ} (hP : SmoothProbe P D K) :
    ∃ A C, 0 < C ∧ ∀ᶠ n in atTop, Buffered (forcing (W:=W) (location x) P n)
      (current W (location x) P n) (location x n) A (supBound n (K+1)) C := by
  obtain ⟨A,hA,C,hC,h⟩ := interior hz hx
  have hK := hP.nonneg
  have hk : 0 < K+1 := by positivity
  refine ⟨A,C,hC,?_⟩
  filter_upwards [h,scale_small,log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop A,width_interior hA,cheap_sup hA hk.le,
    block_inside hz hx] with n hh hs hl hn hw he hbox
  have hr := current_response W (location x) P n
  refine ⟨hr,hA,hn,hl,hh (W n),hw,by unfold supBound; positivity,?_,he⟩
  have hd := probe_d (W:=W n) hP hbox hs.1.le
  have hN := hA.trans_le hn
  intro e
  rw [abs_of_nonneg (hr.positive hN (fun e => (hd e).1) e)]
  exact hr.sup hN hk (fun e => (hd e).2.trans
    ((mul_le_of_le_one_right hK hs.2).trans (le_add_of_nonneg_right zero_le_one))) e

end AlternatingHeight.Point
