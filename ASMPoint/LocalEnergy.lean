module

public import ASMPoint.Evaluation
public import ASMPoint.Outer
public import ASMPoint.Radial

/-! Uniform bounds for the deterministic mean label on shrinking squares. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Descend Real

namespace Green

variable {n r d : ℕ} {f b : Lattice → ℝ} {v t : Lattice} {X Y : ℝ}

structure LocalEnergy (n : ℕ) (v : Lattice) (f : Lattice → ℝ) (X : ℝ) : Prop where
  nn : 0 ≤ X
  grad : ∃ b, Controlled f b (Sweep.square v (2*outer n+1)) ∧
    (∑ p ∈ Sweep.square v (2*outer n+1), (b p)^2) ≤ X^2
  val : (∑ p ∈ Sweep.square v (2*outer n), (f p)^2) ≤ ((n:ℝ)*X)^2

theorem restricted {s S : Finset Lattice} (hs : s ⊆ S)
    (h : (∑ p ∈ S, (f p)^2) ≤ X) : (∑ p ∈ s, (f p)^2) ≤ X :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans h

theorem product_sum {ι : Type*} (s : Finset ι) (g f : ι → ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hg : (∑ p ∈ s, (g p)^2) ≤ X^2) (hf : (∑ p ∈ s, (f p)^2) ≤ Y^2) :
    |∑ p ∈ s, g p * f p| ≤ X*Y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [sq_abs,mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq s g f).trans
    (mul_le_mul hg hf (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

def readings (W : Background) (v : Centers) (P : ℝ → ℝ) (n : ℕ) :=
  u (current W v P n)

theorem regular_mean {z : Plane} {x : ℕ → Plane} (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (W : Background)
    {P D : ℝ → ℝ} {K : ℝ} (hP : SmoothProbe P D K) :
    ∃ X : ℝ, ∀ᶠ n in atTop, LocalEnergy n (location x n) (readings W (location x) P n) X := by
  obtain ⟨A,C,_,h⟩ := buffered hz hx W hP
  obtain ⟨B,hB,hb⟩ := bounded_source hz hx W hP
  let Y := √(√(4*(1+3*C)))
  have hy : 0 ≤ Y := sqrt_nonneg _
  refine ⟨65536*B*Y,?_⟩
  have ha := h.exists.choose_spec.apos
  filter_upwards [h,hb,outer_within A 2 ha] with n hn hs ho
  let T := fun _ : States (W n) => (1:ℝ)
  have he : factor C T = Y := by simp only [T,factor,one_pow,Fintype.expect_const,one_mul,Y]
  have hf (p) : readings W (location x) P n p = dual (current W (location x) P n) T p :=
    (dual_one _ _).symm
  refine ⟨by positivity,⟨fun p => factor C T * density (current W (location x) P n) (n/A)
      (supBound n (K+1)) p,?_,?_⟩,?_⟩
  · unfold readings
    rw [show u (current W (location x) P n) = _ from funext hf]
    exact (hn.controlled T).restrict (square_sub _ ho)
  · apply (restricted (square_sub _ ho) (hn.energy T)).trans
    rw [he]
    have := sd_pos (forcing (W:=W) (location x) P n)
    gcongr
    norm_num
  · simp only [hf]
    apply (restricted (square_sub _ (Nat.le_of_succ_le ho))
      (dual_total (ha.trans_le hn.large) hn.inside hn.resp hn.cap hn.sup hn.cost T)).trans
    rw [he,show 65536 * (n:ℝ) * sd (forcing (W:=W) (location x) P n) * Y = n * (65536 * sd (forcing (W:=W) (location x) P n) * Y)
      from by ring]
    have := sd_pos (forcing (W:=W) (location x) P n)
    gcongr

theorem LocalEnergy.point (h : LocalEnergy n v f X) {p : Lattice}
    (hp : p ∈ Sweep.square v (2*width n)) :
    |f p - f v| ≤ 8 * √(2*(width n:ℝ)+1)*X := by
  obtain ⟨b,hb,he⟩ := h.grad
  have hr := width_outer n
  apply (hb.near (square_sub _ (by omega)) hp (square_center v _)).trans
  apply mul_le_mul _ (sqrt_le_iff.mpr ⟨h.nn,he⟩) (sqrt_nonneg _) (by positivity)
  push_cast
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) (width n)]

end Green
end AlternatingHeight.Point
