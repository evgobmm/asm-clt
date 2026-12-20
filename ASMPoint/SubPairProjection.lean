module

public import ASMPoint.SubKernel
public import ASMPoint.SubCost

/-! Conditioning preserves the local linear pairing and contracts the Dirichlet sum restricted to the support of the local test. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

open Ensemble

variable {n k L R r : ℕ} {V : ASM n} {W : Background} {X : Frame V} {A : Ensemble V}
  {b : Field W} {ω : Ultrafilter ℕ} {z : Plane} {α : Fin k → Weights} {Q : Fin k → Field W}

def pairingKernel (L : ℕ) (h : Lattice) (b : Labels V) : Kernel V :=
  fun e f t => t * finiteLink L h b e f

theorem pair_support (L : ℕ) (h : Lattice) (hb : Cell.Local b) :
    ∃ d : ℕ, ∀ n R r, R + L + d ≤ r → Supported (pairingKernel L h (b n)) L R r := by
  obtain ⟨d,hd⟩ := finite_test_match L h hb
  refine ⟨d,fun n R r hr => ⟨by omega,?_,?_⟩⟩
  · intro e f he t
    rw [pairingKernel,link_formula,capacity_zero he,zero_mul,mul_zero]
  intro X Y hm e f e' f' he ht hf t
  rw [pairingKernel,pairingKernel,hd n r R hr X Y hm e f e' f' he ht hf]

theorem pair_projection (L : ℕ) (h : Lattice) (hb : Cell.Local b) :
    ∃ d : ℕ, ∀ n R r, 2*R ≤ r → R + L + d ≤ r → ∀ A : Ensemble (W n), r ≤ A.D →
      ∀ H, centerPair L R h (b n) A (A.project r H) = centerPair L R h (b n) A H := by
  obtain ⟨d,hd⟩ := pair_support L h hb
  refine ⟨d,fun n R r hR hL A hr H => ?_⟩
  apply congrArg (· / area R)
  refine Eq.trans ?_ (A.fold r (fun X => totalOver R (pairingKernel L h (b n)) X (H X)))
  apply law_congr
  intro X hx
  rw [(hd n R r hL).conditional hx hr hR H]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  unfold pairingKernel
  conv_rhs => arg 4; ext Y; rw [mul_comm]
  rw [conditional_mul,conditional_sub,mul_comm]
  rfl

def energyKernel (L : ℕ) : Kernel V := fun e f t => capacity L e f * t ^ 2

theorem energy_support (hL : R+L ≤ r) :
    Supported (energyKernel (V:=V) L) L R r := by
  refine ⟨hL,?_,?_⟩
  · intro e f he t
    rw [energyKernel,capacity_zero he,zero_mul]
  intro X Y hm e f e' f' he ht hf t
  rw [energyKernel,energyKernel,capacity_match hm ht hf (mem_active.mp he).2.1 hL]

def localEnergy (L R : ℕ) (X : Frame V) (q : Labels V) :=
  totalOver R (energyKernel L) X q

theorem localEnergy_le (L R : ℕ) (X : Frame V) (q : Labels V) :
    localEnergy L R X q ≤ fullCost X R q :=
  sum_le_sum fun e _ => sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_right (capacity_le L e f) (sq_nonneg _)

theorem projected_local (hR : 2*R ≤ r) (hL : R+L ≤ r) (hr : r ≤ A.D) (H : Data V) :
    A.law (fun X => localEnergy L R X (A.project r H X)) ≤
      A.law (fun X => fullCost X R (H X)) := by
  refine le_trans ?_ ((A.fold r (fun X => localEnergy L R X (H X))).le.trans
    (law_le fun _ _ => localEnergy_le ..))
  apply law_le
  intro X hx
  unfold localEnergy
  rw [(energy_support hL).conditional hx hr hR H]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro f _
  unfold energyKernel
  rw [conditional_mul]
  apply mul_le_mul_of_nonneg_left _ (capacity_nn ..)
  have hs := conditional_sq hx r (fun Y => seen X e H Y - seen X f H Y)
  rw [conditional_sub] at hs
  exact hs

theorem local_bound (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ L R D r : ℕ, 2*R ≤ r → R+L ≤ r → r ≤ D → ∀ᶠ n in (ω : Filter ℕ),
      let A := mixture W α D n
      A.law (fun X => localEnergy L R X (A.project r (joint α Q n) X)) ≤ area R * C := by
  choose B hb he using fun i => (hp i).modest.energy
  refine ⟨1 + ∑ i, 2 * B i,add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => mul_nonneg (by norm_num) (hb i).le),fun L R D r hR hL hr => ?_⟩
  filter_upwards [eventually_all.mpr he,(eventually_gt_atTop 0).filter_mono hω] with n hn _
  apply (projected_local hR hL (A:=mixture W α D n) hr _).trans
  apply (joint_law ..).trans
  apply mul_le_mul_of_nonneg_left _ (area_pos R).le
  exact (sum_le_sum (fun i _ => (Taylor.graph_bounds (hn i)).1)).trans
    (le_add_of_nonneg_left zero_le_one)

end AlternatingHeight.Point.Cell.Sublinear
