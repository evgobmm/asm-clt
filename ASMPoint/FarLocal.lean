module

public import ASMPoint.FarInner
public import ASMPoint.FarCenter
public import ASMPoint.FluxTotals

/-! Comparing internal costs sampled at the mark with the same costs sampled at the center. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges Centering Sublinear

variable {P : Plan} {A : Ensemble W} {r : ℕ} {H : Data W}
  {e f : Rises W}

def localCost (P : Plan) (r : ℕ) :=
  roomBound r (4 * (4 * P.R) * (2 * P.K)^2)

theorem localCost_nn (P : Plan) (r : ℕ) : 0 ≤ localCost P r :=
  roomBound_nn _ (by positivity)

theorem single_bound (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice)
    (he : #e.support ≤ P.R) (hf : f ∈ successors e) :
    lifted P A r H p e f ≤ 4 * (4 * P.R) * (2 * P.K)^2 := by
  have hc : carries (carrier e f) e f := Or.inl (transported hf)
  have hm : (net W).mass e ≤ 4 * P.R := by
    rw [Network.mass,(Edge.bulk_four W).len]
    exact mul_le_mul ((Edge.bulk_four W).mult _) (Nat.cast_le.mpr he)
      (Nat.cast_nonneg _) (by norm_num)
  refine mul_le_mul (hc.bound.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) ?_
    (sq_nonneg _) (by positivity)
  apply sq_le_sq.mpr
  refine (abs_sub ..).trans ((add_le_add (label_le ..) (label_le ..)).trans ?_)
  rw [← two_mul]
  exact le_abs_self _

theorem fixedCost_bound (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W)
    (t : Lattice) (e : Rises W) :
    |fixedCost P A r H t e| ≤ localCost P r := by
  rw [abs_of_nonneg (fixedCost_nn ..),fixedCost]
  split
  · next he =>
    let X : Frame W := (root e+t,e.lo)
    let C : ℝ := 4 * (4 * P.R) * (2 * P.K)^2
    have hc : 0 ≤ C := by unfold C; positivity
    refine le_trans (b:=∑ _ ∈ room X r, C) ?_ ?_
    · unfold row
      refine sum_charge (carrier e) (fun f hf => ?_)
        (fun _ a _ b => inject (mem_filter.mp a).1 (mem_filter.mp b).1)
        (fun _ hf => single_bound P A r H _ he (mem_filter.mp hf).1) (fun _ _ => hc)
      obtain ⟨hd,hs⟩ := mem_filter.mp hf
      exact mem_room.mpr (in_within (mem_within.mpr ⟨(transported hd).low.symm,hs⟩))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (room_size ..)) hc
  exact localCost_nn ..

theorem fixed_change (ha : ∀ i, Medium.Weight z (α i)) (Q : Fin k → Field B)
    (P : Plan) (D r : ℕ) (t : Lattice) :
    ∀ᶠ n in atTop,
      let F := fixedCost P (mixture B α D n) r (joint α Q n) t
      mean α F ≤ shiftedMean α t F + 1 := by
  let F : Field B := fun n => fixedCost P (mixture B α D n) r (joint α Q n) t
  have h := shift_limit ha t F (roomBound_nn P.R (localCost_nn P r))
    (Eventually.of_forall fun n p _ _ => mean_at (F:=F n) (localCost_nn P r)
      (fun e he => by simp only [F,fixedCost,ite_eq_right (not_le.mpr he)])
      (fun _ => fixedCost_bound ..) p)
  filter_upwards [h.eventually_le_const one_pos] with n hn
  rw [sub_le_iff_le_add,add_comm] at hn
  exact hn

variable {ω : Ultrafilter ℕ} {Q : Fin k → Field B}

theorem fixed_sampled
    (ha : ∀ i, Medium.Weight z (α i)) (Q : Fin k → Field B) (P : Plan) (D r : ℕ) :
    ∀ᶠ n in atTop,
      let A := mixture B α D n
      let H := joint α Q n
      (𝔼 t ∈ Sweep.square 0 P.R, mean α (fixedCost P A r H t)) ≤
        A.law (fun X => ∑ e ∈ active X P.R, row P A r H X.1 e) / area P.R + 1 := by
  filter_upwards [mixture_full ha B D,eventually_all.mpr
    (fun t : ↥(Sweep.square 0 P.R) => fixed_change ha Q P D r t)] with n hi hn
  let A := mixture B α D n
  let H := joint α Q n
  change (𝔼 t ∈ Sweep.square 0 P.R, mean α (fixedCost P A r H t)) ≤
    A.law (fun X => ∑ e ∈ active X P.R, row P A r H X.1 e) / area P.R + 1
  rw [← shiftedMean_law hi P.R (row P A r H),← expect_const (square_ne 0 P.R) (1:ℝ),
    ← expect_add_distrib]
  exact expect_le_expect fun t ht => hn ⟨t,ht⟩

theorem inner_limit (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q) :
    ∃ C > (0:ℝ), ∀ (P : Plan) (κ : ℝ) (D r : ℕ), Tuned P κ → 2*P.R ≤ r → r ≤ D →
      ∀ᶠ n in (ω : Filter ℕ),
        let A := mixture B α D n
        let H := joint α Q n
        (𝔼 t ∈ Sweep.square 0 P.R, mean α (fixedCost P A r H t)) ≤ C := by
  obtain ⟨C,hC,hc⟩ := law_projectedCost hω hp
  obtain ⟨M,hM,hm⟩ := law_projectedMovement hω hp
  refine ⟨8*(C+M)+1,by positivity,fun P κ D r ht hR hr => ?_⟩
  filter_upwards [(fixed_sampled (fun i => (hp i).weight) Q P D r).filter_mono hω,
    hc P.R D r hR hr,hm P κ D r ht hR hr] with n hs hu hv
  let A := mixture B α D n
  apply hs.trans
  refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ (area_pos _)]
  have hr' : r ≤ A.D := hr
  refine (Ensemble.law_le (A:=A) fun X hx =>
    row_cost hR hr' hx (joint_by_site α Q n)).trans ?_
  rw [Ensemble.law_mul,Ensemble.law_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

end AlternatingHeight.Point.Cell.Far
