module

public import ASMPoint.FarForward
public import ASMPoint.FarLift

/-! The contribution of transporting moves contained in the conditioning square. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {P : Plan} {A : Ensemble W} {r : ℕ} {H : Data W} {X : Frame W}
  {p t : Lattice} {e f u : Rises W}

def withinAt (p : Lattice) (r : ℕ) (e f : Rises W) :=
  (carrier e f).support ⊆ Sweep.square p r

def row (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice) (e : Rises W) :=
  ∑ f ∈ (successors e).filter (withinAt p r e), lifted P A r H p e f

theorem row_eq (he : e ∈ active X P.R) (A : Ensemble W) (r : ℕ) (H : Data W) :
    row P A r H X.1 e =
      ∑ u ∈ (within X r).filter (fun u => e ∈ low X.1 P.R u),
        lifted P A r H X.1 e (up u e) := by
  unfold row
  refine sum_match (fun f u => Carry u e f) ?_ ?_
    (fun _ _ _ h g => h.edge g) (fun _ _ _ h g => h.right g)
    (fun _ _ _ hu hc => by rw [hc.right (up_lift (mem_filter.mp hu).2)])
  · intro f hf
    obtain ⟨hd,hs⟩ := mem_filter.mp hf
    have hc := transported hd
    have hu : carrier e f ∈ within X r :=
      mem_within.mpr ⟨hc.low.symm.trans (mem_active.mp he).1,hs⟩
    have hb : e ∈ active (before X.1 (carrier e f)) P.R := by
      rw [before_eq hu]
      exact he
    have hl : e ∈ low X.1 P.R (carrier e f) := mem_low.mpr ⟨hb,f,hc⟩
    exact ⟨carrier e f,mem_filter.mpr ⟨hu,hl⟩,hc⟩
  intro u hu
  obtain ⟨hh,hl⟩ := mem_filter.mp hu
  have hc := up_lift hl
  refine ⟨up u e,mem_filter.mpr ⟨mem_successors.mpr ⟨u,hc⟩,?_⟩,hc⟩
  rw [withinAt,carrier_eq hc]
  exact (mem_within.mp hh).2

theorem row_cost (hR : 2*P.R ≤ r) (hr : r ≤ A.D) (hx : X ∈ A.space)
    (hh : Ensemble.BySite H) :
    let Q := A.project r H X
    ∑ e ∈ active X P.R, row P A r H X.1 e ≤
      8 * (insideCost X P.R r Q + movement P X r Q) := by
  let Q := A.project r H X
  rw [sum_congr rfl (fun e (he : e ∈ active X P.R) => row_eq he A r H)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (drag_cost hR X Q) le_rfl)
    (by norm_num : (0:ℝ) ≤ 8))
  simp only [sum_filter]
  rw [sum_comm,movement,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hs := low_subset X.1 P.R u
  rw [before_eq hu] at hs
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  exact lift_cost hR hr hx hh hu

def piece (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (t : Lattice)
    (e f : Rises W) :=
  if withinAt (root e+t) r e f then dterm P A r H e t - dterm P A r H f t else 0

def fixedCost (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (t : Lattice)
    (e : Rises W) :=
  if #e.support ≤ P.R then row P A r H (root e+t) e else 0

theorem fixedCost_eq (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W)
    (t : Lattice) (e : Rises W) :
    fixedCost P A r H t e =
      ∑ f ∈ successors e, bond e f * (piece P A r H t e f)^2 := by
  rw [fixedCost,row,sum_filter]
  by_cases he : #e.support ≤ P.R
  · rw [ite_eq_left he]
    refine sum_congr rfl fun f hf => ?_
    have hc := transported hf
    simp only [lifted,piece,dterm,← hc.same,← hc.remote.root,ite_eq_left he]
    split <;> simp
  rw [ite_eq_right he]
  symm
  refine sum_eq_zero fun f hf => ?_
  simp [piece,dterm,← (transported hf).same,he]

theorem fixedCost_nn (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W)
    (t : Lattice) (e : Rises W) : 0 ≤ fixedCost P A r H t e := by
  rw [fixedCost_eq]
  exact sum_nonneg fun _ _ => mul_nonneg (bond_nn ..) (sq_nonneg _)

end AlternatingHeight.Point.Cell.Far
