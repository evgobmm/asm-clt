module

public import ASMPoint.SubMovement
public import ASMPoint.SubPrimitive
public import ASMPoint.FluxContacts

/-! Under an internal move the conditional projection is unchanged on the new anchors. The primitive difference is controlled by the transported link and movement of the anchor average. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

variable {P : Plan} {A : Ensemble W} {r : ℕ} {H : Data W} {X : Frame W}
  {a : States W} {e f u : Rises W}

theorem primitive_reset (hR : 2*P.R ≤ r) (hr : r ≤ A.D) (hx : X ∈ A.space)
    (hh : Ensemble.BySite H) (ha : Core X r a)
    (hf : f ∈ active (reset X a) P.R) :
    primitive P A r H (reset X a) f = label P (reset X a) (A.project r H X) f := by
  have he (g) (hg : g ∈ active (reset X a) P.R) :
      A.project r H X g = A.project r H (reset X a) g := by
    refine Ensemble.project_reset hr hx ha ?_ hh
    have hx' : Core (reset X a) r X.2 := core_reset ha (core_origin X r)
    have hg' : Inside (reset X a) r g := active_inside hR hg
    have hi := inside_reset hx' hg'
    rw [show reset (reset X a) X.2 = X from rfl] at hi
    exact hi
  unfold primitive label sweep mixing
  refine congrArg (· / _) (sum_congr rfl fun g hg => ?_)
  dsimp only
  rw [he _ hf,he _ hg]

theorem carry_square (hR : 2*P.R ≤ r) (hr : r ≤ A.D) (hx : X ∈ A.space)
    (hh : Ensemble.BySite H) (hu : u ∈ within X r)
    (he : e ∈ low X.1 P.R u) (hc : Carry u e f) :
    let Q := A.project r H X
    (primitive P A r H X e - primitive P A r H (reset X f.lo) f)^2 ≤
      2 * (Q e - Q f)^2 + 2 * variation P X.1 Q u := by
  let Q := A.project r H X
  have hv := variation_bound P X.1 Q (Q f) u
  rw [before_eq hu] at hv
  have hl := sq_le_sq.mpr (sweep_lip P X Q (Q e) (Q f))
  rw [hc.high,primitive_reset hR hr hx hh (in_within hu).2
    (hc.active_iff.mp (mem_low.mp he).1)]
  change (sweep P X Q (Q e) - sweep P (after X.1 u) Q (Q f))^2 ≤
    2 * (Q e - Q f)^2 + 2 * variation P X.1 Q u
  linarith only [hl,hv,sq_nonneg (sweep P X Q (Q e) - 2*sweep P X Q (Q f) +
    sweep P (after X.1 u) Q (Q f))]

def lifted (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (p : Lattice)
    (e f : Rises W) :=
  bond e f * (primitive P A r H (p,e.lo) e - primitive P A r H (p,f.lo) f)^2

theorem lift_cost (hR : 2*P.R ≤ r) (hr : r ≤ A.D) (hx : X ∈ A.space)
    (hh : Ensemble.BySite H) (hu : u ∈ within X r) :
    let Q := A.project r H X
    ∑ e ∈ low X.1 P.R u, lifted P A r H X.1 e (up u e) ≤
      8 * (drag X.1 P.R Q u / (net W).len u +
        mass P X * variation P X.1 Q u / (net W).len u) := by
  let Q := A.project r H X
  have hs : low X.1 P.R u ⊆ active X P.R := by
    simpa only [before_eq hu] using low_subset X.1 P.R u
  have hm := (sum_le_sum_of_subset_of_nonneg hs (fun g _ _ => mass_nn g)).trans
    (mass_sum P X)
  have hh' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (variation_nn P X.1 Q u)) ((net W).len_pos u).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh') (by norm_num : (0:ℝ) ≤ 8))
  rw [drag,sum_mul,sum_div,sum_div,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e he
  have hc := up_lift he
  have hd : Charges.carries u e (up u e) := Or.inl hc
  have hx' : (X.1,e.lo) = X := Prod.ext rfl (mem_active.mp (hs he)).1
  rw [lifted,hx']
  refine (mul_le_mul hd.le (carry_square hR hr hx hh hu he hc) (sq_nonneg _)
    (div_nonneg (mul_nonneg (mass_nn _) (by norm_num)) ((net W).len_pos u).le)).trans_eq ?_
  dsimp only [Q,reset]
  ring

end AlternatingHeight.Point.Cell.Far
