module

public import ASMPoint.NearAccounting

/-! Changing the base filling costs at most two elementary changes, each paid from the averaged projected energy. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}
variable {e f : Rises W} {e' f' : Rises V}
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}
variable {L j : ℕ} {κ Λ : ℝ}
open Green
namespace Near

set_option maxHeartbeats 600000

theorem anchor_reset (hx : X ∈ A.space) (hh : Ensemble.BySite H)
    (hr : r ≤ A.D) (hR : 2*P.R ≤ r) (ha : Core X r a) (hb : Core X r b) (t : ℝ) :
    sweep P (X.1,a) (A.project r H X) t =
      sweep P (X.1,a) (A.project r H (reset X b)) t := by
  unfold sweep mixing
  apply congrArg (fun y : ℝ => y / mass P (X.1,a))
  apply sum_congr rfl
  intro g hg
  have hg' := active_inside hR hg
  have h : Inside X r g :=
    ⟨Fixed.trans ha hg'.1,Fixed.trans ha hg'.2⟩
  dsimp only
  rw [Ensemble.project_reset hr hx hb h hh]

theorem primitive_reset (hx : X ∈ A.space) (hh : Ensemble.BySite H)
    (hr : r ≤ A.D) (hR : 2*P.R ≤ r) (hf : Inside X r f) :
    centerData P A r H X f =
      sweep P (X.1,f.lo) (A.project r H X) (A.project r H X f) := by
  rw [anchor_reset (a:=f.lo) hx hh hr hR hf.1 hf.1,Ensemble.project_reset hr hx hf.1 hf hh]
  rfl

theorem single_cost (he : #e.support ≤ L) (ha : Core (origin e) L a)
    (hea : One e.lo a) (hi : Edge.Incident a u)
    (hu : Inside (origin e) L u) (hw : u.support ⊆ Sweep.square p r)
    (P : Plan) (A : Ensemble W) (H : Data W) :
    variation P p (A.project r H (before p u)) u ≤
      area L / P.m * portion P A r H L p e := by
  have hm := fan_member he hu.support ha hea hi
  have hp := (net W).len_pos u
  have ht := P.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (portion_le hm P A r H p)
    (div_nonneg (area_pos _).le ht.le))
  rw [ticket,ite_eq_left hw]
  suffices 1 ≤ area L / P.m * (mass P (before p u) / (net W).len u) by
    refine (le_mul_of_one_le_left (variation_nn ..) this).trans_eq ?_
    ring
  rw [div_mul_div_comm,le_div_iff₀ (by positivity),one_mul,mul_comm P.m]
  exact mul_le_mul (Sublinear.max_length hu) (mass_ge ..) ht.le (area_pos L).le

theorem transport (hx : X ∈ A.space) (hh : Ensemble.BySite H)
    (hr : r ≤ A.D) (hR : 2*P.R ≤ r) (he : e ∈ active X P.R)
    (hL : P.R + L ≤ r) (hl : #e.support ≤ L)
    (ha : Core (origin e) L a) (hea : One e.lo a) (hi : Edge.Incident a u)
    (hu : Inside (origin e) L u) (t : ℝ) :
    (sweep P (X.1,u.lo) (A.project r H X) t -
      sweep P (X.1,u.hi) (A.project r H X) t)^2 ≤
      area L / P.m * portion P A r H L X.1 e := by
  have hw := Sublinear.FitsPair.see (e:=e) (f:=u) ⟨hl,hu⟩ he hL
  rw [anchor_reset hx hh hr hR hw.1 hw.1,anchor_reset hx hh hr hR hw.2 hw.1]
  exact (variation_bound P X.1 (A.project r H (before X.1 u)) t u).trans
    (single_cost hl ha hea hi hu hw.support P A H)

theorem step_cost (hx : X ∈ A.space) (hh : Ensemble.BySite H)
    (hr : r ≤ A.D) (hR : 2*P.R ≤ r) (he : e ∈ active X P.R)
    (hL : P.R + L ≤ r) (hl : #e.support ≤ L)
    (ha : Core (origin e) L a) (hea : One e.lo a)
    (hb : Core (origin e) L b) (h : One b a) (t : ℝ) :
    (sweep P (X.1,b) (A.project r H X) t -
      sweep P (X.1,a) (A.project r H X) t)^2 ≤
      area L / P.m * portion P A r H L X.1 e := by
  rcases h with rfl|h|h
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (div_nonneg (area_pos _).le P.pos.le) (portion_nn ..)
  · exact transport (u:=Edge.mk h) hx hh hr hR he hL hl ha hea (.inr rfl) ⟨hb,ha⟩ t
  rw [← neg_sub (sweep P (X.1,a) (A.project r H X) t),neg_sq]
  exact transport (u:=Edge.mk h) hx hh hr hR he hL hl ha hea (.inl rfl) ⟨ha,hb⟩ t

theorem vertical (hx : X ∈ A.space) (hh : Ensemble.BySite H)
    (hr : r ≤ A.D) (hR : 2*P.R ≤ r) (he : e ∈ active X P.R)
    (hL : P.R + L ≤ r) (hl : #e.support ≤ L)
    (hf : Junction (origin e) L e f) :
    (centerData P A r H X f - primitive P A r H X f)^2 ≤
      4 * (area L / P.m) * portion P A r H L X.1 e := by
  obtain ⟨hi,a,ha,h₁,h₂⟩ := hf
  let t := A.project r H X f
  have heq := (mem_active.mp he).1
  have hw := Sublinear.FitsPair.see (e:=e) (f:=f) ⟨hl,hi⟩ he hL
  have h₃ := step_cost hx hh hr hR he hL hl ha h₁ (core_origin (origin e) L) h₁ t
  have h₄ := step_cost hx hh hr hR he hL hl ha h₁ hi.1 h₂ t
  rw [primitive_reset hx hh hr hR hw]
  let s (a : States W) := sweep P (X.1,a) (A.project r H X) t
  change (s f.lo - sweep P X (A.project r H X) t)^2 ≤ _
  have he' : sweep P X (A.project r H X) t = s e.lo := by unfold s; rw [heq]
  rw [he']
  change (s e.lo - s a)^2 ≤ _ at h₃
  change (s f.lo - s a)^2 ≤ _ at h₄
  linarith only [h₃,h₄,sq_nonneg (s f.lo + s e.lo - 2 * s a)]

end Near

end Cell
end AlternatingHeight.Point
