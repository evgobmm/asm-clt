module

public import ASMPoint.Clip
public import ASMPoint.Roster

/-! An anchored primitive of the projected differences. The denominator is bounded below independently of the observed configuration. -/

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

structure Plan where
  R : ℕ
  K : ℝ
  m : ℝ
  nonneg : 0 ≤ K
  pos : 0 < m

variable {e f : Rises W} {e' f' : Rises V}
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}

def mass (P : Plan) (X : Frame W) := massNorm (active X P.R) (net W).mass P.m

def sweep (P : Plan) (X : Frame W) (Q : Labels W) (t : ℝ) :=
  mixing (active X P.R) (net W).mass P.m (fun e => stop P.K (t - Q e))

def label (P : Plan) (X : Frame W) (Q : Labels W) (e : Rises W) :=
  sweep P X Q (Q e)

theorem mass_pos (P : Plan) (X : Frame W) : 0 < mass P X := massNorm_pos _ _ P.pos
theorem mass_ge (P : Plan) (X : Frame W) : P.m ≤ mass P X := massNorm_ge ..
theorem mass_sum (P : Plan) (X : Frame W) :
    ∑ g ∈ active X P.R, (net W).mass g ≤ mass P X := massNorm_sum ..

theorem mass_nn (e : Rises W) : 0 ≤ (net W).mass e := zero_le_one.trans (mass_one e)

theorem sweep_le (P : Plan) (X : Frame W) (Q : Labels W) (t : ℝ) :
    |sweep P X Q t| ≤ P.K :=
  mixing_le P.pos mass_nn P.nonneg (fun _ _ => stop_le P.nonneg _)

theorem label_le (P : Plan) (X : Frame W) (Q : Labels W) (e : Rises W) :
    |label P X Q e| ≤ P.K := sweep_le ..

theorem sweep_lip (P : Plan) (X : Frame W) (Q : Labels W) (t v : ℝ) :
    |sweep P X Q t - sweep P X Q v| ≤ |t-v| := by
  rw [sweep,sweep,mixing_sub]
  exact mixing_le P.pos mass_nn (abs_nonneg _) (fun _ _ =>
    (stop_lip ..).trans_eq (congrArg _ (sub_sub_sub_cancel_right ..)))

theorem sweep_const {x : ℝ} (P : Plan) (X : Frame W) (Q : Labels W) :
    sweep P X (fun g => Q g + x) (Q e+x) = label P X Q e := by
  simp only [sweep,label,add_sub_add_right_eq_sub]

def primitive (P : Plan) (A : Ensemble W) (r : ℕ) (H : Data W) (X : Frame W) (e : Rises W) :=
  label P X (A.project r H X) e

theorem primitive_eq {Y : Frame W} {g : Rises W} (hm : Match r X Y) (hr : 2*P.R ≤ r)
    (he : Twin X Y e g) (A : Ensemble W) (H : Data W) :
    primitive P A r H X e = primitive P A r H Y g := by
  unfold primitive label sweep mixing massNorm
  have eq : ∑ e ∈ active X P.R, (net W).mass e = ∑ g ∈ active Y P.R, (net W).mass g :=
    hm.active_sum hr (fun _ _ _ hg => hg.mass)
  rw [eq,Ensemble.project_eq hm he A H]
  apply congrArg (· / _)
  apply hm.active_sum hr
  intro a _ b h
  dsimp only
  rw [h.mass,Ensemble.project_eq hm h A H]

end Cell
end AlternatingHeight.Point
