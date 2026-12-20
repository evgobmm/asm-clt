module

public import ASMPoint.Anchors

/-! Changing the configuration by one rise transports every distant anchor through a commuting square. Only the nearby anchors can be lost or created. -/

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

def damage (p : Lattice) (R : ℕ) (u : Rises W) :=
  (∑ e ∈ active (before p u) R \ low p R u, (net W).mass e) +
    ∑ f ∈ active (after p u) R \ high p R u, (net W).mass f

def drag (p : Lattice) (R : ℕ) (Q : Labels W) (u : Rises W) :=
  ∑ e ∈ low p R u, (net W).mass e * (Q e - Q (up u e))^2

theorem drag_nonneg (p : Lattice) (R) (Q : Labels W) (u) :
    0 ≤ drag p R Q u := sum_nonneg fun _ _ => mul_nonneg (mass_nn _) (sq_nonneg _)

def exchange (P : Plan) (p : Lattice) (Q : Labels W) (t : ℝ) (u e : Rises W) :=
  if e ∈ low p P.R u then stop P.K (t - Q (up u e)) else stop P.K (t - Q e)

def interim (P : Plan) (p : Lattice) (Q : Labels W) (t : ℝ) (u : Rises W) :=
  mixing (active (before p u) P.R) (net W).mass P.m (exchange P p Q t u)

theorem exchange_error (P : Plan) (p : Lattice) (Q : Labels W) (t : ℝ) (u) :
    mass P (before p u) * |interim P p Q t u - sweep P (after p u) Q t| ≤
      2*P.K * damage p P.R u := by
  unfold mass interim sweep damage
  refine mixing_compare (s:=active (before p u) P.R) (t:=active (after p u) P.R)
    (a:=low p P.R u) (b:=high p P.R u) (w:=(net W).mass) (f:=exchange P p Q t u) (g:=fun g => stop P.K (t-Q g))
    mass_nn ?_ (fun _ => stop_le P.nonneg _) P.pos P.nonneg
    (low_subset p P.R u) (high_subset p P.R u) ?_ ?_
  · intro g
    unfold exchange
    split <;> exact stop_le P.nonneg _
  · exact anchor_sum _ _ (fun _ hg => mass_copy (up_lift hg).same)
  apply anchor_sum
  intro g hg
  rw [exchange,ite_eq_left hg,mass_copy (up_lift hg).same]

theorem exchange_lip (P : Plan) (p : Lattice) (Q : Labels W) (t : ℝ)
    (he : e ∈ low p P.R u) :
    |stop P.K (t - Q e) - exchange P p Q t u e| ≤ |Q e - Q (up u e)| := by
  rw [exchange,ite_eq_left he]
  exact (stop_lip ..).trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem exchange_sq (P : Plan) (p : Lattice) (Q : Labels W) (t : ℝ) (u) :
    (sweep P (before p u) Q t - interim P p Q t u)^2 ≤
      drag p P.R Q u / mass P (before p u) := by
  let L := before p u
  let f (e : Rises W) := stop P.K (t-Q e) - exchange P p Q t u e
  rw [sweep,interim,mixing_sub]
  refine (mixing_sq P.pos mass_nn (active L P.R) f).trans ?_
  unfold mixing
  apply div_le_div_of_nonneg_right _ (mass_pos P L).le
  have he (g) (_ : g ∈ active L P.R) (hg : g ∉ low p P.R u) :
      (net W).mass g * f g ^ 2 = 0 := by simp [f,exchange,hg]
  rw [← sum_subset (low_subset p P.R u) he]
  exact sum_le_sum fun _ hg => mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (exchange_lip P p Q t hg)) (mass_nn _)

def variation (P : Plan) (p : Lattice) (Q : Labels W) (u) :=
  2 * (drag p P.R Q u / mass P (before p u)) +
    2 * (2*P.K * damage p P.R u / mass P (before p u))^2

theorem variation_nn (P : Plan) (p : Lattice) (Q : Labels W) (u) :
    0 ≤ variation P p Q u := by
  have := drag_nonneg p P.R Q u
  have := mass_pos P (before p u)
  unfold variation
  positivity

theorem variation_bound (P : Plan) (p : Lattice) (Q : Labels W) (t : ℝ) (u) :
    (sweep P (before p u) Q t - sweep P (after p u) Q t)^2 ≤ variation P p Q u := by
  have h := (le_div_iff₀' (mass_pos P (before p u))).mpr (exchange_error P p Q t u)
  have he := sq_le_sq.mpr (h.trans (le_abs_self _))
  have hh := exchange_sq P p Q t u
  unfold variation
  linarith only [he,hh,sq_nonneg (sweep P (before p u) Q t - 2*interim P p Q t u +
    sweep P (after p u) Q t)]

end Cell
end AlternatingHeight.Point
