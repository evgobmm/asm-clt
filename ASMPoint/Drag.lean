module

public import ASMPoint.Anchors

/-! An internal move transports many anchors, but charges each transported link at most once. -/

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

def within (X : Frame W) (r : ℕ) :=
  univ.filter fun u : Rises W => u.lo = X.2 ∧ u.support ⊆ Sweep.square X.1 r

theorem mem_within : u ∈ within X r ↔ u.lo = X.2 ∧ u.support ⊆ Sweep.square X.1 r :=
  mem_filter.trans (and_iff_right (mem_univ u))

theorem in_within (h : u ∈ within X r) : Inside X r u := by
  obtain ⟨he,hs⟩ := mem_within.mp h
  have hl : Core X r u.lo := by rw [he]; exact core_origin X r
  exact ⟨hl,(core_step hs).mp hl⟩

theorem before_eq (h : u ∈ within X r) : before X.1 u = X :=
  Prod.ext rfl (mem_within.mp h).1

theorem carried_inside (hr : 2*R ≤ r) (hu : u ∈ within X r)
    (he : e ∈ low X.1 R u) : Inside X r (up u e) := by
  have ha := active_inside hr (mem_low.mp he).1
  rw [before_eq hu] at ha
  have hc := up_lift he
  have hl : Core X r (up u e).lo := by rw [hc.high]; exact (in_within hu).2
  have hs := ha.support
  rw [hc.same] at hs
  exact ⟨hl,(core_step hs).mp hl⟩

/-- A partial injection suffices to charge a positive sum. -/
theorem sum_charge {ι κ : Type} {S : Finset ι} {T : Finset κ} {F : ι → ℝ} {G : κ → ℝ}
    (f : ι → κ) (hf : ∀ i ∈ S, f i ∈ T)
    (hi : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j)
    (hle : ∀ i ∈ S, F i ≤ G (f i)) (hg : ∀ j ∈ T, 0 ≤ G j) :
    ∑ i ∈ S, F i ≤ ∑ j ∈ T, G j := by
  refine (sum_le_sum hle).trans ?_
  rw [← sum_image (f:=G) (show Set.InjOn f (↑S) from fun i a j b => hi i a j b)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (fun j a _ => hg j a)

theorem carries_bound (hr : 2*R ≤ r) (X : Frame W) (Q : Labels W) (e : Rises W) :
    ∑ u ∈ (within X r).filter (fun u => e ∈ low X.1 R u),
      (net W).mass e * (Q e - Q (up u e))^2 / (net W).len u ≤
    ∑ f ∈ room X r, innerLink X r e f * (Q e - Q f)^2 := by
  refine sum_charge (fun u => up u e) (fun u hu => mem_room.mpr
    (carried_inside hr (mem_filter.mp hu).1 (mem_filter.mp hu).2)) ?_ ?_
    (fun f _ => mul_nonneg (inner_nonneg ..) (sq_nonneg _))
  · intro u hu v hv h
    have hc := up_lift (mem_filter.mp hu).2
    rw [h] at hc
    exact hc.edge (up_lift (mem_filter.mp hv).2)
  intro u hu
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  have he := active_inside hr (mem_low.mp hb).1
  rw [before_eq ha] at he
  have hc := up_lift hb
  rw [hc.remote.inner he (carried_inside hr ha hb),hc.rate,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (mass_nn e)
      ((Edge.bulk_four W).lower _)) ((net W).len_pos u).le) (sq_nonneg _)

end Cell
end AlternatingHeight.Point
