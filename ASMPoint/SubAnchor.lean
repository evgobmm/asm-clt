module

public import ASMPoint.SubConditional
public import ASMPoint.SiteLoad
public import ASMPoint.Primitive

/-! Grouping active anchors by the position of their root. The moments needed below are bounded by the corresponding moments of all rises through that position. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n R : ℕ} {V : ASM n} {X : Frame V} {e : Rises V} {p t : Lattice}

theorem cover_active (X : Frame V) (R : ℕ) (f : Lattice → Rises V → ℝ)
    (hf : ∀ t e, 0 ≤ f t e) :
    ∑ e ∈ active X R, f (root e - X.1) e ≤
      ∑ t ∈ Sweep.square 0 R, ∑ e ∈ atRoot X.2 (X.1+t), f t e := by
  let family := fun t => atRoot X.2 (X.1+t)
  have cover : active X R ⊆ (Sweep.square 0 R).biUnion family := by
    intro e he
    obtain ⟨hl,hm,_⟩ := mem_active.mp he
    refine mem_biUnion.mpr ⟨root e-X.1,by simpa [radius] using hm,?_⟩
    exact mem_atRoot.mpr ⟨hl,(add_sub_cancel ..).symm⟩
  have dis : (↑(Sweep.square 0 R) : Set Lattice).PairwiseDisjoint family := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun e hi hj => hij (add_left_cancel
      ((mem_atRoot.mp hi).2.symm.trans (mem_atRoot.mp hj).2))
  apply (sum_le_sum_of_subset_of_nonneg cover (fun e _ _ => hf _ e)).trans_eq
  rw [sum_biUnion dis]
  refine sum_congr rfl fun t _ => sum_congr rfl fun e he => ?_
  rw [(mem_atRoot.mp he).2,add_sub_cancel_left]

def pile (X : Frame V) (t : Lattice) (j : ℕ) :=
  ∑ e ∈ atRoot X.2 (X.1+t), (net V).mass e * (net V).len e ^ j

theorem pile_nn (X : Frame V) (t : Lattice) (j : ℕ) : 0 ≤ pile X t j :=
  sum_nonneg fun e _ => mul_nonneg (mass_nn e) (pow_nonneg ((net V).len_pos _).le _)

theorem pile_le (X : Frame V) (t : Lattice) (j : ℕ) :
    pile X t j ≤ out (fun e => (net V).len e ^ (j+1) * occupied (X.1+t) e) X.2 := by
  have hs : atRoot X.2 (X.1+t) ⊆ Edge.through X.2 (X.1+t) := by
    intro e he
    obtain ⟨hl,hp⟩ := mem_atRoot.mp he
    exact Edge.mem_through.mpr ⟨.inl hl,hp ▸ rooted e⟩
  rw [site_out]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => ?_))
  · apply sum_le_sum
    intro e he
    rw [ite_eq_left (mem_atRoot.mp he).1,Network.mass,pow_succ',mul_assoc]
  split
  · exact mul_nonneg ((net V).mult_pos _).le (pow_nonneg ((net V).len_pos _).le _)
  exact le_rfl

theorem pile_moment {A : ℕ} {C c : ℝ} (hp : Edge.RunTail (sites n) V (p+t) A C c)
    (j m : ℕ) :
    (𝔼 x : States V, pile (p,x) t j ^ m) ≤
      4^m * (8^m * Edge.budgetCost A ((2+(j+1))*m) C c) :=
  (expect_le_expect fun x _ => pow_le_pow_left₀ (pile_nn (p,x) t j) (pile_le ..) m).trans
    (site_power hp (j+1) m)

variable {W : Background} {z : Plane} {k : ℕ} {α : Fin k → Weights}

theorem nearby_runs (hz : z ∈ liquid) (ha : ∀ i, Medium.Weight z (α i)) (W : Background) :
    ∃ A C c, 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ t : Lattice, ∀ᶠ n in atTop,
      ∀ p, sigma α n p ≠ 0 → Edge.RunTail (sites n) (W n) (p+t) A C c := by
  obtain ⟨ρ,hρ,A,C,c,hA,hC,hc,h⟩ := (SmoothGrid.liquid_regular hz).runs
  refine ⟨A,C,c,hA,hC,hc,fun t => ?_⟩
  obtain ⟨V,hV,hg⟩ := Medium.neighborhood_add (Metric.ball_mem_nhds z hρ) (rad t)
  filter_upwards [focus_sigma ha hV,hg,h] with n hn he hr p hp
  exact hr (p+t) (he p (hn p hp) _ (by rw [radius,add_sub_cancel_left])) (W n)

end AlternatingHeight.Point.Cell.Sublinear
