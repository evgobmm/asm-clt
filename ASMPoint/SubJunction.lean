module

public import ASMPoint.SubLink

/-! Every positive link of the finite test admits an internal junction, even when its two rows belong to a commuting square. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L : ℕ} {V : ASM n} {e f : Rises V}

theorem capacity_junction (h : capacity L e f ≠ 0) : Junction (origin e) L e f := by
  have hb := lt_of_le_of_ne (capacity_nn ..) h.symm
  have hp := pair_of_capacity hb
  rw [capacity,ite_eq_left hp] at hb
  have hn : e ≠ f := by
    intro he
    rw [innerLink,ite_eq_left he] at hb
    exact lt_irrefl _ hb
  rw [innerLink,ite_eq_right hn] at hb
  have hu := (lt_max_iff.mp hb).resolve_left (lt_irrefl _)
  refine ⟨hp.2,?_⟩
  by_cases hd : ∃ i ∈ smallDiagrams (origin e) L, (rates V).update e f i ≠ 0
  · obtain ⟨i,hi,hd⟩ := hd
    have hx : (rates V).z i e ≠ 0 := fun he => hd (by simp [Rank.update,he])
    have hy : (rates V).z i f ≠ 0 := fun hf => hd (by simp [Rank.update,hf])
    exact ⟨i.x,(mem_filter.mp hi).2.1,lower_move hx,lower_move hy⟩
  have hz : ∑ i ∈ smallDiagrams (origin e) L, (rates V).update e f i = 0 :=
    sum_eq_zero fun i hi => by_contra fun hh => hd ⟨i,hi,hh⟩
  have ht : e.hi = f.lo ∨ e.lo = f.hi := by
    by_contra! g
    rw [net,Rank.incidence,ite_eq_right g.1,ite_eq_right g.2,hz,
      sub_zero,zero_sub,sub_neg_eq_add,add_zero] at hu
    have hm := (rates V).graph.mult_pos e
    have hk := (rates V).graph.mult_pos f
    exact (neg_nonpos.mpr (by split_ifs <;> positivity)).not_gt hu
  rcases ht with h'|h'
  · exact ⟨f.lo,hp.2.1,.inr (.inl (h' ▸ e.chain)),.inl rfl⟩
  exact ⟨e.lo,core_origin (origin e) L,.inl rfl,.inr (.inl (h'.symm ▸ f.chain))⟩

end AlternatingHeight.Point.Cell.Sublinear
