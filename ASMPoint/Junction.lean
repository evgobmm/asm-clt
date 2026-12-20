module

public import ASMPoint.Shield

/-! The two lower configurations of an interacting pair can be reconciled by at most one move each, or the link is the opposite side of a commuting square. -/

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
  {i j : Diagram (States W)} {i' j' : Diagram (States V)}

def One (a b : States W) := a = b ∨ ChainBetween a b ∨ ChainBetween b a

theorem One.symm (h : One a b) : One b a :=
  h.imp Eq.symm Or.symm

theorem lower_move (he : (rates W).z i e ≠ 0) : One e.lo i.x := by
  rcases alternatives he with ⟨a,_⟩|⟨u,h|h⟩
  · exact .inl a
  · exact .inl h.2.1.symm
  exact .inr (.inr (by rw [h.2.1,←h.1]; exact u.chain))

def Junction (X : Frame W) (r : ℕ) (e f : Rises W) :=
  Inside X r f ∧ ∃ a, Core X r a ∧ One e.lo a ∧ One f.lo a

theorem junction (he : Shield X r e) (hb : 0 < bond e f) :
    Junction X r e f ∨ Remote e f := by
  have hn : e ≠ f := by
    intro h
    subst f
    simp [bond,Network.link] at hb
  have hs := he.range _ hb
  by_cases h : ∃ i, (rates W).update e f i ≠ 0
  · obtain ⟨i,h⟩ := h
    rcases he.control hn hs h with hc|hh
    · have hx : (rates W).z i e ≠ 0 := fun he => h (by simp [Rank.update,he])
      have hy : (rates W).z i f ≠ 0 := fun hf => h (by simp [Rank.update,hf])
      exact .inl ⟨diagram_inside hc hy,i.x,hc.1,lower_move hx,lower_move hy⟩
    exact .inr hh.1
  have hz : ∑ i, (rates W).update e f i = 0 :=
    sum_eq_zero fun i _ => by_contra fun hh => h ⟨i,hh⟩
  have ht : e.hi = f.lo ∨ e.lo = f.hi := by
    by_contra! g
    rw [bond,Network.link,ite_eq_right hn,Network.M,Rank.incidence,ite_eq_right g.1,
      ite_eq_right g.2] at hb
    change 0 < - (_ + ∑ i,(rates W).update e f i) at hb
    rw [hz,sub_zero,zero_sub,sub_neg_eq_add,add_zero] at hb
    have hm := (net W).mult_pos e
    have hk := (net W).mult_pos f
    exact (neg_nonpos.mpr (by split_ifs <;> positivity)).not_gt hb
  left
  rcases ht with h|h
  · have hc : Core X r f.lo := h ▸ he.inside.2
    exact ⟨⟨hc,(core_step hs).mp hc⟩,f.lo,hc,.inr (.inl (h ▸ e.chain)),.inl rfl⟩
  have hc : Core X r f.hi := h ▸ he.inside.1
  exact ⟨⟨(core_step hs).mpr hc,hc⟩,e.lo,he.inside.1,.inl rfl,.inr (.inl (h.symm ▸ f.chain))⟩

end Cell
end AlternatingHeight.Point
