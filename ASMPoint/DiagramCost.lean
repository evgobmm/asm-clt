module

public import ASMPoint.Diamonds

/-! Translation preserves the quadratic correction attached to each ordered or unordered diagram. -/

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

theorem Copy.resist_le (h : Copy X Y a a') (j : Copy X Y b b')
    (hm : Match r X Y) (ha : Core X r a) (hb : Core X r b) (g : a = b ∨ ChainBetween a b) :
    (rates W).r a b = (rates V).r a' b' := by
  rcases g with g|g
  · rw [g,(h.eq j).mp g,Rank.r_self,Rank.r_self]
  exact h.resistance j g ((h.chain j hm ha hb).mp g)

theorem Copy.pass (ha : Copy X Y a a') (hb : Copy X Y b b') (hc : Copy X Y c c')
    (he : Twin X Y e e') :
    (rates W).pass a b c e = (rates V).pass a' b' c' e' := by
  unfold Rank.pass Across
  simp only [he.lo.eq ha,he.lo.eq hb,he.hi.eq hb,he.hi.eq hc,he.len]
  congr 1

theorem Parallel.cost (h : Parallel X Y i i') (hm : Match r X Y) (hi : Enclosed X r i)
    (he : Twin X Y e e') (hf : Twin X Y f f') :
    (rates W).update e f i = (rates V).update e' f' i' := by
  have hw : (i.x = i.w ∨ ChainBetween i.x i.w) ∧ ChainBetween i.w i.y := by
    rcases i.other with ⟨ha,hb⟩|g
    · rw [ha]; exact ⟨Or.inl rfl,hb⟩
    exact ⟨Or.inr g.1,g.2⟩
  have terms {p} (hp : Copy X Y i.v p) :
      (rates W).r i.x i.v * (rates W).r i.v i.y =
      (rates V).r i'.x p * (rates V).r p i'.y :=
    congrArg₂ (· * ·) (h.x.resist_le hp hm hi.1 hi.left (Or.inr i.path.1))
      (hp.resist_le h.y hm hi.left hi.2 (Or.inr i.path.2))
  have other {p} (hp : Copy X Y i.w p) :
      (rates W).r i.x i.w * (rates W).r i.w i.y =
      (rates V).r i'.x p * (rates V).r p i'.y :=
    congrArg₂ (· * ·) (h.x.resist_le hp hm hi.1 hi.right hw.1)
      (hp.resist_le h.y hm hi.right hi.2 (Or.inr hw.2))
  have denom : (rates W).coeff i = (rates V).coeff i' := by
    apply congrArg Inv.inv
    rcases h.middles with ⟨hv,hk⟩|⟨hv,hk⟩
    · exact congrArg₂ max (terms hv) (other hk)
    exact (congrArg₂ max (terms hv) (other hk)).trans (max_comm _ _)
  rcases h.middles with ⟨hv,hk⟩|⟨hv,hk⟩
  · have push {e e'} (s : Twin X Y e e') : (rates W).z i e = (rates V).z i' e' :=
      congrArg₂ (· - ·) (h.x.pass hv h.y s) (h.x.pass hk h.y s)
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) denom (push he)) (push hf)
  have push {e e'} (s : Twin X Y e e') : (rates W).z i e = - (rates V).z i' e' :=
    (congrArg₂ (· - ·) (h.x.pass hv h.y s) (h.x.pass hk h.y s)).trans (neg_sub _ _).symm
  have pair (a b c : ℝ) : a * (-b) * (-c) = a*b*c := by ring
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) denom (push he)) (push hf)).trans (pair _ _ _)

def smallDiagrams (X : Frame W) (r : ℕ) :=
  univ.filter (Enclosed X r)

theorem Match.cost (h : Match r X Y) (he : Twin X Y e e') (hf : Twin X Y f f') :
    ∑ i ∈ smallDiagrams X r, (rates W).update e f i =
    ∑ j ∈ smallDiagrams Y r, (rates V).update e' f' j := by
  have mem {n : ℕ} {W : ASM n} (X : Frame W) (i : Diagram (States W)) :
      i ∈ smallDiagrams X r ↔ Enclosed X r i := by simp [smallDiagrams]
  have ch (i) (hi : i ∈ smallDiagrams X r) := h.diamond ((mem _ _).mp hi)
  apply sum_bij (fun i hi => (ch i hi).choose)
  · exact fun i hi => (mem _ _).mpr ((ch i hi).choose_spec.enclosed.mp ((mem _ _).mp hi))
  · intro i hi j hj heq
    have g := (ch i hi).choose_spec
    rw [heq] at g
    exact g.symm.unique (ch j hj).choose_spec.symm
  · intro j hj
    obtain ⟨i,g⟩ := h.symm.diamond ((mem _ _).mp hj)
    have hi := (mem _ _).mpr (g.enclosed.mp ((mem _ _).mp hj))
    exact ⟨i,hi,(ch i hi).choose_spec.unique g.symm⟩
  exact fun i hi => (ch i hi).choose_spec.cost h ((mem _ _).mp hi) he hf

end Cell
end AlternatingHeight.Point
