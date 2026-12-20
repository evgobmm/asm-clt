module

public import ASMPoint.Transplant

/-! The translation of a marked interval preserves its support, length and rate. -/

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
  {g : Rises U}

def Inside (X : Frame W) (r : ℕ) (e : Rises W) :=
  Core X r e.lo ∧ Core X r e.hi

structure Twin (X : Frame W) (Y : Frame V) (e : Rises W) (f : Rises V) : Prop where
  lo : Copy X Y e.lo f.lo
  hi : Copy X Y e.hi f.hi

theorem Copy.symm (h : Copy X Y a a') : Copy Y X a' a := Eq.symm h

theorem Copy.trans {u : States U} (h : Copy X Y a a') (j : Copy Y Z a' u) :
    Copy X Z a u := Eq.trans h j

theorem Twin.symm (h : Twin X Y e e') : Twin Y X e' e := ⟨h.lo.symm,h.hi.symm⟩
theorem Twin.trans (h : Twin X Y e e') (j : Twin Y Z e' g) : Twin X Z e g :=
  ⟨h.lo.trans j.lo,h.hi.trans j.hi⟩

theorem Twin.eq (h : Twin X Y e e') (j : Twin X Y f f') : e = f ↔ e' = f' :=
  ⟨fun ef => Edge.ext ((h.lo.eq j.lo).mp (congrArg Edge.lo ef))
      ((h.hi.eq j.hi).mp (congrArg Edge.hi ef)),
    fun ef => Edge.ext ((h.lo.eq j.lo).mpr (congrArg Edge.lo ef))
      ((h.hi.eq j.hi).mpr (congrArg Edge.hi ef))⟩

theorem Twin.inside (h : Twin X Y e e') : Inside X r e ↔ Inside Y r e' :=
  and_congr h.lo.core h.hi.core

theorem Match.rise (h : Match r X Y) (he : Inside X r e) :
    ∃ e', Twin X Y e e' := by
  obtain ⟨a',ha⟩ := h.exists_copy he.1
  obtain ⟨b',hb⟩ := h.exists_copy he.2
  exact ⟨Edge.mk ((ha.chain hb h he.1 he.2).mp e.chain), ha,hb⟩

theorem rise_diff (X : Frame W) (e : Rises W) (p : Lattice) :
    diff X e.hi p - diff X e.lo p = if X.1+p ∈ e.support then 1 else 0 := by
  unfold diff
  by_cases hb : X.1+p ∈ Moves.box n
  · rw [ite_eq_left hb,ite_eq_left hb,e.change hb]
    omega
  rw [ite_eq_right hb,ite_eq_right hb,ite_eq_right (mt (fun h => Moves.subset (e.support_site h)) hb),
    sub_zero]

theorem Twin.mem (h : Twin X Y e e') (p : Lattice) :
    X.1+p ∈ e.support ↔ Y.1+p ∈ e'.support := by
  have hh := rise_diff X e p
  rw [show diff X _ = _ from h.lo,show diff X _ = _ from h.hi,rise_diff] at hh
  split at hh <;> split at hh <;> simp_all

theorem Twin.length (h : Twin X Y e e') : #e.support = #e'.support := by
  have hi : Function.Injective (fun p => Y.1+(p-X.1)) :=
    (add_right_injective _).comp (fun _ _ h => sub_left_inj.mp h)
  have eq : e.support.image (fun p => Y.1+(p-X.1)) = e'.support := by
    ext p
    rw [mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (h.mem _).mp (by simpa)
    exact fun hp => ⟨X.1+(p-Y.1),(h.mem _).mpr (by simpa),by abel⟩
  rw [← eq,card_image_of_injective _ hi]

theorem Twin.len (h : Twin X Y e e') : (net W).len e = (net V).len e' := by
  rw [(Edge.bulk_four W).len,(Edge.bulk_four V).len,h.length]

theorem Twin.mult (h : Twin X Y e e') : (net W).mult e = (net V).mult e' := by
  change (if (net W).len e ≤ 1 then 2 else 1 : ℝ) = (if (net V).len e' ≤ 1 then 2 else 1)
  rw [h.len]

theorem Copy.resistance (h : Copy X Y a a') (j : Copy X Y b b') (hc : ChainBetween a b)
    (hc' : ChainBetween a' b') : (rates W).r a b = (rates V).r a' b' := by
  have hf : Twin X Y (Edge.mk hc) (Edge.mk hc') := ⟨h,j⟩
  exact congrArg₂ (· / ·) hf.len hf.mult

theorem core_step (he : e.support ⊆ Sweep.square X.1 r) :
    Core X r e.lo ↔ Core X r e.hi := by
  have h : Fixed (Sweep.square X.1 r) e.lo.val e.hi.val :=
    fun p hp hn => (e.outside hp (mt (@he p) hn)).symm
  exact ⟨fun hx => Fixed.trans hx h,fun hx => Fixed.trans hx h.symm⟩

theorem Inside.support (h : Inside X r e) : e.support ⊆ Sweep.square X.1 r := by
  intro p hp
  by_contra hn
  have hh := rise_diff X e (p-X.1)
  have ht : p-X.1 ∉ Sweep.square 0 r := by simpa [Sweep.mem_square] using hn
  rw [add_sub_cancel,ite_eq_left hp,core_iff.mp h.1 _ ht,core_iff.mp h.2 _ ht] at hh
  omega

end Cell
end AlternatingHeight.Point
