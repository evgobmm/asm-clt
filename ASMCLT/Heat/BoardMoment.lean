module

public import ASMCLT.Heat.Contact
public import ASMCLT.Heat.Drift

@[expose] public section

/-! Bijection of distant incidences across a move. -/

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {e f g : Edge (Board S W)} {i j : Bool}

local notation "Mark" => Edge (Board S W)

namespace Edge

variable {far : Edge (Board S W) → Edge (Board S W) → Prop}

private theorem copy_sum {T : Type} {A B : Finset T}
    (M : T → T → Prop) (F : T → ℝ)
    (ab : ∀ f ∈ A, ∃ g ∈ B, M f g) (ba : ∀ g ∈ B, ∃ f ∈ A, M f g)
    (uniqA : ∀ f ∈ A, ∀ g ∈ A, ∀ k, M f k → M g k → f = g)
    (uniqB : ∀ f ∈ B, ∀ g ∈ B, ∀ k, M k f → M k g → f = g)
    (same : ∀ f ∈ A, ∀ g ∈ B, M f g → F f = F g) :
    ∑ f ∈ A, F f = ∑ f ∈ B, F f := by
  choose t hB hM using ab
  refine sum_bij t hB ?_ ?_ (fun f hf => same f hf _ (hB f hf) (hM f hf))
  · intro f hf g hg he
    exact uniqA _ hf _ hg _ (hM f hf) (he.symm ▸ hM g hg)
  intro g hg
  obtain ⟨f,hf,k⟩ := ba g hg
  exact ⟨f,hf,uniqB _ (hB f hf) _ hg f (hM f hf) k⟩

private theorem Separation.copy_into (a : Separation far) (e : Mark) (i j : Bool)
    (f : Mark) (hf : f ∈ sideSet far e i j) :
    ∃ g : Mark, g ∈ sideSet far e (!i) j ∧ f.SameMark g := by
  obtain ⟨ha,hb⟩ := sideSet_iff.mp hf
  obtain ⟨g,hg,hm⟩ := (a.safe ha).copy hb
  exact ⟨g,sideSet_iff.mpr ⟨a.stable hm ha,hg⟩,hm⟩

theorem Separation.sum_sides (a : Separation far) (e : Mark) (j : Bool)
    (F : Mark → ℝ) (hF : Transported far F) :
    (sideSet far e true j).sum F = (sideSet far e false j).sum F := by
  refine copy_sum SameMark F (a.copy_into e true j) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨f,hf,hm⟩ := a.copy_into e false j g hg
    exact ⟨f,hf,hm.symm⟩
  · intro f hf g hg k h h'
    exact eq_of_support ((sideSet_iff.mp hf).2.symm.trans (sideSet_iff.mp hg).2)
      (h.trans h'.symm).support
  · intro f hf g hg k h h'
    exact eq_of_support ((sideSet_iff.mp hf).2.symm.trans (sideSet_iff.mp hg).2)
      (h.symm.trans h').support
  intro f hf g hg h
  obtain ⟨ha,hb⟩ := sideSet_iff.mp hf
  exact hF ha hb (sideSet_iff.mp hg).2 h

theorem Separation.copies (a : Separation far) (R : Rank (Board S W)) :
    Transported far R.graph.mult := by
  intro e f g j h hc hr hm
  obtain ⟨m,k,q⟩ := (a.safe h).square hc
  have he : k = g :=
    eq_of_support (q.row.symm.trans hr) (q.vert.symm.trans hm).support
  exact (q.transpose.same_rank R).2.trans (congrArg R.graph.mult he)

private theorem split_inc (far : Mark → Mark → Prop) (R : Rank (Board S W))
    (e : Mark) (i : Bool) (b : Mark → ℝ) :
    (∑ f : Mark, if far e f then R.graph.inc (e.side i) f * (b f - b e) else 0) =
    (sideSet far e i true).sum (fun f => R.graph.mult f * (b f - b e)) -
    (sideSet far e i false).sum (fun f => R.graph.mult f * (b f - b e)) := by
  simp only [sideSet,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hf : far e f
  · simp only [Network.inc,Rank.graph,hf,true_and,ite_true,side_true,side_false]
    have c : (e.side i = f.hi) ↔ (f.hi = e.side i) := eq_comm
    have d : (e.side i = f.lo) ↔ (f.lo = e.side i) := eq_comm
    by_cases u : f.hi = e.side i <;> by_cases v : f.lo = e.side i <;> simp [c,d,u,v]
  simp [hf]

private theorem Separation.copies_weight (a : Separation far) (R : Rank (Board S W))
    {b : Mark → ℝ} (hb : Transported far b) (c : ℝ) :
    Transported far (fun f : Mark => R.graph.mult f * (b f - c)) := by
  intro q f g j hq hc hd hf
  exact congrArg₂ (· * ·) (a.copies R hq hc hd hf) (congrArg (· - c) (hb hq hc hd hf))

theorem Separation.cancel (a : Separation far) (R : Rank (Board S W))
    {b : Mark → ℝ} (hb : Transported far b) : R.graph.FarCancel far b := by
  refine ⟨a.symm,?_⟩
  intro e
  have hF := a.copies_weight R hb (b e)
  have ha := a.sum_sides e true _ hF
  have hc := a.sum_sides e false _ hF
  exact (split_inc far R e true b).trans
    ((congrArg₂ (· - ·) ha hc).trans (split_inc far R e false b).symm)

theorem SameMark.linear (h : SameMark e f) (b : Lattice → ℝ) :
    (Board.rank S W).graph.d (Board.linear b) e =
    (Board.rank S W).graph.d (Board.linear b) f := by
  obtain ⟨p,d,l,he⟩ := e.chain.straight
  have hf := (h p d l).mp he
  rw [Rank.d_eq,Rank.d_eq,he.linear_sub,hf.linear_sub,he.dist,hf.dist]

theorem Separation.linear_transport (a : Separation far) (R : Rank (Board S W))
    (b : Lattice → ℝ) : Transported far (R.graph.d (Board.linear b)) := by
  intro e f g j h hc hr hm
  obtain ⟨m,k,q⟩ := (a.safe h).square hc
  have he : k = g :=
    eq_of_support (q.row.symm.trans hr) (q.vert.symm.trans hm).support
  obtain ⟨p,d,l,hf⟩ := f.chain.straight
  have hg := (hm p d l).mp hf
  have hl : R.dist f.lo f.hi = R.dist g.lo g.hi :=
    (q.transpose.same_rank R).1.trans (congrArg R.graph.len he)
  rw [Rank.d_eq,Rank.d_eq,hf.linear_sub,hg.linear_sub,hl]

theorem Separation.linear_cancel (a : Separation far) (R : Rank (Board S W))
    (b : Lattice → ℝ) : R.graph.FarCancel far (R.graph.d (Board.linear b)) :=
  a.cancel R (a.linear_transport R b)

end Edge

theorem Rank.unitJump_eq {V : Type} [DistribLattice V] [Fintype V]
    (R : Rank V) (e : Edge V) :
    R.graph.unitJump e = R.graph.lap R.val e.hi - R.graph.lap R.val e.lo := by
  unfold Network.lap
  rw [show R.graph.d R.val = fun _ => 1 from funext R.d_val]
  rfl

namespace Board

theorem unitJump_drift (e : Mark) :
    (rank S W).graph.unitJump e =
      (∑ T ∈ Reflection.rules, flatDrift (T.lower e.lo e.hi) (T.upper e.lo e.hi)) / 2 := by
  rw [Rank.unitJump_eq,drift e.lt.le]

theorem mix_unitJump (T : Reflection) {ε : ℝ} (hε : 0 < ε) (e : Mark) :
    (mixRank S W T.allowed hε).graph.unitJump e = ε * (rank S W).graph.unitJump e +
      flatDrift (T.lower e.lo e.hi) (T.upper e.lo e.hi) := by
  rw [Rank.unitJump_eq,Rank.unitJump_eq]
  exact mix_drift e.lt.le hε (fun _ _ => Iff.rfl)

end Board
end AlternatingHeight.Heat
