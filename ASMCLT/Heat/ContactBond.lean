module

public import ASMCLT.Heat.ParallelArms

@[expose] public section

/-! A slot contact crosses two prescribed adjacent levels. A reflection reversing
the board order also reverses their order of crossing. -/

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Reflection

open Moves Contour

variable (R : Reflection) {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {e f : Edge (Board S W)} {p d : Lattice} {u v : FlatSlot n}

theorem slot_admits (he : (R.edge S W e).lo.val = u.lo)
    (he' : (R.edge S W e).hi.val = u.hi) : Board.Admits R.allowed e.lo e.hi := by
  apply (Board.admits_iff_flat (R := R) (fun _ _ => Iff.rfl) e).mpr
  refine ⟨u.start,u.finish,?_⟩
  rw [he,he']
  exact u.link

private theorem contact_bond (hp : p ∈ Moves.box n) (hq : p+d ∈ Moves.box n)
    (hd : d = ex ∨ d = ey)
    (hm : (R.edge S W e).hi.val = (R.edge S W f).lo.val)
    (hs : signed (R.edge S W e).lo.val p + 3 ≤ signed (R.edge S W f).hi.val (p+d)) :
    (e.hi = f.lo ∧ Contact R.allowed e.lo f.hi) ∨
      (f.hi = e.lo ∧ Contact R.allowed f.lo e.hi) := by
  have hu := R.dir_unit (hd.imp_right (fun h => Or.inl h))
  have hn : ¬ R.allowed (R.dir d) := by
    rw [allowed,dir_dir]
    rcases hd with rfl|rfl <;> norm_num [ex,ey]
  have h := Board.ext hm
  have a := R.signed_asm (R.edge S W e).lo.val hp
  have b := R.signed_asm (R.edge S W f).hi.val hq
  cases hr : R.neg <;>
    simp only [edge_hi,edge_lo,upper,lower,hr,Bool.false_eq_true,ite_true,ite_false,
      (R.board S W).injective.eq_iff] at h <;>
    simp only [edge_hi,edge_lo,upper,lower,hr,Bool.false_eq_true,ite_true,ite_false,
      board_val,asm_asm] at a b hs
  · have he : R.site n p + R.dir d = R.site n (p+d) := by simp [R.site_add,dir,hr]
    refine .inl ⟨h,R.site n p,R.site_box.mpr hp,R.dir d,hu,?_,hn,?_⟩
    · rw [he]; exact R.site_box.mpr hq
    rw [he]
    omega
  have he : R.site n (p+d) + R.dir d = R.site n p := by simp [R.site_add,dir,hr]
  refine .inr ⟨h.symm,R.site n (p+d),R.site_box.mpr hq,R.dir d,hu,?_,hn,?_⟩
  · rw [he]; exact R.site_box.mpr hp
  rw [he]
  omega

theorem south_contact
    (he : (R.edge S W e).lo.val = u.lo) (he' : (R.edge S W e).hi.val = u.hi)
    (hf : (R.edge S W f).lo.val = v.lo) (hf' : (R.edge S W f).hi.val = v.hi)
    (hb : v.hi = u.lo) (hy : v.finish = u.pos-ex) :
    ((e.hi = f.lo ∧ Contact R.allowed e.lo f.hi) ∨
      (f.hi = e.lo ∧ Contact R.allowed f.lo e.hi)) ∧
      Board.Admits R.allowed e.lo e.hi ∧ Board.Admits R.allowed f.lo f.hi := by
  refine ⟨Or.symm ?_,R.slot_admits he he',R.slot_admits hf hf'⟩
  apply R.contact_bond (p := u.pos-ex) (d := ex) (neighbors u.site).1
    (by rw [sub_add_cancel]; exact Moves.subset u.site) (.inl rfl)
    (hf'.trans (hb.trans he.symm))
  have h := v.link.change _ (Moves.subset v.link.down.1)
  rw [ite_eq_left v.finish_mem,hb,hy,u.back.1] at h
  rw [hf,he',sub_add_cancel]
  have := u.raised
  simp only [signed,ex,Prod.fst_sub,Prod.snd_sub] at h ⊢
  omega

theorem west_contact
    (he : (R.edge S W e).lo.val = u.lo) (he' : (R.edge S W e).hi.val = u.hi)
    (hf : (R.edge S W f).lo.val = v.lo) (hf' : (R.edge S W f).hi.val = v.hi)
    (hb : v.lo = u.hi) (hx : v.start = u.pos+ey) :
    ((e.hi = f.lo ∧ Contact R.allowed e.lo f.hi) ∨
      (f.hi = e.lo ∧ Contact R.allowed f.lo e.hi)) ∧
      Board.Admits R.allowed e.lo e.hi ∧ Board.Admits R.allowed f.lo f.hi := by
  refine ⟨?_,R.slot_admits he he',R.slot_admits hf hf'⟩
  apply R.contact_bond (p := u.pos) (d := ey) (Moves.subset u.site) (neighbors u.site).2.2.2
    (.inr rfl) (he'.trans (hb.symm.trans hf.symm))
  have h := v.link.change _ (Moves.subset v.link.up.1)
  rw [v.link.same,ite_eq_left v.start_mem,hb,hx,u.front.2] at h
  rw [he,hf']
  have := u.raised
  simp only [signed,ey,Prod.fst_add,Prod.snd_add] at h ⊢
  omega

end AlternatingHeight.Heat.Reflection
