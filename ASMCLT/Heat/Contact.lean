module

public import ASMCLT.Heat.RunMomentLength

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! Each correction is indexed by a pair of paths with a common boundary.
The ordering of the two middles merely removes double counting. -/

variable {V : Type} [DistribLattice V] [Fintype V]

structure Diagram (V : Type) [DistribLattice V] [Fintype V] where
  x : V
  v : V
  y : V
  w : V
  valid : ChainPartner x v y w
  sorted : w = x ∨ Fintype.equivFin V v < Fintype.equivFin V w

namespace Diagram

variable {x v y w : V} (i : Diagram V)

@[ext] theorem ext {i j : Diagram V} (hx : i.x = j.x) (hv : i.v = j.v)
    (hy : i.y = j.y) (hw : i.w = j.w) : i = j := by
  cases i; cases j; congr

instance : Fintype (Diagram V) :=
  Fintype.ofInjective (fun i : Diagram V => (i.x,i.v,i.y,i.w)) (by
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact ext h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem path : ChainPath i.x i.v i.y :=
  i.valid.elim (·.1) (·.1)

theorem other : (i.w = i.x ∧ ChainBetween i.x i.y) ∨ ChainPath i.x i.w i.y :=
  i.valid.elim (fun h => Or.inl h.2.symm) (fun h => Or.inr h.2.1)

theorem ne : i.v ≠ i.w :=
  i.valid.elim (fun h => h.2.2.symm ▸ h.1.1.1.ne.symm) (·.ne)

def Has (i : Diagram V) (x v y : V) :=
  i.x = x ∧ i.y = y ∧ (i.v = v ∨ i.w = v)

theorem reverse (h : i.w ≠ i.x) : ChainPartner i.x i.w i.y i.v :=
  Or.inr ((i.valid.resolve_left (fun k => h k.2.2)).symm)

theorem ordered (h : i.w ≠ i.x) : Fintype.equivFin V i.v < Fintype.equivFin V i.w :=
  i.sorted.resolve_left h

def direct (h : ChainPath x v y) (k : ChainBetween x y) : Diagram V :=
  ⟨x,v,y,x,Or.inl ⟨h,k,rfl⟩,Or.inl rfl⟩

theorem diamond (h : ChainDiamond x v y w) :
    ∃ i : Diagram V, i.x = x ∧ i.y = y ∧
      ((i.v = v ∧ i.w = w) ∨ (i.v = w ∧ i.w = v)) := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne h.ne) with l|r
  · exact ⟨⟨x,v,y,w,Or.inr h,Or.inr l⟩,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨x,w,y,v,Or.inr h.symm,Or.inr r⟩,rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem unique {i j : Diagram V} (h : x < v) (a : i.Has x v y) (b : j.Has x v y) :
    i = j := by
  rcases a with ⟨rfl,rfl,hv⟩
  rcases b with ⟨hx,hy,hw⟩
  have hj := j.valid
  rw [hx,hy] at hj
  rcases hv with rfl | rfl <;> rcases hw with hw | hw
  · rw [hw] at hj
    exact ext hx.symm hw.symm hy.symm (i.valid.unique hj)
  · have k : j.w ≠ j.x := by rw [hx,hw]; exact h.ne.symm
    have e := j.reverse k
    rw [hx,hy,hw] at e
    have t := i.valid.unique e
    have l := j.ordered k
    rw [hw,← t] at l
    exact ((i.ordered (by rw [t, ← hx]; exact j.path.1.1.ne.symm)).not_ge l.le).elim
  · have e := i.reverse h.ne.symm
    rw [hw] at hj
    have t := e.unique hj
    have l := j.ordered (by rw [← t,hx]; exact i.path.1.1.ne.symm)
    rw [hw,← t] at l
    exact ((i.ordered h.ne.symm).not_ge l.le).elim
  · have e := j.reverse (by rw [hw,hx]; exact h.ne.symm)
    rw [hx,hy,hw] at e
    exact ext hx.symm ((i.reverse h.ne.symm).unique e) hy.symm hw.symm

end Diagram

def Across (x v y : V) (e : Edge V) : Prop :=
  (e.lo = x ∧ e.hi = v) ∨ (e.lo = v ∧ e.hi = y)

omit [Fintype V] in
theorem Across.exclusive {x v y w : V} {e : Edge V}
    (h : Across x v y e) (k : Across x w y e) (hv : ChainPath x v y) : v = w := by
  have h₁ := hv.1.1.ne
  have h₂ := hv.2.1.ne
  unfold Across at *
  grind

omit [Fintype V] in
theorem Across.pair {x v y : V} {e f : Edge V} (h : Across x v y e)
    (k : Across x v y f) (hne : e ≠ f) :
    (e.lo = x ∧ e.hi = v ∧ f.lo = v ∧ f.hi = y) ∨
    (f.lo = x ∧ f.hi = v ∧ e.lo = v ∧ e.hi = y) := by
  have h' : e.lo = f.lo → e.hi = f.hi → False := fun a b => hne (Edge.ext a b)
  unfold Across at *
  grind

namespace Rank

variable (R : Rank V) {x v y w : V}

def pass (x v y : V) (e : Edge V) : ℝ :=
  if Across x v y e then R.graph.len e else 0

def z (i : Diagram V) (e : Edge V) := R.pass i.x i.v i.y e - R.pass i.x i.w i.y e

def denom (i : Diagram V) :=
  max (R.r i.x i.v * R.r i.v i.y) (R.r i.x i.w * R.r i.w i.y)

def coeff (i : Diagram V) := (R.denom i)⁻¹

theorem denom_pos (i : Diagram V) : 0 < R.denom i :=
  lt_max_of_lt_left (mul_pos (R.r_pos i.path.1.1) (R.r_pos i.path.2.1))

theorem coeff_pos (i : Diagram V) : 0 < R.coeff i := inv_pos.mpr (R.denom_pos i)

theorem z_left {i : Diagram V} {e : Edge V} (h : Across i.x i.v i.y e) :
    R.z i e = R.graph.len e := by
  have h' : ¬ Across i.x i.w i.y e := fun k => i.ne (h.exclusive k i.path)
  simp [z,pass,h,h']

theorem z_right {i : Diagram V} {e : Edge V} (h : Across i.x i.w i.y e) :
    R.z i e = -R.graph.len e := by
  have h' : ¬ Across i.x i.v i.y e := fun k => i.ne (k.exclusive h i.path)
  simp [z,pass,h,h']

theorem z_trichotomy (i : Diagram V) (e : Edge V) :
    (Across i.x i.v i.y e ∧ R.z i e = R.graph.len e) ∨
    (Across i.x i.w i.y e ∧ R.z i e = -R.graph.len e) ∨ R.z i e = 0 := by
  by_cases h : Across i.x i.v i.y e
  · exact Or.inl ⟨h,R.z_left h⟩
  by_cases k : Across i.x i.w i.y e
  · exact Or.inr (Or.inl ⟨k,R.z_right k⟩)
  simp [z,pass,h,k]

private theorem leg_sum (F : V → ℝ) (x y : V) (h : x = y ∨ ChainBetween x y) :
    (∑ e : Edge V, if e.lo = x ∧ e.hi = y then F e.hi - F e.lo else 0) = F y - F x := by
  rcases h with rfl | h
  · rw [sub_self]
    exact sum_eq_zero fun e _ => ite_eq_right fun he => e.lt.ne (he.1.trans he.2.symm)
  rw [sum_eq_single (Edge.mk h)]
  · simp
  · exact fun e _ hn => ite_eq_right fun he => hn (Edge.ext he.1 he.2)
  · simp

theorem pass_d (F : V → ℝ) (a : x = v ∨ ChainBetween x v) (b : ChainBetween v y) :
    ∑ e, R.pass x v y e * R.graph.d F e = F y - F x := by
  rw [show F y - F x = F v - F x + (F y - F v) by ring,
    ← leg_sum F x v a, ← leg_sum F v y (Or.inr b), ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have he : R.graph.len e * R.graph.d F e = F e.hi - F e.lo :=
    mul_div_cancel₀ _ (R.graph.len_pos e).ne'
  have hn := e.lt.ne
  unfold pass Across
  split_ifs <;> grind

theorem curl (F : V → ℝ) (i : Diagram V) : ∑ e, R.z i e * R.graph.d F e = 0 := by
  simp only [z,sub_mul,sum_sub_distrib,R.pass_d F (Or.inr i.path.1) i.path.2]
  rcases i.other with ⟨h,k⟩|h
  · rw [h, R.pass_d F (Or.inl rfl) k, sub_self]
  rw [R.pass_d F (Or.inr h.1) h.2, sub_self]

end Rank
end

section
/-! Successive edges can receive a positive correction from at most one diagram. -/

variable {V : Type} [DistribLattice V] [Fintype V]

namespace Diagram

def Step (i : Diagram V) (e f : Edge V) := e.hi = f.lo ∧ i.Has e.lo e.hi f.hi

theorem same {i j : Diagram V} {e f : Edge V} (h : i.Step e f) (k : j.Step e f) : i = j :=
  Diagram.unique e.lt h.2 k.2

theorem step_of_across {i : Diagram V} {e f : Edge V} {v : V}
    (hv : i.v = v ∨ i.w = v) (a : Across i.x v i.y e) (b : Across i.x v i.y f)
    (hne : e ≠ f) : i.Step e f ∨ i.Step f e := by
  rcases a.pair b hne with ⟨u,w,t,r⟩|⟨u,w,t,r⟩
  · exact Or.inl ⟨w.trans t.symm,u.symm,r.symm,w.symm ▸ hv⟩
  exact Or.inr ⟨w.trans t.symm,u.symm,r.symm,w.symm ▸ hv⟩

end Diagram

namespace Rank

variable (R : Rank V) {i : Diagram V} {e f : Edge V}

def update (e f : Edge V) (i : Diagram V) := R.coeff i * R.z i e * R.z i f

theorem step_of_pos (hne : e ≠ f) (h : 0 < R.update e f i) : i.Step e f ∨ i.Step f e := by
  have hc := R.coeff_pos i
  have he := R.graph.len_pos e
  have hf := R.graph.len_pos f
  unfold update at h
  rcases R.z_trichotomy i e with ⟨a,ha⟩|⟨a,ha⟩|ha <;>
    rcases R.z_trichotomy i f with ⟨b,hb⟩|⟨b,hb⟩|hb <;>
    rw [ha,hb] at h
  · exact Diagram.step_of_across (Or.inl rfl) a b hne
  · simp only [mul_neg, neg_pos] at h
    exact (h.not_ge (by positivity)).elim
  · simp at h
  · simp only [mul_neg,neg_mul,neg_pos] at h
    exact (h.not_ge (by positivity)).elim
  · exact Diagram.step_of_across (Or.inr rfl) a b hne
  all_goals simp at h

theorem step_eval (h : i.Step e f) :
    R.update e f i = R.graph.len e * R.graph.len f / R.denom i := by
  obtain ⟨h,ha,hb,hv⟩ := h
  unfold update coeff
  rcases hv with hv|hv
  · rw [R.z_left (Or.inl ⟨ha.symm,hv.symm⟩), R.z_left (Or.inr ⟨(hv.trans h).symm,hb.symm⟩)]
    ring
  rw [R.z_right (Or.inl ⟨ha.symm,hv.symm⟩), R.z_right (Or.inr ⟨(hv.trans h).symm,hb.symm⟩)]
  ring

def prod (e f : Edge V) := R.r e.lo e.hi * R.r f.lo f.hi

omit [Fintype V] in
theorem lengths (e f : Edge V) :
    R.graph.len e * R.graph.len f = R.graph.mult e * R.graph.mult f * R.prod e f := by
  change R.dist e.lo e.hi * R.dist f.lo f.hi =
    R.copies e.lo e.hi * R.copies f.lo f.hi * _
  rw [← R.r_mul e.lo, ← R.r_mul f.lo]
  unfold prod
  ring

theorem step_bound (h : i.Step e f) : R.update e f i ≤ R.graph.mult e * R.graph.mult f := by
  have hle : R.prod e f ≤ R.denom i := by
    rcases h with ⟨h,hx,hy,hv|hv⟩ <;> unfold denom prod <;> rw [hx,hy,hv,h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [R.step_eval h, R.lengths, div_le_iff₀ (R.denom_pos i)]
  exact mul_le_mul_of_nonneg_left hle
    (mul_nonneg (R.graph.mult_pos _).le (R.graph.mult_pos _).le)

omit [Fintype V] in
theorem not_reverse (h : e.hi = f.lo) : f.hi ≠ e.lo :=
  ((e.lt.trans (h.symm ▸ f.lt)).ne).symm

omit [Fintype V] in
theorem step_ne (h : e.hi = f.lo) : e ≠ f :=
  fun hf => e.lt.ne (by rw [h,hf])

theorem update_nonpos (hne : e ≠ f) (h : e.hi ≠ f.lo) (h' : f.hi ≠ e.lo)
    (i : Diagram V) : R.update e f i ≤ 0 :=
  le_of_not_gt fun hp => (R.step_of_pos hne hp).elim (fun a => h a.1) (fun b => h' b.1)

theorem other_nonpos (h : i.Step e f) (j : Diagram V) (hne : j ≠ i) :
    R.update e f j ≤ 0 := by
  by_contra! hp
  rcases R.step_of_pos (step_ne h.1) hp with a|b
  · exact hne (Diagram.same a h)
  exact not_reverse h.1 b.1

theorem incidence (e f : Edge V) :
    (∑ x, R.graph.inc x e * R.graph.inc x f) =
      (if e.hi = f.hi then R.graph.mult e * R.graph.mult f else 0) -
      (if e.hi = f.lo then R.graph.mult e * R.graph.mult f else 0) -
      ((if e.lo = f.hi then R.graph.mult e * R.graph.mult f else 0) -
       (if e.lo = f.lo then R.graph.mult e * R.graph.mult f else 0)) := by
  simp only [Network.inc, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq,
    mem_univ, ite_true, mul_sub, mul_ite, mul_zero]
  simp [graph, eq_comm]
  have iden (a b c d : ℝ) : a-b-(c-d) = a-c-(b-d) := by ring
  exact iden _ _ _ _

theorem M_step (h : e.hi = f.lo) :
    R.graph.M R.z R.coeff e f =
      -(R.graph.mult e * R.graph.mult f) + ∑ i, R.update e f i := by
  have h₁ : e.hi ≠ f.hi := h.symm ▸ f.lt.ne
  have h₂ : e.lo ≠ f.lo := h ▸ e.lt.ne
  rw [Network.M,R.incidence,ite_eq_right h₁,ite_eq_left h,
    ite_eq_right (not_reverse h).symm,ite_eq_right h₂,sub_zero,sub_zero,zero_sub]
  rfl

omit [Fintype V] in
theorem sum_le_term {T : Type} [Fintype T] (u : T → ℝ) (a : T)
    (h : ∀ b, b ≠ a → u b ≤ 0) : (∑ b, u b) ≤ u a := by
  classical
  rw [← add_sum_erase _ _ (mem_univ a)]
  exact add_le_of_nonpos_right (sum_nonpos fun b hb => h b (mem_erase.mp hb).1)

theorem step_loss (h : i.Step e f) :
    R.graph.mult e * R.graph.mult f -
      R.graph.len e * R.graph.len f / R.denom i ≤ R.graph.link R.z R.coeff e f := by
  rw [Network.link,ite_eq_right (step_ne h.1),R.M_step h.1,← R.step_eval h]
  linarith only [sum_le_term _ i (R.other_nonpos h)]

theorem no_step (h : e.hi = f.lo) (hn : ∀ i : Diagram V, ¬ i.Step e f) :
    R.graph.mult e * R.graph.mult f ≤ R.graph.link R.z R.coeff e f := by
  rw [Network.link,ite_eq_right (step_ne h),R.M_step h]
  have hs : ∑ i, R.update e f i ≤ 0 := by
    apply sum_nonpos
    intro i _
    by_contra! hp
    exact (R.step_of_pos (step_ne h) hp).elim (hn i) (fun a => not_reverse h a.1)
  linarith

theorem M_successive (h : e.hi = f.lo) : R.graph.M R.z R.coeff e f ≤ 0 := by
  by_cases a : ∃ i : Diagram V, i.Step e f
  · obtain ⟨i,hi⟩ := a
    rw [R.M_step h]
    linarith only [sum_le_term _ i (R.other_nonpos hi), R.step_bound hi]
  have h' := R.no_step h (not_exists.mp a)
  rw [Network.link,ite_eq_right (step_ne h)] at h'
  exact neg_nonneg.mp ((mul_pos (R.graph.mult_pos _) (R.graph.mult_pos _)).le.trans h')

end Rank
end

end AlternatingHeight.Heat

end

noncomputable section
/-! Common endpoints. Every fork is charged by a comparison at its join
or meet, with a resistance product no larger than that at the fork. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Rank

variable {V : Type} [DistribLattice V] [Fintype V]
    (R : Rank V) {x v y w : V} {e f : Edge V} {i : Diagram V}

def Opposed (e f : Edge V) (i : Diagram V) :=
  (Across i.x i.v i.y e ∧ Across i.x i.w i.y f) ∨
  (Across i.x i.w i.y e ∧ Across i.x i.v i.y f)

theorem opposed_eval (h : Opposed e f i) :
    R.update e f i = -(R.graph.len e * R.graph.len f / R.denom i) := by
  unfold update coeff
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · rw [R.z_left h, R.z_right k]
    ring
  rw [R.z_right h, R.z_left k]
  ring

theorem direct_denom (h : ChainPath x v y) (k : ChainBetween x y) :
    R.denom (Diagram.direct h k) = R.r x v * R.r v y := by
  change max (R.r x v * R.r v y) (R.r x x * R.r x y) = R.r x v * R.r v y
  rw [r_self,zero_mul]
  exact max_eq_left (mul_pos (R.r_pos h.1.1) (R.r_pos h.2.1)).le

theorem diamond_pair (h : ChainDiamond x v y w) (a : Across x v y e) (b : Across x w y f) :
    ∃ i : Diagram V, Opposed e f i ∧ i.x = x ∧ i.y = y ∧
      R.denom i = max (R.r x v * R.r v y) (R.r x w * R.r w y) := by
  obtain ⟨i,hx,hy,hv⟩ := Diagram.diamond h
  refine ⟨i,?_,hx,hy,?_⟩
  · unfold Opposed
    rcases hv with ⟨u,t⟩|⟨u,t⟩ <;> rw [hx,hy,u,t]
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
  · unfold denom
    rcases hv with ⟨u,t⟩|⟨u,t⟩ <;> rw [hx,hy,u,t]
    exact max_comm ..

def Cancels (e f : Edge V) (i : Diagram V) := Opposed e f i ∧ R.denom i ≤ R.prod e f

theorem swap (h : R.Cancels e f i) : R.Cancels f e i := by
  refine ⟨(h.1.imp And.symm And.symm).symm, ?_⟩
  rw [prod,mul_comm]
  exact h.2

theorem cancellation (h : R.Cancels e f i) :
    R.update e f i ≤ -(R.graph.mult e * R.graph.mult f) := by
  rw [R.opposed_eval h.1, R.lengths, neg_le_neg_iff, le_div_iff₀ (R.denom_pos i)]
  exact mul_le_mul_of_nonneg_left h.2 (mul_pos (R.graph.mult_pos e) (R.graph.mult_pos f)).le

theorem split_lo (h : ChainPath x v y) (k : ChainBetween x y)
    (a : e.lo = x) (b : e.hi = v) (c : f.lo = x) (d : f.hi = y) :
    R.Cancels e f (Diagram.direct h k) := by
  refine ⟨Or.inl ⟨Or.inl ⟨a,b⟩,Or.inr ⟨c,d⟩⟩,?_⟩
  rw [R.direct_denom,prod,a,b,c,d]
  exact mul_le_mul_of_nonneg_left
    (R.r_le h.2 k le_sup_right (inf_le_right.trans h.1.1.le)) (R.r_pos h.1.1).le

theorem split_hi (h : ChainPath x v y) (k : ChainBetween x y)
    (a : e.lo = v) (b : e.hi = y) (c : f.lo = x) (d : f.hi = y) :
    R.Cancels e f (Diagram.direct h k) := by
  refine ⟨Or.inl ⟨Or.inr ⟨a,b⟩,Or.inr ⟨c,d⟩⟩,?_⟩
  rw [R.direct_denom,prod,a,b,c,d,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (R.r_le h.1 k (h.2.1.le.trans le_sup_right) inf_le_right) (R.r_pos h.2.1).le

theorem fork (hne : e ≠ f) (h : e.lo = f.lo) :
    ∃ i : Diagram V, R.Cancels e f i ∧ i.y = e.hi ⊔ f.hi := by
  have g : ChainBetween e.lo f.hi := h.symm ▸ f.chain
  rcases e.chain.fork g (fun a => hne (Edge.ext h a)) with ⟨a,b⟩|⟨a,b⟩|d
  · exact ⟨_, R.split_lo a b rfl rfl h.symm rfl, (sup_eq_right.mpr a.2.1.le).symm⟩
  · exact ⟨_, R.swap (R.split_lo a b h.symm rfl rfl rfl), (sup_eq_left.mpr a.2.1.le).symm⟩
  obtain ⟨i,ho,_,hy,hd⟩ := R.diamond_pair d
    (e := e) (f := f) (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨h.symm,rfl⟩)
  refine ⟨i,⟨ho,?_⟩,hy⟩
  rw [hd,prod,← h]
  apply max_le
  · exact mul_le_mul_of_nonneg_left
      (R.r_le d.1.2 g le_rfl (inf_le_right.trans e.lt.le)) (R.r_pos e.lt).le
  rw [mul_comm (R.r e.lo e.hi)]
  exact mul_le_mul_of_nonneg_left
    (R.r_le d.2.1.2 e.chain (le_of_eq (sup_comm _ _)) (inf_le_right.trans g.1.le))
    (R.r_pos g.1).le

theorem cofork (hne : e ≠ f) (h : e.hi = f.hi) :
    ∃ i : Diagram V, R.Cancels e f i ∧ i.x = e.lo ⊓ f.lo := by
  have g : ChainBetween f.lo e.hi := h.symm ▸ f.chain
  rcases e.chain.cofork g (fun a => hne (Edge.ext a h)) with ⟨a,b⟩|⟨a,b⟩|d
  · exact ⟨_, R.split_hi a b rfl rfl rfl h.symm, (inf_eq_right.mpr a.1.1.le).symm⟩
  · exact ⟨_, R.swap (R.split_hi a b rfl h.symm rfl rfl), (inf_eq_left.mpr a.1.1.le).symm⟩
  obtain ⟨i,ho,hx,_,hd⟩ := R.diamond_pair d
    (e := e) (f := f) (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,h.symm⟩)
  refine ⟨i,⟨ho,?_⟩,hx⟩
  rw [hd,prod,← h]
  apply max_le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (R.r_le d.1.1 g (e.lt.le.trans le_sup_right) le_rfl) (R.r_pos e.lt).le
  exact mul_le_mul_of_nonneg_right
    (R.r_le d.2.1.1 e.chain (g.1.le.trans le_sup_right) (le_of_eq (inf_comm _ _)))
    (R.r_pos g.1).le

theorem endpoint_incidence (hne : e ≠ f) (h : e.lo = f.lo ∨ e.hi = f.hi) :
    (∑ x, R.graph.inc x e * R.graph.inc x f) = R.graph.mult e * R.graph.mult f := by
  rw [R.incidence]
  have he := e.lt.ne
  have hf := f.lt.ne
  have h' : e.lo = f.lo → e.hi = f.hi → False := fun a b => hne (Edge.ext a b)
  split_ifs <;> grind

omit [Fintype V] in
theorem apart (h : e.lo = f.lo ∨ e.hi = f.hi) : e.hi ≠ f.lo ∧ f.hi ≠ e.lo := by
  have he := e.lt.ne
  have hf := f.lt.ne
  grind

theorem endpoint_bound (hne : e ≠ f) (h : e.lo = f.lo ∨ e.hi = f.hi)
    (c : R.Cancels e f i) : R.graph.M R.z R.coeff e f ≤ 0 := by
  rw [Network.M,R.endpoint_incidence hne h]
  have a := apart h
  have ht := sum_le_term _ i (fun j _ => R.update_nonpos hne a.1 a.2 j)
  change R.graph.mult e * R.graph.mult f + ∑ j, R.update e f j ≤ 0
  linarith only [ht, R.cancellation c]

theorem M_nonpos (e f : Edge V) (hne : e ≠ f) : R.graph.M R.z R.coeff e f ≤ 0 := by
  by_cases a : e.lo = f.lo
  · obtain ⟨i,c,_⟩ := R.fork hne a
    exact R.endpoint_bound hne (Or.inl a) c
  by_cases b : e.hi = f.hi
  · obtain ⟨i,c,_⟩ := R.cofork hne b
    exact R.endpoint_bound hne (Or.inr b) c
  by_cases c : e.hi = f.lo
  · exact R.M_successive c
  by_cases d : f.hi = e.lo
  · rw [Network.M_symm]
    exact R.M_successive d
  rw [Network.M,R.incidence,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right (Ne.symm d),sub_zero,sub_zero,zero_add]
  exact sum_nonpos fun i _ => R.update_nonpos hne c d i

theorem link_nonneg (e f : Edge V) : 0 ≤ R.graph.link R.z R.coeff e f :=
  R.graph.link_nonneg R.z R.coeff R.M_nonpos e f

theorem link_opposed (hne : e ≠ f) (h : e.lo = f.lo ∨ e.hi = f.hi)
    (a : Opposed e f i) :
    R.graph.len e * R.graph.len f / R.denom i - R.graph.mult e * R.graph.mult f ≤
      R.graph.link R.z R.coeff e f := by
  rw [Network.link,ite_eq_right hne,Network.M,R.endpoint_incidence hne h]
  have b := apart h
  have ht := sum_le_term _ i (fun j _ => R.update_nonpos hne b.1 b.2 j)
  rw [R.opposed_eval a] at ht
  unfold update at ht
  linarith only [ht]

theorem extra_link {j : Diagram V} (hne : e ≠ f) (h : e.lo = f.lo ∨ e.hi = f.hi)
    (c : R.Cancels e f j) (hij : i ≠ j) (a : Opposed e f i) :
    R.graph.len e * R.graph.len f / R.denom i ≤ R.graph.link R.z R.coeff e f := by
  rw [Network.link,ite_eq_right hne,Network.M,R.endpoint_incidence hne h]
  have b := apart h
  have ht : (∑ k, R.update e f k) ≤ R.update e f i + R.update e f j := by
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
    exact add_le_add le_rfl (add_le_of_nonpos_right
      (sum_nonpos fun k _ => R.update_nonpos hne b.1 b.2 k))
  rw [R.opposed_eval a] at ht
  have hc := R.cancellation c
  unfold update at ht hc
  linarith only [ht,hc]

end AlternatingHeight.Heat.Rank

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! The exact link conductance between the two copies of a distant move. -/

namespace Rank

variable {V : Type} [DistribLattice V] [Fintype V] (R : Rank V)
    {e g : Edge V} {i : Diagram V}

/-- A nonzero diagram entry places the edge on one of its two paths. -/
theorem across_of_ne (h : R.z i e ≠ 0) :
    ∃ v, (i.v = v ∨ i.w = v) ∧ i.x ≤ v ∧ Across i.x v i.y e := by
  rcases R.z_trichotomy i e with ⟨a,_⟩|⟨a,_⟩|a
  · exact ⟨_,Or.inl rfl,i.path.1.1.le,a⟩
  · refine ⟨_,Or.inr rfl,?_,a⟩
    exact i.other.elim (fun hw => hw.1.ge) (fun hw => hw.1.1.le)
  exact (h a).elim

theorem parallel_has (hl : e.lo < g.lo) (hh : e.hi ≠ g.hi) (h : R.update e g i ≠ 0) :
    i.Has e.lo e.hi g.hi := by
  have he : R.z i e ≠ 0 := fun hn => h (by simp [update, hn])
  have hg : R.z i g ≠ 0 := fun hn => h (by simp [update, hn])
  obtain ⟨v,hv,hx,a⟩ := R.across_of_ne he
  obtain ⟨w,_,_,b⟩ := R.across_of_ne hg
  rcases a with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases b with ⟨hc,hd⟩|⟨hc,hd⟩
  · exact (hl.ne (ha.trans hc.symm)).elim
  · exact ⟨ha.symm,hd.symm,hb.symm ▸ hv⟩
  · exact (hl.not_ge (by rw [ha,hc]; exact hx)).elim
  · exact (hh (hb.trans hd.symm)).elim

/-- For parallel edges in a diamond there is exactly one nonzero update. -/
theorem parallel_eq (h : ChainDiamond e.lo e.hi g.hi g.lo) :
    R.graph.link R.z R.coeff e g = R.graph.len e * R.graph.len g /
      max (R.r e.lo e.hi * R.r e.hi g.hi) (R.r e.lo g.lo * R.r g.lo g.hi) := by
  obtain ⟨i,ho,hx,hy,hd⟩ := R.diamond_pair h (e := e) (f := g)
    (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
  have hl := h.2.1.1.1
  have hh := h.1.2.1.ne
  have hi : i.Has e.lo e.hi g.hi := by
    refine ⟨hx,hy,?_⟩
    rcases ho with ⟨a,_⟩|⟨a,_⟩ <;> rcases a with ⟨_,a⟩|⟨_,a⟩
    · exact Or.inl a.symm
    · exact (hh (a.trans hy)).elim
    · exact Or.inr a.symm
    · exact (hh (a.trans hy)).elim
  have hn : e ≠ g := fun he => hl.ne (he ▸ rfl)
  rw [Network.link,ite_eq_right hn,Network.M,R.incidence,ite_eq_right hl.ne,
    ite_eq_right hh,ite_eq_right h.ne,ite_eq_right h.1.lt.ne,sub_zero,sub_zero,zero_add]
  change -(∑ j, R.update e g j) = _
  rw [sum_eq_single i]
  · rw [R.opposed_eval ho,hd,neg_neg]
  · intro j _ hj
    exact by_contradiction fun hu => hj (Diagram.unique e.lt (R.parallel_has hl hh hu) hi)
  · simp

end Rank

namespace Edge.Square

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {e f g k : Edge (Board S W)} {i j : Bool}

private theorem congr_rank (h : Square e f g k false false) (R : Rank (Board S W)) :
    R.graph.len e = R.graph.len g ∧ R.graph.mult e = R.graph.mult g := by
  have a : e.hi ≤ e.lo ⊔ g.hi := h.diamond.1.2.1.le.trans le_sup_right
  have b : e.hi ⊓ g.lo ≤ e.lo := h.meet.le
  have c : g.hi ≤ g.lo ⊔ e.hi := by rw [sup_comm,h.join]
  have d : g.hi ⊓ e.lo ≤ g.lo := inf_le_right.trans h.diamond.2.1.1.1.le
  exact ⟨le_antisymm (R.dist_le e.lt.le g.lt.le a b) (R.dist_le g.lt.le e.lt.le c d),
    le_antisymm (R.arm g.chain e.chain c d) (R.arm e.chain g.chain a b)⟩

private theorem directed_link (h : Square e f g k false false) (R : Rank (Board S W)) :
    R.graph.link R.z R.coeff e g = R.graph.mass e * R.graph.mult f / R.graph.len f := by
  have hr : e.hi = k.lo := h.row
  have ht : f.hi = g.lo := h.col
  have hy : g.hi = k.hi := h.endpt
  have hx : e.lo = f.lo := h.common
  have a : R.r e.hi g.hi = R.graph.len k / R.graph.mult k := by rw [hr,hy]; rfl
  have b : R.r e.lo g.lo = R.graph.len f / R.graph.mult f := by rw [hx,← ht]; rfl
  rw [R.parallel_eq h.diamond,a,b]
  change R.graph.len e * R.graph.len g /
      max (R.graph.len e / R.graph.mult e * (R.graph.len k / R.graph.mult k))
        (R.graph.len f / R.graph.mult f * (R.graph.len g / R.graph.mult g)) = _
  obtain ⟨he,me⟩ := h.congr_rank R
  obtain ⟨hf,mf⟩ := h.transpose.congr_rank R
  rw [← he,← me,← hf,← mf,mul_comm (R.graph.len f / R.graph.mult f),max_self,Network.mass]
  have := R.graph.len_pos e
  have := R.graph.len_pos f
  have := R.graph.mult_pos e
  have := R.graph.mult_pos f
  field_simp

/-- Reversing either step preserves the rank data under any admissible weighting. -/
theorem same_rank (h : Square e f g k i j) (R : Rank (Board S W)) :
    R.graph.len e = R.graph.len g ∧ R.graph.mult e = R.graph.mult g := by
  cases i <;> cases j
  · exact h.congr_rank R
  · obtain ⟨a,b⟩ := h.swap_row.congr_rank R
    exact ⟨a.symm,b.symm⟩
  · exact h.swap_col.congr_rank R
  obtain ⟨a,b⟩ := h.swap_both.congr_rank R
  exact ⟨a.symm,b.symm⟩

/-- Exact parallel conductance in all orientations, including mixed rule ranks. -/
theorem link (h : Square e f g k i j) (R : Rank (Board S W)) :
    R.graph.link R.z R.coeff e g = R.graph.mass e * R.graph.mult f / R.graph.len f := by
  obtain ⟨he,me⟩ := h.same_rank R
  obtain ⟨hf,mf⟩ := h.transpose.same_rank R
  have hm : R.graph.mass e = R.graph.mass g := by rw [Network.mass,Network.mass,he,me]
  cases i <;> cases j
  · exact h.directed_link R
  · rw [Network.link_symm,h.swap_row.directed_link R,hm]
  · rw [h.swap_col.directed_link R,hf,mf]
  rw [Network.link_symm,h.swap_both.directed_link R,hm,hf,mf]

end Edge.Square
end

section
/-! A contact forces a length-two edge in every competing path. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x v y a b : Board S W}
    {ρ : Lattice → Prop} {p q d : Lattice}

/-- The two sites of the contact have a prescribed order of crossing. -/
def Contact (ρ : Lattice → Prop) (x y : Board S W) : Prop :=
  ∃ p ∈ Moves.box n, ∃ d, UnitDir d ∧ p+d ∈ Moves.box n ∧ ¬ρ d ∧
    signed x.val p + 3 ≤ signed y.val (p+d)

theorem Contact.forbidden (h : Contact ρ x y) : ¬ Board.Admits ρ x y := by
  obtain ⟨p,hp,d,hd,hq,hn,h⟩ := h
  intro g
  have hx := signed_step x.val p hd
  have hy := signed_step y.val p hd
  rw [abs_eq_max_neg] at hx hy
  have he := g p hp (p+d) hq (signed x.val p) le_rfl (by omega) (by omega) h
  exact hn (by simpa using he)

theorem Contact.left (h : Contact ρ x y) (ha : Board.Admits ρ x v) (hs : v ⊔ a = y) :
    Contact ρ x a := by
  obtain ⟨p,hp,d,hd,hq,hn,h⟩ := h
  refine ⟨p,hp,d,hd,hq,hn,?_⟩
  have h' : ¬signed x.val p + 3 ≤ signed v.val (p+d) :=
    fun k => Contact.forbidden (ρ := ρ) (x := x) (y := v) ⟨p,hp,d,hd,hq,hn,k⟩ ha
  rw [← hs] at h
  unfold signed at *
  rw [Board.table_sup _ _ hq] at h
  omega

theorem Contact.right (h : Contact ρ x y) (ha : Board.Admits ρ v y) (hs : v ⊓ a = x) :
    Contact ρ a y := by
  obtain ⟨p,hp,d,hd,hq,hn,h⟩ := h
  refine ⟨p,hp,d,hd,hq,hn,?_⟩
  have h' : ¬signed v.val p + 3 ≤ signed y.val (p+d) :=
    fun k => Contact.forbidden (ρ := ρ) (x := v) (y := y) ⟨p,hp,d,hd,hq,hn,k⟩ ha
  rw [← hs] at h
  unfold signed at *
  rw [Board.table_inf _ _ hp] at h
  omega

theorem Contact.two (h : Contact ρ a b) (hx : x ≤ a) (hy : b ≤ y)
    (hu : Board.Admits ρ x v) (hw : Board.Admits ρ v y) (hc : ChainBetween a b) :
    (Board.rank S W).dist a b = 2 := by
  obtain ⟨p,d,l,g⟩ := hc.straight
  rw [g.dist]
  have hn := mt (g.admits ρ).mpr h.forbidden
  have hl : l ≠ 1 := fun h => hn (Or.inl h)
  have hd : ¬ρ d := fun h => hn (Or.inr h)
  have hpos := g.pos
  suffices l < 3 by rw [show l = 2 by omega]; norm_num
  by_contra! h3
  have loc (k : ℕ) (hk : k < l) :
      p + k • d ∈ Moves.box n ∧
      signed x.val (p+k • d) ≤ signed a.val p + k ∧
      signed a.val p + k + 2 ≤ signed y.val (p+k • d) := by
    have hi := Moves.subset (g.inside k hk)
    have ht := g.at_site (mem_segment.mpr ⟨k,hk,rfl⟩)
    have hx' := hx _ hi
    have hy' := hy _ hi
    refine ⟨hi,?_⟩
    rw [← g.slope k hk]
    unfold signed
    omega
  have n0 := loc 0 (by omega)
  have n1 := loc 1 (by omega)
  have n2 := loc 2 (by omega)
  simp only [zero_smul,add_zero,one_smul,two_smul,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    ← add_assoc] at n0 n1 n2
  have hs : signed a.val (p+d) = signed a.val p + 1 := by
    simpa using g.slope 1 (by omega)
  by_cases hmid : signed v.val (p+d) ≤ signed a.val p + 1
  · have hb := signed_step v.val (p+d) g.dir
    rw [abs_eq_max_neg] at hb
    have t := hw _ n1.1 _ n2.1 (signed a.val p+1) hmid n1.2.2 (by omega) (by omega)
    exact hd (by simpa using t)
  have hm : signed a.val p + 3 ≤ signed v.val (p+d) := by
    unfold signed at hmid hs ⊢
    omega
  have hb := signed_step v.val p g.dir
  rw [abs_eq_max_neg] at hb
  have t := hu _ n0.1 _ n1.1 (signed a.val p) n0.2.1 (by omega) n1.2.1 hm
  exact hd (by simpa using t)
end

end AlternatingHeight.Heat
