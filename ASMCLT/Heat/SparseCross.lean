module

public import ASMCLT.Heat.MarkWeightedWindow

@[expose] public section

/-! A Dirichlet representation with some multiplicities zero. A direct split
through a forbidden long move must be omitted even if both arms are allowed. -/

open Finset
open scoped Classical
noncomputable section

namespace AlternatingHeight.Heat.CrossRate

variable {V : Type} [DistribLattice V] [Fintype V] (D : CrossRate V)
    (R : Rank V) (a : Diagram V → ℝ) {e f : Edge V} {i : Diagram V}

def weight (e f : Edge V) := D.pair e f * (R.graph.len e * R.graph.len f)

def sign (e f : Edge V) : ℝ :=
  (if e.hi = f.hi then 1 else 0) - (if e.hi = f.lo then 1 else 0) -
    ((if e.lo = f.hi then 1 else 0) - (if e.lo = f.lo then 1 else 0))

def matrix (e f : Edge V) := D.weight R e f * sign e f + ∑ i, a i * R.z i e * R.z i f

def link (e f : Edge V) := if e = f then 0 else -D.matrix R a e f

theorem incidence (e f : Edge V) : (∑ x, R.graph.inc x e * R.graph.inc x f) =
    R.graph.mult e * R.graph.mult f * sign e f := by
  rw [R.incidence]
  simp only [sign,mul_sub,mul_ite,mul_one,mul_zero]

theorem matrix_symm (e f : Edge V) : D.matrix R a e f = D.matrix R a f e := by
  have hw : D.weight R e f = D.weight R f e := by
    rw [weight,weight,pair,pair,D.symm,mul_comm (R.graph.len f)]
  have hs : sign e f = sign f e := by
    rw [sign,sign,eq_comm (a := f.hi) (b := e.hi),eq_comm (a := f.lo) (b := e.hi),
      eq_comm (a := f.hi) (b := e.lo),eq_comm (a := f.lo) (b := e.lo)]
    ring
  rw [matrix,matrix,hs,hw]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem link_symm (e f : Edge V) : D.link R a e f = D.link R a f e := by
  by_cases h : e = f
  · simp [h,link]
  rw [link,link,ite_eq_right h,ite_eq_right (Ne.symm h),D.matrix_symm]

omit [Fintype V] in
theorem sign_step (h : e.hi = f.lo) : sign e f = -1 := by
  have h₁ : e.hi ≠ f.hi := h.symm ▸ f.lt.ne
  have h₂ : e.lo ≠ f.lo := h ▸ e.lt.ne
  rw [sign,ite_eq_right h₁,ite_eq_left h,ite_eq_right (Rank.not_reverse h).symm,
    ite_eq_right h₂,sub_zero,sub_zero,zero_sub]

omit [Fintype V] in
theorem sign_same (hne : e ≠ f) (h : e.lo = f.lo ∨ e.hi = f.hi) :
    sign e f = 1 := by
  have he := e.lt.ne
  have hf := f.lt.ne
  have h' : e.lo = f.lo → e.hi = f.hi → False := fun a b => hne (Edge.ext a b)
  unfold sign
  split_ifs <;> grind

structure Good (a : Diagram V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  le : ∀ i, a i ≤ D.cap i
  kept : ∀ {e f i}, Rank.Opposed e f i → 0 < D.pair e f → D.cap i ≤ a i

theorem good_cap : D.Good D.cap := ⟨D.cap_nonneg,fun _ => le_rfl,fun _ _ => le_rfl⟩

variable {D a} (h : D.Good a)
include h

theorem Good.apart (hne : e ≠ f) (hu : e.hi ≠ f.lo) (hv : f.hi ≠ e.lo) (i : Diagram V) :
    a i * R.z i e * R.z i f ≤ 0 := by
  apply le_of_not_gt
  intro hp
  rw [mul_assoc] at hp
  have hc := pos_of_mul_pos_right hp (h.nonneg i)
  have hd := (pos_of_mul_pos_left hp hc.le).trans_le (h.le i)
  exact (D.apart R hne hu hv i).not_gt (by rw [update,mul_assoc]; exact mul_pos hd hc)

theorem Good.step_bound (hs : e.hi = f.lo) :
    ∑ i, a i * R.z i e * R.z i f ≤ D.weight R e f := by
  have hn : 0 ≤ D.weight R e f := mul_nonneg (D.pos e.chain f.chain)
    (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le
  by_cases ht : ∃ j : Diagram V, 0 < a j * R.z j e * R.z j f
  · obtain ⟨i,hi⟩ := ht
    rw [mul_assoc] at hi
    have hc := pos_of_mul_pos_right hi (h.nonneg i)
    have hd := (pos_of_mul_pos_left hi hc.le).trans_le (h.le i)
    have hs' := (D.step R (Rank.step_ne hs) (i := i)
      (by rw [update,mul_assoc]; exact mul_pos hd hc)).resolve_right
        (fun t => Rank.not_reverse hs t.1)
    apply (Rank.sum_le_term _ i ?_).trans
    · rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_right (h.le i) hc.le).trans ?_
      rw [← mul_assoc,← update,D.step_value R hs']
      exact mul_le_mul_of_nonneg_right (D.cap_step hs')
        (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le
    intro j hj
    rw [mul_assoc]
    apply mul_nonpos_of_nonneg_of_nonpos (h.nonneg j)
    apply le_of_not_gt
    intro hp
    apply (R.other_nonpos hs' j hj).not_gt
    rw [Rank.update,mul_assoc]
    exact mul_pos (R.coeff_pos j) hp
  exact (sum_nonpos fun j _ => le_of_not_gt fun hj => ht ⟨j,hj⟩).trans hn

theorem Good.same_bound (hne : e ≠ f) (hu : e.lo = f.lo ∨ e.hi = f.hi) :
    D.matrix R a e f ≤ 0 := by
  obtain ⟨i,hi,hl⟩ := hu.elim (D.fork hne) (D.cofork hne)
  have hv : D.pair e f ≤ a i := by
    rcases le_or_gt (D.pair e f) 0 with h₁|h₁
    · exact h₁.trans (h.nonneg i)
    exact hl.trans (h.kept hi h₁)
  have u := Rank.apart hu
  rw [matrix,sign_same hne hu,mul_one]
  have ht : ∑ j, a j * R.z j e * R.z j f ≤ a i * R.z i e * R.z i f :=
    Rank.sum_le_term _ _ fun j _ => h.apart R hne u.1 u.2 j
  refine (add_le_add (mul_le_mul_of_nonneg_right hv
    (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le) ht).trans_eq ?_
  rcases hi with ⟨h,k⟩|⟨h,k⟩
  · rw [R.z_left h,R.z_right k]; ring
  rw [R.z_right h,R.z_left k]; ring

theorem Good.step_entry (hu : e.hi = f.lo) : D.matrix R a e f ≤ 0 := by
  rw [matrix,sign_step hu,mul_neg_one]
  linarith only [h.step_bound R hu]

theorem Good.entry (hne : e ≠ f) : D.matrix R a e f ≤ 0 := by
  by_cases ha : e.lo = f.lo
  · exact h.same_bound R hne (.inl ha)
  by_cases hb : e.hi = f.hi
  · exact h.same_bound R hne (.inr hb)
  by_cases hc : e.hi = f.lo
  · exact h.step_entry R hc
  by_cases hd : f.hi = e.lo
  · rw [D.matrix_symm]
    exact h.step_entry R hd
  rw [matrix,sign,ite_eq_right hb,ite_eq_right hc,ite_eq_right (Ne.symm hd),
    ite_eq_right ha,sub_zero,sub_zero,mul_zero,zero_add]
  exact sum_nonpos fun i _ => h.apart R hne hc hd i

theorem Good.link_nonneg (e f : Edge V) : 0 ≤ D.link R a e f := by
  unfold link
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (h.entry R ‹_›)

end AlternatingHeight.Heat.CrossRate
/-! Keeping two families of nonnegative corrections separately shows that
the mixed Dirichlet energy dominates the pure one. -/

open Finset
open scoped Classical
noncomputable section

namespace AlternatingHeight.Heat.CrossRate

variable {V : Type} [DistribLattice V] [Fintype V]
    {D B : CrossRate V} {R : Rank V} {a : Diagram V → ℝ}
    {i : Diagram V} {e f : Edge V}

structure Splits (D B : CrossRate V) (R : Rank V) (a : Diagram V → ℝ) : Prop where
  good : D.Good a
  rate : ∀ e f, R.graph.mult e * R.graph.mult f = D.weight R e f + B.weight R e f

namespace Splits

variable (h : D.Splits B R a)
include h

theorem step (hi : i.Step e f) : (a i + B.cap i) * R.prod e f ≤ 1 := by
  have hl : (a i + B.cap i) * (R.graph.len e * R.graph.len f) ≤
      R.graph.mult e * R.graph.mult f := by
    rw [add_mul,h.rate]
    have hp := (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le
    exact add_le_add (mul_le_mul_of_nonneg_right ((h.good.le _).trans (D.cap_step hi)) hp)
      (mul_le_mul_of_nonneg_right (B.cap_step hi) hp)
  rw [R.lengths,mul_left_comm] at hl
  exact le_of_mul_le_mul_left (hl.trans_eq (mul_one _).symm)
    (mul_pos (R.graph.mult_pos e) (R.graph.mult_pos f))

theorem coeff (i : Diagram V) : (a + B.cap) i ≤ R.coeff i := by
  have hp := add_nonneg (h.good.nonneg i) (B.cap_nonneg i)
  have hv : (a i + B.cap i) * (R.r i.x i.v * R.r i.v i.y) ≤ 1 :=
    h.step (e := Edge.mk i.path.1) (f := Edge.mk i.path.2) ⟨rfl,rfl,rfl,Or.inl rfl⟩
  rw [Pi.add_apply,Rank.coeff,← one_div,le_div_iff₀ (R.denom_pos i),Rank.denom,
    mul_max_of_nonneg _ _ hp]
  apply max_le hv
  rcases i.other with ⟨hw,_⟩|hw
  · rw [hw,Rank.r_self,zero_mul,mul_zero]
    exact zero_le_one
  exact h.step (e := Edge.mk hw.1) (f := Edge.mk hw.2) ⟨rfl,rfl,rfl,Or.inr rfl⟩

theorem entry (e f : Edge V) :
    R.graph.M R.z (a + B.cap) e f = D.matrix R a e f + B.matrix R B.cap e f := by
  rw [Network.M,incidence,h.rate,matrix,matrix,add_mul]
  simp only [Pi.add_apply,add_mul,sum_add_distrib]
  ring

theorem link (e f : Edge V) :
    D.link R a e f ≤ R.graph.link R.z (a + B.cap) e f := by
  by_cases he : e = f
  · simp [he,CrossRate.link]
  rw [CrossRate.link,Network.link,ite_eq_right he,ite_eq_right he,h.entry,neg_le_neg_iff]
  exact add_le_of_nonpos_right (B.good_cap.entry R he)

theorem form (k : Edge V → ℝ)
    (hk : ∀ e, k e ≤ R.graph.kappa R.z (a + B.cap) e)
    (q : Edge V → ℝ) :
    (∑ e, ∑ f, D.link R a e f * (q e - q f)^2) / 2 + ∑ e, k e * q e ^ 2 ≤
      R.graph.form R.z R.coeff q := by
  refine le_trans (b := R.graph.form R.z (a + B.cap) q) ?_ ?_
  · rw [R.graph.form_dirichlet]
    exact add_le_add (div_le_div_of_nonneg_right (sum_le_sum fun e _ => sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_right (h.link e f) (sq_nonneg _)) (by norm_num))
      (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hk e) (sq_nonneg _))
  rw [R.graph.form_eq,R.graph.form_eq]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h.coeff i) (sq_nonneg _))

end Splits
end AlternatingHeight.Heat.CrossRate
