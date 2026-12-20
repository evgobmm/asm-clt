module

public import ASMCLT.Heat.TraceLocalCost

@[expose] public section

noncomputable section
/-! Products of rates need not separate into one factor per edge.
To cancel a fork it suffices that their product, divided by the two
lengths, increases on passing to shorter arms. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

structure CrossRate (V : Type) [DistribLattice V] where
  val : V → V → V → V → ℝ
  symm : ∀ a b c d, val a b c d = val c d a b
  pos : ∀ {a b c d}, ChainBetween a b → ChainBetween c d → 0 ≤ val a b c d
  arm : ∀ {a b x y v w}, ChainBetween a b → ChainBetween x y → ChainBetween v w →
    y ≤ x ⊔ w → y ⊓ v ≤ x → val a b v w ≤ val a b x y

namespace CrossRate

variable {V : Type} [DistribLattice V] [Fintype V] (D : CrossRate V)
    {x v y w : V} {e f : Edge V} {i : Diagram V}

def pair (e f : Edge V) := D.val e.lo e.hi f.lo f.hi

def cap (i : Diagram V) :=
  if i.w = i.x then D.val i.x i.v i.v i.y
  else min (D.val i.x i.v i.v i.y) (D.val i.x i.w i.w i.y)

theorem cap_nonneg (i : Diagram V) : 0 ≤ D.cap i := by
  unfold cap
  have h := D.pos i.path.1 i.path.2
  split
  · exact h
  next hn =>
    have h' := i.other.resolve_left (fun h => hn h.1)
    exact le_min h (D.pos h'.1 h'.2)

theorem cap_step (h : i.Step e f) : D.cap i ≤ D.pair e f := by
  have hv := e.lt.ne
  rcases h with ⟨h,hx,hy,hv'|hw⟩
  · unfold cap pair
    rw [hx,hy,hv',h]
    split
    · exact le_rfl
    exact min_le_left ..
  unfold cap pair
  rw [hx,hy,hw,ite_eq_right hv.symm,h]
  exact min_le_right ..

def Cancels (e f : Edge V) (i : Diagram V) :=
  Rank.Opposed e f i ∧ D.pair e f ≤ D.cap i

theorem swap (h : D.Cancels e f i) : D.Cancels f e i := by
  refine ⟨(h.1.imp And.symm And.symm).symm,?_⟩
  rw [pair,D.symm]
  exact h.2

theorem direct_lo (h : ChainPath x v y) (k : ChainBetween x y)
    (a : e.lo = x) (b : e.hi = v) (c : f.lo = x) (d : f.hi = y) :
    D.Cancels e f (Diagram.direct h k) := by
  refine ⟨Or.inl ⟨Or.inl ⟨a,b⟩,Or.inr ⟨c,d⟩⟩,?_⟩
  simp only [pair,a,b,c,d,cap,Diagram.direct,ite_true]
  exact D.arm h.1 h.2 k le_sup_right (inf_le_right.trans h.1.1.le)

theorem direct_hi (h : ChainPath x v y) (k : ChainBetween x y)
    (a : e.lo = v) (b : e.hi = y) (c : f.lo = x) (d : f.hi = y) :
    D.Cancels e f (Diagram.direct h k) := by
  refine ⟨Or.inl ⟨Or.inr ⟨a,b⟩,Or.inr ⟨c,d⟩⟩,?_⟩
  simp only [pair,a,b,c,d,cap,Diagram.direct,ite_true]
  exact (D.arm h.2 h.1 k (h.2.1.le.trans le_sup_right) inf_le_right).trans_eq (D.symm ..)

theorem diamond (h : ChainDiamond x v y w) (a : Across x v y e) (b : Across x w y f)
    (hl : D.pair e f ≤ D.val x v v y) (hr : D.pair e f ≤ D.val x w w y) :
    ∃ i, D.Cancels e f i := by
  obtain ⟨i,hx,hy,hv⟩ := Diagram.diamond h
  refine ⟨i,?_,?_⟩
  · unfold Rank.Opposed
    rcases hv with ⟨u,t⟩|⟨u,t⟩ <;> rw [hx,hy,u,t]
    · exact Or.inl ⟨a,b⟩
    exact Or.inr ⟨a,b⟩
  unfold cap
  rcases hv with ⟨u,t⟩|⟨u,t⟩ <;> rw [hx,hy,u,t] <;> split
  · exact hl
  · exact le_min hl hr
  · exact hr
  · exact le_min hr hl

theorem fork (hne : e ≠ f) (h : e.lo = f.lo) : ∃ i, D.Cancels e f i := by
  have g : ChainBetween e.lo f.hi := h.symm ▸ f.chain
  rcases e.chain.fork g (fun a => hne (Edge.ext h a)) with ⟨a,b⟩|⟨a,b⟩|d
  · exact ⟨_, D.direct_lo a b rfl rfl h.symm rfl⟩
  · exact ⟨_, D.swap (D.direct_lo a b h.symm rfl rfl rfl)⟩
  apply D.diamond d (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨h.symm,rfl⟩)
  · rw [pair,← h]
    exact D.arm e.chain d.1.2 g le_rfl (inf_le_right.trans e.lt.le)
  rw [pair,← h,D.symm]
  exact D.arm g d.2.1.2 e.chain (le_of_eq (sup_comm _ _)) (inf_le_right.trans g.1.le)

theorem cofork (hne : e ≠ f) (h : e.hi = f.hi) : ∃ i, D.Cancels e f i := by
  have g : ChainBetween f.lo e.hi := h.symm ▸ f.chain
  rcases e.chain.cofork g (fun a => hne (Edge.ext a h)) with ⟨a,b⟩|⟨a,b⟩|d
  · exact ⟨_, D.direct_hi a b rfl rfl rfl h.symm⟩
  · exact ⟨_, D.swap (D.direct_hi a b rfl h.symm rfl rfl)⟩
  apply D.diamond d (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,h.symm⟩)
  · rw [pair,← h]
    exact (D.arm e.chain d.1.1 g (e.lt.le.trans le_sup_right) le_rfl).trans_eq (D.symm ..)
  rw [pair,← h,D.symm]
  exact (D.arm g d.2.1.1 e.chain (g.1.le.trans le_sup_right)
    (le_of_eq (inf_comm _ _))).trans_eq (D.symm ..)

end CrossRate
end AlternatingHeight.Heat

end

noncomputable section
/-! A cross rate supplies a second correction, in addition to the
correction of the reference graph. Their sum fits under the available
coefficient of every diagram. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.CrossRate

variable {V : Type} [DistribLattice V] [Fintype V] (D : CrossRate V)
    (R : Rank V) {x v y : V} {e f : Edge V} {i : Diagram V}

def update (e f : Edge V) (i : Diagram V) := D.cap i * R.z i e * R.z i f

theorem step (hne : e ≠ f) (hp : 0 < D.update R e f i) : i.Step e f ∨ i.Step f e := by
  unfold update at hp
  rw [mul_assoc] at hp
  have h := pos_of_mul_pos_right hp (D.cap_nonneg i)
  apply R.step_of_pos hne
  rw [Rank.update,mul_assoc]
  exact mul_pos (R.coeff_pos i) h

theorem step_value (h : i.Step e f) :
    D.update R e f i = D.cap i * (R.graph.len e * R.graph.len f) := by
  unfold update
  obtain ⟨h,ha,hb,hv⟩ := h
  rcases hv with hv|hv
  · rw [R.z_left (Or.inl ⟨ha.symm,hv.symm⟩), R.z_left (Or.inr ⟨(hv.trans h).symm,hb.symm⟩),
      mul_assoc]
  rw [R.z_right (Or.inl ⟨ha.symm,hv.symm⟩), R.z_right (Or.inr ⟨(hv.trans h).symm,hb.symm⟩),
    mul_assoc,neg_mul_neg]

theorem successive (h : e.hi = f.lo) :
    ∑ i, D.update R e f i ≤ D.pair e f * (R.graph.len e * R.graph.len f) := by
  have hs (j : Diagram V) (hj : 0 < D.update R e f j) : j.Step e f :=
    (D.step R (Rank.step_ne h) hj).resolve_right (fun t => Rank.not_reverse h t.1)
  have hl := (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le
  by_cases ht : ∃ j : Diagram V, j.Step e f
  · obtain ⟨j,hj⟩ := ht
    have hle : ∑ i, D.update R e f i ≤ D.update R e f j :=
      Rank.sum_le_term _ _ fun i hi => le_of_not_gt fun h' => hi (Diagram.same (hs i h') hj)
    rw [D.step_value R hj] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (D.cap_step hj) hl)
  exact (sum_nonpos fun i _ => le_of_not_gt fun h' => ht ⟨i,hs i h'⟩).trans
    (mul_nonneg (D.pos e.chain f.chain) hl)

theorem apart (hne : e ≠ f) (hu : e.hi ≠ f.lo) (hv : f.hi ≠ e.lo) (i : Diagram V) :
    D.update R e f i ≤ 0 :=
  le_of_not_gt fun hp => (D.step R hne hp).elim (fun h => hu h.1) (fun h => hv h.1)

theorem cancel (hne : e ≠ f) (h : e.lo = f.lo ∨ e.hi = f.hi) :
    D.pair e f * (R.graph.len e * R.graph.len f) + ∑ i, D.update R e f i ≤ 0 := by
  obtain ⟨i,hi,hl⟩ := h.elim (D.fork hne) (D.cofork hne)
  have a := Rank.apart h
  have ht : ∑ j, D.update R e f j ≤ D.update R e f i :=
    Rank.sum_le_term _ _ fun j _ => D.apart R hne a.1 a.2 j
  have hv := mul_le_mul_of_nonneg_right hl (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le
  refine (add_le_add hv ht).trans_eq ?_
  unfold update
  rcases hi with ⟨u,v⟩|⟨u,v⟩
  · rw [R.z_left u,R.z_right v]; ring
  rw [R.z_right u,R.z_left v]; ring

structure Increase (A : Rank V) (t : ℝ) : Prop where
  scale : 0 ≤ t
  len : A.graph.len = R.graph.len
  rate : ∀ e f, R.graph.mult e * R.graph.mult f = t * (A.graph.mult e * A.graph.mult f)
    + D.pair e f * (R.graph.len e * R.graph.len f)

def corrected (A : Rank V) (t : ℝ) (i : Diagram V) := t*A.coeff i + D.cap i

variable {D R} {A : Rank V} {t : ℝ} (h : D.Increase R A t)
include h

theorem Increase.step_le (hi : i.Step e f) :
    D.corrected A t i * R.prod e f ≤ 1 := by
  have hl : D.corrected A t i * (R.graph.len e * R.graph.len f) ≤
      R.graph.mult e * R.graph.mult f := by
    have hv := A.step_bound hi
    rw [A.step_eval hi,h.len,div_eq_inv_mul] at hv
    rw [corrected,add_mul,mul_assoc,h.rate]
    exact add_le_add (mul_le_mul_of_nonneg_left hv h.scale)
      (mul_le_mul_of_nonneg_right (D.cap_step hi)
        (mul_pos (R.graph.len_pos e) (R.graph.len_pos f)).le)
  rw [R.lengths,mul_left_comm] at hl
  exact le_of_mul_le_mul_left (hl.trans_eq (mul_one _).symm)
    (mul_pos (R.graph.mult_pos e) (R.graph.mult_pos f))

theorem Increase.coeff (i : Diagram V) : D.corrected A t i ≤ R.coeff i := by
  have hp : 0 ≤ D.corrected A t i :=
    add_nonneg (mul_nonneg h.scale (A.coeff_pos i).le) (D.cap_nonneg _)
  have hv : D.corrected A t i * (R.r i.x i.v * R.r i.v i.y) ≤ 1 :=
    h.step_le (e := Edge.mk i.path.1) (f := Edge.mk i.path.2) ⟨rfl,rfl,rfl,Or.inl rfl⟩
  rw [Rank.coeff,← one_div,le_div_iff₀ (R.denom_pos i),Rank.denom,mul_max_of_nonneg _ _ hp]
  apply max_le hv
  rcases i.other with ⟨hw,_⟩|hw
  · rw [hw,Rank.r_self,zero_mul,mul_zero]
    exact zero_le_one
  exact h.step_le (e := Edge.mk hw.1) (f := Edge.mk hw.2) ⟨rfl,rfl,rfl,Or.inr rfl⟩

end AlternatingHeight.Heat.CrossRate

end

noncomputable section
/-! The auxiliary form dominates the reference form term by term in
its Dirichlet representation. Enlarging the correction coefficients
then adds a sum of squares of circulations. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.CrossRate.Increase

variable {V : Type} [DistribLattice V] [Fintype V] {D : CrossRate V}
    {A R : Rank V} {t : ℝ} {e f : Edge V} (h : D.Increase R A t)
include h

private theorem diff (e f : Edge V) :
    R.graph.M R.z (D.corrected A t) e f - t*A.graph.M A.z A.coeff e f =
      ((∑ x, R.graph.inc x e * R.graph.inc x f) -
        t*(∑ x, A.graph.inc x e * A.graph.inc x f)) + ∑ i, D.update R e f i := by
  have hz : A.z = R.z := by funext i e; simp only [Rank.z,Rank.pass,h.len]
  rw [Network.M,Network.M,hz,mul_add,mul_sum,mul_sum]
  simp only [corrected,update,add_mul,sum_add_distrib,mul_assoc]
  ring

private theorem same (hne : e ≠ f) (hu : e.lo = f.lo ∨ e.hi = f.hi) :
    R.graph.M R.z (D.corrected A t) e f ≤ t*A.graph.M A.z A.coeff e f := by
  rw [← sub_nonpos,h.diff,R.endpoint_incidence hne hu,A.endpoint_incidence hne hu,
    h.rate,add_sub_cancel_left]
  exact D.cancel R hne hu

private theorem step (hu : e.hi = f.lo) :
    R.graph.M R.z (D.corrected A t) e f ≤ t*A.graph.M A.z A.coeff e f := by
  have h₁ : e.hi ≠ f.hi := hu.symm ▸ f.lt.ne
  have h₂ : e.lo ≠ f.lo := hu ▸ e.lt.ne
  rw [← sub_nonpos,h.diff,R.incidence,A.incidence]
  simp only [ite_eq_right h₁,ite_eq_left hu,ite_eq_right (Rank.not_reverse hu).symm,
    ite_eq_right h₂,sub_zero,zero_sub,h.rate]
  linarith only [D.successive R hu]

theorem entry (hne : e ≠ f) :
    R.graph.M R.z (D.corrected A t) e f ≤ t*A.graph.M A.z A.coeff e f := by
  by_cases ha : e.lo = f.lo
  · exact h.same hne (Or.inl ha)
  by_cases hb : e.hi = f.hi
  · exact h.same hne (Or.inr hb)
  by_cases hc : e.hi = f.lo
  · exact h.step hc
  by_cases hd : f.hi = e.lo
  · rw [Network.M_symm,Network.M_symm _ _ _ e f]
    exact h.step hd
  rw [← sub_nonpos,h.diff,R.incidence,A.incidence]
  simp only [ite_eq_right ha,ite_eq_right hb,ite_eq_right hc,ite_eq_right (Ne.symm hd),
    sub_zero,mul_zero,zero_add]
  exact sum_nonpos fun i _ => D.apart R hne hc hd i

theorem link (e f : Edge V) :
    t * A.graph.link A.z A.coeff e f ≤ R.graph.link R.z (D.corrected A t) e f := by
  by_cases he : e = f
  · simp [he]
  rw [Network.link,Network.link,ite_eq_right he,ite_eq_right he,mul_neg,neg_le_neg_iff]
  exact h.entry he

theorem form (hk : ∀ e, t * A.graph.kappa A.z A.coeff e ≤
    R.graph.kappa R.z (D.corrected A t) e) (q : Edge V → ℝ) :
    t * A.graph.form A.z A.coeff q ≤ R.graph.form R.z R.coeff q := by
  refine le_trans (b := R.graph.form R.z (D.corrected A t) q) ?_ ?_
  · rw [A.graph.form_dirichlet,R.graph.form_dirichlet,mul_add,← mul_div_assoc]
    simp only [mul_sum,← mul_assoc]
    exact add_le_add (div_le_div_of_nonneg_right (sum_le_sum fun e _ => sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_right (h.link e f) (sq_nonneg _)) (by norm_num))
      (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hk e) (sq_nonneg _))
  rw [R.graph.form_eq,R.graph.form_eq]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h.coeff i) (sq_nonneg _))

end AlternatingHeight.Heat.CrossRate.Increase

end

noncomputable section
/-! The mixed rank dominates epsilon times the reference multiplicity
and epsilon squared times its full corrected form. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Board
open Moves

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {ε : ℝ}
    {ρ : Lattice → Prop} {a b x y : Board S W}

private def extra (ρ : Lattice → Prop) (x y : Board S W) : ℝ :=
  if Admits ρ x y then 1 else 0

private theorem extra_nonneg (ρ : Lattice → Prop) (x y : Board S W) : 0 ≤ extra ρ x y :=
  by unfold extra; split <;> norm_num

variable (S W ρ) (hε : 0 < ε)
local notation "R" => rank S W
local notation "P" => mixRank S W ρ hε
local notation "V" => Board S W

private def excess (a b x y : V) :=
  extra ρ a b * extra ρ x y +
    ε * (extra ρ a b * (R).copies x y + (R).copies a b * extra ρ x y)

include hε in
private theorem excess_nonneg (a b x y : V) : 0 ≤ excess S W ρ (ε := ε) a b x y := by
  have := extra_nonneg ρ a b
  have := extra_nonneg ρ x y
  have := (R).copies_pos a b
  have := (R).copies_pos x y
  unfold excess
  positivity

private def cross : CrossRate V where
  val a b x y := excess S W ρ (ε := ε) a b x y / ((R).dist a b * (R).dist x y)
  symm := by intro a b x y; unfold excess; ring
  pos := by
    intro a b x y h k
    exact div_nonneg (excess_nonneg S W ρ hε ..)
      (mul_pos ((R).dist_pos h.1) ((R).dist_pos k.1)).le
  arm := by
    intro a b x y v w h g k hl hm
    have hd := (R).dist_pos h.1
    refine div_le_div₀ (excess_nonneg S W ρ hε ..) ?_
      (mul_pos hd ((R).dist_pos g.1)) (mul_le_mul_of_nonneg_left
        ((R).dist_le g.1.le k.1.le hl hm) hd.le)
    have hi : extra ρ v w ≤ extra ρ x y := by
      unfold extra
      split
      · next hu => rw [ite_eq_left (hu.arm hl hm)]
      split <;> norm_num
    have he := extra_nonneg ρ a b
    exact add_le_add (mul_le_mul_of_nonneg_left hi he) (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ((R).arm g k hl hm) he)
        (mul_le_mul_of_nonneg_left hi ((R).copies_pos a b).le)) hε.le)

private theorem cross_increase : (cross S W ρ hε).Increase P R (ε^2) := by
  refine ⟨sq_nonneg _,rfl,?_⟩
  intro e f
  change (ε * (R).copies e.lo e.hi + extra ρ e.lo e.hi) *
      (ε * (R).copies f.lo f.hi + extra ρ f.lo f.hi) =
    ε^2 * ((R).copies e.lo e.hi * (R).copies f.lo f.hi) +
      excess S W ρ (ε := ε) e.lo e.hi f.lo f.hi /
        ((R).graph.len e * (R).graph.len f) * ((R).graph.len e * (R).graph.len f)
  rw [div_mul_cancel₀ _ (mul_pos ((R).graph.len_pos e) ((R).graph.len_pos f)).ne']
  unfold excess
  ring

theorem mix_mult (e : Edge V) : ε * (R).graph.mult e ≤ (P).graph.mult e :=
  le_add_of_nonneg_right (extra_nonneg ρ e.lo e.hi)

theorem mix_mass (e : Edge V) : ε * (R).graph.mass e ≤ (P).graph.mass e := by
  rw [Network.mass,Network.mass,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mix_mult S W ρ hε e) ((R).graph.len_pos e).le

theorem mix_kappa {T : Reflection} (hρ : ∀ d, UnitDir d → (ρ d ↔ T.allowed d))
    (c : Diagram V → ℝ) (e : Edge V) :
    ε^2 * (R).graph.kappa (R).z (R).coeff e ≤ (P).graph.kappa (P).z c e := by
  rw [Rank.kappa_val _ _ _ (R).curl,Rank.kappa_val _ _ _ (P).curl,
    mix_drift e.lt.le hε hρ,sq,mul_mul_mul_comm]
  exact mul_le_mul (mix_mult S W ρ hε e)
    (le_add_of_nonneg_right (flatDrift_nonneg (T.lower_le_upper.mpr e.lt.le)))
    (mul_nonneg hε.le (drift_nonneg e.lt.le)) ((P).copies_pos ..).le

theorem mix_form {T : Reflection} (hρ : ∀ d, UnitDir d → (ρ d ↔ T.allowed d))
    (q : Edge V → ℝ) :
    ε^2 * (R).graph.form (R).z (R).coeff q ≤ (P).graph.form (P).z (P).coeff q :=
  (cross_increase S W ρ hε).form (mix_kappa S W ρ hε hρ _) q

end AlternatingHeight.Heat.Board

end

noncomputable section
/-! In a fixed window with a nearly affine trace, control all budget moments
up to a cutoff below the side. Longer probes are charged to a higher
unconditional moment on the original board. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat

namespace SmoothGrid
open Embed Moves

def MidBox (a : Lattice) (s : ℕ) (c : Lattice) :=
  ∀ z ∈ Sweep.square c (s/4), z-a ∈ latticeBox s s

theorem MidBox.center (c : Lattice) (r : ℕ) : MidBox (lowerCorner c r) (2*r) c := by
  intro z hz
  rw [← corner_box,add_sub_cancel]
  simp only [Sweep.mem_square] at hz ⊢
  omega

theorem MidBox.probe {a c q : Lattice} {s k : ℕ} (h : MidBox a s c)
    (hk : k ≤ s/100) (hq : q ∈ Sweep.square c (6*k)) :
    CoreBox a s q := by
  intro z hz
  apply h
  simp only [Sweep.mem_square,abs_le] at hq hz ⊢
  omega

end SmoothGrid

namespace Edge
open Moves Sweep

variable {n s k A : ℕ} {S : Finset Lattice} {W : ASM n}
  {p : Lattice} {C c : ℝ}

private def windowWeight (j : ℕ) (M : ASM n) (p : Lattice) (k : ℕ) :=
  ∑ q ∈ Sweep.square p (6*k), if RawRun M q k then (k:ℝ)^j else 0

private theorem weight_pos (j : ℕ) (M : ASM n) (p : Lattice) (k : ℕ) :
    0 ≤ windowWeight j M p k := sum_nonneg fun _ _ => by split <;> positivity

private theorem cap_span (hA : 0 < A) (j : ℕ) (M : ASM n) (p : Lattice)
    (hs : budget A M p ≤ s/100) :
    ((spanAt A M p : ℝ) + 1)^j ≤
      1 + 2^j * ∑ k ∈ Icc 1 (s/100), windowWeight j M p k := by
  have hn (k : ℕ) (_ : k ∈ Icc 1 (s/100)) := weight_pos j M p k
  rcases (runs A M p).eq_empty_or_nonempty with he|he
  · simp only [spanAt,he,sup_empty,Nat.bot_eq_zero,Nat.cast_zero,zero_add,one_pow]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg hn))
  obtain ⟨k,hk,hmax⟩ := exists_mem_eq_sup (runs A M p) he id
  obtain ⟨hi,q,hq,hr⟩ := mem_filter.mp hk
  have hk' := (mem_Icc.mp hi).1
  have he : spanAt A M p = k := hmax
  have hs' : k ∈ Icc 1 (s/100) := by
    rw [budget,he] at hs
    exact mem_Icc.mpr ⟨hk',(Nat.le_succ k).trans ((Nat.le_mul_of_pos_left _
      (by positivity : 0 < 128*A)).trans hs)⟩
  have hm : (k:ℝ)^j ≤ windowWeight j M p k := by
    unfold windowWeight
    simpa only [ite_eq_left hr] using single_le_sum
      (f := fun q => if RawRun M q k then (k:ℝ)^j else 0)
      (fun _ _ => by split <;> positivity) (mem_inter.mp hq).2
  rw [he]
  have hu : (k:ℝ)+1 ≤ 2*k := by exact_mod_cast (show k+1 ≤ 2*k by omega)
  apply (pow_le_pow_left₀ (by positivity) hu j).trans
  rw [mul_pow]
  exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left
    (hm.trans (single_le_sum hn hs')) (by positivity))

private theorem window_expect (j : ℕ) (hk : 1 ≤ k) (hc : 0 ≤ C)
    (h : ∀ q ∈ Sweep.square p (6*k),
      (𝔼 x : Board S W, if RawRun x.val q k then (1:ℝ) else 0) ≤ C * Real.exp (-c*k)) :
    (𝔼 x : Board S W, windowWeight j x.val p k) ≤
      169*C*((k:ℝ)^(j+2)*Real.exp (-c)^k) := by
  have hu : (#(Sweep.square p (6*k)):ℝ) ≤ (13*(k:ℝ))^2 := by
    rw [Triangle.card_square]
    exact_mod_cast Nat.pow_le_pow_left (show 2*(6*k)+1 ≤ 13*k by omega) 2
  have hh (q) (hq : q ∈ Sweep.square p (6*k)) :
      (𝔼 x : Board S W, if RawRun x.val q k then (k:ℝ)^j else 0) ≤
        (k:ℝ)^j * (C * Real.exp (-c*k)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h q hq) (by positivity))
    rw [mul_expect]
    exact expect_le_expect fun _ _ => by split <;> simp
  unfold windowWeight
  rw [expect_sum_comm]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [mul_comm (-c),Real.exp_nat_mul,pow_add]
  ring

theorem window_moment (hA : 0 < A) (j : ℕ) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ k ∈ Icc 1 (s/100), ∀ q ∈ Sweep.square p (6*k),
      (𝔼 x : Board S W, if RawRun x.val q k then (1:ℝ) else 0) ≤ C * Real.exp (-c*k)) :
    (𝔼 x : Board S W, if budget A x.val p ≤ s/100 then
      (budget A x.val p : ℝ)^j else 0) ≤ budgetCost A j C c := by
  have hs : Summable (fun k : ℕ => (k:ℝ)^(j+2) * Real.exp (-c)^k) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos hc
  have hu (x : Board S W) :
      (if budget A x.val p ≤ s/100 then (budget A x.val p : ℝ)^j else 0) ≤
      (128*(A:ℝ))^j * (1 + 2^j * ∑ k ∈ Icc 1 (s/100), windowWeight j x.val p k) := by
    split
    next h =>
      suffices (budget A x.val p : ℝ)^j =
          (128*(A:ℝ))^j * ((spanAt A x.val p:ℝ)+1)^j by
        rw [this]
        exact mul_le_mul_of_nonneg_left (cap_span hA j x.val p h) (by positivity)
      simp [budget,mul_pow]
    have hn := sum_nonneg (s := Icc 1 (s/100)) (fun k _ => weight_pos j x.val p k)
    positivity
  apply (expect_le_expect (fun x _ => hu x)).trans
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,← mul_expect,
    expect_sum_comm,budgetCost]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by positivity))) (by positivity)
  exact (sum_le_sum (fun k hk => window_expect j (mem_Icc.mp hk).1 hC (h k hk))).trans
    ((hs.mul_left (169*C)).sum_le_tsum _ (fun _ _ => by positivity))

theorem budget_tail (x : ℕ) (j : ℕ) (hs : 0 < s) :
    (if x ≤ s/100 then (0:ℝ) else (x:ℝ)^j) ≤ 100/(s:ℝ) * (x:ℝ)^(j+1) := by
  split
  · positivity
  next h =>
    have ht : (s:ℝ) ≤ 100*x := by exact_mod_cast (show s ≤ 100*x by omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ (x:ℝ)^j by positivity)]

theorem RunTail.large_budget (h : RunTail S W p A C c) (j : ℕ) (hs : 0 < s) :
    (𝔼 x : Board S W, if budget A x.val p ≤ s/100 then (0:ℝ)
      else (budget A x.val p:ℝ)^j) ≤ 100/(s:ℝ) * budgetCost A (j+1) C c := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.moment (j+1)) (by positivity))
  rw [mul_expect]
  exact expect_le_expect fun x _ => budget_tail _ _ hs

end Edge

namespace SmoothGrid
open Embed Moves

theorem pinned_moment {p : Plane} {A : ℕ} (hp : p ∈ openSquare) (hA : 0 < A) (j : ℕ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ᶠ s : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {a c : Lattice}, Fits n s a → MidBox a s c →
      NearTrace (plane p.1 p.2) (Embed.restrict s a W) (η*s) →
      (𝔼 y : Board (region s a) W, if Edge.budget A y.val c ≤ s/100 then
        (Edge.budget A y.val c:ℝ)^j else 0) ≤ D := by
  obtain ⟨η,C,b,hη,hC,hb,h⟩ := pinned_runs hp
  have hd := Edge.budgetCost_nonneg A j hC.le b
  refine ⟨η,Edge.budgetCost A j C b + 1,hη,by positivity,?_⟩
  filter_upwards [h] with s hs
  intro n W a c fit hc ht
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply Edge.window_moment hA j hC.le hb
  intro k hk q hq
  have hu := (mem_Icc.mp hk).2
  have h' := hs fit (hc.probe hu hq) ht k
  rwa [min_eq_left (by omega : k ≤ 2*s)] at h'

end SmoothGrid
end AlternatingHeight.Heat

end

noncomputable section
/-! A discarded long probe costs the squared clipping bound times a
higher moment, divided by the side of the window. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n s A : ℕ} {S : Finset Lattice} {W : ASM n}
  {p : Lattice} {C c T : ℝ} {q : Edge (Board S W) → ℝ}

theorem clipped_site (hA : 0 < A) (hq : ∀ e, |q e| ≤ T)
    (x : Board S W) (p : Lattice) :
    (∑ e ∈ through x p, q e^2) ≤ 8*T^2*(budget A x.val p:ℝ)^2 := by
  have hm := through_poly hA x p 0
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one,Nat.add_zero] at hm
  apply (sum_le_sum (s := through x p) (fun e _ => sq_le_sq.mpr
    ((hq e).trans (le_abs_self T)))).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq (by ring)

theorem RunTail.large_clipped (h : RunTail S W p A C c) (j : ℕ) (hs : 0 < s)
    (hq : ∀ e, |q e| ≤ T) :
    (𝔼 x : Board S W, if budget A x.val p ≤ s/100 then (0:ℝ)
      else (budget A x.val p:ℝ)^j * ∑ e ∈ through x p, q e^2) ≤
      8*T^2 * (100/(s:ℝ) * budgetCost A (j+2+1) C c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.large_budget (j+2) hs) (by positivity))
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  split
  · simp
  exact (mul_le_mul_of_nonneg_left (clipped_site h.margin hq x p)
    (by positivity)).trans_eq (by rw [pow_add]; ring)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! An averaged comparison conditioned on the exterior. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MarkComponent

open Moves Contour Embed SmoothGrid Edge

variable {n s A j : ℕ} {S : Finset Lattice} {W : ASM n} {a c : Lattice}
    {x : Board S W} {b D L u : ℝ}

local notation "Mark" => Edge (Board S W)
local notation "R" => Board.rank S W

def short (q : Mark → ℝ) (s A j : ℕ) (x : Board S W) (c : Lattice) :=
  if budget A x.val c ≤ s/100 then weighted q A j x c else 0

theorem short_nonneg (q : Mark → ℝ) (x : Board S W) :
    0 ≤ short q s A j x c := by
  have := atSite_nonneg q x c
  unfold short weighted
  split <;> positivity

theorem site_pair (q : Mark → ℝ) (hA : 0 < A) (hs : 8 ≤ s) (fit : Fits n s a)
    (hc : CoreBox a s c) (h : region s a ⊆ S)
    (y z : Board (region s a) x.val) :
    short q s A j (lift h x y) c * (if c ∈ pits z.val then (1:ℝ) else 0) ≤
      16 * (if budget A y.val c ≤ s/100 then (budget A y.val c:ℝ)^(j+2) else 0) *
        (atSite q (lift h x z) c + factor s * patchCost R q s a x.val) := by
  have hn := add_nonneg (atSite_nonneg q (lift h x z) c)
    (mul_nonneg (factor_pos (show 0 < s by omega)).le (patchCost_nonneg R q s a x.val))
  by_cases ht : budget A y.val c ≤ s/100
  · rw [ite_eq_left ht]
    by_cases hp : c ∈ pits z.val
    · rw [ite_eq_left hp,mul_one,short,show (lift h x y).val = y.val by rfl,ite_eq_left ht,weighted]
      have hm := through_poly hA (lift h x y) c 0
      simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one,Nat.add_zero] at hm
      have hk := sum_le_sum (s := through (lift h x y) c) fun e he =>
        one_mark q hs fit hc (y := lift h x y) (z := lift h x z) y.fixed z.fixed he
          ((length_le_budget hA he).trans (show budget A y.val c ≤ s/8 by omega)) hp
      rw [sum_const,nsmul_eq_mul] at hk
      have hd := hk.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) hn))
      refine (mul_le_mul_of_nonneg_left hd (pow_nonneg (Nat.cast_nonneg _) j)).trans_eq ?_
      simp only [lift,pow_add]
      ring
    rw [ite_eq_right hp,mul_zero]
    exact mul_nonneg (by positivity) hn
  rw [short,show (lift h x y).val = y.val by rfl,ite_eq_right ht,ite_eq_right ht]
  simp

theorem short_window (q : Mark → ℝ) (hA : 0 < A) (hs : 8 ≤ s) (fit : Fits n s a)
    (hc : CoreBox a s c) (h : region s a ⊆ S) (hb : 0 < b)
    (hp : b ≤ 𝔼 z : Board (region s a) x.val, if c ∈ pits z.val then (1:ℝ) else 0)
    (hm : (𝔼 y : Board (region s a) x.val,
      if budget A y.val c ≤ s/100 then (budget A y.val c:ℝ)^(j+2) else 0) ≤ D) :
    (𝔼 y : Board (region s a) x.val, short q s A j (lift h x y) c) ≤
      (16*D/b) * ((𝔼 z : Board (region s a) x.val, atSite q (lift h x z) c) +
        factor s * patchCost R q s a x.val) := by
  have hh := expect_le_expect (s := univ) fun y _ =>
    expect_le_expect (s := univ) fun z _ => site_pair (x := x) (j := j) q hA hs fit hc h y z
  simp_rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at hh
  rw [← expect_mul,← expect_mul,← mul_expect] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  exact (mul_le_mul_of_nonneg_left hp (expect_nonneg fun _ _ => short_nonneg q _)).trans
    (hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
      (add_nonneg (expect_nonneg fun _ _ => atSite_nonneg q _ _)
        (mul_nonneg (factor_pos (by omega)).le (patchCost_nonneg R q s a x.val)))))

theorem short_large {q : Mark → ℝ} (hA : 0 < A) (hq : ∀ e, |q e| ≤ L) (hu : 0 < u)
    (x : Board S W) : short q s A j x c ≤
      8 * L^2 * (u * (budget A x.val c:ℝ)^((j+2)*2) + 1/u) := by
  unfold short weighted
  split
  · refine (mul_le_mul_of_nonneg_left (clipped_site hA hq x c) (by positivity)).trans ?_
    have h (z : ℝ) : z ≤ u * z^2 + 1/u := by
      rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hu]
      nlinarith only [sq_nonneg (u*z-1/2)]
    rw [pow_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _) (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  · positivity

theorem short_average {q : Mark → ℝ} (hA : 0 < A) (hs : 8 ≤ s)
    (fit : Fits n s a) (hc : CoreBox a s c) (h : region s a ⊆ S)
    (hb : 0 < b) (hD : 0 < D) (hu : 0 < u) (hq : ∀ e, |q e| ≤ L)
    (good : Board S W → Prop) (hp : ∀ x, good x →
      b ≤ 𝔼 z : Board (region s a) x.val, if c ∈ pits z.val then (1:ℝ) else 0)
    (hm : ∀ x, good x → (𝔼 y : Board (region s a) x.val,
      if budget A y.val c ≤ s/100 then (budget A y.val c:ℝ)^(j+2) else 0) ≤ D)
    (x : Board S W) :
    (𝔼 y : Board (region s a) x.val, short q s A j (lift h x y) c) ≤
      (16*D/b) * ((𝔼 z : Board (region s a) x.val, atSite q (lift h x z) c) +
        factor s * patchCost R q s a x.val) + 8*L^2 *
        (u * (𝔼 y : Board (region s a) x.val, (budget A y.val c:ℝ)^((j+2)*2)) +
         (if good x then (0:ℝ) else 1)/u) := by
  by_cases hg : good x
  · refine le_add_of_le_of_nonneg (short_window q hA hs fit hc h hb (hp x hg) (hm x hg)) ?_
    have h₀ : 0 ≤ 𝔼 y : Board (region s a) x.val, (budget A y.val c:ℝ)^((j+2)*2) :=
      expect_nonneg fun _ _ => by positivity
    rw [ite_eq_left hg,zero_div,add_zero]
    positivity
  have hn := add_nonneg (expect_nonneg (s := univ) fun z _ => atSite_nonneg q (lift h x z) c)
    (mul_nonneg (factor_pos (show 0<s by omega)).le (patchCost_nonneg R q s a x.val))
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) hn) ?_
  have ht := expect_le_expect (s := univ) fun y _ =>
    short_large (j := j) (s := s) (c := c) hA hq hu (lift h x y)
  rw [← mul_expect,expect_add_distrib,← mul_expect,Fintype.expect_const] at ht
  rw [ite_eq_right hg]
  exact ht

end AlternatingHeight.Heat.MarkComponent
