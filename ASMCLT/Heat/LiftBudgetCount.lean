module

public import ASMCLT.Heat.LiftUpper
public import ASMCLT.Heat.SpatialBudgetTile

@[expose] public section

noncomputable section
/-! A changing lower endpoint crosses one board move, except at a
common upper endpoint. Its link weight is controlled by the crossing rate. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Rank

variable {V : Type} [DistribLattice V] [Fintype V] (R : Rank V)
    {e f : Edge V} {i : Diagram V}

def moveRate (e : Edge V) := R.graph.mult e / R.graph.len e

omit [Fintype V] in
theorem moveRate_pos (e : Edge V) : 0 < R.moveRate e :=
  div_pos (R.graph.mult_pos e) (R.graph.len_pos e)

private theorem straight_link (h : e.hi = f.lo) :
    R.graph.link R.z R.coeff e f ≤ R.graph.mult e * R.graph.mult f := by
  have hl : e.lo < f.lo := h ▸ e.lt
  have hh : e.hi ≠ f.hi := h.symm ▸ f.lt.ne
  rw [Network.link,ite_eq_right (step_ne h),R.M_step h]
  have hs : 0 ≤ ∑ i, R.update e f i := by
    apply sum_nonneg
    intro i _
    by_cases hi : R.update e f i = 0
    · exact hi.ge
    rw [R.step_eval (i := i) (e := e) (f := f) ⟨h,R.parallel_has hl hh hi⟩]
    exact div_nonneg (mul_nonneg (R.graph.len_pos _).le (R.graph.len_pos _).le)
      (R.denom_pos _).le
  linarith

def Bridge (e f : Edge V) := ∃ u : Edge V, u.lo = e.lo ∧ u.hi = f.lo ∧
  R.graph.link R.z R.coeff e f ≤ R.graph.len e * R.graph.mult f * R.moveRate u

private theorem crossing_bound (h : ChainDiamond e.lo e.hi f.hi f.lo) : R.Bridge e f := by
  let u := Edge.mk h.2.1.1
  refine ⟨u,rfl,rfl,?_⟩
  rw [R.parallel_eq h]
  have ha := R.r_pos h.2.1.1.1
  have hb := R.r_pos f.lt
  have hc := R.graph.len_pos e
  have hd := R.graph.len_pos f
  refine (div_le_div_of_nonneg_left (mul_pos hc hd).le (mul_pos ha hb)
    (le_max_right _ _)).trans_eq ?_
  change R.graph.len e * R.graph.len f /
    (R.graph.len u / R.graph.mult u * (R.graph.len f / R.graph.mult f)) =
      R.graph.len e * R.graph.mult f * (R.graph.mult u / R.graph.len u)
  have := R.graph.len_pos u
  have := R.graph.mult_pos u
  have := R.graph.mult_pos f
  field_simp

private theorem step_bridge (h : e.hi = f.lo) : R.Bridge e f := by
  refine ⟨e,rfl,h,(R.straight_link h).trans_eq ?_⟩
  unfold moveRate
  have := R.graph.len_pos e
  field_simp

private theorem by_diamond {x v y w : V}
    (h : ChainDiamond x v y w) (he : Across x v y e) (hf : Across x w y f)
    (hl : e.lo ≠ f.lo) (hh : e.hi ≠ f.hi) : R.Bridge e f ∨ R.Bridge f e := by
  rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rcases hf with ⟨c,d⟩|⟨c,d⟩
  · exact (hl (a.trans c.symm)).elim
  · exact Or.inl (R.crossing_bound (by rw [a,b,c,d]; exact h))
  · exact Or.inr (R.crossing_bound (by rw [a,b,c,d]; exact h.symm))
  exact (hh (b.trans d.symm)).elim

private theorem opposed_bridge (h : Opposed e f i)
    (hl : e.lo ≠ f.lo) (hh : e.hi ≠ f.hi) : R.Bridge e f ∨ R.Bridge f e := by
  rcases i.valid with ⟨_,_,hw⟩ | hd
  · unfold Opposed Across at h
    have := e.lt.ne
    have := f.lt.ne
    grind
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact R.by_diamond hd a b hl hh
  exact R.by_diamond hd.symm a b hl hh

theorem bridge (hp : 0 < R.graph.link R.z R.coeff e f)
    (hl : e.lo ≠ f.lo) (hh : e.hi ≠ f.hi) : R.Bridge e f ∨ R.Bridge f e := by
  by_cases a : e.hi = f.lo
  · exact Or.inl (R.step_bridge a)
  by_cases b : f.hi = e.lo
  · exact Or.inr (R.step_bridge b)
  have hn : e ≠ f := fun h => hl (h ▸ rfl)
  rw [Network.link,ite_eq_right hn,Network.M,R.incidence,ite_eq_right hl,
    ite_eq_right hh,ite_eq_right a,ite_eq_right (Ne.symm b),sub_zero,sub_zero,zero_add,
    neg_pos] at hp
  change (∑ i, R.update e f i) < 0 at hp
  obtain ⟨i,hi⟩ : ∃ i, R.update e f i < 0 := by
    by_contra! h
    exact hp.not_ge (sum_nonneg fun i _ => h i)
  have he := R.z_trichotomy i e
  have hf := R.z_trichotomy i f
  have hu := R.graph.len_pos e
  have hv := R.graph.len_pos f
  have hw := R.coeff_pos i
  unfold update at hi
  apply R.opposed_bridge (i := i) _ hl hh
  rcases he with ⟨h,u⟩|⟨h,u⟩|u <;> rcases hf with ⟨k,v⟩|⟨k,v⟩|v <;> rw [u,v] at hi
  all_goals first | exact Or.inl ⟨h,k⟩ | exact Or.inr ⟨h,k⟩ |
    (try simp only [mul_neg,neg_mul,neg_neg,mul_zero,zero_mul] at hi
     exact (not_lt_of_ge (by positivity) hi).elim)

end AlternatingHeight.Heat.Rank

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Edge
open Moves

section
/-! Board gradients of a lifted field control changes across all marked
links for a fixed point in the support of the starting mark. -/

variable {n A : ℕ} {W : ASM n} {p : Lattice} {ε : ℝ}
local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
variable {R : Rank (Board (sites n) W)} {e f u : Edge (Board (sites n) W)} {x y : Board (sites n) W}

def moveCost (R : Rank V) (H : V → ℝ) (u : E) :=
  R.moveRate u * (H u.hi-H u.lo)^2

def pointCost (R : Rank V) (H : V → ℝ) (x : V) :=
  ∑ u : E with Incident x u, moveCost R H u

theorem moveCost_nonneg (R : Rank V) (H : V → ℝ) (u : E) :
    0 ≤ moveCost R H u := mul_nonneg (R.moveRate_pos _).le (sq_nonneg _)

theorem pointCost_nonneg (R : Rank V) (H : V → ℝ) (x : V) :
    0 ≤ pointCost R H x := sum_nonneg fun _ _ => moveCost_nonneg _ _ _

theorem moveCost_le (hi : Incident x u) (R : Rank V) (H : V → ℝ) :
    moveCost R H u ≤ pointCost R H x :=
  single_le_sum (f := moveCost R H) (fun _ _ => moveCost_nonneg _ _ _)
    (mem_filter.mpr ⟨mem_univ _,hi⟩)

local notation "F" => Board.rank (sites n) W

theorem moveCost_four (h : LocalRule R) (H : V → ℝ) (u : E) :
    moveCost R H u ≤ 4 * moveCost (F) H u := by
  have h₀ := bulk_four W
  rw [moveCost,moveCost,Rank.moveRate,Rank.moveRate,h.len,h₀.len,
    ← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((h.mult u).trans (le_mul_of_one_le_right (by norm_num) (h₀.lower u))) (by positivity))
      (sq_nonneg _)

private theorem jump_four (hi : Incident x u) (hl : (#u.support:ℝ) ≤ load A x.val p)
    (H : V → ℝ) :
    (H u.hi-H u.lo)^2 ≤ load A x.val p * pointCost (F) H x := by
  have hp := (F).graph.len_pos u
  have ht : (H u.hi-H u.lo)^2 ≤ (F).graph.len u * moveCost (F) H u := by
    rw [moveCost,Rank.moveRate,← mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact le_mul_of_one_le_left (sq_nonneg _) ((bulk_four W).lower _)
  rw [← (bulk_four W).len u] at hl
  exact ht.trans (mul_le_mul hl (moveCost_le hi _ _) (moveCost_nonneg _ _ _) (hp.le.trans hl))

private theorem pointWidth (hA : 0 < A) (hp : p ∈ e.support) (hi : Incident x e)
    (h : LocalRule R) (hl : 0 < R.graph.link R.z R.coeff e f) :
    f ∈ cluster f.lo p (budget A x.val p ^ 2) := by
  obtain ⟨q,hq⟩ := card_pos.mp f.support_pos
  exact mem_cluster.mpr ⟨Or.inl rfl,q,hq,h.link_range_side hA hp hi hl hq⟩

private theorem pointRadius (hA : 0 < A) (hy : Close x y)
    (hg : e ∈ cluster y p (budget A x.val p ^ 2)) :
    (#e.support:ℝ) ≤ load A x.val p := by
  have hh := hy.radius_load hA (pow_pos (by have := budget_lower hA x.val p; omega) 2) le_rfl hg
  exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hh

private theorem pointInitial (hA : 0 < A) (hp : p ∈ e.support) (hi : Incident x e) :
    (#e.support:ℝ) ≤ load A x.val p :=
  pointRadius hA (Close.refl x) (mem_cluster.mpr ⟨hi,p,hp,by simp [Sweep.mem_square]⟩)

private theorem bridge_jump (h : LocalRule R) {L : ℝ} (he : R.graph.len e ≤ L)
    (hb : R.Bridge e f) (H : V → ℝ) :
    ∃ u : E, u.lo = e.lo ∧ u.hi = f.lo ∧
      R.graph.link R.z R.coeff e f * (H e.lo-H f.lo)^2 ≤
        16 * L * moveCost (F) H u := by
  obtain ⟨u,a,b,c⟩ := hb
  have hL := (R.graph.len_pos e).trans_le he
  refine ⟨u,a,b,(mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans ?_⟩
  rw [mul_assoc,← a,← b,sub_sq_comm]
  apply (mul_le_mul (mul_le_mul he (h.mult f) (R.graph.mult_pos _).le hL.le)
    (moveCost_four h H u) (moveCost_nonneg _ _ _) (by positivity)).trans_eq
  ring

private def pairCluster (x : V) (p : Lattice) (A : ℕ) (u : E) :=
  cluster u.lo p (budget A x.val p ^ 2) ∪ cluster u.hi p (budget A x.val p ^ 2)

private theorem cluster_cost (hA : 0 < A) (x : V) (H : V → ℝ) (p : Lattice) :
    (∑ f : E, ∑ u : E with Incident x u,
      if f ∈ pairCluster x p A u then moveCost (F) H u else 0) ≤
      2 * load A x.val p * pointCost (F) H x := by
  rw [sum_comm,pointCost,mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hi := (mem_filter.mp hu).2
  have ht : 0 < budget A x.val p ^ 2 := pow_pos (by have := budget_lower hA x.val p; omega) 2
  rw [← sum_filter,show (univ.filter (· ∈ pairCluster x p A u)) = pairCluster x p A u by ext; simp,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (moveCost_nonneg _ _ _)
  unfold pairCluster
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add,two_mul]
  exact add_le_add ((hi.close (Or.inl rfl)).card_load hA ht le_rfl)
    ((hi.close (Or.inr rfl)).card_load hA ht le_rfl)

private theorem off_top (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support)
    (hl : 0 < R.graph.link R.z R.coeff e f) (ha : e.lo ≠ f.lo) (hb : e.hi ≠ f.hi)
    (H : V → ℝ) :
    R.graph.link R.z R.coeff e f * (H e.lo-H f.lo)^2 ≤
      16 * load A e.lo.val p * ∑ u : E with Incident e.lo u,
        if f ∈ pairCluster e.lo p A u then moveCost (F) H u else 0 := by
  have hw := pointWidth hA hp (Or.inl rfl) h hl
  have hm (u : E) (hu : Incident e.lo u) (hv : Incident f.lo u) :
      moveCost (F) H u ≤ ∑ b : E with Incident e.lo b,
        if f ∈ pairCluster e.lo p A b then moveCost (F) H b else 0 := by
    have hf : f ∈ pairCluster e.lo p A u := by
      rcases hv with h|h
      · apply mem_union_left
        rwa [h]
      apply mem_union_right
      rwa [h]
    apply le_trans _ (single_le_sum (fun _ _ => ?_) (mem_filter.mpr ⟨mem_univ u,hu⟩))
    · rw [ite_eq_left hf]
    split
    · exact moveCost_nonneg _ _ _
    exact le_rfl
  have hg : 0 ≤ 16 * load A e.lo.val p := by unfold load; positivity
  rcases R.bridge hl ha hb with hr|hr
  · have he := (h.len e).trans_le (pointInitial hA hp (Or.inl rfl))
    obtain ⟨u,a,b,c⟩ := bridge_jump h he hr H
    exact c.trans (mul_le_mul_of_nonneg_left (hm u (Or.inl a) (Or.inr b)) hg)
  have hc : Close e.lo f.lo := by
    obtain ⟨u,a,b,_⟩ := hr
    exact Incident.close (e := u) (Or.inr b) (Or.inl a)
  obtain ⟨u,a,b,c⟩ := bridge_jump h ((h.len f).trans_le (pointRadius hA hc hw)) hr H
  rw [Network.link_symm,sub_sq_comm]
  exact c.trans (mul_le_mul_of_nonneg_left (hm u (Or.inr b) (Or.inl a)) hg)

private theorem at_top (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support)
    (hl : 0 < R.graph.link R.z R.coeff e f) (ha : e.lo ≠ f.lo) (hb : e.hi = f.hi)
    (H : V → ℝ) :
    R.graph.link R.z R.coeff e f * (H e.lo-H f.lo)^2 ≤
      (if f.support = e.support then (0:ℝ) else R.graph.link R.z R.coeff e f) *
      (4 * load A e.hi.val p * pointCost (F) H e.hi) := by
  have hs : f.support ≠ e.support := fun ht =>
    ha ((eq_of_support (j := true) hb ht.symm) ▸ rfl)
  have h₁ := jump_four (u := e) (Or.inr rfl) (pointInitial hA hp (Or.inr rfl)) H
  have hx : Close e.hi f.lo := Incident.close (e := f) (Or.inr hb.symm) (Or.inl rfl)
  have h₂ := jump_four (u := f) (Or.inr hb.symm)
    (pointRadius hA hx (pointWidth hA hp (Or.inr rfl) h hl)) H
  rw [← hb] at h₂
  rw [ite_eq_right hs]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [h₁,h₂,sq_nonneg (H e.hi - H e.lo + (H e.hi - H f.lo))]) hl.le

def pointPrice (A : ℕ) (H : V → ℝ) (x : V) (p : Lattice) :=
  (budget A x.val p : ℝ)^60 * pointCost (F) H x

theorem point_change (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support) (H : V → ℝ) :
    (∑ f : E, R.graph.link R.z R.coeff e f * (H e.lo-H f.lo)^2) ≤
      2048 * (pointPrice A H e.lo p + pointPrice A H e.hi p) := by
  let a (f : E) := 16 * load A e.lo.val p * ∑ u : E with Incident e.lo u,
        if f ∈ pairCluster e.lo p A u then moveCost (F) H u else 0
  let b (f : E) := (if f.support = e.support then (0:ℝ) else R.graph.link R.z R.coeff e f) *
      (4 * load A e.hi.val p * pointCost (F) H e.hi)
  have hn (f) : 0 ≤ a f := by
    exact mul_nonneg (by unfold load; positivity)
      (sum_nonneg fun _ _ => ite_nonneg (moveCost_nonneg _ _ _) le_rfl)
  have hb (f) : 0 ≤ b f := by
    exact mul_nonneg (ite_nonneg le_rfl (R.link_nonneg _ _))
      (mul_nonneg (by unfold load; positivity) (pointCost_nonneg _ _ _))
  refine le_trans (b := ∑ f, (a f + b f)) (sum_le_sum fun f _ => ?_) ?_
  · have h0 := add_nonneg (hn f) (hb f)
    rcases (R.link_nonneg e f).eq_or_lt with hz|hl
    · rw [← hz,zero_mul]; exact h0
    by_cases ha : e.lo = f.lo
    · rw [ha,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact h0
    by_cases hh : e.hi = f.hi
    · exact (at_top h hA hp hl ha hh H).trans (le_add_of_nonneg_left (hn f))
    exact (off_top h hA hp hl ha hh H).trans (le_add_of_nonneg_right (hb f))
  rw [sum_add_distrib,mul_add]
  have h1 (x : V) : (1:ℝ) ≤ budget A x.val p := by
    exact_mod_cast (show 1 ≤ budget A x.val p from le_trans (by decide) (budget_lower hA _ _))
  apply add_le_add
  · unfold a
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (cluster_cost hA e.lo H p)
      (by unfold load; positivity)).trans ?_
    rw [pointPrice,load]
    have ht := pow_le_pow_right₀ (h1 e.lo) (by decide : 24 ≤ 60)
    have hh := pointCost_nonneg (F) H e.lo
    linarith only [mul_le_mul_of_nonneg_right ht hh,
      mul_nonneg (pow_nonneg (show (0:ℝ) ≤ budget A e.lo.val p by positivity) 60) hh]
  · unfold b
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (h.upper_mass hA hp)
      (mul_nonneg (by unfold load; positivity) (pointCost_nonneg _ _ _))).trans ?_
    rw [pointPrice,load]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (h1 e.hi)
      (by decide : 48 ≤ 60)) (pointCost_nonneg (F) H e.hi)]
end

section
/-! Changes at both endpoints of a mark can be counted at the board. -/

variable {n : ℕ} {W : ASM n}
local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)

theorem incident_sum (e : E) (f : V → ℝ) :
    (∑ x : V, if Incident x e then f x else 0) = f e.hi + f e.lo := by
  rw [← sum_filter,show (univ.filter fun x => Incident x e) = {e.hi,e.lo} by
    ext; simp [Incident,or_comm,eq_comm],Finset.sum_pair e.lt.ne.symm]

theorem endpoint_sum (f : V → E → ℝ) :
    (∑ e : E, (f e.hi e + f e.lo e)) =
       ∑ x : V, ∑ e : E with Incident x e, f x e := by
  simp only [sum_filter]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun e _ => (incident_sum e (fun x => f x e)).symm

theorem pointCost_sum (R : Rank V) (H : V → ℝ) :
    (∑ x, pointCost R H x) = 2*R.graph.energy H := by
  unfold pointCost
  rw [← endpoint_sum (fun _ e => moveCost R H e),Network.energy,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have := R.graph.len_pos e
  change _ = 2 * (R.graph.mass e * ((H e.hi-H e.lo)/R.graph.len e)^2)
  rw [moveCost,Rank.moveRate,Network.mass]
  field_simp
  ring
end

section
/-! Split the marked form into a spatial cost at a frozen board and a
board cost at a fixed spatial point. -/

variable {n A : ℕ} {W : ASM n} {K : Set Plane}
    {R : Rank (Board (sites n) W)} {e : Edge (Board (sites n) W)}
    {J : Board (sites n) W → Plane → ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "F" => Board.rank (sites n) W

def lift (R : Rank V) (J : V → Plane → ℝ) (e : E) :=
  sampled R (J e.lo) e

def boardPiece (R : Rank V) (J : V → Plane → ℝ) (e f : E) :=
  R.graph.link R.z R.coeff e f * (lift R J e - sampled R (J f.lo) e)^2

private theorem boardPiece_nonneg (R : Rank V) (J : V → Plane → ℝ) (e f : E) :
    0 ≤ boardPiece R J e f := mul_nonneg (R.link_nonneg _ _) (sq_nonneg _)

private theorem lift_change (R : Rank V) (J : V → Plane → ℝ) (e f : E) :
    R.graph.link R.z R.coeff e f * (lift R J e - lift R J f)^2 ≤
      2 * (R.graph.link R.z R.coeff e f * (lift R J e - sampled R (J e.lo) f)^2 +
        boardPiece R J f e) := by
  rw [boardPiece,Network.link_symm _ _ _ f e,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [sq_nonneg (lift R J e + lift R J f - 2*sampled R (J e.lo) f)])
      (R.link_nonneg _ _)

private theorem split_energy {ε : ℝ} (h : Bulk R ε) (J : V → Plane → ℝ) (e : E) :
    localEnergy R (lift R J) e ≤
      2 * localEnergy R (sampled R (J e.lo)) e + 2*(n:ℝ)^2 * ∑ f, boardPiece R J f e := by
  by_cases he : lift R J e = 0
  · unfold lift at he
    simp only [localEnergy,lift,he,ite_true,mul_zero,zero_add]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => boardPiece_nonneg ..)
  have hj := sum_le_sum (s := univ) fun f _ => lift_change R J e f
  rw [← mul_sum,sum_add_distrib] at hj
  unfold lift at he hj ⊢
  rw [localEnergy,localEnergy,ite_eq_right he,ite_eq_right he]
  have hk := mul_nonneg (h.kill e) (sq_nonneg (sampled R (J e.lo) e))
  linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg (n:ℝ)),
    mul_nonneg (sq_nonneg (n:ℝ)) hk]

theorem form_split {ε : ℝ} (h : Bulk R ε) (J : V → Plane → ℝ) (hn : 0 < n) :
    R.graph.form R.z R.coeff (lift R J) ≤
      2 * (∑ e, localEnergy R (sampled R (J e.lo)) e) / (n:ℝ)^2 +
      2 * ∑ e, ∑ f, boardPiece R J e f := by
  have hu := (localEnergy_sum R (lift R J)).trans
    (sum_le_sum fun e _ => split_energy h J e)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (f := fun e f => boardPiece R J f e)] at hu
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)^2 by positivity)).mp
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  exact hu.trans_eq (by ring)

theorem sample_difference (h : LocalRule R) (hJ : ∀ x, Effective.Test K (J x))
    (e : E) (x y : V) :
    (sampled R (J x) e - sampled R (J y) e)^2 ≤
      ∑ p ∈ e.support ∩ meshRegion n K, (J x (meshPoint n p) - J y (meshPoint n p))^2 := by
  let v (p : Lattice) := J x (meshPoint n p) - J y (meshPoint n p)
  have hz (p) (hp : p ∈ e.support) (hn : p ∉ e.support ∩ meshRegion n K) : v p ^ 2 = 0 := by
    have hq : meshPoint n p ∉ K := fun hk =>
      hn (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨e.support_site hp,hk⟩⟩)
    have he (u : V) : J u (meshPoint n p) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hu => hq ((hJ u).2.2 hu)
    simp [v,he]
  rw [sum_subset inter_subset_left hz,sampled,sampled,h.avg_eq,h.avg_eq,
    ← sub_div,← sum_sub_distrib,div_pow]
  have ht : (1:ℝ) ≤ #e.support := by exact_mod_cast (show 1 ≤ #e.support from e.support_pos)
  rw [div_le_iff₀ (by positivity)]
  exact (sq_sum_le_card_mul_sum_sq (s := e.support) (f := v)).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide)) (sum_nonneg fun _ _ => sq_nonneg _))

def markPrice (A : ℕ) (K : Set Plane) (J : V → Plane → ℝ) (x : V) (e : E) :=
  ∑ p ∈ e.support ∩ meshRegion n K, pointPrice A (fun y => J y (meshPoint n p)) x p

theorem board_piece (h : LocalRule R) (hA : 0 < A) (hJ : ∀ x, Effective.Test K (J x))
    (e : E) :
    ∑ f, boardPiece R J e f ≤
      2048 * (markPrice A K J e.hi e + markPrice A K J e.lo e) := by
  have ht (f : E) (_ : f ∈ (univ : Finset E)) :=
    mul_le_mul_of_nonneg_left (sample_difference h hJ e e.lo f.lo) (R.link_nonneg e f)
  refine (sum_le_sum ht).trans ?_
  simp_rw [mul_sum]
  unfold markPrice
  rw [sum_comm,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [add_comm (pointPrice A _ e.hi p)]
  exact point_change h hA (mem_inter.mp hp).1 (fun y => J y (meshPoint n p))

theorem board_total (h : LocalRule R) (hA : 0 < A) (hJ : ∀ x, Effective.Test K (J x)) :
    ∑ e, ∑ f, boardPiece R J e f ≤
      16384 * ∑ x : V, ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
        pointCost (F) (fun y => J y (meshPoint n p)) x := by
  refine (sum_le_sum (s := univ) (fun e _ => board_piece h hA hJ e)).trans ?_
  rw [← mul_sum,endpoint_sum,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hs (e : E) : markPrice A K J x e =
      ∑ p ∈ meshRegion n K, if p ∈ e.support then
        pointPrice A (fun y => J y (meshPoint n p)) x p else 0 := by
    rw [markPrice,← sum_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [hs]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter,show ((univ.filter (Incident x)).filter fun e => p ∈ e.support) =
    through x p by ext; simp [mem_through,Incident],sum_const,nsmul_eq_mul,pointPrice]
  have hc : (#(through x p):ℝ) ≤ 8 * (budget A x.val p:ℝ)^2 := by
    exact_mod_cast through_card (x := x) (p := p) (fun _ he => length_le_budget hA he)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by positivity) (pointCost_nonneg _ _ _))) (by norm_num : (0:ℝ) ≤ 2048)).trans_eq ?_
  ring
end

section
/-! Finite estimates of the lifted energy for a
finite family of tests. -/

variable {n A : ℕ} {W : ASM n} {K : Set Plane}
    {R : Rank (Board (sites n) W)} {e : Edge (Board (sites n) W)}
    {J : Board (sites n) W → Plane → ℝ}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "F" => Board.rank (sites n) W
variable {B L ε : ℝ}

private theorem site_price (h : LocalRule R) (hA : 0 < A) (hn : A ≤ n)
    (hm : ∀ p ∈ meshRegion n K, Sweep.square p (n/A) ⊆ sites n)
    (hJ : ∀ x, Effective.Test K (J x))
    (hr : ∀ x, Effective.Regular (J x) L) (hb : ∀ x z, |J x z| ≤ B) (e : E) :
    localEnergy R (sampled R (J e.lo)) e ≤
    ∑ p ∈ meshRegion n K, if p ∈ e.support then
      localSlope (J e.lo) n (L^2 + A^4*B^2) p * (budget A e.lo.val p:ℝ)^60 else 0 := by
  have ht (x : V) (p : Lattice) : 0 ≤ localSlope (J x) n (L^2 + A^4*B^2) p :=
    by unfold localSlope; positivity
  have h0 (p) (_ : p ∈ meshRegion n K) :
      0 ≤ if p ∈ e.support then
        localSlope (J e.lo) n (L^2 + A^4*B^2) p * (budget A e.lo.val p:ℝ)^60 else 0 :=
    ite_nonneg (mul_nonneg (ht _ _) (by positivity)) le_rfl
  by_cases hne : sampled R (J e.lo) e = 0
  · rw [localEnergy,ite_eq_left hne]
    exact sum_nonneg h0
  obtain ⟨p,hp,hs⟩ := h.sample_support (hJ _) hne
  have hT : p ∈ meshRegion n K := mem_filter.mpr ⟨e.support_site hp,hs⟩
  exact (localEnergy_le h hA hn hp (hm p hT) (hr _) (hb _)).trans
    ((ite_eq_left hp).symm.trans_le (single_le_sum h0 hT))

theorem spatial_price (h : LocalRule R) (hA : 0 < A) (hn : A ≤ n)
    (hm : ∀ p ∈ meshRegion n K, Sweep.square p (n/A) ⊆ sites n)
    (hJ : ∀ x, Effective.Test K (J x))
    (hr : ∀ x, Effective.Regular (J x) L) (hb : ∀ x z, |J x z| ≤ B) :
    (∑ e, localEnergy R (sampled R (J e.lo)) e) ≤
    32768 * ∑ x : V, ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
      (‖fderiv ℝ (J x) (meshPoint n p)‖^2 + (L^2 + A^4*B^2)/(n:ℝ)^2) := by
  let v (x : V) (p : Lattice) :=
    localSlope (J x) n (L^2 + A^4*B^2) p * (budget A x.val p:ℝ)^60
  have hv (x : V) (p : Lattice) : 0 ≤ v x p := by unfold v localSlope; positivity
  refine (sum_le_sum (s := univ) (fun e _ => site_price h hA hn hm hJ hr hb e)).trans ?_
  rw [sum_comm,sum_comm (s := (univ : Finset V)),mul_sum]
  refine sum_le_sum fun p _ => ?_
  refine le_trans (b := ∑ x : V, ∑ _e ∈ through x p, v x p) ?_ ?_
  · have hu (x : V) : through x p = univ.filter (· ∈ through x p) := by ext; simp
    simp_rw [show ∀ x : V, (∑ _e ∈ through x p, v x p) = ∑ e, if e ∈ through x p then v x p else 0 from fun x => by rw [← sum_filter,← hu]]
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_le_sum fun e _ => ?_
    apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (hv _ _) le_rfl) (mem_univ e.lo))
    by_cases hp : p ∈ e.support
    · rw [ite_eq_left hp,ite_eq_left (mem_through.mpr ⟨Or.inl rfl,hp⟩)]
    rw [ite_eq_right hp]
    exact ite_nonneg (hv _ _) le_rfl
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (#(through x p):ℝ) ≤ 8 * (budget A x.val p:ℝ)^2 := by
    exact_mod_cast through_card (x := x) (p := p) (fun _ he => length_le_budget hA he)
  refine (mul_le_mul_of_nonneg_right hc (hv x p)).trans_eq ?_
  unfold v localSlope
  ring

theorem lift_finite (h : Bulk R ε) (hA : 0 < A) (hn : A ≤ n)
    (hm : ∀ p ∈ meshRegion n K, Sweep.square p (n/A) ⊆ sites n)
    (hJ : ∀ x, Effective.Test K (J x))
    (hr : ∀ x, Effective.Regular (J x) L) (hb : ∀ x z, |J x z| ≤ B) :
    normalizer (sites n) W * R.graph.form R.z R.coeff (lift R J) ≤
      65536 * ((𝔼 x : V, ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
        (‖fderiv ℝ (J x) (meshPoint n p)‖^2 + (L^2 + A^4*B^2)/(n:ℝ)^2))/(n:ℝ)^2) +
      32768 * (𝔼 x : V, ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
        pointCost (F) (fun y => J y (meshPoint n p)) x) := by
  have hs := spatial_price h.toLocalRule hA hn hm hJ hr hb
  have ht := board_total h.toLocalRule hA hJ
  have hu := (form_split h J (hA.trans_le hn)).trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg (n:ℝ))) (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)))
  refine (mul_le_mul_of_nonneg_left hu (normalizer_pos _ _).le).trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,normalizer]
  ring
end

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! A changed run budget forces the move to meet a neighborhood whose
radius is controlled by the larger endpoint budget. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Contour Edge

variable {n A : ℕ} {W : ASM n} {p : Lattice}
    {x y : Board (sites n) W} {e : Edge (Board (sites n) W)}

private theorem same_out (hx : Incident x e) (hy : Incident y e) (hp : p ∉ e.support) :
    table x.val p = table y.val p := by
  by_cases hn : 0 < n
  · let q : Lattice := (min (max p.1 0) n, min (max p.2 0) n)
    have hq : q ∈ latticeBox n n := box_membership.mpr (by omega)
    have ho : q ∉ e.support := by
      intro h
      have ht := Moves.interior.mp (e.support_site h)
      have he : p = q := by ext <;> simp only [q] at ht ⊢ <;> omega
      exact hp (he.symm ▸ h)
    have he : ∀ W : ASM n, table W p = table W q + distanceCost p q := by
      intro W
      rw [table, dite_eq_left hn, (globalPatch_valid _).2 hq]
      apply IsLeast.csInf_eq
      refine ⟨⟨q,hq,rfl⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      have h (a b : ℤ) (hb : 0 ≤ b) (hu : b ≤ n) : max (a-b) 0 =
          max (a-min (max a 0) n) 0 + max (min (max a 0) n-b) 0 := by omega
      obtain ⟨h₁,h₂,h₃,h₄⟩ := box_membership.mp hz
      have he : distanceCost p z = distanceCost p q + distanceCost q z := by
        simp only [distanceCost,q]
        rw [h p.1 z.1 h₁ h₂,h p.2 z.2 h₃ h₄]
        abel
      have ht := (actualPatch hn (valid W)).compat q hq z hz
      dsimp only
      omega
    have h0 := e.outside (show q ∈ Moves.box n by rw [in_box]; unfold q; omega) ho
    rw [he,he]
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [h0]
  simp [table,hn]

theorem budget_near (hA : 0 < A) (hx : Incident x e) (hy : Incident y e)
    (hp : budget A y.val p < budget A x.val p) :
    e ∈ cluster x p (budget A x.val p) := by
  have hh : spanAt A y.val p < spanAt A x.val p := by
    by_contra! hh
    exact hp.not_ge (Nat.mul_le_mul_left _ (Nat.succ_le_succ hh))
  have hn : (runs A x.val p).Nonempty := by
    by_contra h
    simp [spanAt,not_nonempty_iff_eq_empty.mp h] at hh
  obtain ⟨k,hk,hm⟩ := exists_mem_eq_sup (runs A x.val p) hn id
  change spanAt A x.val p = k at hm
  rw [hm] at hh
  obtain ⟨hr,v,hv,q,d,hd,hs,ht⟩ := mem_filter.mp hk
  have hb : 7*k ≤ budget A x.val p := by
    rw [budget,hm]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨j,hj,rfl⟩ := mem_segment.mp hs
  by_contra he
  have heq (i) (hi : i < k) : signed y.val (q+i • d) = signed x.val (q+i • d) := by
    unfold signed
    rw [same_out hy hx]
    intro h
    apply he
    refine mem_cluster.mpr ⟨hx,_,h,square_le hb ?_⟩
    have hp := (mem_inter.mp hv).2
    rcases hd with rfl|rfl|rfl|rfl <;>
      simp [ex,ey,Sweep.mem_square,abs_le] at hp ⊢ <;> omega
  have hq : signed y.val q = signed x.val q := by simpa using heq 0 (by omega)
  exact hh.not_ge (le_span (mem_inter.mp hv).1 (mem_inter.mp hv).2 (mem_Icc.mp hr).2
    ⟨q,d,hd,mem_segment.mpr ⟨j,hj,rfl⟩,fun i hi => by rw [heq i hi,hq,ht _ hi]⟩)

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Counting changes in a polynomial run weight, first over sites and
then over moves. Both counts use the largest participating budget. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Edge

variable {n A : ℕ} {W : ASM n} {p : Lattice}
    {x y : Board (sites n) W} {e : Edge (Board (sites n) W)}

local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)

def nearWeight (A j : ℕ) (x : V) (p : Lattice) (e : E) :=
  if e ∈ cluster x p (budget A x.val p) then (budget A x.val p:ℝ)^j else 0

theorem near_nonneg (A j : ℕ) (x : V) (p : Lattice) (e : E) :
    0 ≤ nearWeight A j x p e := by unfold nearWeight; split <;> positivity

private theorem limited {ι : Type} (T : Finset ι) (b : ι → ℕ) (a : ι → Prop) [DecidablePred a]
    (j : ℕ) (h : ∀ i ∈ T, a i → (∀ k ∈ T, a k → b k ≤ b i) →
      (↑(T.filter a).card:ℝ) ≤ (b i:ℝ)^12) :
    (∑ i ∈ T, if a i then (b i:ℝ)^j else 0)^2 ≤
    ∑ i ∈ T, if a i then (b i:ℝ)^(2*(12+j)) else 0 := by
  rw [← sum_filter,← sum_filter]
  rcases (T.filter a).eq_empty_or_nonempty with ht|ht
  · simp [ht]
  obtain ⟨i,hi,hm⟩ := exists_max_image _ b ht
  have hv := h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    (fun k hk ha => hm k (mem_filter.mpr ⟨hk,ha⟩))
  have hb : ∑ k ∈ T.filter a, (b k:ℝ)^j ≤ (b i:ℝ)^(12+j) := by
    refine le_trans (b := ∑ _k ∈ T.filter a, (b i:ℝ)^j)
      (sum_le_sum fun k hk => pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hm k hk)) j) ?_
    rw [sum_const,nsmul_eq_mul,pow_add]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  rw [Nat.mul_comm 2,show (fun k => (b k:ℝ)^((12+j)*2)) =
    fun k => ((b k:ℝ)^(12+j))^2 by ext; rw [pow_mul]]
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hb 2).trans
    (single_le_sum (f := fun k => ((b k:ℝ)^(12+j))^2) (fun _ _ => sq_nonneg _) hi)

theorem near_sites (hA : 0 < A) (T : Finset Lattice) (x : V) (e : E) :
    (∑ p ∈ T, nearWeight A 62 x p e)^2 ≤ ∑ p ∈ T, nearWeight A 148 x p e := by
  apply limited T (budget A x.val) (fun p => e ∈ cluster x p (budget A x.val p)) 62
  intro p hp he hm
  obtain ⟨q,hq⟩ := card_pos.mp e.support_pos
  let b := budget A x.val p
  have hb : 128 ≤ b := budget_lower hA _ _
  have ht : T.filter (fun p => e ∈ cluster x p (budget A x.val p)) ⊆ Sweep.square q (b^2) := by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    have hv : 0 < budget A x.val z := by have := budget_lower hA x.val z; omega
    have hw := (Close.refl x).cluster_length hA hv hh
    have hu : budget A x.val z + #e.support ≤ b^2 :=
      hw.trans (by rw [sq]; exact Nat.mul_le_mul (hm z hz hh) (hm z hz hh))
    have := square_le hu (cluster_region hh hq).mem
    simpa only [Sweep.mem_square,abs_sub_comm q.1,abs_sub_comm q.2] using this
  have h₁ : 2*b^2+1 ≤ b^3 := by
    have hv := Nat.mul_le_mul_left (b^2) hb
    rw [pow_succ]
    nlinarith
  have h₂ := card_le_card ht
  rw [Triangle.card_square] at h₂
  have h₃ := h₂.trans (Nat.pow_le_pow_left h₁ 2)
  rw [← pow_mul] at h₃
  exact_mod_cast h₃.trans (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3*2 ≤ 12))

theorem near_marks (hA : 0 < A) (x : V) (p : Lattice) (i : Bool) :
    (∑ e : E with Incident x e, nearWeight A 148 (e.side i) p e)^2 ≤
      ∑ e : E with Incident x e, nearWeight A 320 (e.side i) p e := by
  apply limited (univ.filter (Incident x)) (fun e : E => budget A (e.side i).val p)
    (fun e => e ∈ cluster (e.side i) p (budget A (e.side i).val p)) 148
  intro e he ha hm
  have hx := (mem_filter.mp he).2
  have hs : Incident (e.side i) e := by cases i; exact Or.inl rfl; exact Or.inr rfl
  have ht : 1 ≤ budget A (e.side i).val p := le_trans (by decide) (budget_lower hA _ _)
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans
    ((hs.close hx).card_load hA ht (le_self_pow₀ ht (by decide : 2 ≠ 0)))
  intro f hf
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  obtain ⟨_,q,hq,hq'⟩ := mem_cluster.mp hg
  exact mem_cluster.mpr ⟨(mem_filter.mp hf).2,q,hq,square_le (hm f hf hg) hq'⟩

end AlternatingHeight.Heat.SpatialBoard
