module

public import ASMCLT.Heat.RestrictPair

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.FlatEdge

section
/-! A second-moment estimate in terms of single-board run probabilities. -/

open Moves Contour Sweep

private theorem sum_cover {I J : Type} [Fintype I] (F : I → ℝ) (A : Finset J)
    (shell : J → Finset I) (h : ∀ i, 0 ≤ F i)
    (cov : ∀ i, 0 < F i → ∃ j ∈ A, i ∈ shell j) :
    ∑ i, F i ≤ ∑ j ∈ A, ∑ i ∈ shell j, F i := by
  have split (j : J) : ∑ i ∈ shell j, F i = ∑ i, if i ∈ shell j then F i else 0 := by
    rw [← sum_filter]
    simp
  simp only [split]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have hn (j : J) (_ : j ∈ A) : 0 ≤ if i ∈ shell j then F i else 0 := by
    split
    · exact h i
    exact le_rfl
  rcases (h i).eq_or_lt with h0|hp
  · rw [← h0]
    exact sum_nonneg (fun j _ => by split <;> exact le_rfl)
  obtain ⟨j,hj,hi⟩ := cov i hp
  exact (ite_eq_left hi).symm.le.trans (single_le_sum hn hj)

variable {n l : ℕ} {S T : Finset Lattice} {W : ASM n} {x : Board S W}
    {e f : FlatEdge S W} {p q : Lattice} {w : Lattice → ℝ} {L : ℝ}

theorem avg_bound (e : FlatEdge S W) {a b : ℝ}
    (h : ∀ q ∈ e.val.support, |w q - a| ≤ b) : |avg w e - a| ≤ b := by
  have hc : (0 : ℝ) < e.val.support.card := by exact_mod_cast e.support_pos
  rw [avg_eq,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  have hs := (abs_sum_le_sum_abs (fun q => w q - a) e.val.support).trans (sum_le_sum h)
  simpa [sum_sub_distrib,mul_comm] using hs

theorem nearby_avg (he : e ∈ nearby x p l) (hf : f ∈ nearby x p l) (hL : 0 ≤ L)
    (hw : ∀ p q, |w p - w q| ≤ L * (Sweep.tax p q : ℝ)) :
    |avg w e - avg w f| ≤ L * (8*l) := by
  apply avg_bound
  intro a ha
  rw [abs_sub_comm]
  apply avg_bound
  intro b hb
  apply (hw b a).trans
  apply mul_le_mul_of_nonneg_left _ hL
  have ht := Sweep.diam ((mem_nearby.mp hf).2 hb) ((mem_nearby.mp he).2 ha)
  have hn : tax b a ≤ 8*l := by omega
  exact_mod_cast hn

theorem avg_nonzero (hs : ∀ p ∉ T, w p = 0) (he : avg w e ≠ 0) :
    ∃ p ∈ T, p ∈ e.val.support := by
  by_contra! hn
  apply he
  rw [avg_eq,sum_eq_zero (fun p hp => hs p (fun ht => hn p ht hp)),zero_div]

private def cost (w : Lattice → ℝ) (x : Board S W) (a : FlatEdge S W × FlatEdge S W) : ℝ :=
  if Incident x a.1 ∧ Incident x a.2 ∧ ¬far a.1 a.2 then (avg w a.1 - avg w a.2)^2 else 0

def runs (T : Finset Lattice) (x : Board S W) :=
  (T ×ˢ Icc 1 S.card).filter fun j => FlatRun x.val j.1 j.2

private def pairs (x : Board S W) (j : Lattice × ℕ) :=
  nearby x j.1 j.2 ×ˢ nearby x j.1 j.2

private theorem center (hs : ∀ p ∉ T, w p = 0)
    (he : Incident x e) (hf : Incident x f) (h : ¬far e f)
    (hle : e.val.support.card ≤ l) (hlf : f.val.support.card ≤ l)
    (ha : 0 < (avg w e - avg w f)^2) :
    ∃ p ∈ T, e ∈ nearby x p l ∧ f ∈ nearby x p l := by
  by_cases hne : avg w e = 0
  · have hnf : avg w f ≠ 0 := by intro hz; rw [hne,hz] at ha; norm_num at ha
    obtain ⟨p,hp,hp'⟩ := avg_nonzero hs hnf
    have H := near_cover hf he (fun g => h (Edge.Far.symm g)) hlf hle hp'
    exact ⟨p,hp,H.2,H.1⟩
  obtain ⟨p,hp,hp'⟩ := avg_nonzero hs hne
  exact ⟨p,hp,near_cover he hf h hle hlf hp'⟩

private theorem mem_runs (hp : p ∈ T) (hl : l ∈ Icc 1 S.card) (hr : FlatRun x.val p l) :
    (p,l) ∈ runs T x := by
  rw [runs,mem_filter,mem_product]
  exact ⟨⟨hp,hl⟩,hr⟩

private theorem mem_pairs (he : e ∈ nearby x p l) (hf : f ∈ nearby x p l) :
    (e,f) ∈ pairs x (p,l) := by
  rw [pairs,mem_product]
  exact ⟨he,hf⟩

set_option maxHeartbeats 650000 in
private theorem pair_cover (hs : ∀ p ∉ T, w p = 0)
    (he : Incident x e) (hf : Incident x f) (h : ¬far e f)
    (ha : 0 < (avg w e - avg w f)^2) :
    ∃ j ∈ runs T x, (e,f) ∈ pairs x j := by
  obtain ⟨l,hle,hlf,hl,r⟩ : ∃ l, e.val.support.card ≤ l ∧ f.val.support.card ≤ l ∧
      l ∈ Icc 1 S.card ∧ (e.val.support.card = l ∨ f.val.support.card = l) := by
    rcases le_total e.val.support.card f.val.support.card with u|u
    · exact ⟨_,u,le_rfl,mem_Icc.mpr ⟨f.support_pos,card_le_card f.val.support_free⟩,Or.inr rfl⟩
    exact ⟨_,le_rfl,u,mem_Icc.mpr ⟨e.support_pos,card_le_card e.val.support_free⟩,Or.inl rfl⟩
  obtain ⟨p,hp,he',hf'⟩ := center hs he hf h hle hlf ha
  have hr : FlatRun x.val p l := r.elim (run_of_nearby he') (run_of_nearby hf')
  exact ⟨(p,l),mem_runs hp hl hr,mem_pairs he' hf'⟩

private theorem covered (hs : ∀ p ∉ T, w p = 0) (a : FlatEdge S W × FlatEdge S W)
    (ha : 0 < cost w x a) : ∃ j ∈ runs T x, a ∈ pairs x j := by
  unfold cost at ha
  split at ha
  next h => exact pair_cover hs h.1 h.2.1 h.2.2 ha
  exact (lt_irrefl _ ha).elim

private theorem sum_pairs (x : Board S W) (j : Lattice × ℕ) (hl : 1 ≤ j.2)
    (hL : 0 ≤ L) (hw : ∀ p q, |w p - w q| ≤ L * (Sweep.tax p q : ℝ)) :
    ∑ a ∈ pairs x j, cost w x a ≤ 160000 * L^2 * (j.2:ℝ)^6 := by
  have hc := nearby_card x j.1 hl
  have hc' : (#(nearby x j.1 j.2):ℝ) ≤ 50*j.2^2 := by exact_mod_cast hc
  calc
    _ ≤ ∑ _a ∈ pairs x j, (L * (8*j.2))^2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨he,hf⟩ := mem_product.mp ha
      unfold cost
      split
      · exact sq_le_sq.mpr ((nearby_avg he hf hL hw).trans (le_abs_self _))
      exact sq_nonneg _
    _ ≤ (50*j.2^2 : ℝ)*(50*j.2^2)*(L * (8*j.2))^2 := by
      rw [sum_const,nsmul_eq_mul,pairs,card_product,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hc') (sq_nonneg _)
    _ = _ := by ring

def runMass (T : Finset Lattice) (x : Board S W) : ℝ :=
  ∑ p ∈ T, ∑ l ∈ Icc 1 S.card, if FlatRun x.val p l then (l:ℝ)^6 else 0

/-- Local deterministic estimate. The event on the right reads the board
only through flat runs in squares of radius proportional to their length. -/
theorem differences_le (x : Board S W) (hL : 0 ≤ L)
    (hw : ∀ p q, |w p - w q| ≤ L * (Sweep.tax p q : ℝ))
    (hs : ∀ p ∉ T, w p = 0) :
    differences w x ≤ 160000 * L^2 * runMass T x := by
  have he : differences w x = ∑ a, cost w x a := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [he]
  refine (sum_cover (cost w x) (runs T x) (pairs x)
    (fun a => by unfold cost; split <;> positivity) (covered hs)).trans ?_
  have hr : runMass T x = ∑ j ∈ runs T x, (j.2:ℝ)^6 := by
    rw [runs,sum_filter,sum_product]
    rfl
  rw [hr,mul_sum]
  exact sum_le_sum fun j hj => sum_pairs x j
    (mem_Icc.mp (mem_product.mp (mem_filter.mp hj).1).2).1 hL hw

def runProb (μ : Law (Board S W)) (p : Lattice) (l : ℕ) :=
  μ.avg (fun x => if FlatRun x.val p l then 1 else 0)
end

section
/-! A deterministic polynomial bound for the pinned cell correction.
It is needed only when a flat run crosses a positive fraction of the box. -/

open Moves Contour Sweep

variable {n K R : ℕ} {c p : Lattice} {S : Finset Lattice} {W : ASM n}
    {x : Board S W} {e : FlatEdge S W} {w : Lattice → ℝ}

theorem correction_zero (hS : S = Sweep.square c K) (hi : S ⊆ sites n)
    (hK : 2*R+10 ≤ K) (hs : Short c K x.val) (hw : ∀ p ∉ Sweep.square c R, w p = 0) :
    correction w x = 0 := by
  apply sum_eq_zero
  intro e _
  by_cases h : Incident x e
  · by_cases h0 : avg w e = 0
    · simp [h0]
    obtain ⟨p,hp,he⟩ := avg_nonzero hw h0
    simp [inner_drift_zero hS hi hK hs h he hp]
  simp [h]

theorem charge_le_four (e : FlatEdge S W) (hp : p ∈ sites n) :
    flatCharge e.val.lo e.val.hi p ≤ 4 := by
  have hd : deltaAt e.val.lo.val e.val.hi.val p ≤ 1 := by
    rw [deltaAt,e.val.change (Moves.subset hp)]
    split <;> simp
  have h1 (P : Prop) [Decidable P] : (if P then deltaAt e.val.lo.val e.val.hi.val p else 0) ≤ 1 :=
    by split <;> first | exact hd | norm_num
  have h2 (P : Prop) [Decidable P] : (if P then 1 else 0 : ℝ) ≤ 1 := by split <;> norm_num
  rw [flatCharge]
  refine (add_le_add (add_le_add (add_le_add (h1 _) (h1 _)) (h2 _)) (h2 _)).trans ?_
  norm_num

theorem square_size (p : Lattice) (K : ℕ) : #(Sweep.square p K) = (2*K+1)^2 := by
  rw [Sweep.square,card_Icc_prod,Int.card_Icc,Int.card_Icc,sq]
  congr 1 <;> dsimp only <;> omega

theorem drift_le (e : FlatEdge S W) :
    flatDrift e.val.lo e.val.hi ≤ 36 * (S.card:ℝ) := by
  let U := (sites n).filter (fun p => flatCharge e.val.lo e.val.hi p ≠ 0)
  have hu : U ⊆ S.biUnion (fun p => Sweep.square p 1) := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨q,hq,h⟩ := charge_near (e := e) hp hn
    exact mem_biUnion.mpr ⟨q,e.val.support_free hq,h⟩
  have hq : U.card ≤ S.card*9 := by
    apply ((card_le_card hu).trans card_biUnion_le).trans
    simp [square_size]
  have hn : (U.card:ℝ) ≤ S.card * 9 := by exact_mod_cast hq
  calc
    _ = ∑ p ∈ U, flatCharge e.val.lo e.val.hi p := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      exact fun p hp h => Classical.byContradiction fun hn => h (mem_filter.mpr ⟨hp,hn⟩)
    _ ≤ ∑ _p ∈ U, (4:ℝ) := sum_le_sum fun _ h => charge_le_four e (mem_filter.mp h).1
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith

theorem incident_card (x : Board S W) :
    #(univ.filter (Incident x)) ≤ 2 * S.card := by
  have ha : #(univ.filter (Incident x)) ≤ #((univ : Finset Bool) ×ˢ S) := by
    refine card_le_card_of_injOn (anchor x) ?_ ?_
    · exact fun e _ => mem_product.mpr ⟨mem_univ _,e.val.support_free (anchor_mem x e)⟩
    exact fun _ he _ hf => anchor_inj (mem_filter.mp he).2 (mem_filter.mp hf).2
  simpa using ha

theorem correction_le (x : Board S W) (hw : ∀ p, |w p| ≤ 1) :
    correction w x ≤ 72 * (S.card:ℝ)^2 := by
  have hu (e : FlatEdge S W) : |avg w e| ≤ 1 := by
    simpa using avg_bound (w := w) (a := 0) (b := 1) e (fun p _ => by simpa using hw p)
  have hd (e : FlatEdge S W) : flatDrift e.val.lo e.val.hi * (avg w e)^2 ≤
      36 * (S.card:ℝ) := by
    have he : (avg w e)^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hu e)
    exact (mul_le_of_le_one_right (flatDrift_nonneg e.val.lt.le) he).trans e.drift_le
  have hc : (#(univ.filter (Incident x)):ℝ) ≤ 2 * S.card := by
    exact_mod_cast incident_card x
  rw [correction,← sum_filter]
  apply (sum_le_sum (fun e _ => hd e)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 36 * (S.card:ℝ))).trans_eq
  ring

theorem correction_box (hS : S = Sweep.square c K) (hi : S ⊆ sites n)
    (hK : 2*R+10 ≤ K) (hs : ∀ p ∉ Sweep.square c R, w p = 0)
    (hw : ∀ p, |w p| ≤ 1) (x : Board S W) :
    correction w x ≤ 72 * (2*(K:ℝ)+1)^4 * (if Short c K x.val then 0 else 1) := by
  by_cases h : Short c K x.val
  · simp [h,correction_zero hS hi hK h hs]
  rw [ite_eq_right h,mul_one]
  apply (correction_le x hw).trans_eq
  rw [congrArg Finset.card hS,square_size]
  push_cast
  ring
end

end AlternatingHeight.Heat.FlatEdge

end

noncomputable section
/-! Resample the pinning square. Wall corrections only charge a failure
of shortness and nearby pairs only charge a bounded list of flat runs. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.FlatEdge

open Moves Sweep

variable {n R K L : ℕ} {S : Finset Lattice} {c : Lattice} {w : Lattice → ℝ} {b : ℝ}

private theorem runs_expect (S T : Finset Lattice) (W : ASM n) (m : ℕ) :
    (𝔼 x : Board S W, ∑ p ∈ T, ∑ l ∈ Icc 1 m,
      if FlatRun x.val p l then (l:ℝ)^6 else 0) =
    ∑ p ∈ T, ∑ l ∈ Icc 1 m, (l:ℝ)^6 * runProb (Law.uniform (Board S W)) p l := by
  rw [expect_sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun l _ => ?_
  change _ = (l:ℝ)^6 * 𝔼 x : Board S W, if FlatRun x.val p l then 1 else 0
  simp only [mul_expect,mul_ite,mul_one,mul_zero]

variable (hK : 2*R+10 ≤ K) (hS : Sweep.square c K ⊆ S) (hi : S ⊆ sites n)
    (hs : ∀ p ∉ Sweep.square c R, w p = 0) (hw : ∀ p, |w p| ≤ 1) (hb : 0 ≤ b)
    (hl : ∀ p q, |w p - w q| ≤ b * (tax p q : ℝ))

include hK hS hi hs hw hb hl

theorem resample_cost (W : ASM n) :
    (𝔼 x : Board S W, 𝔼 y : Board (Sweep.square c K) x.val,
      (correction w y + differences w y)) ≤
    72 * (2*(K:ℝ)+1)^4 * (𝔼 x : Board S W, if Short c K x.val then (0:ℝ) else 1) +
    160000 * b^2 * (∑ p ∈ Sweep.square c R, ∑ l ∈ Icc (1:ℕ) ((2*K+1)^2),
      (l:ℝ)^6 * runProb (Law.uniform (Board S W)) p l) := by
  let f (M : ASM n) :=
    72 * (2*(K:ℝ)+1)^4 * (if Short c K M then (0:ℝ) else 1) +
    160000 * b^2 * (∑ p ∈ Sweep.square c R, ∑ l ∈ Icc (1:ℕ) ((2*K+1)^2),
      if FlatRun M p l then (l:ℝ)^6 else 0)
  have aux (x : Board S W) (y : Board (Sweep.square c K) x.val) :
      correction w y + differences w y ≤ f y.val := by
    have e := differences_le y hb hl hs
    rw [runMass,square_size] at e
    exact add_le_add (correction_box rfl (hS.trans hi) hK hs hw y) e
  apply (expect_le_expect (fun x _ => expect_le_expect (fun y _ => aux x y))).trans_eq
  rw [Board.resample hS W f]
  unfold f
  rw [expect_add_distrib,← mul_expect,← mul_expect,runs_expect]

end AlternatingHeight.Heat.FlatEdge

end

noncomputable section
/-! Transfer a flat interval to the second board when the relative
height oscillates by at most one. Lengths in AxisRun count bonds. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.FlatEdge
open Moves Contour Sweep

variable {n m R K l j : ℕ} {M W V : ASM n} {S : Finset Lattice}
  {x : Pair S W V} {c p q d : Lattice}

def AxisRun (M : ASM n) (p : Lattice) (R j : ℕ) : Prop :=
  ∃ q ∈ Sweep.square p R, ∃ d, (d = -ex ∨ d = -ey) ∧
    q + j • d ∈ Sweep.square p R ∧ table M (q + j • d) = table M q

theorem run_square (hp : p ∈ Sweep.square c R) (hm : R + K ≤ m) :
    Sweep.square p K ⊆ Sweep.square c m := by
  intro z hz
  simp only [mem_square, abs_le] at hp hz ⊢
  omega

private theorem back_le (q : Lattice) (hd : d = -ex ∨ d = -ey) (j : ℕ) :
    q + j • d ≤ q := by
  rcases hd with rfl|rfl <;> simp [Prod.le_def, ex, ey]

/-- If the second board drops by one along the whole interval,
one of its two equal halves is flat. -/
theorem AxisRun.transfer (h : AxisRun x.1.val p R (2*j))
    (hs : Sweep.square p R ⊆ Sweep.square c m) (hn : ¬rough m x c) :
    AxisRun x.2.val p R j := by
  obtain ⟨q,hq,d,hd,hz,he⟩ := h
  rw [two_mul, add_smul, ← add_assoc] at hz he
  let y := q + j • d
  let z := y + j • d
  have hyq : y ≤ q := back_le q hd j
  have hzy : z ≤ y := back_le y hd j
  have hy : y ∈ Sweep.square p R :=
    mem_Icc.mpr ⟨(mem_Icc.mp hz).1.trans hzy, hyq.trans (mem_Icc.mp hq).2⟩
  by_cases hf : table x.2.val y = table x.2.val q
  · exact ⟨q,hq,d,hd,hy,hf⟩
  refine ⟨y,hy,d,hd,hz,?_⟩
  have hu : |(table x.1.val z - table x.2.val z) -
      (table x.1.val q - table x.2.val q)| ≤ 1 :=
    le_of_not_gt fun e => hn ⟨z,hs hz,q,hs hq,e⟩
  change table x.1.val z = table x.1.val q at he
  rw [abs_le] at hu
  change table x.2.val z = table x.2.val y
  have := ordered x.2.val hzy
  have := ordered x.2.val hyq
  omega

theorem FlatRun.axis (h : FlatRun M p l) (hj : j < l) :
    AxisRun M p (3*l) j := by
  obtain ⟨q,hq,d,hd,hf⟩ := h
  refine ⟨q, sub_square (by omega) hq, d,hd,?_,hf j hj⟩
  rcases hd with rfl|rfl <;> simp [mem_square, abs_le, ex, ey] at hq ⊢ <;> omega

theorem FlatRun.transfer (h : FlatRun x.1.val p l) (hl : 1 ≤ l)
    (hp : p ∈ Sweep.square c R) (hm : R + 3*l ≤ m) (hn : ¬rough m x c) :
    AxisRun x.2.val p (3*l) ((l-1)/2) :=
  (h.axis (j := 2*((l-1)/2)) (by omega)).transfer (run_square hp hm) hn

theorem axis_of_not_short (h : ¬Short c K M) : AxisRun M c K (2*(K/20)) := by
  unfold Short at h
  push Not at h
  obtain ⟨p,hp,q,hq,hpq,ha,he,hb⟩ := h
  obtain ⟨d,hd,hl⟩ : ∃ d, (d = -ex ∨ d = -ey) ∧ p ≤ q + (2*(K/20)) • d := by
    rcases ha with ha|ha
    · refine ⟨-ey,Or.inr rfl,?_⟩
      simp [Prod.le_def,ey] at hpq ⊢
      omega
    refine ⟨-ex,Or.inl rfl,?_⟩
    simp [Prod.le_def,ex] at hpq ⊢
    omega
  have hu := back_le q hd (2*(K/20))
  exact ⟨q,hq,d,hd,mem_Icc.mpr ⟨(mem_Icc.mp hp).1.trans hl,hu.trans (mem_Icc.mp hq).2⟩,
    le_antisymm (ordered M hu) (he.symm.trans_le (ordered M hl))⟩

theorem transfer_not_short (h : ¬Short c K x.1.val) (hm : K ≤ m) (hn : ¬rough m x c) :
    AxisRun x.2.val c K (K/20) :=
  (axis_of_not_short h).transfer (sub_square hm) hn

end AlternatingHeight.Heat.FlatEdge

end

noncomputable section
/-! The short part of the dyadic work, summed over arbitrary centers. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Law Moves FlatEdge Sweep

variable {n R L K : ℕ} {S T : Finset Lattice}

/-- Number of centers with a large flat interval, in expectation. -/
def longMean (S T : Finset Lattice) (K : ℕ) (W : ASM n) :=
  ∑ c ∈ T, 𝔼 x : Board S W, if Short c K x.val then (0:ℝ) else 1

/-- Local sixth moments summed over the supports, with multiplicity. -/
def runsMean (S T : Finset Lattice) (R K : ℕ) (W : ASM n) :=
  ∑ c ∈ T, ∑ p ∈ Sweep.square c (2*R), ∑ l ∈ Icc (1:ℕ) ((2*K+1)^2),
    (l:ℝ)^6 * runProb (Law.uniform (Board S W)) p l

variable (hr : 0 < R) (hK : 4*R+10 ≤ K) (hi : S ⊆ sites n)
    (hs : ∀ c ∈ T, Sweep.square c K ⊆ S) (hL : #S ≤ L)
include hr hK hi hs hL

theorem shortWork_cost (W : ASM n) :
    2 * (𝔼 x : Board S W, shortWork S T R L K x.val) ≤
      72 * (2*(K:ℝ)+1)^4 * longMean S T K W +
      160000 * (2 / (R:ℝ)^3)^2 * runsMean S T R K W := by
  unfold shortWork longMean runsMean
  rw [expect_sum_comm,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  have hK' : 2*(2*R)+10 ≤ K := by omega
  have hw (p) : |w R (p-c)| ≤ 1 := by
    apply (bound hr _).trans
    apply (div_le_one (by positivity : 0 < (R:ℝ)^2)).mpr
    exact one_le_pow₀ (by exact_mod_cast hr)
  exact (restrict_second hK' (hs c hc) hi ((card_le_card (hs c hc)).trans hL)
    (support_at R c) W).trans
    (resample_cost hK' (hs c hc) hi (support_at R c) hw (by positivity) (lipschitz_at hr c) W)

theorem shortWork_pair (W V : ASM n) :
    2 * ((𝔼 x : Board S W, shortWork S T R L K x.val) +
        𝔼 y : Board S V, shortWork S T R L K y.val) ≤
      72 * (2*(K:ℝ)+1)^4 * (longMean S T K W + longMean S T K V) +
      160000 * (2 / (R:ℝ)^3)^2 * (runsMean S T R K W + runsMean S T R K V) := by
  rw [mul_add,mul_add,mul_add,add_add_add_comm (72 * _ * _)]
  exact add_le_add (shortWork_cost hr hK hi hs hL W) (shortWork_cost hr hK hi hs hL V)

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! A union bound for flat axial runs inside the reference window. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat
open Moves Contour Sweep FlatEdge

variable {N r j R : ℕ} {k d p c : Lattice} {σ : ℝ}

namespace Period

theorem backward_step (hd : d = -ex ∨ d = -ey) (u : Period N k) :
    0 - 1 ≤ u.H d ∧ u.H d ≤ 0 := by
  have a := u.valid d (Set.mem_univ _) 0 (Set.mem_univ _)
  have b := u.valid 0 (Set.mem_univ _) d (Set.mem_univ _)
  rcases hd with rfl|rfl <;> norm_num [distanceCost,ex,ey,u.zero] at a b ⊢ <;> omega

variable [NeZero N] [Nonempty (Period N k)]

theorem Margin.flat_tail (hk : Margin N k σ) (hd : d = -ex ∨ d = -ey)
    (p : Lattice) (j : ℕ) :
    (𝔼 u : Period N k, full d 0 j (shift p u)) ≤ (1-σ)^j := by
  rw [stationary p (full d 0 j)]
  apply (saturated N k d 0 (backward_step hd) j).trans
  have h : 0 ≤ 1 + mean N k d - (↑(0:ℤ):ℝ) ∧ 1 + mean N k d - (↑(0:ℤ):ℝ) ≤ 1-σ := by
    constructor
    · have hl : (0:ℝ)-1 ≤ mean N k d := le_expect univ_nonempty fun u _ => by
        exact_mod_cast (backward_step hd u).1
      push_cast
      linarith
    rcases hd with rfl|rfl <;> simp [mean_plane, ex, ey] <;>
      linarith only [hk.1.1,hk.2.1]
  exact pow_le_pow_left₀ h.1 h.2 _

end Period

namespace Embed

def runCost (σ : ℝ) (R j : ℕ) := 2 * (2*(R:ℝ)+1)^2 * (1-σ)^j

private theorem read_free (u : Period N k) (hp : p ∈ free r) :
    table (board (sample r u)) p = base r + u.H (p - corner r) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [board_read _ (Moves.subset hq), sample_read u (Moves.subset hq), add_sub_cancel_left]

private theorem axis_sum_le (u : Period N k) (hs : Sweep.square c R ⊆ free r) (j : ℕ) :
    (if AxisRun (board (sample r u)) c R j then (1:ℝ) else 0) ≤
    ∑ p ∈ Sweep.square c R, (Period.full (-ex) 0 j (Period.shift (p - corner r) u) +
      Period.full (-ey) 0 j (Period.shift (p - corner r) u)) := by
  have h (d p : Lattice) : 0 ≤ Period.full d 0 j (Period.shift (p - corner r) u) := by
    unfold Period.full
    split <;> norm_num
  have h₀ (p : Lattice) (_ : p ∈ Sweep.square c R) := add_nonneg (h (-ex) p) (h (-ey) p)
  split
  · next hh =>
    obtain ⟨q,hq,d,hd,he,ha⟩ := hh
    have hf : Period.full d 0 j (Period.shift (q - corner r) u) = 1 := by
      rw [read_free u (hs he), read_free u (hs hq),
        show q + j • d - corner r = q - corner r + j • d by abel] at ha
      rw [Period.full, Period.shift_H, add_left_cancel ha, sub_self, mul_zero, ite_eq_left le_rfl]
    apply le_trans _ (single_le_sum h₀ hq)
    rcases hd with rfl|rfl
    · exact hf.ge.trans (le_add_of_nonneg_right (h _ _))
    exact hf.ge.trans (le_add_of_nonneg_left (h _ _))
  exact sum_nonneg h₀

variable [NeZero N] [Nonempty (Period N k)]

theorem axis_tail (hk : Period.Margin N k σ) (hs : Sweep.square c R ⊆ free r) (j : ℕ) :
    (𝔼 u : Period N k, if AxisRun (board (sample r u)) c R j then (1:ℝ) else 0) ≤
      runCost σ R j := by
  apply (expect_le_expect fun u _ => axis_sum_le u hs j).trans
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _p ∈ Sweep.square c R, ((1-σ)^j + (1-σ)^j) := by
      refine sum_le_sum fun p _ => ?_
      rw [expect_add_distrib]
      exact add_le_add (hk.flat_tail (Or.inl rfl) _ _) (hk.flat_tail (Or.inr rfl) _ _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, square_size, runCost]
      push_cast
      ring

theorem flat_tail {l : ℕ} (hk : Period.Margin N k σ) (hl : 1 ≤ l)
    (hs : Sweep.square p (3*l) ⊆ free r) :
    (𝔼 u : Period N k, if FlatRun (board (sample r u)) p l then (1:ℝ) else 0) ≤
      runCost σ (3*l) (l-1) := by
  refine le_trans ?_ (axis_tail hk hs (l-1))
  refine expect_le_expect fun u _ => ?_
  split
  · next h => rw [ite_eq_left (h.axis (by omega))]
  split <;> norm_num

theorem short_tail (hk : Period.Margin N k σ) (hs : Sweep.square c R ⊆ free r) :
    (𝔼 u : Period N k, if Short c R (board (sample r u)) then (0:ℝ) else 1) ≤
      runCost σ R (2*(R/20)) := by
  refine le_trans ?_ (axis_tail hk hs (2*(R/20)))
  refine expect_le_expect fun u _ => ?_
  split
  · split <;> norm_num
  next h => rw [ite_eq_left (axis_of_not_short h)]

end Embed
end AlternatingHeight.Heat

end

noncomputable section
/-! Uniform summability and decay of the costs after transferring a run. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed

variable {σ : ℝ} {R j l : ℕ}

def sixthCost (σ : ℝ) := ∑' l : ℕ, (l:ℝ)^6 * runCost σ (3*l) ((l-1)/2)

theorem runCost_nonneg (hu : σ ≤ 1) (R j : ℕ) : 0 ≤ runCost σ R j := by
  have := sub_nonneg.mpr hu
  unfold runCost
  positivity

theorem runCost_anti (hs : 0 < σ) (hu : σ ≤ 1) (R : ℕ) (h : l ≤ j) :
    runCost σ R j ≤ runCost σ R l :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hu)
    (sub_le_self _ hs.le) h) (by positivity)

private theorem series (hs : 0 < σ) (hu : σ ≤ 1) (k : ℕ) :
    Summable (fun l : ℕ => (l:ℝ)^k * (1 + -σ/20)^l) := by
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

private theorem majorant (hs : 0 < σ) (hu : σ ≤ 1) (hl : 1 ≤ l)
    (hR : R ≤ 3*l) (hj : l ≤ 20*j+20) :
    runCost σ R j ≤ (98 / (1 + -σ/20)^20) * ((l:ℝ)^2 * (1 + -σ/20)^l) := by
  let b := 1 + -σ/20
  have hb : 0 < b := by unfold b; linarith
  have hc : 1-σ ≤ b^20 := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ -σ/20 by linarith) 20)
    push_cast
    linarith
  have he : (1-σ)^j ≤ b^l / b^20 := by
    rw [le_div_iff₀ (pow_pos hb 20)]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hu) hc j)
      (pow_pos hb 20).le).trans
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hb.le (by unfold b; linarith) hj
  have ha : 2*(R:ℝ)+1 ≤ 7*l := by exact_mod_cast (show 2*R+1 ≤ 7*l by omega)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ha 2) (show (0:ℝ) ≤ 2 by norm_num)) he
      (pow_nonneg (sub_nonneg.mpr hu) _) (by positivity)).trans_eq ?_
  change _ = 98 / b^20 * ((l:ℝ)^2 * b^l)
  ring

theorem sixthCost_nonneg (hu : σ ≤ 1) : 0 ≤ sixthCost σ :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (runCost_nonneg hu _ _)

theorem sum_run_cost (hs : 0 < σ) (hu : σ ≤ 1) (B : ℕ) :
    ∑ l ∈ Icc 1 B, (l:ℝ)^6 * runCost σ (3*l) ((l-1)/2) ≤ sixthCost σ := by
  have h : Summable (fun l : ℕ => (l:ℝ)^6 * runCost σ (3*l) ((l-1)/2)) := by
    refine Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (runCost_nonneg hu _ _)) ?_
      ((series hs hu 8).mul_left (98 / (1 + -σ/20)^20))
    intro l
    by_cases hl : l = 0
    · simp [hl]
    refine (mul_le_mul_of_nonneg_left
      (majorant hs hu (show 1 ≤ l by omega) le_rfl (j := (l-1)/2) (by omega))
      (pow_nonneg (Nat.cast_nonneg l) 6)).trans_eq ?_
    ring
  exact h.sum_le_tsum _ fun _ _ => mul_nonneg (by positivity) (runCost_nonneg hu _ _)

theorem short_decay (hs : 0 < σ) (hu : σ ≤ 1) :
    Tendsto (fun K : ℕ => (2*(K:ℝ)+1)^4 * runCost σ K (K/20)) atTop (𝓝 0) := by
  have h := ((series hs hu 6).mul_left (3^4 * (98 / (1 + -σ/20)^20))).tendsto_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (runCost_nonneg hu _ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have ha : 2*(K:ℝ)+1 ≤ 3*K := by exact_mod_cast (show 2*K+1 ≤ 3*K by omega)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ha 4)
    (majorant hs hu hK (R := K) (by omega) (j := K/20) (by omega))
    (runCost_nonneg hu _ _) (by positivity)).trans_eq ?_
  ring

end AlternatingHeight.Heat.Embed
