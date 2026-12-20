module

public import ASMCLT.Heat.LocalWord

@[expose] public section

noncomputable section
/-! A word independent of the size of the square amplifies the mass of
defects by at most a constant, up to an arbitrarily small additive error. -/

open Finset ASM.Paper.Surface
open scoped Classical
namespace AlternatingHeight.Heat

open Moves Contour Sweep

def Controls (R : ℕ) (v : List Lattice) (ε C : ℝ) :=
  ∀ {n L : ℕ} {U S T : Finset Lattice} {W V : ASM n} (π : Paired S L W V)
    (K : Finset ℤ), 2 ≤ L → Room U S n R →
    (∀ c ∈ U, ∀ d, Inside 0 R d → c+d ∈ T) →
    Mass π U (failure K v) ≤ C * Mass π T (defectAt K) + ε * #S

theorem controls (R : ℕ) (v : List Lattice) (hv : ∀ d ∈ v, Inside 0 R d)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ Controls R v ε C := by
  induction v generalizing ε with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro n L U S T W V π K _ _ _
    have e : countAt U (failure K [] : Pair S W V → _) = fun _ => 0 := by
      ext x
      have hz : event U (failure K []) x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        exact (mem_filter.mp hc).2
      rw [countAt,hz,card_empty,Nat.cast_zero]
    rw [Mass,e,π.const,zero_mul,zero_add]
    positivity
  | cons a v ih =>
    have ha := hv a (by simp)
    have hv' : ∀ d ∈ v, Inside 0 R d := fun d h => hv d (List.mem_cons_of_mem _ h)
    let m : ℝ := #(Sweep.square 0 R)
    let δ := ε / (2*(8*m+1))
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hd : 0 < δ := by unfold δ; positivity
    let B := 1 + 80*m/δ
    have hB : 0 < B := by unfold B; positivity
    obtain ⟨C,hC,h⟩ := ih hv' (ε/(2*B)) (by positivity)
    refine ⟨1+B*C,by positivity,?_⟩
    intro n L U S T W V π K hl hu ht
    let f := failure (S := S) (W := W) (V := V) K v
    have hs : 8*m*δ ≤ ε/2 := by
      have he : 2*(8*m+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
      linarith
    have h₁ : Mass π U (pre a f) ≤ B * Mass π U f + 8*m*δ*#S :=
      π.pre_le (failure_local K hu hv') hu.1 hl (fun c hc => hu.2 c hc a ha) hd
    have h₂ := h π K hl hu ht
    have h₃ := Mass.spot_le π K (fun c hc => ht c hc a ha)
    have h₄ := Mass.union π U (spot a K) (pre a f)
    refine h₄.trans ((add_le_add h₃ h₁).trans ?_)
    have he : B * (ε/(2*B)) = ε/2 := by field_simp
    have hb := mul_le_mul_of_nonneg_left h₂ hB.le
    rw [mul_add,← mul_assoc B (ε/(2*B)),he] at hb
    unfold f
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) #S)]

variable {n L R r : ℕ} {U S T : Finset Lattice} {W V : ASM n}

theorem Mass.mono (π : Paired S L W V) (U : Finset Lattice) {E F : Pair S W V → Lattice → Prop}
    (h : ∀ x c, c ∈ U → E x c → F x c) : Mass π U E ≤ Mass π U F := by
  apply π.mono
  intro x
  apply Nat.cast_le.mpr
  apply card_le_card
  intro c hc
  obtain ⟨hc,he⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hc,h x c hc he⟩

theorem Mass.finite {ι : Type} (π : Paired S L W V) (U : Finset Lattice)
    (I : Finset ι) (f : ι → Pair S W V → Lattice → Prop) :
    Mass π U (fun x c => ∃ i ∈ I, f i x c) ≤ ∑ i ∈ I, Mass π U (f i) := by
  unfold Mass
  rw [←map_sum]
  apply π.mono
  intro x
  rw [Finset.sum_apply]
  have h : event U (fun x c => ∃ i ∈ I, f i x c) x = I.biUnion fun i => event U (f i) x := by
    ext c
    simp only [event,mem_biUnion,mem_filter]
    grind
  unfold countAt
  rw [h]
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

def tests (r : ℕ) := Sweep.square 0 r ×ˢ Sweep.square 0 r

def failed (r R : ℕ) (K : Finset ℤ) (x : Pair S W V) (c : Lattice) :=
  ∃ i ∈ tests r, failure K (word 0 R i.1 i.2) x c

theorem controls_all (r R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n L : ℕ} {U S T : Finset Lattice} {W V : ASM n}
      (π : Paired S L W V) (K : Finset ℤ), 2 ≤ L → Room U S n R →
      (∀ c ∈ U, ∀ d, Inside 0 R d → c+d ∈ T) →
      Mass π U (failed r R K) ≤ C * Mass π T (defectAt K) + ε * #S := by
  let m : ℝ := #(tests r)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let δ := ε / (m+1)
  have hd : 0 < δ := by unfold δ; positivity
  have h (i : Lattice × Lattice) :
      ∃ C : ℝ, 0 ≤ C ∧ Controls R (word 0 R i.1 i.2) δ C :=
    controls R _ (fun _ h => (mem_word h).1) δ hd
  choose C hC hb using h
  refine ⟨∑ i ∈ tests r, C i,sum_nonneg fun _ _ => hC _,?_⟩
  intro n L U S T W V π K hl hu ht
  refine (Mass.finite π U (tests r) (fun i => failure K (word 0 R i.1 i.2))).trans ?_
  refine (sum_le_sum fun i _ => hb i π K hl hu ht).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,← mul_assoc]
  have e : (m+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (show m * δ ≤ ε by linarith)
    (Nat.cast_nonneg _))

def rough (r : ℕ) (x : Pair S W V) (c : Lattice) :=
  ∃ a ∈ Sweep.square c r, ∃ b ∈ Sweep.square c r,
    1 < |(table x.1.val a - table x.2.val a) - (table x.1.val b - table x.2.val b)|

def apart (r : ℕ) (D : ℤ) (x : Pair S W V) (c : Lattice) :=
  ∃ p ∈ Sweep.square c r, D < |table x.1.val p - table x.2.val p|

def lowAt (R r : ℕ) (x : Pair S W V) (c : Lattice) := Low x.2.val c R r

theorem translate_square (c p : Lattice) (R : ℕ) :
    p ∈ Sweep.square c R ↔ p-c ∈ Sweep.square 0 R := by
  simp [mem_square]

theorem rough_cases (hu : Room U S n R) (hr : r ≤ R) (D : ℤ)
    (x : Pair S W V) (c : Lattice) (hc : c ∈ U) (h : rough r x c) :
    lowAt R r x c ∨ apart r D x c ∨ failed r R (Icc (-D) D) x c := by
  by_contra! he
  obtain ⟨hl,hd,hf⟩ := he
  obtain ⟨a,ha,b,hb,hn⟩ := h
  have hm : Sweep.square c R ⊆ Moves.box n := by
    intro q hq
    simpa using hu.1 c hc (q-c) ((translate_square c q R).mp hq)
  have hi (p : Lattice) (hp : Inside c R p) : p ∈ S := by
    have h' : Inside 0 R (p-c) := by simpa [Inside] using hp
    simpa using hu.2 c hc _ h'
  apply hn.not_ge
  apply oscillation x.1.val x.2.val hm hm (fun p hp => ⟨hi p hp,hi p hp⟩) hr hl
    (fun p hp => le_of_not_gt (fun h => hd ⟨p,hp,h⟩)) _ ha hb
  intro p hp q hq k hk h
  apply hf
  refine ⟨(p-c,q-c),mem_product.mpr ⟨(translate_square c p r).mp hp,
    (translate_square c q r).mp hq⟩,?_⟩
  apply failure_of_defect _ (k := k) (mem_Icc.mpr (abs_le.mp hk))
  simpa using h

theorem rough_mass (r R : ℕ) (hr : r ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n L : ℕ} {U S T : Finset Lattice} {W V : ASM n}
      (π : Paired S L W V) (D : ℤ), 2 ≤ L → Room U S n R →
      (∀ c ∈ U, ∀ d, Inside 0 R d → c+d ∈ T) →
      Mass π U (rough r) ≤ Mass π U (lowAt R r) + Mass π U (apart r D) +
        C * Mass π T (defectAt (Icc (-D) D)) + ε * #S := by
  obtain ⟨C,hC,h⟩ := controls_all r R ε hε
  refine ⟨C,hC,?_⟩
  intro n L U S T W V π D hl hu ht
  let f : Pair S W V → _ := failed r R (Icc (-D) D)
  have he := Mass.mono π U (rough_cases hu hr D)
  have hb := h π (Icc (-D) D) hl hu ht
  rw [add_assoc,add_assoc]
  exact he.trans ((Mass.union π U _ _).trans (add_le_add le_rfl
    ((Mass.union π U (apart r D) f).trans (add_le_add le_rfl hb))))

end AlternatingHeight.Heat

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! A suppressed plateau candidate is stopped at its first wall site. For an
order-convex free region this counts its free sites and one wall site. -/

open Moves Contour

variable {n : ℕ}

def clipped (S U : Finset Lattice) : ℕ := #(U ∩ S) + if U ⊆ S then 0 else 1

def hitLength (S T U : Finset Lattice) : ℝ :=
  if (U ∩ T).Nonempty then (clipped S U : ℝ) else 0

def upLength (S T : Finset Lattice) (M : ASM n) (p : Lattice) : ℝ :=
  if Rise M p then hitLength S T (reach M p) else 0

def downLength (S T : Finset Lattice) (M : ASM n) (p : Lattice) : ℝ :=
  if Fall M p then hitLength S T (past M p) else 0

def totalLength (S T : Finset Lattice) (M : ASM n) : ℝ :=
  ∑ p ∈ S, (upLength S T M p + downLength S T M p)

theorem clipped_free {S U : Finset Lattice} (h : U ⊆ S) : clipped S U = #U := by
  rw [clipped,inter_eq_left.mpr h,ite_eq_left h,add_zero]
end

section
/-! Pair the two roots of each legal move. Suppressed roots keep their
full signed discrepancy with the trace extension. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p q : Lattice} {M N : ASM n}

theorem Board.root_exchange (U D : Board S W → Lattice → ℝ)
    (he : ∀ x p y q, Linked x.val p y.val q → U x p = D y q) :
    (∑ x, ∑ p ∈ S, if Rise x.val p ∧ reach x.val p ⊆ S then U x p else 0) =
      ∑ y, ∑ q ∈ S, if Fall y.val q ∧ past y.val q ⊆ S then D y q else 0 := by
  let T := (univ : Finset (Board S W)) ×ˢ S
  let A := T.filter fun a => Rise a.1.val a.2 ∧ reach a.1.val a.2 ⊆ S
  let B := T.filter fun a => Fall a.1.val a.2 ∧ past a.1.val a.2 ⊆ S
  have ex (a) (ha : a ∈ A) : ∃ b ∈ B, Linked a.1.val a.2 b.1.val b.2 := by
    obtain ⟨_,hu,hs⟩ := mem_filter.mp ha
    obtain ⟨y,q,h⟩ := free_rise (x := a.1) hu hs
    rw [h.same] at hs
    have hq := hs (show q ∈ past y.val q from
      mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩)
    exact ⟨(y,q),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hq⟩,h.down,hs⟩,h⟩
  choose f hf hl using ex
  have hx : ∑ a ∈ A, U a.1 a.2 = ∑ b ∈ B, D b.1 b.2 := by
    refine sum_bij f hf ?_ ?_ (fun a h => he _ _ _ _ (hl a h))
    · intro a ha b hb hab
      have h := hl a ha
      rw [hab] at h
      obtain ⟨e,g⟩ := h.inj (hl b hb)
      exact Prod.ext (Board.ext e) g
    · intro b hb
      obtain ⟨_,hd,hs⟩ := mem_filter.mp hb
      obtain ⟨x,p,h⟩ := free_fall (y := b.1) hd hs
      rw [← h.same] at hs
      have hp := hs (show p ∈ reach x.val p from
        mem_filter.mpr ⟨Moves.subset h.up.1,le_rfl,rfl⟩)
      have ha : (x,p) ∈ A := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hp⟩,h.up,hs⟩
      obtain ⟨e,g⟩ := (hl _ ha).unique h
      exact ⟨_,ha,Prod.ext (Board.ext e) g⟩
  simpa only [A,B,T,sum_filter,sum_product] using hx

namespace Trace

def upTip (M : ASM n) (p : Lattice) := if h : Rise M p then (last h).choose else p

def downTip (M : ASM n) (p : Lattice) := if h : Fall M p then (earliest h).choose else p

theorem up_spec (h : Rise M p) :
    upTip M p ∈ reach M p ∧ ∀ r ∈ reach M p, r ≤ upTip M p := by
  rw [upTip,dite_eq_left h]
  exact (last h).choose_spec

theorem down_spec (h : Fall M q) :
    downTip M q ∈ past M q ∧ ∀ r ∈ past M q, downTip M q ≤ r := by
  rw [downTip,dite_eq_left h]
  exact (earliest h).choose_spec

theorem tips (h : Linked M p N q) : upTip M p = q ∧ downTip N q = p := by
  have hp : p ∈ reach M p := mem_filter.mpr ⟨Moves.subset h.up.1,le_rfl,rfl⟩
  have hq : q ∈ past N q := mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩
  obtain ⟨ha,hb⟩ := up_spec h.up
  obtain ⟨hc,hd⟩ := down_spec h.down
  rw [h.same] at ha hb hp
  rw [← h.same] at hc
  exact ⟨le_antisymm (mem_filter.mp ha).2.1 (hb _ hq),
    le_antisymm (hd _ hp) (mem_filter.mp hc).2.1⟩

variable (S : Finset Lattice) (P : Lattice → ℝ)

def error (M : ASM n) (p : Lattice) : ℝ := table M p - P p

def upCost (M : ASM n) (p : Lattice) : ℝ :=
  if Rise M p then
    if reach M p ⊆ S then P (upTip M p) - P p else 2 * error P M p
  else 0

def downCost (M : ASM n) (p : Lattice) : ℝ :=
  if Fall M p then
    if past M p ⊆ S then P p - P (downTip M p) else -2 * error P M p
  else 0

def legal (M : ASM n) (p : Lattice) : ℝ :=
  (if Rise M p ∧ reach M p ⊆ S then 1 else 0) + (if Fall M p ∧ past M p ⊆ S then 1 else 0)

private def startPay (M : ASM n) (p : Lattice) : ℝ :=
  1 + 2 * error P M p - (P (upTip M p) - P p)

private def endPay (M : ASM n) (q : Lattice) : ℝ :=
  2 * error P M q - 1 + (P q - P (downTip M q))

private theorem at_root (M : ASM n) (p : Lattice) :
    2 * (error P M p * flux (fun _ => 1) M p) + (upCost S P M p + downCost S P M p) =
      legal S M p + ((if Fall M p ∧ past M p ⊆ S then endPay P M p else 0) -
        (if Rise M p ∧ reach M p ⊆ S then startPay P M p else 0)) := by
  unfold Moves.flux upCost downCost legal startPay endPay
  by_cases hu : Rise M p <;> by_cases hd : Fall M p <;>
    simp only [hu,hd,true_and,false_and,ite_true,ite_false] <;> (try split_ifs) <;> ring

/-- Legal intervals are counted once at each end. Each suppressed root
contributes twice the discrepancy to its fixed-height endpoint. -/
theorem balance (W : ASM n) :
    2 * (∑ x : Board S W, ∑ p ∈ S, error P x.val p * flux (fun _ => 1) x.val p) +
      (∑ x : Board S W, ∑ p ∈ S, (upCost S P x.val p + downCost S P x.val p)) =
      ∑ x : Board S W, ∑ p ∈ S, legal S x.val p := by
  have hx := Board.root_exchange (S := S) (W := W) (fun x p => startPay P x.val p)
    (fun x p => endPay P x.val p) (by
      intro x p y q h
      rw [startPay,endPay,error,error,(tips h).1,(tips h).2,h.level,Int.cast_add,Int.cast_one]
      ring)
  simp only [mul_sum,← sum_add_distrib,at_root S P]
  simp only [sum_add_distrib,sum_sub_distrib,hx,sub_self,add_zero]

end Trace
end

section
/-! At a strict lead, a candidate of the maximum is contained in the
leading board's candidate up to and including its first point outside S. -/

open Moves Contour

variable {n : ℕ} {S T U V : Finset Lattice} {p q : Lattice} {A B M : ASM n}

theorem hitLength_nonneg (S T U : Finset Lattice) : 0 ≤ hitLength S T U := by
  unfold hitLength
  split <;> positivity

theorem upLength_nonneg (S T : Finset Lattice) (M : ASM n) (p : Lattice) :
    0 ≤ upLength S T M p := by
  unfold upLength
  split
  · exact hitLength_nonneg ..
  exact le_rfl

theorem downLength_nonneg (S T : Finset Lattice) (M : ASM n) (p : Lattice) :
    0 ≤ downLength S T M p := by
  unfold downLength
  split
  · exact hitLength_nonneg ..
  exact le_rfl

private theorem hit_mono (hp : p ∈ S) (ht : T ⊆ S)
    (hc : ∀ q ∈ U, (p ≤ q ∧ Icc p q ⊆ U) ∨ (q ≤ p ∧ Icc q p ⊆ U))
    (hm : ∀ q ∈ U, ClockNear S q → q ∈ V) :
    hitLength S T U ≤ hitLength S T V := by
  have hw : V ⊆ S → U ⊆ S := by
    intro hv
    by_contra hn
    obtain ⟨r,hr,hl⟩ := exists_min_image (U \ S) (fun z => |rankAt z - rankAt p|)
      (sdiff_nonempty.mpr hn)
    obtain ⟨hr,hs⟩ := mem_sdiff.mp hr
    have hne : r ≠ p := ne_of_mem_of_not_mem hp hs |>.symm
    have prev (z : Lattice) (hz : z ∈ U)
        (ha : |rankAt z - rankAt p| < |rankAt r - rankAt p|) : z ∈ S := by
      by_contra hb
      exact ha.not_ge (hl z (mem_sdiff.mpr ⟨hz,hb⟩))
    apply hs
    apply hv
    apply hm r hr
    simp only [ne_eq,Prod.ext_iff] at hne
    rcases hc r hr with ⟨ha,hb⟩|⟨ha,hb⟩
    · by_cases hx : p.1 < r.1
      · refine Or.inr (Or.inl (prev (r-ex) (hb (mem_Icc.mpr ?_)) ?_)) <;>
          simp only [Prod.le_def,rankAt,Prod.fst_sub,Prod.snd_sub,ex,abs_eq_max_neg] at ha ⊢ <;> omega
      · refine Or.inr (Or.inr (Or.inl (prev (r-ey) (hb (mem_Icc.mpr ?_)) ?_))) <;>
          simp only [Prod.le_def,rankAt,Prod.fst_sub,Prod.snd_sub,ey,abs_eq_max_neg] at ha ⊢ <;> omega
    · by_cases hx : r.1 < p.1
      · refine Or.inr (Or.inr (Or.inr (Or.inl (prev (r+ex) (hb (mem_Icc.mpr ?_)) ?_)))) <;>
          simp only [Prod.le_def,rankAt,Prod.fst_add,Prod.snd_add,ex,abs_eq_max_neg] at ha ⊢ <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (prev (r+ey) (hb (mem_Icc.mpr ?_)) ?_)))) <;>
          simp only [Prod.le_def,rankAt,Prod.fst_add,Prod.snd_add,ey,abs_eq_max_neg] at ha ⊢ <;> omega
  have sub (W : Finset Lattice) (h : W ⊆ S) : U ∩ W ⊆ V ∩ W := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hm z ha (.inl (h hb)),hb⟩
  by_cases hu : (U ∩ T).Nonempty
  · rw [hitLength,hitLength,ite_eq_left hu,ite_eq_left (hu.mono (sub T ht))]
    apply Nat.cast_le.mpr
    unfold clipped
    apply Nat.add_le_add (card_le_card (sub S (Subset.refl _)))
    split_ifs <;> grind
  rw [hitLength,ite_eq_right hu]
  exact hitLength_nonneg ..

private theorem reach_interval (hp : p ∈ Moves.box n) (h : q ∈ reach M p) : p ≤ q ∧ Icc p q ⊆ reach M p := by
  obtain ⟨hq,hpq,he⟩ := mem_filter.mp h
  refine ⟨hpq,?_⟩
  intro z hz
  obtain ⟨ha,hb⟩ := mem_Icc.mp hz
  have h₁ := in_box.mp hq
  have h₂ := in_box.mp hp
  refine mem_filter.mpr ⟨?_,ha,le_antisymm ((ordered M hb).trans_eq he) (ordered M ha)⟩
  simp only [in_box,Prod.le_def] at ha hb ⊢
  omega

private theorem past_interval (hp : p ∈ Moves.box n) (h : q ∈ past M p) : q ≤ p ∧ Icc q p ⊆ past M p := by
  obtain ⟨hq,hqp,he⟩ := mem_filter.mp h
  refine ⟨hqp,?_⟩
  intro z hz
  obtain ⟨ha,hb⟩ := mem_Icc.mp hz
  have h₁ := in_box.mp hq
  have h₂ := in_box.mp hp
  refine mem_filter.mpr ⟨?_,hb,le_antisymm (ordered M hb) (he.symm.trans_le (ordered M ha))⟩
  simp only [in_box,Prod.le_def] at ha hb ⊢
  omega

theorem strict_length {a b : ℤ}
    (hm : ∀ r ∈ Moves.box n, ClockNear S r →
      table M r = max (table A r+a) (table B r+b))
    (ht : T ⊆ S) (hp : p ∈ S) (hs : table B p+b < table A p+a) :
    upLength S T M p + downLength S T M p ≤ upLength S T A p + downLength S T A p := by
  by_cases hi : p ∈ sites n
  swap
  · simp [upLength,downLength,Rise,Fall,hi]
  have h₀ := hm p (Moves.subset hi) (.inl hp)
  rw [max_eq_left hs.le] at h₀
  have h₁ : backFlat M p ↔ backFlat A p := by
    have hx := steps A (p-ex)
    have hy := steps A (p-ey)
    have hx' := steps B (p-ex)
    have hy' := steps B (p-ey)
    rw [sub_add_cancel] at hx hy hx' hy'
    rw [backFlat,backFlat,hm _ (neighbors hi).1 (by simp [ClockNear,hp]),
      hm _ (neighbors hi).2.1 (by simp [ClockNear,hp]),h₀]
    omega
  have h₂ : frontFlat M p ↔ frontFlat A p := by
    have := steps A p
    have := steps B p
    rw [frontFlat,frontFlat,hm _ (neighbors hi).2.2.1 (by simp [ClockNear,hp]),
      hm _ (neighbors hi).2.2.2 (by simp [ClockNear,hp]),h₀]
    omega
  have hu : Rise M p ↔ Rise A p := by simp only [Rise,h₁,h₂]
  have hd : Fall M p ↔ Fall A p := by simp only [Fall,h₁,h₂]
  apply add_le_add
  · simp only [upLength,hu]
    split
    · apply hit_mono hp ht (fun _ hr => Or.inl (reach_interval (Moves.subset hi) hr))
      intro r hr hn
      obtain ⟨hb,hle,he⟩ := mem_filter.mp hr
      have := hm _ hb hn
      have := ordered A hle
      exact mem_filter.mpr ⟨hb,hle,by omega⟩
    exact le_rfl
  · simp only [downLength,hd]
    split
    · apply hit_mono hp ht (fun _ hr => Or.inr (past_interval (Moves.subset hi) hr))
      intro r hr hn
      obtain ⟨hb,hle,he⟩ := mem_filter.mp hr
      have := hm _ hb hn
      have := ordered B hle
      exact mem_filter.mpr ⟨hb,hle,by omega⟩
    exact le_rfl
end

section
/-! A flat interval of the maximum is flat on a board which realizes
the maximum at its smaller endpoint. -/

open Moves Contour

variable {n : ℕ} {S T U : Finset Lattice} {p q : Lattice} {M N W V : ASM n}

/-- Maximal flat axial distance, plus one for the first site and one for a wall. -/
def flatSpan (S : Finset Lattice) (M : ASM n) : ℕ :=
  (S ×ˢ S).sup (fun t => if t.1 ≤ t.2 ∧ (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧
    table M t.1 = table M t.2 then (rankAt t.2 - rankAt t.1).toNat else 0) + 2

theorem two_le_flatSpan (S : Finset Lattice) (M : ASM n) : 2 ≤ flatSpan S M :=
  Nat.le_add_left _ _

theorem flatSpan_le {D : ℕ} (hd : 2 ≤ D)
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → (p.1 = q.1 ∨ p.2 = q.2) →
      table M p = table M q → rankAt q - rankAt p + 2 ≤ (D : ℤ)) : flatSpan S M ≤ D := by
  rw [flatSpan,← Nat.le_sub_iff_add_le hd]
  apply Finset.sup_le
  rintro ⟨p,q⟩ ht
  obtain ⟨hp,hq⟩ := mem_product.mp ht
  split
  · next hc =>
      have := h p hp q hq hc.1 hc.2.1 hc.2.2
      change (rankAt q - rankAt p).toNat ≤ D - 2
      omega
  exact Nat.zero_le _

theorem le_flatSpan (hp : p ∈ S) (hq : q ∈ S) (hle : p ≤ q)
    (ha : p.1 = q.1 ∨ p.2 = q.2) (he : table M p = table M q) :
    rankAt q - rankAt p + 2 ≤ (flatSpan S M : ℤ) := by
  unfold flatSpan
  have h := Finset.le_sup (s := S ×ˢ S) (f := fun t =>
    if t.1 ≤ t.2 ∧ (t.1.1 = t.2.1 ∨ t.1.2 = t.2.2) ∧ table M t.1 = table M t.2
    then (rankAt t.2 - rankAt t.1).toNat else 0) (show (p,q) ∈ S ×ˢ S from mem_product.mpr ⟨hp,hq⟩)
  rw [ite_eq_left ⟨hle,ha,he⟩] at h
  dsimp only at h
  omega

theorem Joins.flatSpan_le {k : ℤ} {x : Board S W × Board S V} (h : Joins k x M)
    (hs : S ⊆ sites n) : flatSpan S M ≤ max (flatSpan S x.1.val) (flatSpan S x.2.val) := by
  apply Heat.flatSpan_le ((two_le_flatSpan _ _).trans (le_max_left _ _))
  intro p hp q hq hle ha he
  rw [h p (Moves.subset (hs hp)) (.inl hp),h q (Moves.subset (hs hq)) (.inl hq),
    highest,highest] at he
  have := ordered x.1.val hle
  have := ordered x.2.val hle
  by_cases ht : table x.1.val p = table x.1.val q
  · exact (le_flatSpan hp hq hle ha ht).trans (Int.ofNat_le.mpr (le_max_left _ _))
  have ht' : table x.2.val p = table x.2.val q := by omega
  exact (le_flatSpan hp hq hle ha ht').trans (Int.ofNat_le.mpr (le_max_right _ _))

private theorem clipped_link (S : Finset Lattice) (g : Linked M p N q) :
    clipped S (reach M p) ≤ flatSpan S M ∧ clipped S (past N q) ≤ flatSpan S N := by
  rw [← g.same,clipped]
  by_cases hu : (reach M p ∩ S).Nonempty
  swap
  · have := two_le_flatSpan S M
    have := two_le_flatSpan S N
    rw [not_nonempty_iff_eq_empty.mp hu,card_empty]
    split <;> omega
  have hq : q ∈ reach M p := g.same.symm ▸ mem_filter.mpr ⟨Moves.subset g.down.1,le_rfl,rfl⟩
  obtain ⟨_,hpq,he⟩ := mem_filter.mp hq
  have ha : p.1 = q.1 ∨ p.2 = q.2 := by
    rcases straight hpq he with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    exact (g.up.2.2 h.1).elim
  have hU (r : Lattice) (hr : r ∈ reach M p ∩ S) : p ≤ r ∧ r ≤ q := by
    have hv := (mem_inter.mp hr).1
    exact ⟨(mem_filter.mp hv).2.1,(mem_filter.mp (g.same ▸ hv : r ∈ past N q)).2.1⟩
  obtain ⟨a,ha₁,hl⟩ := exists_min_image _ rankAt hu
  obtain ⟨b,hb₁,hr⟩ := exists_max_image _ rankAt hu
  have hc : #(reach M p ∩ S) ≤ #(Icc (rankAt a) (rankAt b)) := by
    refine card_le_card_of_injOn rankAt (fun r h => mem_Icc.mpr ⟨hl _ h,hr _ h⟩) ?_
    intro r h₁ t h₂ he
    have h₃ := hU r h₁
    have h₄ := hU t h₂
    simp only [rankAt,Prod.le_def] at he h₃ h₄
    exact Prod.ext (by omega) (by omega)
  rw [Int.card_Icc] at hc
  have h₁ := hU _ ha₁
  have h₂ := hU _ hb₁
  have hh := hl b hb₁
  have hab : a ≤ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
    simp only [rankAt,Prod.le_def] at h₁ h₂ hh ⊢
    omega
  obtain ⟨ha₂,ha₃⟩ := mem_inter.mp ha₁
  obtain ⟨hb₂,hb₃⟩ := mem_inter.mp hb₁
  have hM := le_flatSpan ha₃ hb₃ hab.1 hab.2
    ((mem_filter.mp ha₂).2.2.trans (mem_filter.mp hb₂).2.2.symm)
  rw [g.same] at ha₂ hb₂
  have hN := le_flatSpan ha₃ hb₃ hab.1 hab.2
    ((mem_filter.mp ha₂).2.2.trans (mem_filter.mp hb₂).2.2.symm)
  split <;> omega

private theorem hit_le_clip (S T U : Finset Lattice) : hitLength S T U ≤ clipped S U := by
  rw [hitLength]
  split
  · exact le_rfl
  positivity

theorem root_span (S T : Finset Lattice) (M : ASM n) (p : Lattice) :
    upLength S T M p + downLength S T M p ≤ flatSpan S M := by
  unfold upLength downLength
  by_cases hu : Rise M p
  · have hd : ¬ Fall M p := fun h => hu.2.2 h.2.1
    obtain ⟨_,_,g⟩ := forward hu
    rw [ite_eq_left hu,ite_eq_right hd,add_zero]
    exact (hit_le_clip ..).trans (Nat.cast_le.mpr (clipped_link S g).1)
  rw [ite_eq_right hu,zero_add]
  split
  · next hd =>
      obtain ⟨_,_,g⟩ := backward hd
      exact (hit_le_clip ..).trans (Nat.cast_le.mpr (clipped_link S g).2)
  positivity
end

end AlternatingHeight.Heat

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Trace

section
/-! The first variation of the root count bounds the cost measured in a
real-valued extension of the prescribed heights. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {P : Lattice → ℝ}

/-- The extension may have real steps in the unit interval. -/
structure Extension (S : Finset Lattice) (W : ASM n) (P : Lattice → ℝ) : Prop where
  inside : S ⊆ sites n
  fixed : ∀ p ∈ Moves.box n, p ∉ S → P p = table W p
  valid : ∀ p ∈ Moves.box n, ∀ q ∈ Moves.box n, P p ≤ P q + distanceCost p q

variable (h : Extension S W P)
include h

theorem Extension.mono {p q : Lattice} (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (hle : p ≤ q) : P p ≤ P q := by
  have hd : distanceCost p q = 0 := by simp only [Prod.le_def,distanceCost] at *; omega
  simpa only [hd,Int.cast_zero,add_zero] using h.valid p hp q hq

theorem Extension.error_fixed (x : Board S W) (p : Lattice) (hp : p ∈ Moves.box n)
    (ho : p ∉ S) : error P x.val p = 0 := by
  rw [error,h.fixed p hp ho,x.fixed p hp ho,sub_self]

theorem Extension.error_step (x : Board S W) (p : Lattice) (hp : p ∈ Moves.box n)
    (q : Lattice) (hq : q ∈ Moves.box n) (hd : |p.1-q.1| + |p.2-q.2| = 1) :
    |error P x.val p - error P x.val q| ≤ 1 := by
  have hv (a b : Lattice) : (table x.val a : ℝ) ≤ table x.val b + distanceCost a b := by
    exact_mod_cast valid_table x.val a (Set.mem_univ _) b (Set.mem_univ _)
  have hh : ((distanceCost p q : ℤ) : ℝ) + distanceCost q p = 1 := by
    norm_cast
    simp only [distanceCost,abs_eq_max_neg] at hd ⊢
    omega
  rw [abs_le,error,error]
  constructor <;> linarith only [hh,hv p q,hv q p,h.valid p hp q hq,h.valid q hq p hp]

theorem Extension.cell (x : Board S W) :
    |∑ p ∈ S, error P x.val p * flux (fun _ => 1) x.val p| ≤ 6 * (#S : ℝ) := by
  simpa only [mul_one] using cell_bound x.val (error P x.val) h.inside
    (h.error_fixed x) zero_le_one (h.error_step x)

theorem Extension.cost_bound :
    (∑ x : Board S W, ∑ p ∈ S, (upCost S P x.val p + downCost S P x.val p)) ≤
      Fintype.card (Board S W) * (14 * (#S : ℝ)) := by
  have hB := balance S P W
  have hp (x : Board S W) : (∑ p ∈ S, legal S x.val p) ≤ 2 * (#S : ℝ) := by
    have h₁ (p : Lattice) : legal S x.val p ≤ 2 := by
      unfold legal
      split_ifs <;> norm_num
    simpa only [sum_const,nsmul_eq_mul,mul_comm (2 : ℝ)] using
      (sum_le_sum (s := S) (fun p _ => h₁ p))
  have ha := sum_le_sum (s := univ) (fun x _ => hp x)
  have hb := sum_le_sum (s := univ) (fun x _ => (abs_le.mp (h.cell x)).1)
  simp only [sum_const,card_univ,nsmul_eq_mul] at ha hb
  linarith only [ha,hb,hB]
end

section
/-! A plateau hitting the inner window spends a positive fraction of its
length in the part of the extension with strictly positive slopes. -/

open Moves Contour

variable {n : ℕ} {S T U : Finset Lattice} {W : ASM n} {P : Lattice → ℝ}
    {D K : ℕ} {σ : ℝ} {p q r : Lattice}

/-- D is the width of the collar of T where P has slope at least σ.
K bounds the ratio of the diameter of S to D. -/
structure Window (S T : Finset Lattice) (P : Lattice → ℝ) (D K : ℕ) (σ : ℝ) : Prop where
  convex : ∀ p ∈ S, ∀ q ∈ S, ∀ r, p ≤ r → r ≤ q → r ∈ S
  width : ∀ p ∈ S, ∀ q ∈ S, rankAt q - rankAt p ≤ (K : ℤ) * D
  scale : 1 ≤ K
  pos : 0 < σ
  slope : ∀ p q, p ≤ q → p ∈ T ∨ q ∈ T → rankAt q - rankAt p ≤ D →
    σ * ((rankAt q - rankAt p : ℤ) : ℝ) ≤ P q - P p

private theorem between_rank (_h : p ≤ q) (ha : p.1 = q.1 ∨ p.2 = q.2) (m : ℤ)
    (h₁ : rankAt p ≤ m) (h₂ : m ≤ rankAt q) :
    ∃ r, p ≤ r ∧ r ≤ q ∧ rankAt r = m := by
  rcases ha with a|a
  · exact ⟨(p.1,m-p.1),by simp only [Prod.le_def,rankAt] at *; omega⟩
  exact ⟨(m-p.2,p.2),by simp only [Prod.le_def,rankAt] at *; omega⟩

private theorem in_interval (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (h₁ : p ≤ r) (h₂ : r ≤ q) : r ∈ Moves.box n :=
  (Icc_subset_Icc (mem_Icc.mp hp).1 (mem_Icc.mp hq).2) (mem_Icc.mpr ⟨h₁,h₂⟩)

variable (h : Extension S W P) (w : Window S T P D K σ)

include h w in
theorem Window.lower (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (ha : p.1 = q.1 ∨ p.2 = q.2) (h₁ : p ≤ r) (h₂ : r ≤ q) (hr : r ∈ T) :
    σ * ((min (rankAt q - rankAt p) (D : ℤ) : ℤ) : ℝ) ≤ P q - P p := by
  have hl : rankAt p ≤ rankAt r ∧ rankAt r ≤ rankAt q := by
    simp only [rankAt,Prod.le_def] at h₁ h₂ ⊢
    omega
  have ha' : p.1 = r.1 ∨ p.2 = r.2 := by simp only [Prod.le_def] at h₁ h₂; omega
  have ha'' : r.1 = q.1 ∨ r.2 = q.2 := by simp only [Prod.le_def] at h₁ h₂; omega
  obtain ⟨a,hpa,har,ea⟩ := between_rank h₁ ha' (max (rankAt p) (rankAt r - D))
    (by omega) (by omega)
  obtain ⟨b,hrb,hbq,eb⟩ := between_rank h₂ ha'' (min (rankAt q) (rankAt r + D))
    (by omega) (by omega)
  have hu := w.slope _ _ har (Or.inr hr) (by omega)
  have hv := w.slope _ _ hrb (Or.inl hr) (by omega)
  have ha₀ := h.mono hp (in_interval hp hq hpa (har.trans h₂)) hpa
  have hb₀ := h.mono (in_interval hp hq (h₁.trans hrb) hbq) hq hbq
  have he : min (rankAt q - rankAt p) (D : ℤ) ≤ (rankAt r - rankAt a) + (rankAt b - rankAt r) :=
    by omega
  apply le_trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr he) w.pos.le)
  rw [Int.cast_add,mul_add]
  linarith only [hu,hv,ha₀,hb₀]

include w in
private theorem clipped_bound (ha : p.1 = q.1 ∨ p.2 = q.2)
    (hU : ∀ r ∈ U, p ≤ r ∧ r ≤ q) (hu : (U ∩ S).Nonempty) :
    (clipped S U : ℤ) ≤ 2 + (K : ℤ) * min (rankAt q - rankAt p) (D : ℤ) := by
  obtain ⟨a,ha₁,hl⟩ := exists_min_image _ rankAt hu
  obtain ⟨b,hb₁,hr⟩ := exists_max_image _ rankAt hu
  have hc : #(U ∩ S) ≤ #(Icc (rankAt a) (rankAt b)) := by
    refine card_le_card_of_injOn rankAt (fun r h => mem_Icc.mpr ⟨hl _ h,hr _ h⟩) ?_
    intro r h₁ t h₂ he
    have := hU r (mem_inter.mp h₁).1
    have := hU t (mem_inter.mp h₂).1
    simp only [rankAt,Prod.le_def] at *
    exact Prod.ext (by omega) (by omega)
  rw [Int.card_Icc] at hc
  have ha' := hU _ (mem_inter.mp ha₁).1
  have hb' := hU _ (mem_inter.mp hb₁).1
  have he : 0 ≤ rankAt b - rankAt a ∧ rankAt b - rankAt a ≤ rankAt q - rankAt p := by
    have := hl b hb₁
    simp only [rankAt,Prod.le_def] at ha' hb' this ⊢
    omega
  have hv := w.width a (mem_inter.mp ha₁).2 b (mem_inter.mp hb₁).2
  have hk : (1 : ℤ) ≤ K := by exact_mod_cast w.scale
  have hg := le_mul_of_one_le_left (le_trans he.1 he.2) hk
  rw [clipped,mul_min_of_nonneg _ _ (by omega : (0 : ℤ) ≤ K)]
  split <;> omega

include h w in
theorem Window.hit (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (hpq : p ≤ q) (ha : p.1 = q.1 ∨ p.2 = q.2)
    (hU : ∀ r ∈ U, p ≤ r ∧ r ≤ q) (hu : (U ∩ S).Nonempty) :
    hitLength S T U ≤ 2 + (K / σ) * (P q - P p) := by
  have hσ := w.pos
  rw [hitLength]
  split
  next ht =>
    obtain ⟨r,hr⟩ := ht
    obtain ⟨hl,hu'⟩ := hU r (mem_inter.mp hr).1
    have hb := Window.lower h w hp hq ha hl hu' (mem_inter.mp hr).2
    have hc := clipped_bound w ha hU hu
    have hc' := Int.cast_le (R := ℝ) |>.mpr hc
    rw [Int.cast_natCast,Int.cast_add,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast] at hc'
    refine hc'.trans (add_le_add_right ?_ _)
    rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) K)]
  have := sub_nonneg.mpr (h.mono hp hq hpq)
  positivity
end

end AlternatingHeight.Heat.Trace
