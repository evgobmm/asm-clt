module

public import ASMCLT.Heat.LengthGeometry

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! The common threshold clock charges the average weight of each
admissible interval, with positive sign at rises and negative at falls. -/

open Moves Contour Law

variable {n : ℕ} {S U : Finset Lattice} {M : ASM n}

def clockValue (U : Finset Lattice) (w : Lattice → ℝ) (M : ASM n) :=
  ∑ p ∈ U, w p * (table M p : ℝ)

def clockMean (S : Finset Lattice) (L : ℕ) (w : Lattice → ℝ) (V : Finset Lattice) : ℝ :=
  if V ⊆ S ∧ #V ≤ L then (#V : ℝ)⁻¹ * ∑ p ∈ V, w p else 0

def clockFlow (S : Finset Lattice) (L : ℕ) (w : Lattice → ℝ) (M : ASM n) (p : Lattice) :=
  (if Rise M p then clockMean S L w (reach M p) else 0) -
  (if Fall M p then clockMean S L w (past M p) else 0)

theorem clockValue_up (hS : S ⊆ U) (hu : U ⊆ Moves.box n)
    (w : Lattice → ℝ) (p : Lattice) (j : ℕ) :
    clockValue U w (upClock S p j M) - clockValue U w M =
      if UpReady S p j M then ∑ q ∈ reach M p, w q else 0 := by
  by_cases h : UpReady S p j M
  · have he : U.filter (· ∈ reach M p) = reach M p := by
      ext q
      exact mem_filter.trans (and_iff_right_of_imp fun t => hS (h.2.1 t))
    rw [clockValue,clockValue,← sum_sub_distrib,ite_eq_left h,← he,sum_filter]
    apply sum_congr rfl
    intro q hq
    rw [upClock_table S p j M (hu hq)]
    by_cases a : q ∈ reach M p <;> simp [a,h,mul_add]
  rw [upClock_eq_self h,sub_self,ite_eq_right h]

theorem clockValue_down (hS : S ⊆ U) (hu : U ⊆ Moves.box n)
    (w : Lattice → ℝ) (p : Lattice) (j : ℕ) :
    clockValue U w M - clockValue U w (downClock S p j M) =
      if DownReady S p j M then ∑ q ∈ past M p, w q else 0 := by
  by_cases h : DownReady S p j M
  · have he : U.filter (· ∈ past M p) = past M p := by
      ext q
      exact mem_filter.trans (and_iff_right_of_imp fun t => hS (h.2.1 t))
    rw [clockValue,clockValue,← sum_sub_distrib,ite_eq_left h,← he,sum_filter]
    apply sum_congr rfl
    intro q hq
    rw [downClock_table S p j M (hu hq)]
    by_cases a : q ∈ past M p <;> simp [a,h,mul_sub]
  rw [downClock_eq_self h,sub_self,ite_eq_right h]

private theorem rate_mean (S V : Finset Lattice) (L : ℕ) (w : Lattice → ℝ)
    (P : Prop) [Decidable P] (hh : P → V.Nonempty) :
    (∑ j ∈ range L, rate L j * (if P ∧ V ⊆ S ∧ #V ≤ j+1 then ∑ p ∈ V, w p else 0)) =
      if P then clockMean S L w V else 0 := by
  by_cases hp : P
  · by_cases hs : V ⊆ S
    · by_cases hl : #V ≤ L
      · have hv := card_pos.mpr (hh hp)
        have hc : ((#V-1:ℕ) : ℝ) + 1 = #V := by
          exact_mod_cast Nat.sub_add_cancel hv
        simp only [hp,hs,true_and,ite_true,clockMean,hl,mul_ite,mul_zero,
          show ∀ j, #V ≤ j+1 ↔ #V-1 ≤ j from fun j => by omega]
        rw [← sum_filter,← sum_mul,sum_filter,rate_sum L _ (by omega),hc]
      rw [ite_eq_left hp,clockMean,ite_eq_right (fun h => hl h.2)]
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      rw [ite_eq_right (fun h => hl (h.2.2.trans this)),mul_zero]
    simp [clockMean,hs]
  simp [hp]

theorem drift_clock (hS : S ⊆ U) (hu : U ⊆ Moves.box n) (L : ℕ)
    (w : Lattice → ℝ) (M : ASM n) :
    drift weight (ringClock (upClock S) (downClock S) : Bell S L → ASM n → ASM n)
      (clockValue U w) M = ∑ p ∈ S, clockFlow S L w M p := by
  rw [drift_formula]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [clockValue_up hS hu,← sub_eq_add_neg,
    show ∀ j, clockValue U w (downClock S p j M) - clockValue U w M =
      -(clockValue U w M - clockValue U w (downClock S p j M)) from fun j => by ring,
    clockValue_down hS hu,mul_sub,sum_sub_distrib,clockFlow]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Eq.trans ?_ (rate_mean S (reach M p) L w (Rise M p) (fun h =>
      ⟨p,mem_filter.mpr ⟨Moves.subset h.1,le_rfl,rfl⟩⟩))
    exact sum_congr rfl fun _ _ => by simp only [UpReady]; congr 2
  · refine Eq.trans ?_ (rate_mean S (past M p) L w (Fall M p) (fun h =>
      ⟨p,mem_filter.mpr ⟨Moves.subset h.1,le_rfl,rfl⟩⟩))
    exact sum_congr rfl fun _ _ => by simp only [DownReady]; congr 2
end

section
/-! Replacing a flat interval average by its root weight. A suppressed interval
only pays for its portion inside the free set. -/

open Moves Contour

structure ClockCutoff (n : ℕ) (S T : Finset Lattice) (K : ℝ) (w : Lattice → ℝ) : Prop where
  free : S ⊆ sites n
  support : T ⊆ S
  zero : ∀ p ∈ Moves.box n, p ∉ T → w p = 0
  nonneg : ∀ p ∈ Moves.box n, 0 ≤ w p
  pos : 0 ≤ K
  lip : ∀ p ∈ Moves.box n, ∀ q ∈ Moves.box n,
    |p.1-q.1| + |p.2-q.2| = 1 → |w p - w q| ≤ K

namespace ClockCutoff

variable {n L : ℕ} {S T U V : Finset Lattice} {K : ℝ} {w : Lattice → ℝ}
    {p q : Lattice} (h : ClockCutoff n S T K w)
include h

theorem outside (hp : p ∈ Moves.box n) (hs : p ∉ S) : w p = 0 :=
  h.zero p hp (fun ht => hs (h.support ht))

private theorem add_bond (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (ha : |p.1-q.1| + |p.2-q.2| = 1) (hi : insert p U ⊆ V) (hn : p ∉ U) :
    w p - w q + K * #(U ∩ S) ≤ K * #(V ∩ S) := by
  have hm := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (inter_subset_inter_right hi)) :
      (#(insert p U ∩ S) : ℝ) ≤ #(V ∩ S)) h.pos
  apply le_trans _ hm
  by_cases hs : p ∈ S
  · have he : insert p U ∩ S = insert p (U ∩ S) := by ext; simp; grind
    rw [he,card_insert_of_notMem (by simp [hn]),Nat.cast_add,Nat.cast_one]
    linarith only [(abs_le.mp (h.lip _ hp _ hq ha)).2]
  · have he : insert p U ∩ S = U ∩ S := by ext; simp; grind
    rw [he,h.outside hp hs]
    linarith only [h.nonneg _ hq]

private theorem walk (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n) (hpq : p ≤ q) :
    w q - w p ≤ K * #(Ioc p q ∩ S) ∧ w p - w q ≤ K * #(Ico p q ∩ S) := by
  induction he : (q.1-p.1+(q.2-p.2)).toNat using Nat.strong_induction_on generalizing q with
  | h k ih =>
    rcases hpq.eq_or_lt with rfl|ha
    · simp
    obtain ⟨d,hd,hle⟩ : ∃ d : Lattice, (d = ex ∨ d = ey) ∧ p ≤ q-d := by
      simp only [lt_iff_le_not_ge,Prod.le_def] at ha
      by_cases hb : p.1 < q.1
      · exact ⟨ex,.inl rfl,by simp [ex,Prod.le_def]; omega⟩
      · exact ⟨ey,.inr rfl,by simp [ey,Prod.le_def]; omega⟩
    have hs : q-d < q := by
      rcases hd with rfl|rfl <;> simp only [lt_iff_le_not_ge,Prod.le_def,ex,ey,
        Prod.fst_sub,Prod.snd_sub] <;> omega
    have hb : q-d ∈ Moves.box n :=
      Icc_subset_Icc (mem_Icc.mp hp).1 (mem_Icc.mp hq).2 (mem_Icc.mpr ⟨hle,hs.le⟩)
    have hk : ((q-d).1-p.1+((q-d).2-p.2)).toNat < k := by
      simp only [lt_iff_le_not_ge,Prod.le_def] at ha
      rcases hd with rfl|rfl <;> simp [ex,ey] <;> omega
    obtain ⟨a,b⟩ := ih _ hk hb hle rfl
    constructor
    · have hi : insert q (Ioc p (q-d)) ⊆ Ioc p q := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact mem_Ioc.mpr ⟨ha,le_rfl⟩
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
        exact mem_Ioc.mpr ⟨h₁,h₂.trans hs.le⟩
      have hl := h.add_bond hq hb (by rcases hd with rfl|rfl <;> simp [ex,ey]) hi
        (fun ht => hs.not_ge (mem_Ioc.mp ht).2)
      linarith only [hl,a]
    · have hi : insert (q-d) (Ico p (q-d)) ⊆ Ico p q := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact mem_Ico.mpr ⟨hle,hs⟩
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
        exact mem_Ico.mpr ⟨h₁,h₂.trans hs⟩
      have hl := h.add_bond hb hq (by rcases hd with rfl|rfl <;> simp [ex,ey]) hi
        (by simp)
      linarith only [hl,b]

theorem interval (hpq : p ≤ q) (hi : Icc p q ⊆ V) (hv : V ⊆ Moves.box n) :
    |w p-w q| ≤ K * (clipped S V : ℝ) := by
  obtain ⟨a,b⟩ := h.walk (hv (hi (mem_Icc.mpr ⟨le_rfl,hpq⟩)))
    (hv (hi (mem_Icc.mpr ⟨hpq,le_rfl⟩))) hpq
  have hu {U : Finset Lattice} (hs : U ⊆ Icc p q) :
      K * #(U ∩ S) ≤ K * (clipped S V : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ h.pos
    apply Nat.cast_le.mpr
    exact le_trans (card_le_card (inter_subset_inter_right (hs.trans hi)))
      (Nat.le_add_right ..)
  exact abs_sub_le_iff.mpr ⟨b.trans (hu Ico_subset_Icc_self),a.trans (hu Ioc_subset_Icc_self)⟩

theorem mean_error (hp : p ∈ V) (hb : V ⊆ Moves.box n)
    (ha : ∀ q ∈ V, |w p - w q| ≤ K * (clipped S V : ℝ))
    (hl : V ⊆ S → #V ≤ L ∨ w p ≤ K * (L : ℝ)) :
    |w p - clockMean S L w V| ≤ K * hitLength S T V := by
  by_cases ht : (V ∩ T).Nonempty
  · rw [hitLength,ite_eq_left ht,clockMean]
    split
    · have hv : (0:ℝ) < #V := by exact_mod_cast card_pos.mpr ⟨p,hp⟩
      have he : w p - (#V:ℝ)⁻¹ * ∑ q ∈ V, w q =
          (#V:ℝ)⁻¹ * ∑ q ∈ V, (w p - w q) := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hv.ne']
      rw [he,abs_mul,abs_of_pos (inv_pos.mpr hv)]
      refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum ha))
        (inv_pos.mpr hv).le).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hv.ne']
    · next hn =>
      rw [sub_zero,abs_of_nonneg (h.nonneg _ (hb hp))]
      by_cases hs : V ⊆ S
      · have hh : ¬#V ≤ L := fun t => hn ⟨hs,t⟩
        rw [clipped_free hs]
        exact ((hl hs).resolve_left hh).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hh)) h.pos)
      obtain ⟨q,hq,hs⟩ := not_subset.mp hs
      have hc := ha q hq
      rw [h.outside (hb hq) hs,sub_zero,abs_of_nonneg (h.nonneg _ (hb hp))] at hc
      exact hc
  have hz : ∀ q ∈ V, w q = 0 := fun q hq =>
    h.zero q (hb hq) (fun ht' => ht ⟨q,mem_inter.mpr ⟨hq,ht'⟩⟩)
  simp [clockMean,hitLength,ht,hz p hp,sum_eq_zero hz]

end ClockCutoff
end

section
/-! Deterministic control of one surface's drift. The error uses only
candidates meeting the support of the cutoff. -/

open Moves Contour Law

variable {n L : ℕ} {S T U : Finset Lattice} {K : ℝ} {w : Lattice → ℝ}
    {p q : Lattice} {M N : ASM n}

theorem clock_length_le (h : Linked M p N q) : #(reach M p) ≤ n := by
  have hq : q ∈ reach M p := h.same.symm ▸ mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩
  obtain ⟨_,hle,he⟩ := mem_filter.mp hq
  have := span_eq h
  have := interior.mp h.up.1
  have := interior.mp h.down.1
  have hx := (straight hle he).imp_right (fun a => a.resolve_right (fun b => h.up.2.2 b.1))
  unfold rankAt at *
  omega

namespace ClockCutoff

variable (h : ClockCutoff n S T K w)
    (hl : n ≤ L ∨ #S ≤ L ∨ ∀ p ∈ S, w p ≤ K * (L:ℝ))
include h hl

private theorem up_error (hp : p ∈ S) (M : ASM n) :
    |(if Rise M p then w p else 0) -
      (if Rise M p then clockMean S L w (reach M p) else 0)| ≤ K * upLength S T M p := by
  unfold upLength
  by_cases hu : Rise M p
  · rw [ite_eq_left hu,ite_eq_left hu,ite_eq_left hu]
    obtain ⟨_,_,g⟩ := forward hu
    have hb : reach M p ⊆ Moves.box n := fun _ hq => (mem_filter.mp hq).1
    refine h.mean_error (mem_filter.mpr ⟨Moves.subset hu.1,le_rfl,rfl⟩) hb ?_ ?_
    · intro q hq
      obtain ⟨hq,hle,he⟩ := mem_filter.mp hq
      apply h.interval hle _ hb
      have ht := Icc_subset_Icc (mem_Icc.mp (Moves.subset hu.1)).1 (mem_Icc.mp hq).2
      intro r hr
      obtain ⟨a,b⟩ := mem_Icc.mp hr
      exact mem_filter.mpr ⟨ht hr,a,le_antisymm ((ordered M b).trans_eq he) (ordered M a)⟩
    · intro hs
      rcases hl with hl|hl|hl
      · exact Or.inl ((clock_length_le g).trans hl)
      · exact Or.inl ((card_le_card hs).trans hl)
      · exact Or.inr (hl p hp)
  simp [hu]

private theorem down_error (hp : p ∈ S) (M : ASM n) :
    |(if Fall M p then w p else 0) -
      (if Fall M p then clockMean S L w (past M p) else 0)| ≤ K * downLength S T M p := by
  unfold downLength
  by_cases hd : Fall M p
  · rw [ite_eq_left hd,ite_eq_left hd,ite_eq_left hd]
    obtain ⟨_,_,g⟩ := backward hd
    have hb : past M p ⊆ Moves.box n := fun _ hq => (mem_filter.mp hq).1
    refine h.mean_error (mem_filter.mpr ⟨Moves.subset hd.1,le_rfl,rfl⟩) hb ?_ ?_
    · intro q hq
      obtain ⟨hq,hle,he⟩ := mem_filter.mp hq
      rw [abs_sub_comm]
      apply h.interval hle _ hb
      have ht := Icc_subset_Icc (mem_Icc.mp hq).1 (mem_Icc.mp (Moves.subset hd.1)).2
      intro r hr
      obtain ⟨a,b⟩ := mem_Icc.mp hr
      exact mem_filter.mpr ⟨ht hr,b,le_antisymm (ordered M b) (he.symm.trans_le (ordered M a))⟩
    · intro hs
      rcases hl with hl|hl|hl
      · rw [← g.same]
        exact Or.inl ((clock_length_le g).trans hl)
      · exact Or.inl ((card_le_card hs).trans hl)
      · exact Or.inr (hl p hp)
  simp [hd]

theorem root_error (hp : p ∈ S) (M : ASM n) :
    |clockFlow S L w M p + w p * flux (fun _ => 1) M p| ≤
      K * (upLength S T M p + downLength S T M p) := by
  rw [clockFlow,Moves.flux,mul_sub,mul_ite,mul_ite,mul_one,mul_zero,mul_add]
  have a := abs_le.mp (h.up_error hl hp M)
  have b := abs_le.mp (h.down_error hl hp M)
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem flow_bound (M : ASM n) :
    |∑ p ∈ S, clockFlow S L w M p| ≤ K * (6 * #S + totalLength S T M) := by
  have hb := cell_bound M w h.free (fun _ hp hs => h.outside hp hs) h.pos h.lip
  have he := sum_le_sum (s := S) fun _ hp => h.root_error hl hp M
  have ha := (abs_sum_le_sum_abs ..).trans he
  rw [sum_add_distrib,← mul_sum] at ha
  unfold totalLength
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

theorem drift_bound (hS : S ⊆ U) (hu : U ⊆ Moves.box n) (M : ASM n) :
    |drift weight (ringClock (upClock S) (downClock S) : Bell S L → ASM n → ASM n)
      (clockValue U w) M| ≤ K * (6 * #S + totalLength S T M) := by
  rw [drift_clock hS hu]
  exact h.flow_bound hl M

end ClockCutoff
end

section
/-! Each root pays the maximal flat-run penalty for at most one shift. -/

open Moves Contour

variable {n L : ℕ} {S T : Finset Lattice} {W V M : ASM n}
    {k : ℤ} {x : Pair S W V} {p : Lattice}

theorem Joins.root_length (h : Joins k x M) (hs : S ⊆ sites n) (ht : T ⊆ S) (hp : p ∈ S) :
    upLength S T M p + downLength S T M p ≤
      (upLength S T x.1.val p + downLength S T x.1.val p +
        (upLength S T x.2.val p + downLength S T x.2.val p)) +
      if k = table x.1.val p - table x.2.val p then
        (flatSpan S x.1.val : ℝ) + flatSpan S x.2.val else 0 := by
  have nn (A : ASM n) : 0 ≤ upLength S T A p + downLength S T A p :=
    add_nonneg (upLength_nonneg ..) (downLength_nonneg ..)
  split
  · apply le_add_of_nonneg_of_le (add_nonneg (nn _) (nn _))
    refine (root_span ..).trans ?_
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((h.flatSpan_le hs).trans (max_le (Nat.le_add_right _ _)
      (Nat.le_add_left _ _)))
  next he =>
    rw [add_zero]
    rcases lt_or_gt_of_ne he with h₁ | h₂
    · apply le_add_of_le_of_nonneg _ (nn _)
      apply strict_length (a := 0) (b := k) (B := x.2.val) _ ht hp (by omega)
      intro r hr hn
      rw [h r hr hn,highest,add_zero]
    · apply le_add_of_nonneg_of_le (nn _)
      apply strict_length (a := k) (b := 0) (B := x.1.val) _ ht hp (by omega)
      intro r hr hn
      rw [h r hr hn,highest,add_zero,max_comm]

theorem sum_join_length (hs : S ⊆ sites n) (ht : T ⊆ S)
    (K : Finset ℤ) (Y : ℤ → ASM n) (ha : ∀ k ∈ K, Joins k x (Y k)) :
    (∑ k ∈ K, totalLength S T (Y k)) ≤
      (#K : ℝ) * (totalLength S T x.1.val + totalLength S T x.2.val) +
        #S * ((flatSpan S x.1.val : ℝ) + flatSpan S x.2.val) := by
  have root (p : Lattice) (hp : p ∈ S) :
      (∑ k ∈ K, (upLength S T (Y k) p + downLength S T (Y k) p)) ≤
        (#K : ℝ) * (upLength S T x.1.val p + downLength S T x.1.val p +
          (upLength S T x.2.val p + downLength S T x.2.val p)) +
        ((flatSpan S x.1.val : ℝ) + flatSpan S x.2.val) := by
    refine (sum_le_sum (s := K) (fun k hk => (ha k hk).root_length hs ht hp)).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
    split
    · exact le_rfl
    rw [add_zero]
    exact le_add_of_nonneg_right (by positivity)
  unfold totalLength
  rw [sum_comm]
  refine (sum_le_sum root).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]

theorem ClockCutoff.sum_join_generator {c : ℝ} {w : Lattice → ℝ}
    (h : ClockCutoff n S T c w) (hl : n ≤ L ∨ #S ≤ L ∨ ∀ p ∈ S, w p ≤ c * (L:ℝ))
    (K : Finset ℤ) (Y : ℤ → ASM n) (ha : ∀ k ∈ K, Joins k x (Y k)) :
    (∑ k ∈ K, generator S L w (Y k)) ≤
      c * (#K * (6 * #S + (totalLength S T x.1.val + totalLength S T x.2.val)) +
        #S * ((flatSpan S x.1.val : ℝ) + flatSpan S x.2.val)) := by
  have bound (k : ℤ) : generator S L w (Y k) ≤ c * (6 * #S + totalLength S T (Y k)) :=
    le_trans (le_abs_self _) (h.drift_bound hl (Subset.refl S) (fun _ hr =>
      Moves.subset (h.free hr)) (Y k))
  refine (sum_le_sum (fun k _ => bound k)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ h.pos
  rw [mul_add,add_assoc]
  exact add_le_add_right (sum_join_length h.free h.support K Y ha) _
end

end AlternatingHeight.Heat

end

noncomputable section
/-! The paired stationary estimate uses only separate one-board expectations. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat

variable {n L : ℕ} {S T : Finset Lattice} {W V : ASM n}

theorem Paired.defect_length (π : Paired S L W V) {c : ℝ} {w : Lattice → ℝ}
    (h : ClockCutoff n S T c w) (hl : n ≤ L ∨ #S ≤ L ∨ ∀ p ∈ S, w p ≤ c * (L:ℝ))
    (hL : 2 ≤ L) (hw : 0 ≤ w) (K : Finset ℤ) (A : ℤ → Pair S W V → ASM n)
    (ha : ∀ k ∈ K, ∀ x, Joins k x (A k x)) :
    π.avg (fun x => ∑ p ∈ S, if defectAt K x p then w p else 0) ≤
      2 * (c * (#K * (6 * #S + ((𝔼 x : Board S W, totalLength S T x.val) +
        (𝔼 y : Board S V, totalLength S T y.val))) +
        #S * ((𝔼 x : Board S W, (flatSpan S x.val : ℝ)) +
          (𝔼 y : Board S V, (flatSpan S y.val : ℝ))))) := by
  let f (B : ASM n) := fun x : Board S B => totalLength S T x.val
  let g (B : ASM n) := fun x : Board S B => (flatSpan S x.val : ℝ)
  let G (k : ℤ) := fun x : Pair S W V => generator S L w (A k x)
  have he : (∑ k ∈ K, G k) ≤
      c • ((#K : ℝ) • ((fun _ : Pair S W V => 6 * (#S : ℝ)) +
        ((f W ∘ Prod.fst) + (f V ∘ Prod.snd))) +
        (#S : ℝ) • ((g W ∘ Prod.fst) + (g V ∘ Prod.snd))) := by
    intro x
    rw [Finset.sum_apply]
    exact h.sum_join_generator hl K (fun k => A k x) (fun k hk => ha k hk x)
  refine (π.defect_le h.free hL hw K A ha).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hb := π.mono he
  simp only [map_sum,map_add,map_smul,smul_eq_mul,π.const,π.marginal.1,π.marginal.2] at hb
  exact hb

theorem Mass.weighted (π : Paired S L W V) {U : Finset Lattice} {w : Lattice → ℝ}
    (hu : U ⊆ S) (hw : 0 ≤ w) (ho : ∀ p ∈ U, w p = 1)
    (E : Pair S W V → Lattice → Prop) :
    Mass π U E ≤ π.avg (fun x => ∑ p ∈ S, if E x p then w p else 0) := by
  apply π.mono
  intro x
  simp only [countAt,event,← sum_boole]
  refine le_trans (b := ∑ p ∈ U, if E x p then w p else 0) ?_ ?_
  · exact le_of_eq (sum_congr rfl (fun p hp => by rw [ho p hp]))
  exact sum_le_sum_of_subset_of_nonneg hu (fun p _ _ => by split; exact hw p; exact le_rfl)

theorem Paired.defect_mass (π : Paired S L W V) {c : ℝ} {w : Lattice → ℝ}
    {U : Finset Lattice} (h : ClockCutoff n S T c w)
    (hl : n ≤ L ∨ #S ≤ L ∨ ∀ p ∈ S, w p ≤ c * (L:ℝ)) (hL : 2 ≤ L)
    (hu : U ⊆ S) (hw : 0 ≤ w) (ho : ∀ p ∈ U, w p = 1) (K : Finset ℤ)
    (ha : ∀ k ∈ K, ∀ x : Pair S W V, ∃ M, Joins k x M) :
    Mass π U (defectAt K) ≤
      2 * (c * (#K * (6 * #S + ((𝔼 x : Board S W, totalLength S T x.val) +
        (𝔼 y : Board S V, totalLength S T y.val))) +
        #S * ((𝔼 x : Board S W, (flatSpan S x.val : ℝ)) +
          (𝔼 y : Board S V, (flatSpan S y.val : ℝ))))) := by
  have aux (k : ℤ) (x : Pair S W V) : ∃ M, k ∈ K → Joins k x M := by
    by_cases hk : k ∈ K
    · obtain ⟨M,hM⟩ := ha k hk x
      exact ⟨M,fun _ => hM⟩
    exact ⟨W,fun he => (hk he).elim⟩
  choose A hA using aux
  exact (Mass.weighted π hu hw ho _).trans
    (π.defect_length h hl hL hw K A (fun k hk x => hA k x hk))

end AlternatingHeight.Heat

end

noncomputable section
/-! Area rank, directional multiplicities, and linear scores on pinned boards. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y v w : Board S W}
    {p q d : Lattice} {l : ℕ}

namespace Board

def area (x : Board S W) : ℝ := ∑ p ∈ Moves.box n, (table x.val p : ℝ)

theorem area_sub (x y : Board S W) :
    area y - area x = totalArea y.val - totalArea x.val := by
  rw [← total_delta, area, area, ← sum_sub_distrib]
  rfl

def unitRank (S : Finset Lattice) (W : ASM n) : Rank (Board S W) where
  val := area
  mono := by
    intro x y h
    obtain ⟨z,p,hp,hz⟩ := exists_single_of_lt h
    have hb := Moves.subset hp.site
    apply sum_lt_sum
    · intro q hq
      exact Int.cast_le.mpr (h.le q hq)
    · refine ⟨p,hb,Int.cast_lt.mpr ?_⟩
      have := hz p hb
      have := hp.at_site
      omega
  modular := by
    intro x y
    simp only [area, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [table_sup x y hp, table_inf x y hp, ← Int.cast_add, ← Int.cast_add, max_add_min]
  step := by
    intro x y h
    obtain ⟨p,hp⟩ := covBy_iff_single.mp h
    rw [area_sub, (hp.straight (d := ex) (.inl rfl)).area, Nat.cast_one]
  copies _ _ := 1
  copies_pos _ _ := one_pos
  arm _ _ _ _ := le_rfl

/-- Half the sum of the four rules. -/
def rank (S : Finset Lattice) (W : ASM n) : Rank (Board S W) where
  val := area
  mono := (unitRank S W).mono
  modular := (unitRank S W).modular
  step := (unitRank S W).step
  copies x y := if area y - area x ≤ 1 then 2 else 1
  copies_pos _ _ := by split <;> norm_num
  arm := by
    intro x y v w h k a b
    have hd : area y - area x ≤ area w - area v :=
      (unitRank S W).dist_le h.1.le k.1.le a b
    split <;> split <;> linarith

/-- All pairs of consecutive signed heights crossed by the move point in allowed
directions. Using levels makes the condition hereditary under arm restriction. -/
def Admits (ρ : Lattice → Prop) (x y : Board S W) : Prop :=
  ∀ p ∈ Moves.box n, ∀ q ∈ Moves.box n, ∀ t : ℤ,
    signed x.val p ≤ t → t + 2 ≤ signed y.val p →
    signed x.val q ≤ t + 1 → t + 3 ≤ signed y.val q → ρ (q - p)

theorem Admits.arm {ρ : Lattice → Prop} (h : Admits ρ v w)
    (a : y ≤ x ⊔ w) (b : y ⊓ v ≤ x) : Admits ρ x y := by
  have sub (p : Lattice) (hp : p ∈ Moves.box n) (t : ℤ)
      (ht : signed x.val p ≤ t) (hu : t + 2 ≤ signed y.val p) :
      signed v.val p ≤ t ∧ t + 2 ≤ signed w.val p := by
    have ha := a p hp
    have hb := b p hp
    rw [table_sup x w hp] at ha
    rw [table_inf y v hp] at hb
    unfold signed at ht hu ⊢
    omega
  intro p hp q hq t u₁ u₂ u₃ u₄
  obtain ⟨r,s⟩ := sub p hp t u₁ u₂
  obtain ⟨j,k⟩ := sub q hq (t+1) u₃ (by omega)
  exact h p hp q hq t r s j (by omega)

/-- One directional rule plus a positive multiple of the four-rule generator. -/
def mixRank (S : Finset Lattice) (W : ASM n) (ρ : Lattice → Prop)
    {ε : ℝ} (hε : 0 < ε) : Rank (Board S W) where
  val := area
  mono := (rank S W).mono
  modular := (rank S W).modular
  step := (rank S W).step
  copies x y := ε * (rank S W).copies x y + if Admits ρ x y then 1 else 0
  copies_pos x y := add_pos_of_pos_of_nonneg (mul_pos hε ((rank S W).copies_pos x y))
    (by split <;> norm_num)
  arm h k a b := by
    apply add_le_add (mul_le_mul_of_nonneg_left ((rank S W).arm h k a b) hε.le)
    split
    · next hv => rw [ite_eq_left (hv.arm a b)]
    · split <;> norm_num

def linear (f : Lattice → ℝ) (x : Board S W) : ℝ :=
  ∑ p ∈ sites n, f p * (table x.val p : ℝ)

theorem linear_sub (f : Lattice → ℝ) (x y : Board S W) :
    linear f y - linear f x = ∑ p ∈ sites n, f p * deltaAt x.val y.val p := by
  simp only [linear, deltaAt, mul_sub, sum_sub_distrib]

end Board

namespace StraightMark

variable (h : StraightMark x y p d l)
include h

theorem dist : (Board.rank S W).dist x y = l :=
  (Board.area_sub x y).trans h.area

theorem copies : (Board.rank S W).copies x y = if l = 1 then 2 else 1 := by
  change (if (Board.rank S W).dist x y ≤ 1 then 2 else 1 : ℝ) = _
  simp only [h.dist, Nat.cast_le_one]
  have := h.pos
  simp [show l ≤ 1 ↔ l = 1 by omega]

theorem admits (ρ : Lattice → Prop) : Board.Admits ρ x y ↔ l = 1 ∨ ρ d := by
  constructor
  · intro ha
    by_cases hl : l = 1
    · exact Or.inl hl
    have h₁ : 1 < l := by have := h.pos; omega
    have hp := segment_start (p := p) (d := d) h.pos
    have hq : p + d ∈ segment p d l :=
      mem_segment.mpr ⟨1,h₁,by simp⟩
    have hs : signed x.val (p+d) = signed x.val p + 1 := by simpa using h.slope 1 h₁
    have u := h.at_site hp
    have v := h.at_site hq
    have hd := ha p (Moves.subset (h.segment_subset hp))
      (p+d) (Moves.subset (h.segment_subset hq)) (signed x.val p) le_rfl
      (by unfold signed; omega) hs.le (by unfold signed at hs ⊢; omega)
    exact Or.inr (by simpa using hd)
  · intro ha a hab b hbb t h₁ h₂ h₃ h₄
    have witness (q : Lattice) (hq : q ∈ Moves.box n) (u : ℤ)
        (hu : signed x.val q ≤ u) (hv : u + 2 ≤ signed y.val q) :
        ∃ i < l, p + i • d = q ∧ signed x.val p + i = u := by
      have hm := (h.mem_iff hq).mpr (by unfold signed at hu hv; omega)
      have ht := h.at_site hm
      obtain ⟨i,hi,rfl⟩ := mem_segment.mp hm
      refine ⟨i,hi,rfl,?_⟩
      rw [← h.slope i hi]
      unfold signed at hu hv ⊢
      omega
    obtain ⟨i,hi,rfl,ti⟩ := witness a hab t h₁ h₂
    obtain ⟨j,hj,rfl,tj⟩ := witness b hbb (t+1) h₃ (by omega)
    rw [show j = i + 1 by omega, succ_nsmul, ← add_assoc, add_sub_cancel_left]
    exact ha.resolve_left (by omega)

theorem mix_copies (ρ : Lattice → Prop) {ε : ℝ} (hε : 0 < ε) :
    (Board.mixRank S W ρ hε).copies x y =
      if l = 1 then 2 * ε + 1 else ε + if ρ d then 1 else 0 := by
  change ε * (Board.rank S W).copies x y + (if Board.Admits ρ x y then 1 else 0) = _
  rw [h.copies, h.admits]
  by_cases hl : l = 1 <;> simp [hl,mul_comm]

theorem linear_sub (f : Lattice → ℝ) :
    Board.linear f y - Board.linear f x = ∑ q ∈ segment p d l, f q :=
  (Board.linear_sub f x y).trans (h.sum_delta f)

end StraightMark

namespace Board

variable (R : Rank (Board S W)) (hR : R.val = area)
include hR

theorem dist_eq_delta (x y : Board S W) :
    R.dist x y = ∑ p ∈ sites n, deltaAt x.val y.val p := by
  rw [Rank.dist, hR, area_sub, totalArea, totalArea, ← sum_sub_distrib]
  rfl

/-- Edgewise estimate retaining the spatial location of the coefficients. -/
theorem linear_edge (f : Lattice → ℝ) (e : Edge (Board S W)) :
    R.graph.mass e * R.graph.d (linear f) e ^ 2 ≤
      R.graph.mult e * ∑ p ∈ sites n, f p ^ 2 * deltaAt e.lo.val e.hi.val p := by
  have hd (p : Lattice) (hp : p ∈ sites n) : 0 ≤ deltaAt e.lo.val e.hi.val p :=
    sub_nonneg.mpr (Int.cast_le.mpr (e.lt.le p (Moves.subset hp)))
  have hs : (linear f e.hi - linear f e.lo) ^ 2 ≤ R.dist e.lo e.hi *
      ∑ p ∈ sites n, f p ^ 2 * deltaAt e.lo.val e.hi.val p := by
    rw [linear_sub, dist_eq_delta R hR]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ hd
      (fun p hp => mul_nonneg (sq_nonneg _) (hd p hp)) (fun _ _ => le_of_eq (by ring))
  have hp := R.dist_pos e.lt
  rw [Rank.d_eq, Network.mass, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (R.graph.mult_pos e).le
  change R.dist e.lo e.hi * _ ≤ _
  field_simp
  simpa only [mul_comm] using hs

theorem energy_linear (f : Lattice → ℝ) :
    R.graph.energy (linear f) ≤
      ∑ e, R.graph.mult e * ∑ p ∈ sites n, f p ^ 2 * deltaAt e.lo.val e.hi.val p :=
  sum_le_sum fun e _ => linear_edge R hR f e

end Board
end AlternatingHeight.Heat
