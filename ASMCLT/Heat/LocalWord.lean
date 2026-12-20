module

public import ASMCLT.Heat.FlatRule
public import ASMCLT.Lengths

@[expose] public section

noncomputable section
/-! A deterministic maximal inequality for line intervals rooted at distinct
points. It controls escapes from arbitrary rare local events. -/

open Finset ASM.Paper.Surface
open scoped Classical
namespace AlternatingHeight.Heat

namespace Cover

def fraction (E A : Finset Lattice) : ℝ := #(A ∩ E) / (#A : ℝ)

def close (I : Lattice → Finset Lattice) (p q : Lattice) :=
  #(I q) ≤ #(I p) ∧ ¬ Disjoint (I q) (I p)

variable {S : Finset Lattice} {I : Lattice → Finset Lattice} {ε : ℝ}

theorem crowded (h : ∀ p ∈ S, #{q ∈ S | close I p q} ≤ 5 * #(I p))
    (hε : 0 < ε) (E : Finset Lattice)
    (ha : ∀ p ∈ S, ε ≤ fraction E (I p)) :
    ε * #S ≤ 5 * (#E : ℝ) := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := exists_max_image S (fun q => #(I q)) he
      let T := {q ∈ S | close I p q}
      have hp' := ha p hp
      have hn : (I p).Nonempty := by
        by_contra! hn
        simp [fraction,hn] at hp'
        linarith
      have hpt : p ∈ T :=
        mem_filter.mpr ⟨hp,le_rfl,fun h' => hn.ne_empty (disjoint_self.mp h')⟩
      have hst : S \ T ⊂ S := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hp)).2 hpt⟩
      have hu : ε * (#(S \ T) : ℝ) ≤ 5 * (#(E \ I p) : ℝ) := by
        apply ih _ hst _ (E \ I p)
        · intro q hq
          obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
          have hd : Disjoint (I q) (I p) := by
            by_contra hd
            exact hq' (mem_filter.mpr ⟨hq,hm q hq,hd⟩)
          have eq : I q ∩ (E \ I p) = I q ∩ E := by
            ext r
            simp only [mem_inter,mem_sdiff]
            exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h =>
              ⟨h.1,h.2,disjoint_left.mp hd h.1⟩⟩
          simpa only [fraction,eq] using (show ε ≤ fraction E (I q) from ha q hq)
        · intro q hq
          exact le_trans (card_le_card (filter_subset_filter _ sdiff_subset)) (h q (hst.1 hq))
      have hh := (le_div_iff₀ (show (0:ℝ) < #(I p) by exact_mod_cast card_pos.mpr hn)).mp hp'
      have h₁ : (#T : ℝ) ≤ 5 * #(I p) := by exact_mod_cast h p hp
      have e₁ : (#(S \ T) : ℝ) + #T = #S := by
        exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ S)
      have e₂ : (#(E \ I p) : ℝ) + #(I p ∩ E) = #E := by
        rw [inter_comm]
        exact_mod_cast card_sdiff_add_card_inter E (I p)
      rw [← e₁,← e₂,mul_add]
      linarith [mul_le_mul_of_nonneg_left h₁ hε.le]
    · rw [not_nonempty_iff_eq_empty.mp he]
      simp

theorem fraction_le_one (A E : Finset Lattice) : fraction E A ≤ 1 := by
  by_cases h : A.Nonempty
  · rw [fraction,div_le_iff₀ (by exact_mod_cast card_pos.mpr h),one_mul]
    exact_mod_cast card_le_card inter_subset_left
  · simp [fraction,not_nonempty_iff_eq_empty.mp h]

theorem bound (h : ∀ p ∈ S, #{q ∈ S | close I p q} ≤ 5 * #(I p)) (hε : 0 < ε)
    (E : Finset Lattice) :
    (∑ p ∈ S, fraction E (I p)) ≤ ε * #S + 5 * (#E : ℝ) / ε := by
  let T := {p ∈ S | ε ≤ fraction E (I p)}
  have ht : T ⊆ S := filter_subset _ _
  have he : ε * #T ≤ 5 * (#E : ℝ) := crowded (I := I)
    (fun p hp => le_trans (card_le_card (filter_subset_filter _ ht)) (h p (ht hp)))
    hε E (fun _ hp => (mem_filter.mp hp).2)
  calc
    _ ≤ ∑ p ∈ S, (ε + if p ∈ T then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      split
      · linarith [fraction_le_one (I p) E]
      · next hn =>
        have hn' : ¬ ε ≤ fraction E (I p) := fun e => hn (mem_filter.mpr ⟨hp,e⟩)
        linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
      simp only [sum_const,nsmul_eq_mul,mul_one,mul_comm _ ε]
      exact add_le_add le_rfl ((le_div_iff₀ hε).mpr (by linarith))

open Moves

def Axis (a : Lattice → ℤ) (p : Lattice) (A : Finset Lattice) :=
  ∀ q ∈ A, a q = a p ∧ |rankAt q - rankAt p| < (#A : ℤ)

theorem count {a : Lattice → ℤ} (hi : ∀ p q, a p = a q → rankAt p = rankAt q → p = q)
    (ha : ∀ p ∈ S, Axis a p (I p)) (p : Lattice) (hp : p ∈ S) :
    #{q ∈ S | close I p q} ≤ 5 * #(I p) := by
  let m : ℤ := #(I p)
  let T := {q ∈ S | close I p q}
  have hx (q : Lattice) (hq : q ∈ T) :
      a q = a p ∧ rankAt q ∈ Icc (rankAt p - 2*m) (rankAt p + 2*m - 1) := by
    obtain ⟨hq,hle,hd⟩ := mem_filter.mp hq
    obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp hd
    obtain ⟨e,h⟩ := ha q hq r hr
    obtain ⟨e',h'⟩ := ha p hp r hr'
    refine ⟨e.symm.trans e', mem_Icc.mpr ?_⟩
    rw [abs_lt] at h h'
    unfold m
    omega
  refine le_trans (card_le_card_of_injOn rankAt (fun q hq => (hx q hq).2)
    (fun q hq r hr eq => hi q r ((hx q hq).1.trans (hx r hr).1.symm) eq)) ?_
  rw [Int.card_Icc]
  unfold m
  omega

def Line (p : Lattice) (A : Finset Lattice) := Axis Prod.fst p A ∨ Axis Prod.snd p A

theorem maximal (h : ∀ p ∈ S, Line p (I p)) (hε : 0 < ε) (E : Finset Lattice) :
    (∑ p ∈ S, fraction E (I p)) ≤ ε * #S + 10 * (#E : ℝ) / ε := by
  let P (p : Lattice) := Axis Prod.fst p (I p)
  have h₁ := bound (S := S.filter P) (I := I)
    (count (a := Prod.fst) (by intro p q e f; simp only [Prod.ext_iff,rankAt] at *; omega)
      (fun _ hp => (mem_filter.mp hp).2)) hε E
  have h₂ := bound (S := S.filter fun p => ¬P p) (I := I)
    (count (a := Prod.snd) (by intro p q e f; simp only [Prod.ext_iff,rankAt] at *; omega)
      (fun p hp => (h p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2)) hε E
  rw [← sum_filter_add_sum_filter_not S P,
    ← card_filter_add_card_filter_not (s := S) P]
  push_cast
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

variable {n : ℕ} {M N : ASM n} {p q : Lattice}

theorem lines (h : Linked M p N q) : Line p (reach M p) ∧ Line q (past N q) := by
  have hq : q ∈ reach M p := h.same.symm ▸ mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩
  obtain ⟨_,hpq,he⟩ := mem_filter.mp hq
  have hs := (straight hpq he).imp_right (fun a => a.resolve_right (fun b => h.up.2.2 b.1))
  have hl (r : Lattice) (hr : r ∈ reach M p) : p ≤ r ∧ r ≤ q :=
    ⟨(mem_filter.mp hr).2.1,(mem_filter.mp (h.same ▸ hr : r ∈ past N q)).2.1⟩
  rw [← h.same]
  rcases hs with hx|hy
  · refine ⟨.inl ?_, .inl ?_⟩
    all_goals
      intro r hr
      have := hl r hr
      rw [span_eq h,abs_lt]
      simp only [rankAt,Prod.le_def] at *
      omega
  · refine ⟨.inr ?_, .inr ?_⟩
    all_goals
      intro r hr
      have := hl r hr
      rw [span_eq h,abs_lt]
      simp only [rankAt,Prod.le_def] at *
      omega

end Cover

end AlternatingHeight.Heat

end

noncomputable section
/-! A localized square bound on the total rate of clocks touching a site. -/

open Finset ASM.Paper.Surface
open scoped Classical

namespace AlternatingHeight.Heat.Cover

def load (S : Finset Lattice) (I : Lattice → Finset Lattice) (q : Lattice) : ℝ :=
  ∑ p ∈ S, if q ∈ I p then (#(I p) : ℝ)⁻¹ else 0

variable {S : Finset Lattice} {I : Lattice → Finset Lattice} {ε : ℝ}

private def overlap (E A B : Finset Lattice) : ℝ :=
  ∑ q ∈ E, (if q ∈ A then (#A : ℝ)⁻¹ else 0) * (if q ∈ B then (#B : ℝ)⁻¹ else 0)

private theorem overlap_comm (E A B : Finset Lattice) :
    overlap E A B = overlap E B A :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem overlap_nonneg (E A B : Finset Lattice) : 0 ≤ overlap E A B :=
  sum_nonneg fun _ _ => mul_nonneg (by split <;> positivity) (by split <;> positivity)

private theorem overlap_eq (E A B : Finset Lattice) :
    overlap E A B = fraction (E ∩ A) B / (#A : ℝ) := by
  have hf : E.filter (fun q => q ∈ A ∧ q ∈ B) = B ∩ (E ∩ A) := by
    ext q
    simp [and_assoc,and_comm]
  calc
    _ = ∑ q ∈ E, if q ∈ A ∧ q ∈ B then (#A:ℝ)⁻¹ * (#B:ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro q _
      by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp [ha,hb]
    _ = _ := by
      rw [← sum_filter,hf,sum_const,nsmul_eq_mul,fraction]
      simp only [div_eq_mul_inv]
      ring

private theorem overlap_zero {A B : Finset Lattice} (E : Finset Lattice) (h : Disjoint B A) :
    overlap E A B = 0 := by
  apply sum_eq_zero
  intro q _
  by_cases ha : q ∈ A
  · simp [disjoint_left.mp h.symm ha]
  simp [ha]

private def partialLoad (I : Lattice → Finset Lattice) (E : Finset Lattice)
    (p b : Lattice) := if close I p b then overlap E (I p) (I b) else 0

private theorem overlap_le (I : Lattice → Finset Lattice) (E : Finset Lattice)
    (p b : Lattice) :
    overlap E (I p) (I b) ≤ partialLoad I E p b + partialLoad I E b p := by
  have h (r s : Lattice) : 0 ≤ partialLoad I E r s := by
    unfold partialLoad
    split
    · exact overlap_nonneg _ _ _
    exact le_rfl
  by_cases hd : Disjoint (I b) (I p)
  · rw [overlap_zero E hd]
    exact add_nonneg (h p b) (h b p)
  rcases le_total #(I b) #(I p) with hb|hp
  · apply le_add_of_le_of_nonneg _ (h b p)
    exact (ite_eq_left (show close I p b from ⟨hb,hd⟩)).symm.le
  apply le_add_of_nonneg_of_le (h p b)
  rw [overlap_comm]
  exact (ite_eq_left (show close I b p from ⟨hp,fun h => hd h.symm⟩)).symm.le

private theorem load_expand (S E : Finset Lattice) (I : Lattice → Finset Lattice) :
    (∑ q ∈ E, load S I q ^ 2) = ∑ p ∈ S, ∑ b ∈ S, overlap E (I p) (I b) := by
  simp only [load,sq,sum_mul,mul_sum,overlap]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

private theorem load_partial (S E : Finset Lattice) (I : Lattice → Finset Lattice) :
    (∑ q ∈ E, load S I q ^ 2) ≤ 2 * ∑ p ∈ S, ∑ b ∈ S, partialLoad I E p b := by
  rw [load_expand]
  apply (sum_le_sum fun p _ => sum_le_sum fun b _ => overlap_le I E p b).trans_eq
  simp only [sum_add_distrib]
  rw [two_mul,add_right_inj]
  exact sum_comm

private theorem partial_bound (h : ∀ p ∈ S, #{q ∈ S | close I p q} ≤ 5 * #(I p))
    (hε : 0 < ε) (E : Finset Lattice) (p : Lattice) (hp : p ∈ S) :
    (∑ b ∈ S, partialLoad I E p b) ≤ 5*ε + 5/ε * fraction E (I p) := by
  let T := {b ∈ S | close I p b}
  have ht : T ⊆ S := filter_subset _ _
  have hc : (#T : ℝ) ≤ 5 * #(I p) := by exact_mod_cast h p hp
  have hu := bound (I := I) (S := T)
    (fun b hb => (card_le_card (filter_subset_filter _ ht)).trans (h b (ht hb))) hε (E ∩ I p)
  have he : (∑ b ∈ S, partialLoad I E p b) =
      (∑ b ∈ T, fraction (E ∩ I p) (I b)) / #(I p) := by
    unfold partialLoad
    rw [← sum_filter,Finset.sum_div]
    exact sum_congr rfl fun b _ => overlap_eq _ _ _
  rw [he]
  apply (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)).trans
  rw [add_div,inter_comm E (I p),fraction]
  apply add_le_add
  · by_cases hz : #(I p) = 0
    · rw [hz,Nat.cast_zero,div_zero]; positivity
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hc hε.le).trans_eq (by ring)
  exact le_of_eq (by ring)

theorem load_sq_count (h : ∀ p ∈ S, #{q ∈ S | close I p q} ≤ 5 * #(I p))
    (hε : 0 < ε) (E : Finset Lattice) :
    (∑ q ∈ E, load S I q ^ 2) ≤ 20 * ε * #S + 50 * (#E : ℝ) / ε^3 := by
  have ha := sum_le_sum (fun p hp => partial_bound h hε E p hp)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at ha
  have hb := mul_le_mul_of_nonneg_left (bound h (pow_pos hε 2) E)
    (show 0 ≤ 5/ε by positivity)
  apply (load_partial S E I).trans
  apply (mul_le_mul_of_nonneg_left (ha.trans (add_le_add le_rfl hb))
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
  field_simp
  ring

open Moves

theorem load_sq (h : ∀ p ∈ S, Line p (I p)) (hε : 0 < ε) (E : Finset Lattice) :
    (∑ q ∈ E, load S I q ^ 2) ≤ 40 * ε * #S + 200 * (#E : ℝ) / ε^3 := by
  let P (p : Lattice) := Axis Prod.fst p (I p)
  have h₁ := load_sq_count (S := S.filter P) (I := I)
    (count (a := Prod.fst) (by intro p q e f; simp only [Prod.ext_iff,rankAt] at *; omega)
      (fun _ hp => (mem_filter.mp hp).2)) hε E
  have h₂ := load_sq_count (S := S.filter fun p => ¬P p) (I := I)
    (count (a := Prod.snd) (by intro p q e f; simp only [Prod.ext_iff,rankAt] at *; omega)
      (fun p hp => (h p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2)) hε E
  have he (q : Lattice) : load S I q ^ 2 ≤ 2 *
      (load (S.filter P) I q ^ 2 + load (S.filter fun p => ¬P p) I q ^ 2) := by
    have hs : load S I q =
        load (S.filter P) I q + load (S.filter fun p => ¬P p) I q :=
      (sum_filter_add_sum_filter_not S P _).symm
    rw [hs]
    nlinarith only [sq_nonneg (load (S.filter P) I q - load (S.filter fun p => ¬P p) I q)]
  apply (sum_le_sum fun q _ => he q).trans
  rw [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [← card_filter_add_card_filter_not (s := S) P,Nat.cast_add]
  ring

end AlternatingHeight.Heat.Cover

end

noncomputable section
/-! Clock rates at any selected set of sites, even when that set depends
on both boards. No tail assumption on the lengths is required. -/

open Finset ASM.Paper.Surface
open scoped Classical
namespace AlternatingHeight.Heat.Cover
open Moves Contour Law

variable {n L : ℕ} {S E : Finset Lattice} {ε : ℝ}

def changes (E : Finset Lattice) (M N : ASM n) :=
  {q ∈ E | table N q ≠ table M q}

def interval (S : Finset Lattice) (L : ℕ) (M : ASM n) (p : Lattice) : Bool → Finset Lattice
  | true => if UpReady S p L M then reach M p else ∅
  | false => if DownReady S p L M then past M p else ∅

theorem interval_line (S : Finset Lattice) (L : ℕ) (M : ASM n) (p : Lattice) (b : Bool) :
    Line p (interval S L M p b) := by
  cases b <;> rw [interval] <;> split
  · next h =>
    obtain ⟨q,hq⟩ := h.link
    exact (lines hq).2
  · simp [Line,Axis]
  · next h =>
    obtain ⟨q,hq⟩ := h.link
    exact (lines hq).1
  · simp [Line,Axis]

theorem changed_set (he : E ⊆ Moves.box n) (M : ASM n) (j : Fin L) (p : ↥S) (b : Bool) :
    changes E M (tick (j,p,b) M) =
      if #(interval S L M p b) ≤ j.val+1 then interval S L M p b ∩ E else ∅ := by
  ext q
  by_cases hq : q ∈ E
  · cases b
    · change q ∈ changes E M (downClock S p (j.val+1) M) ↔ _
      by_cases h : DownReady S p L M
      · have e : DownReady S p (j.val+1) M ↔ #(past M p) ≤ j.val+1 :=
          ⟨fun h => h.2.2,fun a => ⟨h.1,h.2.1,a⟩⟩
        simp only [changes,mem_filter,hq,true_and,downClock_table _ _ _ _ (he hq),
          e,interval,ite_eq_left h]
        split_ifs <;> simp_all
      · have h' : ¬DownReady S p (j.val+1) M :=
          fun a => h ⟨a.1,a.2.1,a.2.2.trans j.isLt⟩
        simp [changes,interval,h,downClock_eq_self h']
    · change q ∈ changes E M (upClock S p (j.val+1) M) ↔ _
      by_cases h : UpReady S p L M
      · have e : UpReady S p (j.val+1) M ↔ #(reach M p) ≤ j.val+1 :=
          ⟨fun h => h.2.2,fun a => ⟨h.1,h.2.1,a⟩⟩
        simp only [changes,mem_filter,hq,true_and,upClock_table _ _ _ _ (he hq),
          e,interval,ite_eq_left h]
        split_ifs <;> simp_all
      · have h' : ¬UpReady S p (j.val+1) M :=
          fun a => h ⟨a.1,a.2.1,a.2.2.trans j.isLt⟩
        simp [changes,interval,h,upClock_eq_self h']
  · simp [changes,hq,apply_ite (fun s => q ∈ s)]

theorem rate_card (A E : Finset Lattice) (L : ℕ) :
    (∑ j : Fin L, rate L j * (#(if #A ≤ j.val+1 then A ∩ E else ∅) : ℝ)) ≤
    fraction E A := by
  by_cases ha : A.Nonempty
  · have hn : 0 < #A := card_pos.mpr ha
    by_cases hl : #A ≤ L
    · have e : ∀ j : ℕ, rate L j * (#(if #A ≤ j+1 then A ∩ E else ∅) : ℝ) =
          (if #A - 1 ≤ j then rate L j else 0) * #(A ∩ E) := by
        intro j
        simp only [show #A ≤ j+1 ↔ #A-1 ≤ j by omega]
        split <;> simp
      simp only [e, ←sum_mul]
      have hs := rate_sum L (#A-1) (by omega)
      rw [← Fin.sum_univ_eq_sum_range] at hs
      rw [hs,
        Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,fraction,div_eq_inv_mul]
    · have h (j : Fin L) : ¬ #A ≤ j.val+1 := by omega
      simp only [h,ite_false,card_empty,Nat.cast_zero,mul_zero,sum_const_zero,fraction]
      positivity
  · simp [fraction,not_nonempty_iff_eq_empty.mp ha]

theorem touches (M : ASM n) (S : Finset Lattice) (L : ℕ)
    (hε : 0 < ε) (he : E ⊆ Moves.box n) :
    (∑ i : Bell S L, weight i * (#(changes E M (tick i M)) : ℝ)) ≤
      2 * (ε * #S + 10 * (#E : ℝ) / ε) := by
  have h (b : Bool) :
      (∑ p : ↥S, ∑ j : Fin L, weight (j,p,b) *
         (#(changes E M (tick (j,p,b) M)) : ℝ)) ≤
      ε * #S + 10 * (#E : ℝ) / ε := by
    have h' := maximal (S := S) (I := fun p => interval S L M p b)
      (fun p _ => interval_line S L M p b) hε E
    rw [← Finset.sum_attach S,attach_eq_univ] at h'
    refine le_trans (sum_le_sum fun p _ => ?_) h'
    simp only [changed_set he,weight]
    exact rate_card _ _ _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin L))),two_mul]
  exact add_le_add (h true) (h false)

end AlternatingHeight.Heat.Cover

end

noncomputable section
open Finset ASM.Paper.Surface
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! Uniform propagation to preimages of fixed local updates. -/

open Law Cover Moves Contour
variable {n L : ℕ} {S D U : Finset Lattice} {W V : ASM n} {ε : ℝ}

def LocalOn (U D : Finset Lattice) (E : Pair S W V → Lattice → Prop) :=
  ∀ (x y : Pair S W V) c, c ∈ U →
    (∀ d ∈ D, table x.1.val (c+d) = table y.1.val (c+d)) →
    (∀ d ∈ D, table x.2.val (c+d) = table y.2.val (c+d)) → E x c → E y c

def event (U : Finset Lattice) (E : Pair S W V → Lattice → Prop) (x : Pair S W V) :=
  U.filter (E x)

def shifted (C : Finset Lattice) (d : Lattice) := C.image (· + d)

theorem shifted_card (C : Finset Lattice) (d : Lattice) : #(shifted C d) = #C :=
  card_image_of_injective _ (add_left_injective d)

def touch (i : Bell S L) (C : Finset Lattice) (d : Lattice) (M : ASM n) :=
  C.filter fun c => table (tick i M) (c+d) ≠ table M (c+d)

theorem touch_count (i : Bell S L) (C : Finset Lattice) (d : Lattice) (M : ASM n) :
    #(touch i C d M) = #(changes (shifted C d) M (tick i M)) := by
  rw [← shifted_card (touch i C d M) d]
  congr 1
  ext p
  simp only [shifted,changes,touch,mem_filter,mem_image]
  constructor
  · rintro ⟨c,⟨hc,e⟩,rfl⟩
    exact ⟨⟨c,hc,rfl⟩,e⟩
  · rintro ⟨⟨c,hc,rfl⟩,e⟩
    exact ⟨c,⟨hc,e⟩,rfl⟩

variable {E : Pair S W V → Lattice → Prop}

def lost (U : Finset Lattice) (E : Pair S W V → Lattice → Prop) (x : Pair S W V)
    (i : Bell S L) := U.filter fun c => E x c ∧ ¬ E (simultaneous i x) c

theorem LocalOn.loss (h : LocalOn U D E) (x : Pair S W V) (i : Bell S L) :
    (#(lost U E x i) : ℝ) ≤ ∑ d ∈ D, ((#(touch i (event U E x) d x.1.val) : ℝ) +
      #(touch i (event U E x) d x.2.val)) := by
  let C := event U E x
  let T d := touch i C d x.1.val ∪ touch i C d x.2.val
  have hs : lost U E x i ⊆ D.biUnion T := by
    intro c hc
    obtain ⟨hc,he,hn⟩ := mem_filter.mp hc
    have hm : c ∈ C := mem_filter.mpr ⟨hc,he⟩
    by_contra hg
    have heq (d : Lattice) (hd : d ∈ D) : c ∉ T d :=
      fun h' => hg (mem_biUnion.mpr ⟨d,hd,h'⟩)
    apply hn
    apply h _ _ _ hc _ _ he
    · intro d hd
      change _ = table (Board.tick i x.1).val _
      rw [tick_val]
      exact Eq.symm (not_ne_iff.mp fun e =>
        heq d hd (mem_union_left _ (mem_filter.mpr ⟨hm,e⟩)))
    · intro d hd
      change _ = table (Board.tick i x.2).val _
      rw [tick_val]
      exact Eq.symm (not_ne_iff.mp fun e =>
        heq d hd (mem_union_right _ (mem_filter.mpr ⟨hm,e⟩)))
  have ht : #(lost U E x i) ≤ ∑ d ∈ D,
      (#(touch i C d x.1.val) + #(touch i C d x.2.val)) :=
    (card_le_card hs).trans ((card_biUnion_le).trans
      (sum_le_sum fun _ _ => card_union_le _ _))
  exact_mod_cast ht

theorem LocalOn.exit_bound (h : LocalOn U D E)
    (hu : ∀ c ∈ U, ∀ d ∈ D, c+d ∈ Moves.box n) (hε : 0 < ε)
    (x : Pair S W V) (L : ℕ) :
    (∑ i : Bell S L, weight i * #(lost U E x i)) ≤
      4 * #D * (ε * #S + 10 * (#(event U E x) : ℝ) / ε) := by
  let C := event U E x
  let t := ε * #S + 10 * (#C : ℝ) / ε
  have hb (d : Lattice) (hd : d ∈ D) (M : ASM n) :
      ∑ i : Bell S L, weight i * #(touch i C d M) ≤ 2 * t := by
    have he : shifted C d ⊆ Moves.box n := by
      intro q hq
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
      exact hu c (mem_filter.mp hc).1 d hd
    have ha := touches M S L hε he
    rw [shifted_card] at ha
    simp only [touch_count]
    exact ha
  refine le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h.loss x i) (weight_nonneg i)) ?_
  simp only [mul_sum,mul_add]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => 2 * t + 2 * t) ?_) ?_
  · intro d hd
    rw [sum_add_distrib]
    exact add_le_add (hb d hd _) (hb d hd _)
  · rw [sum_const,nsmul_eq_mul]
    unfold t C
    exact le_of_eq (by ring)

def pre (a : Lattice) (E : Pair S W V → Lattice → Prop) (x : Pair S W V) (c : Lattice) :=
  E (raisePair (c+a) x) c

def gained (U : Finset Lattice) (E : Pair S W V → Lattice → Prop) (x : Pair S W V)
    (i : Bell S L) := U.filter fun c => ¬E x c ∧ E (simultaneous i x) c

def countAt (U : Finset Lattice) (E : Pair S W V → Lattice → Prop) (x : Pair S W V) :=
  (#(event U E x) : ℝ)

theorem gained_eq (U : Finset Lattice) (x : Pair S W V) (i : Bell S L) :
    (#(gained U E x i) : ℝ) = countAt U E (simultaneous i x) - countAt U E x +
      #(lost U E x i) := by
  simp only [countAt,event,gained,lost,← sum_boole,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases h : E x c <;> by_cases e : E (simultaneous i x) c <;> simp [h,e]

theorem pre_charge {a : Lattice} (ha : ∀ c ∈ U, c+a ∈ S) (hl : 2 ≤ L)
    (E : Pair S W V → Lattice → Prop) (x : Pair S W V) :
    countAt U (pre a E) x ≤ countAt U E x +
      2 * (drift weight (simultaneous (L := L)) (countAt U E) x +
        ∑ i : Bell S L, weight i * #(lost U E x i)) := by
  rw [drift,← sum_add_distrib]
  simp only [← mul_add,← gained_eq]
  simp only [countAt,event,gained,← sum_boole,mul_sum]
  rw [sum_comm (s := (univ : Finset (Bell S L))),← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  let f (i : Bell S L) := 2 * (weight i * if ¬E x c ∧ E (simultaneous i x) c then 1 else 0)
  have h₀ (i : Bell S L) (_ : i ∈ univ) : 0 ≤ f i := by
    unfold f
    split <;> simp [show 0 ≤ weight i from weight_nonneg i]
  by_cases hd : E x c
  · rw [ite_eq_left hd]
    exact (show (if pre a E x c then (1:ℝ) else 0) ≤ 1 by split <;> norm_num).trans
      (le_add_of_nonneg_right (sum_nonneg h₀))
  rw [ite_eq_right hd,zero_add]
  split
  · next he =>
    let i := singleBell hl (⟨c+a,ha c hc⟩ : ↥S)
    refine le_trans ?_ (single_le_sum h₀ (mem_univ i))
    have he' : E (simultaneous i x) c := he
    unfold f
    rw [ite_eq_left ⟨hd,he'⟩,singleBell_weight]
    norm_num
  · exact sum_nonneg h₀

theorem Paired.pre_le (π : Paired S L W V) (h : LocalOn U D E)
    (hu : ∀ c ∈ U, ∀ d ∈ D, c+d ∈ Moves.box n) (hl : 2 ≤ L)
    {a : Lattice} (ha : ∀ c ∈ U, c+a ∈ S) (hε : 0 < ε) :
    π.avg (countAt U (pre a E)) ≤
      (1 + 80 * #D / ε) * π.avg (countAt U E) + 8 * #D * ε * #S := by
  let g : Pair S W V → ℝ := countAt U E
  let f : Pair S W V → ℝ := drift weight (simultaneous (L := L)) g
  let b : Pair S W V → ℝ := fun _ => ε * #S
  let t : ℝ := 4 * #D
  have hle : countAt U (pre a E) ≤ g + (2:ℝ) • (f + t • (b + (10/ε) • g)) := by
    intro x
    refine (pre_charge ha hl E x).trans ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hu' := h.exit_bound hu hε x L
    unfold t b
    rw [div_mul_eq_mul_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu') (by norm_num))
  have hf : π.avg f = 0 := π.stationary g
  have hb : π.avg b = ε * #S := π.const _
  refine (π.mono hle).trans ?_
  simp only [map_add,map_smul,smul_eq_mul,hf,hb,t,g]
  exact le_of_eq (by ring)
end

section
/-! Local defects after a word of singleton updates. -/

open Moves Contour Sweep
variable {n L R : ℕ} {S U : Finset Lattice} {W V : ASM n} {ε : ℝ} {a c : Lattice}

def Room (U S : Finset Lattice) (n R : ℕ) :=
  (∀ c ∈ U, ∀ d ∈ Sweep.square 0 R, c+d ∈ Moves.box n) ∧
  (∀ c ∈ U, ∀ d, Inside 0 R d → c+d ∈ S)

def Agree (R : ℕ) (c : Lattice) (M N : ASM n) :=
  ∀ d ∈ Sweep.square 0 R, table M (c+d) = table N (c+d)

variable {M N : ASM n}

theorem Agree.pits_eq (h : Agree R c M N) (ha : Inside 0 R a) :
    c+a ∈ pits M ↔ c+a ∈ pits N := by
  have hs (d : Lattice) (hd : UnitDir d) :
      table M (c+a+d) = table N (c+a+d) := by rw [add_assoc]; exact h _ (ha.step hd)
  simp only [pits,mem_filter,pit,backFlat,h a ha.mem,sub_eq_add_neg,
    hs _ (.inl rfl),hs _ (.inr (.inl rfl)),hs _ (.inr (.inr (.inl rfl))),
    hs _ (.inr (.inr (.inr rfl)))]

theorem Agree.raised (h : Agree R c M N) (hc : ∀ d ∈ Sweep.square 0 R, c+d ∈ Moves.box n)
    (ha : Inside 0 R a) (S : Finset Lattice) :
    Agree R c (upClock S (c+a) 1 M) (upClock S (c+a) 1 N) := by
  intro d hd
  simp only [upClock_one _ _ _ (hc d hd),h d hd,h.pits_eq ha]

theorem LocalOn.pre {E : Pair S W V → Lattice → Prop} (he : LocalOn U (Sweep.square 0 R) E)
    (hu : Room U S n R) (ha : Inside 0 R a) :
    LocalOn U (Sweep.square 0 R) (Heat.pre a E) := by
  intro x y c hc h₁ h₂
  apply he _ _ c hc
  · exact Agree.raised h₁ (hu.1 c hc) ha S
  · exact Agree.raised h₂ (hu.1 c hc) ha S

def spot (a : Lattice) (K : Finset ℤ) (x : Pair S W V) (c : Lattice) :=
  defectAt K x (c+a)

theorem spot_local (ha : Inside 0 R a) (K : Finset ℤ) :
    LocalOn U (Sweep.square 0 R) (spot (W := W) (V := V) (S := S) a K) := by
  rintro x y c _ h₁ h₂ ⟨k,hk,hm,hx,hy,hh⟩
  refine ⟨k,hk,?_,?_,?_,?_⟩
  · rw [← h₁ a ha.mem,← h₂ a ha.mem]
    exact hm
  · exact mt (Agree.pits_eq h₁ ha).mpr hx
  · exact mt (Agree.pits_eq h₂ ha).mpr hy
  · intro d hd
    have e := hh d hd
    simp only [Sweep.top,signed,add_assoc c a d,h₁ a ha.mem,h₂ a ha.mem,
      h₁ _ (ha.step hd),h₂ _ (ha.step hd)] at e ⊢
    exact e

set_option maxHeartbeats 600000 in
def failure (K : Finset ℤ) : List Lattice → Pair S W V → Lattice → Prop
  | [], _, _ => False
  | a :: v, x, c => spot a K x c ∨ pre a (failure K v) x c

theorem failure_local (K : Finset ℤ) (hu : Room U S n R) {v : List Lattice}
    (hv : ∀ d ∈ v, Inside 0 R d) :
    LocalOn U (Sweep.square 0 R) (failure (W := W) (V := V) (S := S) K v) := by
  induction v with
  | nil => intro _ _ _ _ _ _; exact id
  | cons a v ih =>
    have ha := hv a (by simp)
    have ht := (ih (fun d hd => hv d (List.mem_cons_of_mem _ hd))).pre hu ha
    intro x y c hc h₁ h₂ e
    exact Or.imp (spot_local ha K x y c hc h₁ h₂) (ht x y c hc h₁ h₂) e

theorem failure_of_bad (K : Finset ℤ) {k : ℤ} (hk : k ∈ K) {v t : List Lattice}
    {x : Pair S W V} (h : Bad k (run (act S) (v.map (c+·)) x.1.val,
      run (act S) (v.map (c+·)) x.2.val) (c+a)) :
    failure K (v ++ a :: t) x c := by
  induction v generalizing x with
  | nil => exact Or.inl ⟨k,hk,h⟩
  | cons d v ih => exact Or.inr (ih (x := raisePair (c+d) x) h)

theorem failure_of_defect (K : Finset ℤ) {k : ℤ} (hk : k ∈ K) {x : Pair S W V}
    {b : Lattice} (h : Defect S S c R (c+a) (c+b) k x.1.val x.2.val) :
    failure K (word 0 R a b) x c := by
  obtain ⟨v,p,t,he,hb⟩ := h.offsets
  rw [he]
  exact failure_of_bad K hk hb

def Mass (π : Paired S L W V) (U : Finset Lattice) (E : Pair S W V → Lattice → Prop) :=
  π.avg (countAt U E)

theorem Mass.union (π : Paired S L W V) (U : Finset Lattice)
    (E F : Pair S W V → Lattice → Prop) :
    Mass π U (fun x c => E x c ∨ F x c) ≤ Mass π U E + Mass π U F := by
  unfold Mass
  rw [← map_add]
  apply π.mono
  intro x
  simp only [countAt,Pi.add_apply,event,filter_or]
  exact_mod_cast card_union_le _ _

theorem Mass.spot_le (π : Paired S L W V) (K : Finset ℤ) {T : Finset Lattice}
    (ha : ∀ c ∈ U, c+a ∈ T) :
    Mass π U (spot a K) ≤ Mass π T (defectAt K) := by
  apply π.mono
  intro x
  have hs : shifted (event U (spot a K) x) a ⊆ event T (defectAt K) x := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨ha c hc,he⟩
  have he := card_le_card hs
  rw [shifted_card] at he
  unfold countAt
  exact Nat.cast_le.mpr he
end

end AlternatingHeight.Heat
