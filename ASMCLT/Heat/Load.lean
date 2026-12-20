module

public import ASMCLT.Heat.SyncMass

@[expose] public section

/-! Bound the signed clock drift by the rate of visits to each site. -/

open Finset ASM.Paper.Surface
open scoped Classical
noncomputable section
namespace AlternatingHeight.Heat.Cover

open Moves Contour Law
variable {n L : ℕ} {S : Finset Lattice} {q : Lattice}

def activity (S : Finset Lattice) (L : ℕ) (M : ASM n) (q : Lattice) :=
  ∑ i : Bell S L, weight i * (#(changes {q} M (tick i M)) : ℝ)

theorem activity_nonneg (S : Finset Lattice) (L : ℕ) (M : ASM n) (q : Lattice) :
    0 ≤ activity S L M q :=
  sum_nonneg (fun i _ => mul_nonneg (weight_nonneg i) (Nat.cast_nonneg _))

theorem activity_le (S : Finset Lattice) (L : ℕ) (M : ASM n) (hq : q ∈ Moves.box n) :
    activity S L M q ≤ ∑ b : Bool, ∑ p ∈ S,
      if q ∈ interval S L M p b then (#(interval S L M p b) : ℝ)⁻¹ else 0 := by
  have h (b : Bool) :
      (∑ p : ↥S, ∑ j : Fin L, weight (j,p,b) *
         (#(changes {q} M (tick (j,p,b) M)) : ℝ)) ≤
      ∑ p ∈ S, if q ∈ interval S L M p b then (#(interval S L M p b) : ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_attach S,attach_eq_univ]
    apply sum_le_sum
    intro p _
    simp only [changed_set (singleton_subset_iff.mpr hq) M,weight]
    refine (rate_card (interval S L M p b) {q} L).trans ?_
    unfold fraction
    rw [inter_comm]
    split
    · next hq' =>
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr hq'),card_singleton]
      simp
    · next hq' =>
      rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hq')]
      simp
  simp only [activity,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin L)))]
  exact add_le_add (h true) (h false)

theorem table_change (M : ASM n) (i : Bell S L) (hq : q ∈ Moves.box n) :
    |(table (tick i M) q : ℝ) - table M q| = (#(changes {q} M (tick i M)) : ℝ) := by
  rw [changes,filter_singleton]
  unfold tick ringClock
  split
  · rw [upClock_table _ _ _ _ hq]
    split <;> simp
  · rw [downClock_table _ _ _ _ hq]
    split <;> simp

theorem generator_le (hs : S ⊆ Moves.box n) (L : ℕ) (M : ASM n) (w : Lattice → ℝ) :
    |generator S L w M| ≤ ∑ p ∈ S, |w p| * activity S L M p := by
  simp only [generator,drift,tested,activity,←sum_sub_distrib,←mul_sub,mul_sum]
  rw [sum_comm (s := (univ : Finset (Bell S L)))]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_))
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ weight i from weight_nonneg i),
    table_change M i (hs hp),mul_left_comm]

open Triangle

theorem generator_window (hs : S ⊆ Moves.box n) (L : ℕ) (M : ASM n)
    (c : Lattice) {R : ℕ} (hr : 0 < R) :
    |generator S L (fun p => w R (p-c)) M| ≤
      ∑ d ∈ Sweep.square 0 (2*R), activity S L M (c+d) := by
  let A := Sweep.square c (2*R)
  have he : A = (Sweep.square 0 (2*R)).image (c+·) := by
    ext p
    rw [mem_image]
    exact ⟨fun h => ⟨p-c,(translate_square ..).mp h,add_sub_cancel _ _⟩,
      by rintro ⟨d,hd,rfl⟩; rw [translate_square,add_sub_cancel_left]; exact hd⟩
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hb (p : Lattice) : |w R p| ≤ 1 := (Triangle.bound hr p).trans
    ((div_le_self (by norm_num) (one_le_pow₀ h₁)))
  refine (generator_le hs L M _).trans ?_
  have hex : ∑ d ∈ Sweep.square 0 (2*R), activity S L M (c+d) = ∑ p ∈ A, activity S L M p := by
    rw [he,sum_image (add_right_injective c).injOn]
  rw [hex]
  refine le_trans (b := ∑ p ∈ S ∩ A, activity S L M p) ?_
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => activity_nonneg ..))
  rw [← filter_mem_eq_inter,sum_filter]
  apply sum_le_sum
  intro p _
  split
  · exact mul_le_of_le_one_left (activity_nonneg ..) (hb _)
  · next h =>
    rw [support R _ (mt (translate_square c p (2*R)).mpr h),abs_zero,zero_mul]

end AlternatingHeight.Heat.Cover
