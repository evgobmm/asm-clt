module

public import ASMPoint.Injury
public import ASMPoint.Vertical

/-! Counting the effect of nearby changes of a filling. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves Embed SmoothGrid

namespace Cell

variable {n m l r k : ℕ} {W : ASM n} {V : ASM m} {U : ASM l}
  {X : Frame W} {Y : Frame V} {Z : Frame U}
  {a b c d : States W} {a' b' c' d' : States V} {p q : Lattice}
variable {e f : Rises W} {e' f' : Rises V}
variable {R : ℕ} {u : Rises W} {P : Plan} {A : Ensemble W} {H : Data W}

variable {L : ℕ}

def harm (p : Lattice) (R : ℕ) (W : ASM n) :=
  ∑ u : Rises W, damage p R u ^ 2

def loss (s : Rises W → Finset (Rises W)) (u : Rises W) :=
  ∑ e ∈ s u, (net W).mass e

theorem loss_bound (hL : 0 < L) (s : Rises W → Finset (Rises W))
    (h : ∀ u, ∀ e ∈ s u, e ∈ active (p,e.lo) R ∧ Edge.Incident e.lo u ∧ ¬ e.Far u)
    (x : Rises W → States W) (hx : ∀ u, ∀ e ∈ s u, e.lo = x u) :
    ∑ u, loss s u ^ 2 ≤
      16 * ∑ y : States W, ∑ g ∈ active (p,y) R, loadAt L g ^ 4 := by
  let charge (e u : Rises W) := if e ∈ s u then (net W).mass e * loss s u else 0
  have heal (e : Rises W) :
      ∑ u, charge e u ≤ if e ∈ active (p,e.lo) R then 16 * loadAt L e ^ 4 else 0 := by
    by_cases ha : e ∈ active (p,e.lo) R
    · rw [ite_eq_left ha]
      let C := Edge.cluster e.lo (root e) (Edge.budget L e.lo.val (root e))
      rw [← sum_subset (subset_univ C) (fun u _ hu => ite_eq_right
        (show e ∉ s u from fun he => hu (at_touch hL (h u e he).2.1 (h u e he).2.2)))]
      have ht : 0 ≤ loadAt L e := (Nat.cast_nonneg _).trans (card_touch hL e)
      refine le_trans (b:= ∑ _ ∈ C, (4 * loadAt L e)*(4 * loadAt L e ^ 2)) ?_ ?_
      · apply sum_le_sum
        intro u _
        split
        · rename_i he
          have hh := (h u e he).2
          have sub : s u ⊆ crowd e.lo u := fun g hg =>
            crowd_mem.mpr ⟨(hx u g hg).trans (hx u e he).symm,(h u g hg).2.2⟩
          exact mul_le_mul_of_nonneg (mass_load hL e)
            ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mass_nn _)).trans
              (wound_bound hL hh.1 hh.2)) (mass_nn _) (by positivity)
        · positivity
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_touch hL e) (by positivity)).trans_eq (by ring)
    rw [ite_eq_right ha]
    exact le_of_eq (sum_eq_zero fun u _ =>
      ite_eq_right (show e ∉ s u from fun he => ha (h u e he).1))
  have ex (u) : loss s u ^ 2 = ∑ e, charge e u := by
    simp only [charge,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,sq,loss]
  simp_rw [ex]
  rw [sum_comm]
  refine (sum_le_sum (fun e _ => heal e)).trans ?_
  have cross (e : Rises W) :
      (if e ∈ active (p,e.lo) R then 16 * loadAt L e ^ 4 else 0) ≤
      ∑ y : States W, if e ∈ active (p,y) R then 16 * loadAt L e ^ 4 else 0 :=
    single_le_sum (f:=fun y : States W => if e ∈ active (p,y) R then 16 * loadAt L e ^ 4 else 0)
      (fun _ _ => ite_nonneg (by positivity) le_rfl) (mem_univ e.lo)
  refine (sum_le_sum (fun e _ => cross e)).trans_eq ?_
  rw [sum_comm]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

set_option maxHeartbeats 800000 in
theorem harm_bound (hL : 0 < L) (p : Lattice) (R) (W : ASM n) :
    harm p R W ≤ 64 * ∑ y : States W, ∑ g ∈ active (p,y) R, loadAt L g ^ 4 := by
  let l (u : Rises W) := active (before p u) R \ low p R u
  let b (u : Rises W) := active (after p u) R \ high p R u
  have hl (u) (e) (he : e ∈ l u) : e.lo = u.lo := (mem_active.mp (mem_sdiff.mp he).1).1
  have hb (u) (e) (he : e ∈ b u) : e.lo = u.hi := (mem_active.mp (mem_sdiff.mp he).1).1
  have L1 := loss_bound (p:=p) (R:=R) hL l (fun u e he =>
    ⟨by rw [hl u e he]; exact (mem_sdiff.mp he).1, .inl (hl u e he).symm,low_touch he⟩) _ hl
  have L2 := loss_bound (p:=p) (R:=R) hL b (fun u e he =>
    ⟨by rw [hb u e he]; exact (mem_sdiff.mp he).1, .inr (hb u e he).symm,high_touch he⟩) _ hb
  have hd (u : Rises W) : damage p R u ^ 2 ≤ 2 * loss l u ^ 2 + 2 * loss b u ^ 2 := by
    change (loss l u + loss b u)^2 ≤ _
    linarith only [sq_nonneg (loss l u - loss b u)]
  refine (sum_le_sum (s:=univ) (fun u _ => hd u)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [L1,L2]

end Cell
end AlternatingHeight.Point
