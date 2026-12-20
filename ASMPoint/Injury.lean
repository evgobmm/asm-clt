module

public import ASMPoint.Roster

/-! A two-step neighborhood bound. Summing the squared mass of anchors affected by a move costs a fixed moment of the straight-run bound. -/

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
variable {R : ℕ}

variable {L : ℕ} {x : States W} {u : Rises W}

def loadAt (L : ℕ) (e : Rises W) := Edge.load L e.lo.val (root e)

def crowd (x : States W) (u : Rises W) :=
  univ.filter fun e : Rises W => e.lo = x ∧ ¬e.Far u

def wound (x : States W) (u : Rises W) :=
  ∑ e ∈ crowd x u, (net W).mass e

theorem crowd_mem : e ∈ crowd x u ↔ e.lo = x ∧ ¬e.Far u :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem wound_nn (x : States W) (u) : 0 ≤ wound x u :=
  sum_nonneg fun g _ => zero_le_one.trans (mass_one g)

theorem at_start (e : Rises W) : e ∈ Edge.cluster e.lo (root e) 1 :=
  Edge.mem_cluster.mpr ⟨.inl rfl,root e, rooted _,square_center ..⟩

theorem at_touch (hL : 0 < L) (hu : Edge.Incident e.lo u) (hn : ¬e.Far u) :
    u ∈ Edge.cluster e.lo (root e) (Edge.budget L e.lo.val (root e)) := by
  simpa only [mul_one] using Edge.next_cluster (at_start e) hL one_pos hn hu

theorem budget_high (hL : 0 < L) (x : States W) (p : Lattice) :
    1 ≤ Edge.budget L x.val p := le_trans (by decide) (Edge.budget_lower hL _ _)

theorem card_touch (hL : 0 < L) (e : Rises W) :
    (#(Edge.cluster e.lo (root e) (Edge.budget L e.lo.val (root e))):ℝ) ≤ loadAt L e :=
  (Edge.Close.refl _).card_load hL (budget_high hL _ _)
    (le_self_pow₀ (budget_high hL _ _) (by decide))

theorem mass_cluster (hL : 0 < L) (hk : 0 < k) (ht : k ≤ Edge.budget L x.val p ^ 2)
    (hg : e ∈ Edge.cluster x p k) : (net W).mass e ≤ 4 * Edge.load L x.val p := by
  have hh := (Edge.Close.refl x).radius_load hL hk ht hg
  have hm := (Edge.bulk_four W).mult e
  have hn := (net W).len_pos e
  apply mul_le_mul hm _ hn.le (by norm_num)
  rw [(Edge.bulk_four W).len]
  exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hh

theorem mass_load (hL : 0 < L) (e : Rises W) :
    (net W).mass e ≤ 4 * loadAt L e :=
  mass_cluster hL one_pos (one_le_pow₀ (budget_high hL _ _)) (at_start e)

theorem wound_bound (hL : 0 < L) (hu : Edge.Incident e.lo u) (hn : ¬e.Far u) :
    wound e.lo u ≤ 4 * loadAt L e ^ 2 := by
  let D := Edge.budget L e.lo.val (root e)
  have hp : 0 < D := budget_high hL _ _
  have h : crowd e.lo u ⊆ Edge.cluster e.lo (root e) (D^2) := by
    intro g hg
    obtain ⟨ha,hb⟩ := crowd_mem.mp hg
    rw [sq]
    exact Edge.next_cluster (at_touch hL hu hn) hL hp (mt Edge.Far.symm hb) (.inl ha)
  have hc : (#(crowd e.lo u):ℝ) ≤ loadAt L e :=
    (Nat.cast_le.mpr (card_le_card h)).trans
      ((Edge.Close.refl _).card_load hL (pow_pos hp _) le_rfl)
  have ht : 0 ≤ loadAt L e := (Nat.cast_nonneg _).trans hc
  apply (sum_le_sum (s:=crowd e.lo u) (fun g hg => mass_cluster hL (pow_pos hp _) le_rfl (h hg))).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by unfold loadAt at ht; positivity)).trans_eq
    (by unfold loadAt; ring)

end Cell
end AlternatingHeight.Point
