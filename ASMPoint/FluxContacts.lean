module

public import ASMPoint.FluxFinite
public import ASMPoint.Drag
public import ASMPoint.Junction

/-! Charging estimates for changes of the environment of a marked rise.
A move away from a fixed view leaves that view unchanged. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Charges

variable {n A r : ℕ} {W : ASM n} {p : Lattice} {x : States W} {e f u : Rises W}

def carries (u e f : Rises W) := Carry u e f ∨ Carry u f e

theorem carries.remote (h : carries u e f) : Remote e f :=
  h.elim Carry.remote (fun g => g.remote.symm)

theorem carries.incident (h : carries u e f) : Edge.Incident e.lo u :=
  h.imp (fun k => k.low.symm) (fun k => k.high.symm)

theorem carries.rate (h : carries u e f) :
    bond e f = (net W).mass e * (net W).mult u / (net W).len u := by
  rcases h with h|h
  · exact h.rate
  rw [bond_swap,h.rate,mass_copy h.same]

theorem carries.le (h : carries u e f) :
    bond e f ≤ (net W).mass e * 4 / (net W).len u := by
  rw [h.rate]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((Edge.bulk_four W).mult _) (mass_nn e))
    ((net W).len_pos u).le

theorem carries.bound (h : carries u e f) : bond e f ≤ 4 * (net W).mass e := by
  rw [mul_comm]
  exact h.le.trans (div_le_self (mul_nonneg (mass_nn _) (by norm_num)) (len_one u))

theorem carries.match_env (h : carries u e f)
    (hw : Wide (p,e.lo) r) (hs : ∀ y ∈ u.support, y ∉ Sweep.square p (r+1)) :
    Match r (p,e.lo) (p,f.lo) := by
  refine ⟨hw,hw,tile_of_read ?_⟩
  have hh (t) (ht : t ∈ Sweep.square 0 (r+1)) :
      table e.lo.val (p+t) = table f.lo.val (p+t) := by
    have he := u.outside (hw.add ht) (fun h => hs _ h (by simpa [Sweep.mem_square] using ht))
    rcases h with h|h
    · rw [h.low,h.high]
      exact he.symm
    rw [h.low,h.high]
    exact he
  have hc := hh 0 (square_center ..)
  rw [add_zero] at hc
  intro t ht
  simp only [read,hh t ht,hc]

theorem carries.inside (h : carries u e f)
    (hs : u.support ⊆ Sweep.square p r) (he : Inside (p,e.lo) r e) :
    Inside (p,e.lo) r f := by
  have hf : Core (p,e.lo) r f.lo := by
    rcases h with h|h
    · rw [h.high]
      apply (core_step (e:=u) (X:=(p,e.lo)) hs).mp
      rw [← h.low]
      exact he.1
    rw [h.low]
    apply (core_step (e:=u) (X:=(p,e.lo)) hs).mpr
    rw [← h.high]
    exact he.1
  have ht := he.support
  rw [h.remote.support] at ht
  exact ⟨hf,(core_step ht).mp hf⟩

theorem same_twin (h : e.support = f.support) (p : Lattice) :
    Twin (p,e.lo) (p,f.lo) e f := by
  refine ⟨Copy.origin ..,?_⟩
  funext t
  have hh := rise_diff (p,e.lo) e t
  have hk := rise_diff (p,f.lo) f t
  have hx : diff (p,e.lo) e.lo = 0 := diff_self _
  have hy : diff (p,f.lo) f.lo = 0 := diff_self _
  simp only [hx,hy,Pi.zero_apply,sub_zero,h] at hh hk
  exact hh.trans hk.symm

def reach (x : States W) (p : Lattice) (r : ℕ) (j : ℕ) :=
  ∑ y ∈ Sweep.square p r, ∑ u ∈ Edge.through x y, (#u.support:ℝ)^j

theorem reach_nn (x : States W) (p : Lattice) (r j : ℕ) : 0 ≤ reach x p r j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem remote_row {F G : Rises W → ℝ} (e : Rises W)
    (hg : ∀ u, 0 ≤ G u) (hf : ∀ u f, carries u e f → F f ≤ G u) :
    ∑ f, (if Remote e f then F f else 0) ≤ 2 * ∑ u, G u := by
  let cost := fun (u f : Rises W) =>
    (if Carry u e f then G u else 0) + (if Carry u f e then G u else 0)
  have hn (u f) : 0 ≤ cost u f :=
    add_nonneg (ite_nonneg (hg _) le_rfl) (ite_nonneg (hg _) le_rfl)
  apply le_trans (b:=∑ f, ∑ u, cost u f)
  · apply sum_le_sum
    intro f _
    split
    · next hr =>
      rcases down_or_up.mp hr with ⟨u,h⟩|⟨u,h⟩
      · exact ((hf u f (.inl h)).trans (le_add_of_le_of_nonneg (ite_eq_left h).symm.le
          (ite_nonneg (hg _) le_rfl))).trans (single_le_sum (fun i _ => hn i f) (mem_univ u))
      exact ((hf u f (.inr h)).trans (le_add_of_nonneg_of_le
        (ite_nonneg (hg _) le_rfl) (ite_eq_left h).symm.le)).trans
          (single_le_sum (fun i _ => hn i f) (mem_univ u))
    exact sum_nonneg fun i _ => hn i f
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro u _
  have ht {s : Rises W → Prop} (h : ∀ a b, s a → s b → a = b) :
      ∑ f, (if s f then G u else 0) ≤ G u := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (hg _) (Nat.cast_le_one.mpr
      (card_le_one.mpr fun a ha b hb => h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2))
  simp only [cost,sum_add_distrib,two_mul]
  exact add_le_add (ht fun _ _ => Carry.right) (ht fun _ _ => Carry.left)

end Charges
end AlternatingHeight.Point.Cell
