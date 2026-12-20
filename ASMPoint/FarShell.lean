module

public import ASMPoint.FluxRemote
public import ASMPoint.SubPrimitive

/-! For each center the radii that cut a given transporting rise occupy only an interval of length controlled by its support. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {r R L : ℕ} {p y t : Lattice} {u : Rises W}

def cuts (p : Lattice) (u : Rises W) (r : ℕ) :=
  touches p (r+1) u ∧ ¬ (u.support ⊆ Sweep.square p r)

theorem distance_step (a b p : Lattice) : rad (a-p) ≤ rad (a-b) + rad (b-p) := by
  simpa only [sub_add_sub_cancel] using rad_triangle (a-b) (b-p)

theorem cut_radii (p : Lattice) (u : Rises W) (L : ℕ) :
    #((spanRadii L).filter (cuts p u)) ≤ 3 * #u.support := by
  let d := rad (root u-p)
  let m := #u.support
  let I := Ico (d - (m+1)) (d+m)
  have hs : (spanRadii L).filter (cuts p u) ⊆ I := by
    intro r hr
    obtain ⟨_,⟨y,hy,hy'⟩,ho⟩ := mem_filter.mp hr
    refine mem_Ico.mpr ⟨?_,?_⟩
    · have hd : d ≤ m+(r+1) := (distance_step _ y _).trans
        (Nat.add_le_add (radius.mp (Edge.small_diam hy (rooted u)).mem) (radius.mp hy'))
      omega
    by_contra! h
    apply ho
    intro a ha
    have ht : rad (a-p) ≤ m+d := (distance_step _ (root u) _).trans
      (Nat.add_le_add_right (radius.mp (Edge.small_diam (rooted u) ha).mem) d)
    exact radius.mpr (by omega)
  apply (card_le_card hs).trans
  rw [show I = Ico (d-(m+1)) (d+m) from rfl,Nat.card_Ico]
  have hp : 0 < m := u.support_pos
  change d+m-(d-(m+1)) ≤ 3*m
  omega

theorem shell_subset (ht : t ∈ Sweep.square 0 R) (hR : R ≤ L)
    (hr : r ∈ spanRadii L) :
    Sweep.square (p+t) (r+1) ⊆ Sweep.square p (3*L) := by
  intro y hy
  have hd : rad (p+t-p) ≤ R := by
    simpa only [add_sub_cancel_left,sub_zero] using radius.mp ht
  refine radius.mpr ((distance_step _ (p+t) _).trans ?_)
  have := (mem_Ico.mp hr).2
  have := radius.mp hy
  omega

theorem large_touch (ht : t ∈ Sweep.square 0 R) (hR : R ≤ L)
    (hr : r ∈ spanRadii L) (hc : cuts (p+t) u r) :
    touches p (3*L) u := by
  obtain ⟨y,hy,hp⟩ := hc.1
  exact ⟨y,hy,shell_subset ht hR hr hp⟩

theorem shell_wide (ht : t ∈ Sweep.square 0 R) (hR : R ≤ L)
    (hr : r ∈ spanRadii L) (x : States W)
    (hw : Sweep.square p (3*L+1) ⊆ Moves.box n) :
    Wide (p+t,x) r := by
  apply Wide.iff.mpr
  intro y hy
  exact hw (radius.mpr ((radius.mp (shell_subset ht hR hr hy)).trans (Nat.le_succ _)))

theorem cut_average {K : ℝ} {g : ℕ → ℝ} (hK : 0 ≤ K)
    (h : ∀ r ∈ spanRadii L, |g r| ≤ if cuts p u r then 2*K else 0) :
    |𝔼 r ∈ spanRadii L, g r| ≤ 6 * K * #u.support / L := by
  apply (abs_expect_le ..).trans
  rw [expect_eq_sum_div_card,spanRadii_card]
  refine div_le_div_of_nonneg_right ((sum_le_sum h).trans ?_) (Nat.cast_nonneg _)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hm : (#((spanRadii L).filter (cuts p u)) : ℝ) ≤ 3 * (#u.support:ℝ) :=
    by exact_mod_cast cut_radii p u L
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*K)).trans_eq (by ring)

end AlternatingHeight.Point.Cell.Far
