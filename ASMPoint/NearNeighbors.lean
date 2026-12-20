module

public import ASMPoint.NearFan

/-! Every junction used to change a filling has bounded multiplicity at a given scale. -/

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
variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {D : ℕ}
  {α : Fin k → Green.Weights} {Q : Fin k → Field B}
variable {L j : ℕ} {κ Λ : ℝ}
open Green
namespace Near

def neighbors (x : States W) (p : Lattice) (L : ℕ) :=
  insert x (((contained x p L).image fun e => e.lo) ∪ ((contained x p L).image fun e => e.hi))

theorem near_member (ha : Core X L a) (hb : Core X L b) (h : One a b) :
    a ∈ neighbors b X.1 L := by
  apply mem_insert.mpr
  rcases h with h|h|h
  · exact .inl h
  · have he : Inside X L (Edge.mk h) := ⟨ha,hb⟩
    exact .inr (mem_union.mpr (.inl (mem_image.mpr ⟨Edge.mk h,mem_contained.mpr
      ⟨.inr rfl,he.support⟩,rfl⟩)))
  have he : Inside X L (Edge.mk h) := ⟨hb,ha⟩
  exact .inr (mem_union.mpr (.inr (mem_image.mpr ⟨Edge.mk h,mem_contained.mpr
    ⟨.inl rfl,he.support⟩,rfl⟩)))

theorem neighbors_card (a : States W) (p L) :
    (#(neighbors a p L):ℝ) ≤ 1 + 2 * limit L := by
  let T := contained a p L
  have hh : #(neighbors a p L) ≤ #T + #T + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) _)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hv
  have ht : (#T:ℝ) ≤ limit L := contained_card a p L
  linarith only [hv,ht]

def fan (L : ℕ) (u : Rises W) :=
  ((neighbors u.lo (root u) (2*L)) ∪ (neighbors u.hi (root u) (2*L))).biUnion
    (fun y => contained y (root u) (2*L))

def size (L : ℕ) := 2 * (1 + 2 * limit (2*L)) * limit (2*L)

theorem size_nn (L : ℕ) : 0 ≤ size L := by
  have := limit_nn (2*L)
  unfold size
  positivity

theorem fan_card (L : ℕ) (u : Rises W) : (#(fan L u):ℝ) ≤ size L := by
  let N := neighbors u.lo (root u) (2*L)
  let T := neighbors u.hi (root u) (2*L)
  have h : (#(N ∪ T):ℝ) ≤ 2 * (1 + 2 * limit (2*L)) := by
    have hu : (#(N ∪ T):ℝ) ≤ (#N:ℝ)+#T := by exact_mod_cast card_union_le N T
    rw [two_mul]
    exact hu.trans (add_le_add (neighbors_card ..) (neighbors_card ..))
  have hc : #(fan L u) ≤ ∑ x ∈ N ∪ T, #(contained x (root u) (2*L)) := card_biUnion_le
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_sum] at hv
  refine hv.trans ((sum_le_sum (fun x _ => contained_card x (root u) (2*L))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h (limit_nn _)

theorem enlarge {Y : Frame W} (hy : X.2 = Y.2)
    (hs : Sweep.square X.1 L ⊆ Sweep.square Y.1 r) (ha : Core X L a) :
    Core Y r a := by
  intro p hp hn
  have hh := ha p hp (mt (@hs p) hn)
  rwa [hy] at hh

set_option maxHeartbeats 750000 in
theorem fan_member (he : #e.support ≤ L) (hs : u.support ⊆ Sweep.square (root e) L)
    (ha : Core (origin e) L a) (h : One e.lo a) (hu : Edge.Incident a u) :
    e ∈ fan L u := by
  let Y : Frame W := (root u,e.lo)
  have ht : Sweep.square (origin e).1 L ⊆ Sweep.square Y.1 (2*L) := by
    have hr := hs (rooted u)
    intro p hp
    simp only [Sweep.mem_square,abs_le,Y,origin] at hp hr ⊢
    omega
  have hm : e.lo ∈ neighbors a (root u) (2*L) := near_member (X:=Y) (a:=e.lo) (b:=a)
    (core_origin Y (2*L)) (enlarge (X:=origin e) (Y:=Y) rfl ht ha) h
  refine mem_biUnion.mpr ⟨e.lo,mem_union.mpr ?_, mem_contained.mpr ⟨.inl rfl,
    (Sublinear.short_inside he).support.trans ht⟩⟩
  rcases hu with h|h
  · left
    rw [h]
    exact hm
  right
  rw [h]
  exact hm

end Near

end Cell
end AlternatingHeight.Point
