module

public import ASMPoint.FluxRemainder
public import ASMPoint.FluxRows

/-! The killing contribution is negligible. A rise rooted in the shrinking
window must have macroscopic length to reach a site next to the boundary. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Taylor
open Heat Contour Moves Green SmoothGrid

variable {n A D : ℕ} {W : ASM n} {C c K : ℝ}
    {z : Plane} {f a b : Weights}

def live (f a b : Weights) (n : ℕ) (p : Lattice) :=
  f n p ≠ 0 ∨ a n p ≠ 0 ∨ b n p ≠ 0

theorem Regular.window (h : Regular z f a b) {U : Set Plane} (hu : U ∈ 𝓝 z) :
    ∀ᶠ n in atTop, ∀ p, live f a b n p → meshPoint n p ∈ U := by
  filter_upwards [h.focus U hu,h.first.focus U hu,h.second.focus U hu]
    with n hf ha hb p hp
  exact hp.elim (hf p) (fun ha' => ha'.elim (ha p) (hb p))

theorem Regular.buffer (h : Regular z f a b) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n in atTop,
      ∀ p, live f a b n p → Sweep.square p (n/D) ⊆ sites n := by
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (open_liquid.mem_nhds h.first.wet)
  obtain ⟨D,hd⟩ := exists_nat_gt (2/δ)
  have hD : 0 < D := Nat.cast_pos.mp (lt_trans (by positivity) hd)
  have hm : 1/(D:ℝ) < δ/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact (div_lt_iff₀ hδ).mp hd
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,h.window (Metric.ball_mem_nhds z (half_pos hδ))]
    with n hn ht p hp q hq
  suffices meshPoint n q ∈ liquid from mesh_open_site hn this.1
  apply hu
  rw [Metric.mem_ball]
  have hh := Metric.mem_ball.mp (ht p hp)
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add ((Heat.mesh_close hn hD hq).trans_lt hm) hh).trans_eq (add_halves _))

theorem Regular.runs (h : Regular z f a b) (B : Background) :
    ∃ A C c, 0 < A ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∀ p, live f a b n p → Edge.RunTail (sites n) (B n) p A C c := by
  obtain ⟨ρ,hρ,A,C,c,hA,hC,_,hr⟩ := (liquid_regular h.first.wet).runs
  refine ⟨A,C,c,hA,hC,?_⟩
  filter_upwards [hr,h.window (Metric.ball_mem_nhds _ hρ)] with n hn ht p hp
  exact hn p (ht p hp) (B n)

def wall (W : ASM n) (f : Weights) :=
  (∑ e : Rises W, kill e * f n (root e) ^ 2) / Fintype.card (States W)

theorem wall_nn (W : ASM n) (f : Weights) : 0 ≤ wall W f :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (kill_nn _) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem wall_bound (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    (ht : ∀ p, live f a b n p → Edge.RunTail (sites n) W p A C c)
    (hs : ∀ p, live f a b n p → Sweep.square p (n/D) ⊆ sites n)
    (hk : 0 ≤ K) (hx : Cap (inc ex (f n)) K) (hy : Cap (inc ey (f n)) K) :
    wall W f ≤ (Edge.budgetCost A (12+4) C c * (32*(D:ℝ)^3) * K) / ((n:ℝ)+1) := by
  let d := 32*(D:ℝ)^3 / ((n:ℝ)+1)^3
  have hd : 0 ≤ d := by unfold d; positivity
  have hf := cap_sites (n:=n) hx hy hk
    (fun p hp => hs p (Or.inl hp) (square_center ..))
  refine le_trans (root_budget hA hC.le ht
    (M:=fun p => d * f n p ^ 2) (j:=4) (fun _ => by positivity) ?_) ?_
  swap
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hd)
      (Edge.budgetCost_nonneg _ _ hC.le _)).trans_eq ?_
    unfold d
    field_simp
  intro e
  split
  · next hv =>
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kill_cost hD hA (hs _ hv)) (sq_nonneg _)
  next hv =>
    have he : f n (root e) = 0 := not_ne_iff.mp fun hn => hv (Or.inl hn)
    simp [he]

theorem Regular.wall_zero (h : Regular z f a b) (B : Background) :
    Tendsto (fun n => wall (B n) f) atTop (𝓝 0) := by
  obtain ⟨A,C,c,hA,hC,ht⟩ := h.runs B
  obtain ⟨D,hD,hs⟩ := h.buffer
  obtain ⟨K,hK,hk⟩ := h.energy
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun n => wall_nn ..) _
    ((tendsto_const_nhds (x:=Edge.budgetCost A (12+4) C c * (32*(D:ℝ)^3) * K)).div_atTop ht')
  filter_upwards [ht,hs,hk] with n hr hh he
  exact wall_bound hA hC hD hr hh hK.le he.1 he.2.1

end AlternatingHeight.Point.Cell.Taylor
