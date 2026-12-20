module

public import ASMPoint.FluxPair

/-! Comparison of the moving location test with the weighted fluxes. The
identification is uniform over fields with bounded energy per state. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane} {ψ a b : Weights} {Q : Field B}

theorem flux_taylor (hω : (ω : Filter ℕ) ≤ atTop) (hq : Modest ω Q)
    (hf : Medium.Focus z ψ) (ha : Medium.Weight z a) (hb : Medium.Weight z b)
    (hx : Tiny (fun n p => inc ex (ψ n) p - a n p))
    (hy : Tiny (fun n p => inc ey (ψ n) p - b n p)) :
    Tendsto (fun n => interaction (Q n) (fun e => ψ n (root e)) -
      (flux a Q ex n + flux b Q ey n)) (ω : Filter ℕ) (𝓝 0) := by
  have h : Taylor.Regular z ψ a b := ⟨hf,ha,hb,hx,hy⟩
  obtain ⟨C,_,hc⟩ := hq.energy
  have hh := (((h.wall_zero B).add (h.loss_zero B)).const_mul 2).mul_const C
  simp only [add_zero,mul_zero,zero_mul] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc,(hh.mono_left hω).eventually_lt_const (pow_pos hε 2)]
    with n hn he
  rw [Real.dist_eq,sub_zero,Taylor.graph_identity]
  apply lt_of_not_ge
  intro hd
  have h' := pow_le_pow_left₀ hε.le hd 2
  rw [sq_abs] at h'
  exact (lt_of_le_of_lt (Taylor.paired_sq hn ψ a b) he).not_ge h'

end AlternatingHeight.Point.Cell
