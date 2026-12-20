module

public import ASMPoint.CalConcentration
public import ASMPoint.CalParts
public import ASMPoint.CalRoot
public import ASMPoint.CalFlat

/-! The finite tests and error bounds used in the diagonal selection.
The bounds on positional weights are deterministic and apply on the
entire lattice. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {n : ℕ} {V : ASM n} {z ξ : Plane} {ε : ℝ} {a f : Plane → ℝ}
  {ψ α : Lattice → ℝ}

def Focused (z : Plane) (ε : ℝ) (g : Lattice → ℝ) (n : ℕ) :=
  ∀ p, g p ≠ 0 → dist (meshPoint n p) z < ε

structure Ready (z ξ : Plane) (ε : ℝ) (n : ℕ) (ψ α : Lattice → ℝ) : Prop where
  atTest : Focused z ε ψ n
  atWeight : Focused z ε α n
  bound : Cap α 2
  norm : |(∑ p ∈ sites n, α p^2) - 1| ≤ ε
  shift : ∀ t, UnitDir t → Cap (inc t α) (ε^2)
  gradient : ∀ t, t = ex ∨ t = ey →
    Cap (fun p => inc t ψ p - axis t ξ * α p) ((2*ε)^2)

structure Packet (V : ASM n) where
  test : Lattice → ℝ
  weight : Lattice → ℝ
  response : Labels V

def packet (V : ASM n) (f a : Plane → ℝ) (t : ℝ) : Packet V :=
  ⟨site f n,wt a n,solve V f t⟩

structure Fits (z ξ : Plane) (ε : ℝ) (P : Packet V) : Prop where
  ready : Ready z ξ ε n P.test P.weight
  energy : marked V P.response ≤ (|rate z ξ| + 2) * Fintype.card (States V)
  small : ∀ e, |P.response e| ≤ (n:ℝ)
  flat : Flat P.response P.weight ε
  reading : ∀ t, t = ex ∨ t = ey →
    |weighted n P.weight (u P.response) t - axis t ξ * ∑ p ∈ sites n, P.weight p^2| ≤ 5*ε
  work : |interaction P.response (fun e => P.test (root e)) - rate z ξ| ≤ 2*ε

theorem ready_eventually (he : 0 < ε) (h₁ : ε ≤ 1)
    (hf : Effective.Test (Metric.ball z ε ∩ liquid) f)
    (ha : Effective.Test (Metric.ball z ε ∩ liquid) a) (hs : size a = 1)
    (hg : ∀ x, ‖grad f x - a x • ξ‖ ≤ ε)
    (hc : ∀ᶠ n in atTop, Covers (sites n) (site f n) ∧ Covers (sites n) (wt a n)) :
    ∀ᶠ n in atTop, Ready z ξ ε n (site f n) (wt a n) := by
  obtain ⟨F,hF⟩ := hf.regular
  obtain ⟨A,hA⟩ := ha.regular
  have hh := wt_norm (ha.mono Set.inter_subset_right)
  rw [hs] at hh
  filter_upwards [hc,eventually_gt_atTop 0,Metric.tendsto_nhds.mp hh ε he,
    (tendsto_const_div_atTop_nhds_zero_nat F).eventually_le_const he,
    (tendsto_const_div_atTop_nhds_zero_nat A).eventually_le_const he]
    with n hc hn hnorm hd hshift
  rw [Real.dist_eq] at hnorm
  refine ⟨?_,?_,cap_from_sum hc.2.support ?_,hnorm.le,
    fun _ ht => slow_bound hn hA hc.2 hshift ht,
    fun _ ht => gradient_bound hn ht hF hc.1 hc.2 hd hg⟩
  · exact fun p hp => (hf.2.2 (subset_tsupport f (show f (meshPoint n p) ≠ 0 from hp))).1
  · intro p hp
    have hp' : a (meshPoint n p) ≠ 0 := fun hh => hp (by simp [wt,site,hh])
    exact (ha.2.2 (subset_tsupport a hp')).1
  linarith only [(abs_lt.mp hnorm).2,h₁]

theorem reading_bound (h : Ready z ξ ε n ψ α) (he : 0 < ε) (q : Labels V)
    {t : Lattice} (ht : t = ex ∨ t = ey)
    (hc : |weighted n α (u q) t - weighted n α ψ t| ≤ ε) :
    |weighted n α (u q) t - axis t ξ * ∑ p ∈ sites n, α p^2| ≤ 5*ε := by
  apply (abs_sub_le _ (weighted n α ψ t) _).trans
  exact (add_le_add hc (projected he.le h.bound (h.gradient t ht) n)).trans_eq (by ring)

end AlternatingHeight.Point.Cell.Cal
