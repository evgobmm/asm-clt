module

public import ASMPoint.FluxRemote

/-! Orientation of remote links and counting the distinct transporting rises of a fixed mark. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Far
open Heat Contour Moves Green

variable {n k : ℕ} {W : ASM n} {B : Background} {z : Plane} {α : Fin k → Weights}

open Charges

variable {e f g u : Rises W} {r : ℕ}

def successors (e : Rises W) := univ.filter fun f => ∃ u, Carry u e f

theorem mem_successors : f ∈ successors e ↔ ∃ u, Carry u e f :=
  mem_filter.trans (and_iff_right (mem_univ _))

def carrier (e f : Rises W) := if h : ∃ u, Carry u e f then h.choose else e

theorem transported (hf : f ∈ successors e) : Carry (carrier e f) e f := by
  have h := mem_successors.mp hf
  rw [carrier,dite_eq_left h]
  exact h.choose_spec

theorem carrier_eq (hc : Carry u e f) : carrier e f = u :=
  (transported (mem_successors.mpr ⟨u,hc⟩)).edge hc

theorem inject (hf : f ∈ successors e) (hg : g ∈ successors e)
    (h : carrier e f = carrier e g) : f = g := by
  have hf' := transported hf
  rw [h] at hf'
  exact hf'.right (transported hg)

theorem remote_twice (α : Fin k → Weights) (q : Labels W) :
    mean α (fun e => ∑ f ∈ univ.filter (Remote e), bond e f * (q e - q f)^2) ≤
      2 * mean α (fun e => ∑ f ∈ successors e, bond e f * (q e - q f)^2) := by
  let F := fun e f => sigma α n (root e) * (bond e f * (q e - q f)^2)
  have hn (e f) : 0 ≤ F e f := mul_nonneg (sigma_nn ..) (mul_nonneg (bond_nn ..) (sq_nonneg _))
  have hs (e f) (h : Remote e f) : F e f = F f e := by
    unfold F
    rw [h.root,bond_swap,sub_sq_comm]
  rw [mean,mean,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [two_mul]
  simp only [mul_sum]
  change (∑ e, ∑ f ∈ univ.filter (Remote e), F e f) ≤
    (∑ e, ∑ f ∈ successors e, F e f) + ∑ e, ∑ f ∈ successors e, F e f
  simp only [successors,sum_filter]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
  by_cases h : Remote e f
  · rw [ite_eq_left h]
    rcases down_or_up.mp h with hd | hd
    · rw [ite_eq_left hd]
      exact le_add_of_nonneg_right (ite_nonneg (hn ..) le_rfl)
    rw [ite_eq_left hd,hs e f h]
    exact le_add_of_nonneg_left (ite_nonneg (hn ..) le_rfl)
  rw [ite_eq_right h]
  exact add_nonneg (ite_nonneg (hn ..) le_rfl) (ite_nonneg (hn ..) le_rfl)

theorem successor_weight {F : Labels W} (e : Rises W) (j : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ f ∈ successors e, F f ≠ 0 →
      touches (root e) r (carrier e f) ∧
      F f ≤ M * (net W).mass e * (#(carrier e f).support:ℝ)^j) :
    ∑ f ∈ successors e, F f ≤ M * charge r j e := by
  let G := fun u : Rises W => ∑ y ∈ Sweep.square (root e) r,
    if u ∈ Edge.through e.lo y then M * (net W).mass e * (#u.support:ℝ)^j else 0
  have hn (u : Rises W) (y : Lattice) : 0 ≤
      if u ∈ Edge.through e.lo y then M * (net W).mass e * (#u.support:ℝ)^j else 0 :=
    ite_nonneg (mul_nonneg (mul_nonneg hM (mass_nn _)) (by positivity)) le_rfl
  have hg (u) : 0 ≤ G u := sum_nonneg fun y _ => hn u y
  have ht : ∑ u, G u = M * charge r j e := by
    unfold G
    rw [sum_comm]
    simp only [← sum_filter]
    simp only [charge,Charges.reach,filter_mem_eq_inter,univ_inter,mul_sum,mul_assoc]
  rw [← ht]
  refine sum_charge (carrier e) (fun _ _ => mem_univ _) (fun _ h _ k => inject h k)
    (fun f h => ?_) (fun _ _ => hg _)
  by_cases hz : F f = 0
  · rw [hz]
    exact hg _
  obtain ⟨⟨y,hy,hp⟩,hle⟩ := hf f h hz
  apply le_trans _ (single_le_sum (fun i _ => hn _ i) hp)
  have hc : carries (carrier e f) e f := Or.inl (transported h)
  rwa [ite_eq_left (Edge.mem_through.mpr ⟨hc.incident,hy⟩)]

end AlternatingHeight.Point.Cell.Far
