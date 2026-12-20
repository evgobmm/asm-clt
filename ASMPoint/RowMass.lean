module

public import ASMPoint.LocalBond

/-! Remove precisely the commuting-square links from each row. The remaining
conductance has moments of every order, even for moves with the same support.
This adapts the support-indicator estimate in Heat.ResolventLocal. -/

@[expose] public section
noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Heat.Edge

variable {n A : ℕ} {W : ASM n} {p : Lattice}
local notation "V" => States W
local notation "E" => Rises W
variable {R : Rank (States W)} {e f g k : Rises W} {i : Diagram (States W)}

namespace LocalBond
theorem same_div (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A)
    {x : V} (hx : Edge.Close e.lo x) :
    |R.graph.div (same e) x| ≤ 4 * load A e.lo.val p := by
  let T := cluster x p 1
  have ht : (#T:ℝ) ≤ load A e.lo.val p :=
    hx.card_load hA one_pos (one_le_pow₀ (le_trans (by decide) (budget_lower hA _ _)))
  have hz (f : E) (_ : f ∈ (univ : Finset E)) (hf : f ∉ T) :
      R.graph.inc x f * same e f = 0 := by
    by_cases hi : R.graph.inc x f = 0
    · rw [hi,zero_mul]
    have hs : ¬atHome e f := by
      intro hh
      apply hf
      exact mem_cluster.mpr ⟨inc_incident hi,p,by rw [same_mem hh]; exact hp,by simp [Sweep.mem_square]⟩
    simp [same,hs]
  rw [Network.div,← sum_subset (subset_univ T) hz]
  apply (abs_sum_le_sum_abs _ _).trans
  have ha (f : E) (_ : f ∈ T) : |R.graph.inc x f * same e f| ≤ 4 := by
    unfold same
    split
    · simpa using h.inc x f
    norm_num
  apply (sum_le_sum ha).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem link_sum (R : Rank V) (e : E) :
    (∑ f : E, if atHome e f then (0:ℝ) else R.graph.link R.z R.coeff e f) =
      R.graph.Mmul R.z R.coeff (same e) e - R.graph.kappa R.z R.coeff e := by
  rw [R.graph.Mmul_link,same_self e,mul_one,add_sub_cancel_left]
  refine sum_congr rfl fun f _ => ?_
  unfold same
  split <;> simp

theorem base (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A) :
    R.graph.Mmul R.z R.coeff (same e) e - R.graph.kappa R.z R.coeff e ≤
      64 * load A e.lo.val p + 192 * load A e.lo.val p * R.graph.len e ^ 2 := by
  have hx : Edge.Close e.lo e.hi := Incident.close (e := e) (Or.inl rfl) (Or.inr rfl)
  have hl : (#e.support:ℝ) ≤ load A e.lo.val p := by
    have h₁ : (1:ℝ) ≤ Edge.budget A e.lo.val p := by
      exact_mod_cast (show 1 ≤ Edge.budget A e.lo.val p from le_trans (by decide) (budget_lower hA _ _))
    exact le_trans (Nat.cast_le.mpr (length_le_budget hA
      (mem_through.mpr ⟨Or.inl rfl,hp⟩))) (le_self_pow₀ h₁ (by decide))
  have hh := abs_le.mp (same_div h hp hA hx)
  have hb := abs_le.mp (same_div h hp hA (Edge.Close.refl _))
  have hw := abs_le.mp (h.wall e)
  have he : R.graph.div (same e) e.hi - R.graph.div (same e) e.lo - R.graph.unitJump e ≤
      16 * load A e.lo.val p := by linarith only [hh.2,hb.1,hw.1,hl]
  have hm := mul_le_mul_of_nonneg_left he (R.graph.mult_pos e).le
  have hm' := mul_le_mul_of_nonneg_right (h.mult e)
    (show 0 ≤ 16 * load A e.lo.val p by unfold load; positivity)
  rw [Network.Mmul_eq,R.kappa_val _ _ R.curl,← R.unitJump_eq]
  have ha : (∑ x, R.graph.inc x e * R.graph.div (same e) x) =
      R.graph.mult e * (R.graph.div (same e) e.hi - R.graph.div (same e) e.lo) := by
    simp only [Network.inc,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
    exact (mul_sub ..).symm
  rw [ha]
  change _ + (∑ i, term R e i) - R.graph.mult e * R.graph.unitJump e ≤ _
  linarith only [hm,hm',terms h hp hA]

theorem link_mass (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support) :
    (∑ f : E, if atHome e f then (0:ℝ) else R.graph.link R.z R.coeff e f) ≤
      512 * (Edge.budget A e.lo.val p:ℝ)^36 := by
  rw [link_sum]
  apply (base h hp hA).trans
  have hl : R.graph.len e ≤ (Edge.budget A e.lo.val p:ℝ) := by
    rw [h.len]
    exact Nat.cast_le.mpr (length_le_budget hA (mem_through.mpr ⟨Or.inl rfl,hp⟩))
  have h₁ : (1:ℝ) ≤ Edge.budget A e.lo.val p := by
    exact_mod_cast (show 1 ≤ Edge.budget A e.lo.val p from le_trans (by decide) (budget_lower hA _ _))
  have h₂ : R.graph.len e ≤ load A e.lo.val p := hl.trans (le_self_pow₀ h₁ (by decide))
  have h₃ : 1 ≤ load A e.lo.val p := one_le_pow₀ h₁
  have h₄ := le_self_pow₀ h₃ (by decide : 3 ≠ 0)
  rw [show (Edge.budget A e.lo.val p:ℝ)^36 = load A e.lo.val p ^ 3 by rw [load,← pow_mul]]
  linarith only [h₄, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R.graph.len_pos e).le h₂ 2)
    (show 0 ≤ load A e.lo.val p by unfold load; positivity),
    show 0 ≤ load A e.lo.val p ^ 3 by unfold load; positivity]

end LocalBond
end AlternatingHeight.Point.Cell
