module

public import ASMCLT.Heat.ResolventLocal

@[expose] public section

/-! The support-change count from the upper endpoint of a lifted label. -/

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge.LinkCount

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)

variable {R : Rank (Board S W)} {e f : Edge (Board S W)} {i : Diagram (Board S W)}

theorem upper_cluster (hp : p ∈ e.support) (hA : 0 < A) :
    neighbors e ⊆ cluster e.lo p (budget A e.hi.val p) ∪
      cluster e.hi p (budget A e.hi.val p) := by
  have he : e ∈ cluster e.hi p 1 :=
    mem_cluster.mpr ⟨Or.inr rfl,p,hp,by simp [Sweep.mem_square]⟩
  intro f hf
  obtain ⟨hi,hn⟩ := (mem_filter.mp hf).2
  rcases hi with hi | hi
  · exact mem_union_left _ (by simpa using next_cluster he hA one_pos hn hi)
  exact mem_union_right _ (by simpa using next_cluster he hA one_pos hn hi)

theorem upper_neighbors (hp : p ∈ e.support) (hA : 0 < A) :
    (#(neighbors e):ℝ) ≤ 2*load A e.hi.val p := by
  have hx : Close e.hi e.lo :=
    Incident.close (e := e) (Or.inr rfl) (Or.inl rfl)
  have h₁ : 1 ≤ budget A e.hi.val p := le_trans (by decide) (budget_lower hA _ _)
  have h₂ := le_self_pow₀ h₁ (by decide : 2 ≠ 0)
  apply (Nat.cast_le.mpr ((card_le_card (upper_cluster hp hA)).trans (card_union_le _ _))).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add (hx.card_load hA h₁ h₂) ((Close.refl _).card_load hA h₁ h₂)

theorem upper_terms (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A) :
    ∑ i, term R e i ≤ 192 * load A e.hi.val p * R.graph.len e ^ 2 := by
  let J := (neighbors e).biUnion (diagrams e)
  have hs (i) (hn : term R e i ≠ 0) : i ∈ J := by
    obtain ⟨f,hf,hu⟩ := near_of_term hn
    exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hj : #J ≤ #(neighbors e) * 3 :=
    card_biUnion_le.trans ((sum_le_sum fun f _ => card_diagrams e f).trans_eq
      (by rw [sum_const,smul_eq_mul]))
  have hc : (#J:ℝ) ≤ 2 * load A e.hi.val p * 3 := by
    refine le_trans (b := (#(neighbors e):ℝ)*3) (by exact_mod_cast hj) ?_
    exact mul_le_mul_of_nonneg_right (upper_neighbors hp hA) (by norm_num)
  rw [← sum_subset (subset_univ J) (fun i _ hn => Classical.byContradiction fun h => hn (hs i h))]
  apply (sum_le_sum (fun i _ => term_bound h e i)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

theorem upper_div (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A)
    {x : V} (hx : Close e.hi x) :
    |R.graph.div (same e) x| ≤ 4 * load A e.hi.val p := by
  let T := cluster x p 1
  have ht : (#T:ℝ) ≤ load A e.hi.val p :=
    hx.card_load hA one_pos (one_le_pow₀ (le_trans (by decide) (budget_lower hA _ _)))
  have hz (f : E) (_ : f ∈ (univ : Finset E)) (hf : f ∉ T) :
      R.graph.inc x f * same e f = 0 := by
    by_cases hi : R.graph.inc x f = 0
    · rw [hi,zero_mul]
    have hs : f.support ≠ e.support := by
      intro hh
      apply hf
      exact mem_cluster.mpr ⟨inc_incident hi,p,hh.symm ▸ hp,by simp [Sweep.mem_square]⟩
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

theorem upper_base (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A) :
    R.graph.Mmul R.z R.coeff (same e) e - R.graph.kappa R.z R.coeff e ≤
      64 * load A e.hi.val p + 192 * load A e.hi.val p * R.graph.len e ^ 2 := by
  have hx : Close e.hi e.lo := Incident.close (e := e) (Or.inr rfl) (Or.inl rfl)
  have hl : (#e.support:ℝ) ≤ load A e.hi.val p := by
    have h₁ : (1:ℝ) ≤ budget A e.hi.val p := by
      exact_mod_cast (show 1 ≤ budget A e.hi.val p from le_trans (by decide) (budget_lower hA _ _))
    exact le_trans (Nat.cast_le.mpr (length_le_budget hA
      (mem_through.mpr ⟨Or.inr rfl,hp⟩))) (le_self_pow₀ h₁ (by decide))
  have hb := abs_le.mp (upper_div h hp hA hx)
  have hh := abs_le.mp (upper_div h hp hA (Close.refl _))
  have hw := abs_le.mp (h.wall e)
  have he : R.graph.div (same e) e.hi - R.graph.div (same e) e.lo - R.graph.unitJump e ≤
      16 * load A e.hi.val p := by linarith only [hh.2,hb.1,hw.1,hl]
  have hm := mul_le_mul_of_nonneg_left he (R.graph.mult_pos e).le
  have hm' := mul_le_mul_of_nonneg_right (h.mult e)
    (show 0 ≤ 16 * load A e.hi.val p by unfold load; positivity)
  rw [Network.Mmul_eq,R.kappa_val _ _ R.curl,← R.unitJump_eq]
  have ha : (∑ x, R.graph.inc x e * R.graph.div (same e) x) =
      R.graph.mult e * (R.graph.div (same e) e.hi - R.graph.div (same e) e.lo) := by
    simp only [Network.inc,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
    exact (mul_sub ..).symm
  rw [ha]
  change _ + (∑ i, term R e i) - R.graph.mult e * R.graph.unitJump e ≤ _
  linarith only [hm,hm',upper_terms h hp hA]

end AlternatingHeight.Heat.Edge.LinkCount

namespace AlternatingHeight.Heat.Edge

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}
local notation "E" => Edge (Board S W)
variable {R : Rank (Board S W)} {e : Edge (Board S W)}

theorem LocalRule.upper_mass (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support) :
    (∑ f : E, if f.support = e.support then (0:ℝ) else R.graph.link R.z R.coeff e f) ≤
      512 * (budget A e.hi.val p:ℝ)^36 := by
  rw [LinkCount.link_sum]
  apply (LinkCount.upper_base h hp hA).trans
  have hl : R.graph.len e ≤ (budget A e.hi.val p:ℝ) := by
    rw [h.len]
    exact Nat.cast_le.mpr (length_le_budget hA (mem_through.mpr ⟨Or.inr rfl,hp⟩))
  have h₁ : (1:ℝ) ≤ budget A e.hi.val p := by
    exact_mod_cast (show 1 ≤ budget A e.hi.val p from le_trans (by decide) (budget_lower hA _ _))
  have h₂ : R.graph.len e ≤ load A e.hi.val p := hl.trans (le_self_pow₀ h₁ (by decide))
  have h₃ : 1 ≤ load A e.hi.val p := one_le_pow₀ h₁
  have h₄ := le_self_pow₀ h₃ (by decide : 3 ≠ 0)
  rw [show (budget A e.hi.val p:ℝ)^36 = load A e.hi.val p ^ 3 by rw [load,← pow_mul]]
  linarith only [h₄, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R.graph.len_pos e).le h₂ 2)
    (show 0 ≤ load A e.hi.val p by unfold load; positivity),
    show 0 ≤ load A e.hi.val p ^ 3 by unfold load; positivity]

end AlternatingHeight.Heat.Edge
