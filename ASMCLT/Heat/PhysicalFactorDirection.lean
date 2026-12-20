module

public import ASMCLT.Heat.PhysicalMatrixSeparate

@[expose] public section

noncomputable section
/-! Four-rule density moments from single-site straight-run probabilities. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S T : Finset Lattice} {W : ASM n} {b c A K : ℝ}

local notation "Mark" => Edge (Board S W)

theorem Edge.sum_through (x : Board S W) (T : Finset Lattice) :
    (∑ e : Mark, if e.lo = x ∨ e.hi = x then (#(e.support ∩ T):ℝ) else 0) =
      ∑ p ∈ T, (#(Edge.through x p) : ℝ) := by
  have hs (p : Lattice) : (#(Edge.through x p) : ℝ) =
      ∑ e : Mark, if (e.lo = x ∨ e.hi = x) ∧ p ∈ e.support then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : e.lo = x ∨ e.hi = x
  · simp only [h,ite_true,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext p
    simp [and_comm]
  simp [h]

namespace Rank

variable (R : Rank (Board S W)) {U : Edge (Board S W) → ℝ}

theorem read_through (x : Board S W)
    (h : ∀ e, R.graph.mass e * U e ≤ 2 * A * #(e.support ∩ T)) :
    R.graph.read U x ≤ A * ∑ p ∈ T, (#(Edge.through x p):ℝ) := by
  rw [← Edge.sum_through,mul_sum]
  unfold Network.read
  apply sum_le_sum
  intro e _
  have he := h e
  change ((if e.lo = x then R.graph.mass e else 0) +
    (if e.hi = x then R.graph.mass e else 0)) * U e / 2 ≤ _
  have hne := e.lt.ne
  by_cases h1 : e.lo = x
  · subst x
    simp [hne.symm]
    linarith only [he]
  by_cases h2 : e.hi = x
  · simp [h1,h2]
    linarith only [he]
  simp [h1,h2]

private theorem read_nonneg (x : Board S W) (hu : 0 ≤ U) : 0 ≤ R.graph.read U x := by
  apply sum_nonneg
  intro e _
  have hm := R.graph.mass_pos e
  exact div_nonneg (mul_nonneg (add_nonneg (by split <;> positivity)
    (by split <;> positivity)) (hu e)) (by norm_num)

theorem read_sq (x : Board S W) (hu : 0 ≤ U)
    (h : ∀ e, R.graph.mass e * U e ≤ 2 * A * #(e.support ∩ T)) :
    R.graph.read U x ^ 2 ≤ A^2 * (T.card * (64 * ∑ p ∈ T, Edge.runMoment S x.val p)) := by
  apply (pow_le_pow_left₀ (R.read_nonneg x hu) (R.read_through x h) 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hc : (∑ p ∈ T, (#(Edge.through x p):ℝ))^2 ≤
      (∑ _p ∈ T, (1:ℝ)) * (∑ p ∈ T, (#(Edge.through x p):ℝ)^2) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => le_of_eq (one_mul _).symm)
  rw [sum_const,nsmul_eq_mul,mul_one] at hc
  apply hc.trans
  conv_rhs => rhs; rw [mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => Edge.through_sq x p) (Nat.cast_nonneg _)

theorem read_second (hc : 0 ≤ c) (hu : 0 ≤ U)
    (h : ∀ e, R.graph.mass e * U e ≤ 2 * A * #(e.support ∩ T))
    (ht : ∀ p ∈ T, ∑ x : Board S W, c * Edge.runMoment S x.val p ≤ K) :
    (∑ x, c * (b⁻¹ * R.graph.read U x)^2) ≤ 64 * (A * T.card / b)^2 * K := by
  let D := (b⁻¹)^2 * A^2 * T.card * 64
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 (x : Board S W) : c * (b⁻¹ * R.graph.read U x)^2 ≤
      D * ∑ p ∈ T, c * Edge.runMoment S x.val p := by
    rw [mul_pow,← mul_sum]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (R.read_sq x hu h) (sq_nonneg b⁻¹)) hc).trans_eq
    unfold D
    ring
  apply (sum_le_sum (fun x _ => h1 x)).trans
  rw [← mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum ht) hd).trans_eq
  rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  unfold D
  ring

end Rank
end AlternatingHeight.Heat

end

noncomputable section
/-! Transfer the local bound to the original run sum, whose cutoff
is the number of free sites. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Sweep

variable {n A l k : ℕ} {S : Finset Lattice} {W : ASM n} {M : ASM n}
  {p : Lattice} {c C : ℝ}

theorem RawRun.shorten (h : RawRun M p k) (hl : 0 < l) (hk : l ≤ k) : RawRun M p l := by
  obtain ⟨q,d,hd,hp,he⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hp
  let j := min i (k-l)
  have hj : j ≤ i := min_le_left _ _
  have hj' : j ≤ k-l := min_le_right _ _
  have hl' : i < j+l := by unfold j; omega
  refine ⟨q+j • d,d,hd,mem_segment.mpr ⟨i-j,by omega,?_⟩,?_⟩
  · rw [add_assoc,← add_nsmul,Nat.add_sub_of_le hj]
  intro a ha
  rw [add_assoc,← add_nsmul,he _ (by omega),he j (by omega),Nat.cast_add,add_assoc]

private theorem capped (hA : 0 < A) (h : RawRun M p k) (hk : k ≤ (n+1)^2) :
    k ≤ budget A M p ^ 2 := by
  have hs : spanAt A M p + 1 ≤ budget A M p := by
    unfold budget
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hi : min k (2*n) ≤ spanAt A M p := by
    by_cases hl : 0 < min k (2*n)
    · have hs (r) : p ∈ Sweep.square p r := by simp [mem_square]
      exact le_span (hs _) (hs _) (min_le_right ..)
        (h.shorten hl (min_le_left ..))
    omega
  by_cases hu : k ≤ 2*n
  · have h₁ : 1 ≤ budget A M p := by omega
    exact (show k ≤ budget A M p by omega).trans (le_self_pow₀ h₁ (by decide : 2 ≠ 0))
  exact hk.trans (Nat.pow_le_pow_left (by omega) _)

theorem runMoment_le (M : ASM n) (p : Lattice) (hA : 0 < A) (hS : S.card ≤ (n+1)^2) :
    runMoment S M p ≤ (budget A M p:ℝ)^10 := by
  let D := budget A M p ^ 2
  have hs : (Icc 1 S.card).filter (fun k => RawRun M p k) ⊆ Icc 1 D := by
    intro k hk
    obtain ⟨hi,h⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,capped hA h ((mem_Icc.mp hi).2.trans hS)⟩
  rw [runMoment,← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  refine (sum_le_sum (s := Icc 1 D) (fun k hk => pow_le_pow_left₀ (Nat.cast_nonneg k)
    (Nat.cast_le.mpr (mem_Icc.mp hk).2) 4)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  unfold D
  push_cast
  ring

theorem RunTail.runMoment_mean (h : RunTail S W p A C c) (hS : S.card ≤ (n+1)^2) :
    (𝔼 x : Board S W, runMoment S x.val p) ≤ budgetCost A 10 C c :=
  (expect_le_expect fun x _ => runMoment_le x.val p h.margin hS).trans (h.moment _)

theorem RunTail.density_input (h : RunTail S W p A C c) (hS : S.card ≤ (n+1)^2) :
    ∑ x : Board S W, (Fintype.card (Board S W) : ℝ)⁻¹ * runMoment S x.val p ≤
      budgetCost A 10 C c := by
  simpa only [expect_eq_sum_div_card,card_univ,div_eq_inv_mul,mul_sum] using h.runMoment_mean hS

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! A uniform density estimate for families of spatial tests. The constant
depends only on a region with run tails and the pointwise sum of squares. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat
open Moves Network

variable {I : Type*} [Fintype I] {n : ℕ} {S T : Finset Lattice} {W : ASM n}
  {R : Rank (Board S W)} {B : ℝ} {f : I → Lattice → ℝ}

theorem Edge.LocalRule.squares (h : Edge.LocalRule R) (e : Edge (Board S W))
    (hf : ∀ p ∈ sites n, ∑ i, f i p ^ 2 ≤ if p ∈ T then B else 0) :
    R.graph.mass e * ∑ i, (R.graph.d (Board.linear (f i)) e)^2 ≤
      2*(2*B)*#(e.support ∩ T) := by
  have hl : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
  have aux (i : I) : R.graph.len e * (R.graph.d (Board.linear (f i)) e)^2 ≤
      ∑ p ∈ e.support, f i p ^ 2 := by
    rw [h.len,h.avg_eq,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := e.support) (f := f i))
      hl.le).trans_eq (by ring)
  have he : R.graph.len e * ∑ i, (R.graph.d (Board.linear (f i)) e)^2 ≤
      #(e.support ∩ T) * B := by
    rw [mul_sum]
    apply (sum_le_sum fun i _ => aux i).trans
    rw [sum_comm]
    apply (sum_le_sum fun p hp => hf p (e.support_site hp)).trans_eq
    rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter]
  rw [Network.mass,mul_assoc]
  have hn := R.graph.len_pos e
  exact (mul_le_mul (h.mult e) he (by positivity) (by norm_num)).trans_eq (by ring)

def densitySum (R : Rank (Board S W)) (f : I → Lattice → ℝ) :=
  ∑ i, let v := R.graph.density ((n:ℝ)^2) (R.graph.d (Board.linear (f i)))
       pair (fun _ => (Fintype.card (Board S W) : ℝ)⁻¹) v v

theorem Edge.LocalRule.density_sum {A : ℕ} {C c : ℝ}
    (h : Edge.LocalRule R) (hn : 0 < n) (hS : S.card ≤ (n+1)^2) (hT : T ⊆ sites n)
    (hr : ∀ p ∈ T, Edge.RunTail S W p A C c)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : ∀ p ∈ sites n, ∑ i, f i p ^ 2 ≤ if p ∈ T then B else 0) :
    densitySum R f ≤ 64*(2*B)^2 * Edge.budgetCost A 10 C c := by
  let g i := R.graph.d (Board.linear (f i))
  let U e := ∑ i, g i e ^ 2
  apply (R.graph.density_family (g := g) (U := U)
    (by positivity) (by positivity) (fun _ => le_rfl)).trans
  apply (R.read_second (by positivity) (fun e => sum_nonneg fun i _ => sq_nonneg _)
    (fun e => h.squares e hf) (fun p hp => (hr p hp).density_input hS)).trans
  have hK := Edge.budgetCost_nonneg A 10 hC c
  have ht := (Nat.cast_le.mpr (card_le_card hT)).trans (Outer.card_sites_le n)
  gcongr
  rw [div_le_iff₀ (by positivity)]
  gcongr

theorem HasRuns.density {U : Set Plane} (h : HasRuns U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ R : Rank (Board (sites n) W),
      Edge.LocalRule R → ∀ (I : Type) [Fintype I] (f : I → Lattice → ℝ) (B : ℝ), 0 ≤ B →
      (∀ p, ∑ i, f i p ^ 2 ≤ B) →
      (∀ i p, meshPoint n p ∉ U → f i p = 0) → densitySum R f ≤ K * B^2 := by
  obtain ⟨A,C,c,_,hC,_,he⟩ := h
  have hK := Edge.budgetCost_nonneg A 10 hC.le c
  refine ⟨256 * Edge.budgetCost A 10 C c,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro W R hR I _ f B hB hb hs
  let T := (sites n).filter (fun p => meshPoint n p ∈ U)
  have ht (p) (hp : p ∈ T) := hn p (mem_filter.mp hp).2 W
  have hS : (sites n).card ≤ (n+1)^2 := by
    have : (sites n).card ≤ n^2 := by exact_mod_cast Outer.card_sites_le n
    exact this.trans (Nat.pow_le_pow_left (by omega) _)
  refine (hR.density_sum hn' hS (filter_subset _ _) ht hC.le hB ?_).trans_eq (by ring)
  intro p hp
  split
  · exact hb p
  next h =>
    have hu : meshPoint n p ∉ U := fun hu => h (mem_filter.mpr ⟨hp,hu⟩)
    simp [fun i => hs i p hu]

end AlternatingHeight.Heat

end

noncomputable section
/-! Logarithmic cutoffs around overlapping pairs of hats. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SquareHats
open MeshCut Edge

variable {N m : ℕ} {K D : Set Plane}

private abbrev Offset := ↥(Sweep.square 0 4)

private def offset (p : ↥(neighbors N K)) : Offset :=
  ⟨p.val.2.val - p.val.1.val, by
    have h := (mem_neighbors _ _).mp p.property
    simpa only [Sweep.mem_square,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,
      sub_zero] using h⟩

private theorem offsets : (Fintype.card Offset : ℝ) = 81 := by
  rw [Fintype.card_coe,Triangle.card_square]
  norm_num

private theorem offset_inj :
    Function.Injective (fun p : ↥(neighbors N K) => (p.val.1.val,offset p)) := by
  intro p q h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  have he := congrArg Subtype.val hb
  change p.val.2.val - p.val.1.val = q.val.2.val - q.val.1.val at he
  rw [ha] at he
  exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext (sub_left_inj.mp he)))

private theorem offset_inj' :
    Function.Injective (fun p : ↥(neighbors N K) => (p.val.2,offset p)) := by
  intro p q h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  have he := congrArg Subtype.val hb
  change p.val.2.val - p.val.1.val = q.val.2.val - q.val.1.val at he
  rw [ha] at he
  exact Subtype.ext (Prod.ext (Subtype.ext (sub_right_inj.mp he)) ha)

theorem pair_hats (hN : 0 < N) (K : Set Plane) (x : Plane) :
    (∑ p : ↥(neighbors N K), (hat N p.val.2.val x)^2) ≤ 81 := by
  refine le_trans (b := ∑ p : Grid N K × Offset, (hat N p.1.val x)^2) ?_ ?_
  · apply sum_le_sum_of_injOn (fun p => (p.val.2,offset p))
    · exact offset_inj'.injOn
    · exact fun _ _ => mem_univ _
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
  rw [← univ_product_univ,sum_product]
  simp only [sum_const,card_univ,nsmul_eq_mul,offsets,← mul_sum]
  have ht : (∑ i : Grid N K, (hat N i.val x)^2) ≤ 1 := by
    exact (Finset.sum_attach (meshRegion N K) (fun i => (hat N i x)^2)).trans_le (hat_sq hN)
  exact mul_le_of_le_one_right (by norm_num) ht

private theorem pair_growth (hN : 0 < N) (K : Set Plane) (x : Plane) :
    Growth (step N ^ 2) (6*step N) (81*81)
      (fun p : ↥(neighbors N K) => dist x (node p.val.1)) := by
  have h : 0 < step N := by unfold step; positivity
  rw [← offsets]
  apply grid_growth (fun p => p.val.1.val) offset offset_inj (x := x.1) (y := x.2)
    h (by linarith)
  intro i
  rw [dist_comm x,Prod.dist_eq]
  simp only [node,meshPoint,mul_one_div,step,Real.dist_eq]
  exact ⟨le_max_left _ _,le_max_right _ _⟩

def mask (m : ℕ) (p : ↥(neighbors N K)) (x : Plane) : ℝ :=
  cutoff m (6*step N) (dist x (node p.val.1))

theorem mask_mass (hm : 0 < m) (hN : 0 < N) (K : Set Plane) (x : Plane) :
    step N ^ 2 * ∑ p : ↥(neighbors N K), mask m p x ^ 2 ≤
      (81*81)*(2^m*(6*step N))^2 :=
  MeshCut.mass (sq_nonneg _) (by unfold step; positivity) (pair_growth hN K x) hm

theorem mask_energy (hm : 0 < m) (hN : 0 < N) {ρ : ℝ}
    (hKD : ∀ x ∈ K, ∀ y, dist y x ≤ ρ → y ∈ D)
    (hρ : 2^m*(6*step N) ≤ ρ) (x y : Plane) :
    step N ^ 2 * ∑ p : ↥(neighbors N K), (mask m p x - mask m p y)^2 ≤
      (6*(81*81)/m) * (if x ∈ D ∨ y ∈ D then dist x y ^ 2 else 0) := by
  have hv := grad_local (sq_nonneg _) (by unfold step; positivity) (pair_growth hN K x)
    (pair_growth hN K y) (fun _ => abs_dist_sub_le _ _ _) hm (x ∈ D ∨ y ∈ D) (by
    intro i hi
    exact hi.imp (fun h => hKD _ (node_mem _) _ (h.le.trans hρ))
      (fun h => hKD _ (node_mem _) _ (h.le.trans hρ)))
  unfold mask
  by_cases hd : x ∈ D ∨ y ∈ D <;> simpa only [hd, ite_true, ite_false] using hv

end AlternatingHeight.Heat.SquareHats

end

noncomputable section
/-! Divergence and incidence budgets for the physical mesh. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network SquareHats

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε B M ρ : ℝ} {K D : Set Plane} {m N : ℕ}
    {q : ∀ n, Edge (Board (sites n) (W n)) → ℝ}

def screens (W : ∀ n, ASM n) (m : ℕ) (p : ↥(neighbors N K))
    (n : ℕ) (e : Edge (Board (sites n) (W n))) := mask m p e.sitePoint

def screenCost (B M : ℝ) (m N : ℕ) : ℝ :=
  2 * ((81*81)*(2^m*(6*SquareHats.step N))^2*B + (6*(81*81)/(m:ℝ))*M)

theorem div_budget (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hq : ∀ᶠ n in l, pair (scaledMass (R n)) (q n) (operator (R n) (q n)) ≤ B)
    (hs : SpreadBound l (fun n => scaledLink (R n)) (fun _ => jumpSq D) q M)
    (hKD : ∀ x ∈ K, ∀ y, dist y x ≤ ρ → y ∈ D)
    (hm : 0 < m) (hN : 0 < N) (hρ : 2^m*(6*SquareHats.step N) ≤ ρ) :
    DivBudget l (fun n => (R n).graph) (scale W) q
      (screens (N := N) (K := K) W m) (SquareHats.step N ^ 2) (screenCost B M m N) := by
  refine divBudget_of_spread (b := diffusive) (A := fun n => operator (R n))
    (k := fun n => scaledKill (R n)) ?_ ?_ hq (sq_nonneg _) (by positivity)
    (by positivity) ?_ ?_ hs
  · filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with n hn hn'
    exact hn.links hn'
  · filter_upwards [diffusion_pos hl,scale_pos W] with n hn hp
    exact (R n).graph.scaled_div (R n).z (R n).coeff hn hp (fun i => ((R n).coeff_pos i).le)
  · exact Eventually.of_forall fun _ e => mask_mass hm hN K e.sitePoint
  · exact Eventually.of_forall fun _ e f => mask_energy hm hN hKD hρ e.sitePoint f.sitePoint

theorem hat_mem (hKD : ∀ x ∈ K, ∀ y, dist y x ≤ ρ → y ∈ D)
    (hN : 0 < N) (hρ : SquareHats.step N ≤ ρ) (i : Grid N K) (y : Plane) (hy : SquareHats.hat N i.val y ≠ 0) :
    y ∈ D :=
  hKD _ (node_mem i) y ((hat_loc hN hy).trans hρ)

theorem density_budget (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hD : HasRuns D) (hKD : ∀ x ∈ K, ∀ y, dist y x ≤ ρ → y ∈ D) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ N : ℕ, 0 < N → SquareHats.step N ≤ ρ →
      DensityBudget l (fun n => (R n).graph) diffusive (scale W)
        (fun p : ↥(neighbors N K) => hats R N K p.val.2) (SquareHats.step N ^ 2) (SquareHats.step N ^ 2 * J) := by
  obtain ⟨J,hJ,hj⟩ := hD.density
  refine ⟨J*81^2,by positivity,?_⟩
  intro N hN hρ
  filter_upwards [h,hj.filter_mono hl] with n hn hd
  exact mul_le_mul_of_nonneg_left
    (hd (W n) (R n) hn.toLocalRule ↥(neighbors N K)
      (fun i p => SquareHats.hat N i.val.2.val (meshPoint n p)) 81 (by norm_num)
      (fun p => pair_hats hN K _) (fun i p hp => by
        by_contra hne
        exact hp (hat_mem hKD hN hρ _ _ hne))) (sq_nonneg _)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Fourth moments and length tails of the marked density for bounded
tests supported in a compact liquid patch. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network

variable {n A N : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
    {T : Finset Lattice} {φ : Plane → ℝ} {L C c : ℝ}

local notation "Mark" => Edge (Board (sites n) W)
local notation "β₀" => (n:ℝ)^2
local notation "m" => normalizer (sites n) W

private theorem read_le (h : LocalRule R) (x : Board (sites n) W)
    (hφ : ∀ x, |φ x| ≤ 1) (ht : ∀ p ∈ sites n, φ (meshPoint n p) ≠ 0 → p ∈ T) :
    R.graph.read (sampled R φ * sampled R φ) x ≤ 2 * ∑ p ∈ T, (#(through x p):ℝ) := by
  apply R.read_through
  intro e
  have hu := h.squares (T := T) (f := fun _ : Unit => φ ∘ meshPoint n)
    (B := 1) e (fun p hp => by
      simp only [Fintype.sum_unique,Function.comp_apply]
      split
      · simpa using sq_le_sq.mpr ((hφ (meshPoint n p)).trans (le_abs_self _))
      next hn =>
        have h₀ := not_ne_iff.mp (mt (ht p hp) hn)
        simp [h₀])
  simpa only [Fintype.sum_unique,mul_one,Pi.mul_apply,sampled,sq] using hu

private theorem sum_pow_four {I : Type} (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ (#s:ℝ)^3 * ∑ i ∈ s, f i^4 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_le_card_mul_sum_sq (s := s) (f := f)) 2
  have k := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i ^ 2)
  simp only [← pow_mul,show 2*2 = (4:ℕ) by norm_num] at k
  rw [← pow_mul,show 2*2 = (4:ℕ) by norm_num,mul_pow] at h
  exact h.trans ((mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans_eq (by ring))

theorem LocalRule.density_four (h : LocalRule R) (hn : 0 < n) (hs : T ⊆ sites n)
    (hr : ∀ p ∈ T, RunTail (sites n) W p A C c) (hC : 0 ≤ C)
    (hφ : ∀ x, |φ x| ≤ 1) (ht : ∀ p ∈ sites n, φ (meshPoint n p) ≠ 0 → p ∈ T) :
    (∑ x, m * R.graph.density β₀ (sampled R φ) x ^ 4) ≤
      2^4 * (8^4 * budgetCost A 8 C c) := by
  let D := 8^4 * budgetCost A 8 C c
  have hd : 0 ≤ D := mul_nonneg (by norm_num) (budgetCost_nonneg _ _ hC _)
  have hc (p) (hp : p ∈ T) : (𝔼 x : Board (sites n) W, (#(through x p):ℝ)^4) ≤ D := by
    simpa [D] using (hr p hp).through_moment 0 4
  have hh (x : Board (sites n) W) :
      R.graph.density β₀ (sampled R φ) x ^ 4 ≤
        (β₀⁻¹ * 2)^4 * ((#T:ℝ)^3 * ∑ p ∈ T, (#(through x p):ℝ)^4) := by
    refine (pow_le_pow_left₀ (R.graph.density_nonneg (by positivity) _ x)
      (mul_le_mul_of_nonneg_left (read_le h x hφ ht) (inv_nonneg.mpr (sq_nonneg (n:ℝ)))) 4).trans ?_
    rw [← mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_left (sum_pow_four T _) (by positivity)
  rw [← mul_sum,normalizer,← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card]
  refine (expect_le_expect fun x _ => hh x).trans ?_
  rw [← mul_expect,← mul_expect,expect_sum_comm]
  have he := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul] at he
  have hb := (Nat.cast_le.mpr (card_le_card hs)).trans (Outer.card_sites_le n)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)).trans ?_
  refine le_trans (b := (β₀⁻¹ * 2)^4 * (β₀^3 * (β₀ * D))) ?_ ?_
  · gcongr
  · change _ ≤ 2^4 * D
    exact le_of_eq (by field_simp)

theorem LocalRule.tail_le (h : LocalRule R) (hn : 0 < n) (hs : T ⊆ sites n)
    (hA : 0 < A) (hr : ∀ p ∈ T, RunTail (sites n) W p A C c) (hC : 0 ≤ C)
    (hφ : ∀ x, |φ x| ≤ 1) (ht : ∀ p ∈ sites n, φ (meshPoint n p) ≠ 0 → p ∈ T)
    (hL : 0 < L) :
    R.graph.tailCost m β₀ L (sampled R φ) ≤ 8 * budgetCost A 4 C c * (4/L) := by
  let u (e : Mark) := if R.graph.len e ≤ L then (0:ℝ)
    else R.graph.mass e * (sampled R φ e * sampled R φ e)
  have hw (e : Mark) (he : u e ≠ 0) :
      ∃ p ∈ e.support, p ∈ T ∧ u e ≤ 4/L * (budget A e.lo.val p:ℝ)^2 := by
    have hl : L < R.graph.len e := lt_of_not_ge fun hk => he (ite_eq_left hk)
    have hv : sampled R φ e ≠ 0 := fun hk => he (by simp [u,hk])
    obtain ⟨p,hp,hv⟩ : ∃ p ∈ e.support, φ (meshPoint n p) ≠ 0 := by
      by_contra! hbad
      apply hv
      rw [sampled,h.avg_eq,sum_eq_zero (f := φ ∘ meshPoint n) (fun p hp => hbad p hp),zero_div]
    refine ⟨p,hp,ht p (e.support_site hp) hv,?_⟩
    have hk := length_le_budget hA (mem_through.mpr ⟨Or.inl (Eq.refl e.lo),hp⟩)
    have hb : R.graph.len e ≤ (budget A e.lo.val p:ℝ) := by rw [h.len]; exact_mod_cast hk
    have hq : sampled R φ e * sampled R φ e ≤ 1 := by
      rw [← sq]
      simpa using sq_le_sq.mpr ((h.sample_abs hφ e).trans (le_abs_self _))
    unfold u
    rw [ite_eq_right hl.not_ge]
    refine (mul_le_of_le_one_right (R.graph.mass_pos e).le hq).trans ?_
    rw [Network.mass,div_mul_eq_mul_div,le_div_iff₀ hL,sq]
    rw [mul_assoc]
    exact mul_le_mul (h.mult e) (mul_le_mul hb (hl.le.trans hb) hL.le
      (Nat.cast_nonneg _)) (mul_nonneg (R.graph.len_pos e).le hL.le) (by norm_num)
  have h' := weighted_charge hA hr 2 (fun _ => 4/L) u (fun _ => by positivity) hw
  rw [sum_const,nsmul_eq_mul] at h'
  have hb := (Nat.cast_le.mpr (card_le_card hs)).trans (Outer.card_sites_le n)
  have he : R.graph.tailCost m β₀ L (sampled R φ) = m * (∑ e, u e) / β₀ := by
    rw [Network.tailCost,mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro e _
    simp only [Pi.smul_apply,smul_eq_mul,u]
    split <;> ring
  rw [he,div_le_iff₀ (by positivity)]
  have hd := budgetCost_nonneg A 4 hC c
  exact (h'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (show 0 ≤ 4/L by positivity))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hd))).trans_eq (by ring)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Moment estimates for the physical hats, uniformly in the width. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat
open Moves Network

section
variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {l : Filter ι} {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    {f : ∀ n, E n → ℝ} {H : ∀ n, V n → ℝ} {D C : ℝ}

theorem Network.MarkControl.mono (h : MarkControl l G b c f D) (hD : D ≤ C) :
    MarkControl l G b c f C :=
  ⟨h.second.mono fun _ ht => ht.trans hD,h.fourth.mono fun _ ht => ht.trans hD,
    h.incident.mono fun _ ht => ht.trans hD⟩

theorem Network.DirectionControl.mono (h : DirectionControl l G b c H f D) (hD : D ≤ C) :
    DirectionControl l G b c H f C :=
  ⟨h.bound.mono fun _ ht e => (ht e).trans hD,h.third.mono fun _ ht => ht.trans hD,
    h.tail,h.regular⟩

end

namespace Edge
variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε : ℝ} {K : Set Plane}

theorem mark_control (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ x : Plane, ∀ φ : Plane → ℝ,
      (∀ y, |φ y| ≤ 1) → (∀ y z, |φ y-φ z| ≤ 2*(N:ℝ)*dist y z) →
      (∀ y, φ y ≠ 0 → y ∈ K ∧ dist y x ≤ 1/(N:ℝ)) →
      MarkControl l (fun n => (R n).graph) diffusive (scale W) (labels R φ) C := by
  have hr := IsCompact_runs hk (fun _ hz => SmoothGrid.liquid_regular (hu hz))
  obtain ⟨D,hD,hm⟩ := hr.linear_moments hk (fun _ hz => (hu hz).1)
  obtain ⟨A,C,c,_,hC,_,hr'⟩ := hr
  let J := 2^4 * (8^4 * budgetCost A 8 C c)
  let B := max (max 1 J) (max (D*729) (1+D*729^2))
  refine ⟨B,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro N hN x φ hφ hf hz
  let T (n : ℕ) := (sites n).filter (fun p => φ (meshPoint n p) ≠ 0)
  have hs (n : ℕ) (p : Lattice) (hp : p ∈ T n) := hz _ (mem_filter.mp hp).2
  have hv : ∀ᶠ n in l,
      (𝔼 x : Board (sites n) (W n),
        (R n).graph.lap (Board.linear (φ ∘ meshPoint n)) x ^ 2) ≤ B ∧
      (𝔼 x : Board (sites n) (W n),
        (R n).graph.lap (Board.linear (φ ∘ meshPoint n)) x ^ 4) ≤ B := by
    filter_upwards [h,hm.filter_mono hl,(eventually_ge_atTop (2*N)).filter_mono hl] with n hn hn' h₂
    have hn₀ : 0 < n := by omega
    have h₁ : 2*(N:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h₂)
    have ht (p) (hp : p ∉ T n) : (φ ∘ meshPoint n) p = 0 := by
      by_contra hh
      exact hp (mem_filter.mpr ⟨mesh_open_site hn₀ (hu (hz _ hh).1).1,hh⟩)
    obtain ⟨a,b⟩ := hn' _ _ hn.toLocalRule (T n) (fun p hp => (hs n p hp).1)
      _ (by positivity) h₁ _ ht (fun p => hφ _) (sample_tax hn₀ hf)
    have h₃ := hat_count hN (show N ≤ n by omega) (fun p hp => (hs n p hp).2)
    have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
    exact ⟨a.trans ((mul_le_mul_of_nonneg_left h₃ hD).trans
      ((le_max_left _ _).trans (le_max_right _ _))),
      b.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ hD)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))⟩
  constructor
  · filter_upwards [hv] with n hn
    simpa only [pair,source,boardWeight,labels_apply,sampled,Network.lap,scale,normalizer,
      Fintype.expect_eq_sum_div_card,div_eq_inv_mul,sq,← mul_sum] using hn.1
  · filter_upwards [hv] with n hn
    simpa only [source,labels_apply,sampled,Network.lap,scale,normalizer,
      Fintype.expect_eq_sum_div_card,div_eq_inv_mul,← mul_sum] using hn.2
  filter_upwards [h,hr'.filter_mono hl,(eventually_gt_atTop 0).filter_mono hl] with n hn hn' h₀
  exact (hn.toLocalRule.density_four h₀ (filter_subset _ _)
    (fun p hp => hn' p (hs n p hp).1 (W n)) hC.le hφ
    (fun _ hp hv => mem_filter.mpr ⟨hp,hv⟩)).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end Edge

end AlternatingHeight.Heat

end

noncomputable section
/-! Uniform size of a pair of test labels from moment control. The same
control works for every compactly supported normalized Lipschitz test
by viewing it as a hat at mesh 1. -/

open ASM.Paper.Surface Filter Finset Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    {b c C : ℝ} {u v : E → ℝ}

def pairCost (C t : ℝ) := C * C * t^2 + C * (1+C) * t^4

private theorem size_scaled (hc : 0 ≤ c) (hC : 0 ≤ C) (hV : Fintype.card V * c = 1)
    (hu : pair (fun _ => c) (G.div u) (G.div u) ≤ C)
    (hv : pair (fun _ => c) (G.div v) (G.div v) ≤ C)
    (h₄ : ∑ x, c * G.div u x ^ 4 ≤ C)
    (hD : ∑ x, c * G.density b v x ^ 4 ≤ C) (a d : ℝ) :
    G.size b c (a • u) (d • v) ≤ pairCost C (a*d) := by
  have hh : pair (fun _ => c) (G.density b v) (G.density b v) ≤ 1+C := by
    have he : ∑ _ : V, c = 1 := by simpa using hV
    refine le_trans ?_ (add_le_add he.le hD)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    simpa only [mul_add,mul_one,sq] using (mul_le_mul_of_nonneg_left
      (show (G.density b v x)^2 ≤ 1 + (G.density b v x)^4 by
        nlinarith [sq_nonneg ((G.density b v x)^2-1)]) hc)
  have hs (a : ℝ) (u : E → ℝ) (x : V) : G.div (a • u) x = a * G.div u x := by
    simp only [div,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hd (x : V) : G.density b (d • v) x = d^2 * G.density b v x := by
    simp only [density,sample,read,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have he (a : ℝ) (u : E → ℝ) :
      pair (fun _ => c) (G.div (a • u)) (G.div (a • u)) =
        pair (fun _ => c) (G.div u) (G.div u) * a^2 := by
    rw [pair,pair,sum_mul]
    exact sum_congr rfl fun x _ => by rw [hs]; ring
  have hf : (∑ x, c * G.div (a • u) x ^ 4) = (∑ x, c * G.div u x ^ 4)*a^4 := by
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by rw [hs]; ring
  have hg : pair (fun _ => c) (G.density b (d • v)) (G.density b (d • v)) =
      pair (fun _ => c) (G.density b v) (G.density b v) * d^4 := by
    rw [pair,pair,sum_mul]
    exact sum_congr rfl fun x _ => by rw [hd]; ring
  unfold size pairCost
  dsimp only
  rw [he,he,hf,hg]
  refine le_trans (b := C*a^2 * (C*d^2) + C*a^4 * ((1+C)*d^4)) ?_ (le_of_eq (by ring))
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
    (mul_nonneg (pair_nonneg (fun _ => hc) _) (sq_nonneg _)) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right h₄ (by positivity))
      (mul_le_mul_of_nonneg_right hh (by positivity))
      (mul_nonneg (pair_nonneg (fun _ => hc) _) (by positivity)) (by positivity))

end Network

namespace Edge
open Moves
variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {δ a d : ℝ} {K : Set Plane} {f g : Plane → ℝ}

structure TestCap (K : Set Plane) (a : ℝ) (f : Plane → ℝ) : Prop where
  pos : 0 < a
  supp : ∀ x, f x ≠ 0 → x ∈ K
  bound : ∀ x, |f x| ≤ a
  lip : ∀ x y, |f x - f y| ≤ a * dist x y

theorem TestCap.sub (hf : TestCap K a f) (hg : TestCap K d g) : TestCap K (a+d) (f-g) := by
  refine ⟨add_pos hf.pos hg.pos,?_,fun x => (abs_sub _ _).trans
    (add_le_add (hf.bound x) (hg.bound x)),?_⟩
  · intro x hx
    by_contra h
    exact hx (by simp [show f x = 0 from by_contra fun hh => h (hf.supp _ hh),
      show g x = 0 from by_contra fun hh => h (hg.supp _ hh)])
  intro x y
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.lip x y) (hg.lip x y))

theorem size_test (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hk : IsCompact K) (hU : K ⊆ liquid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a d : ℝ⦄ ⦃f g⦄, TestCap K a f → TestCap K d g →
      ∀ᶠ n in l, (R n).graph.size (diffusive n) (scale W n) (labels R f n) (labels R g n) ≤
        Network.pairCost C (a*d) := by
  obtain ⟨C,hC,hc⟩ := mark_control hl h hk hU
  have hs {a : ℝ} {f : Plane → ℝ} (hf : TestCap K a f) :
      ∃ u, labels R f = a • u ∧
        Network.MarkControl l (fun n => (R n).graph) diffusive (scale W) u C := by
    refine ⟨labels R (a⁻¹ • f),?_,?_⟩
    · rw [← map_smul,smul_inv_smul₀ hf.pos.ne']
    apply hc 1 (by decide) 0
    · intro y
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hf.pos),inv_mul_le_iff₀ hf.pos,
        mul_one]
      exact hf.bound y
    · intro y z
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hf.pos),
        Nat.cast_one,mul_one]
      exact ((inv_mul_le_iff₀ hf.pos).mpr (hf.lip _ _)).trans
        (le_mul_of_one_le_left dist_nonneg (by norm_num))
    intro y hy
    have hy' : y ∈ K := hf.supp y (fun he => hy (by simp [he]))
    have hh := (hU hy').1
    refine ⟨hy',?_⟩
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,
      abs_of_pos hh.1.1,abs_of_pos hh.2.1,Nat.cast_one,div_one]
    exact max_le hh.1.2.le hh.2.2.le
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro a d f g hf hg
  obtain ⟨u,hu,hu'⟩ := hs hf
  obtain ⟨v,hv,hv'⟩ := hs hg
  rw [hu,hv]
  filter_upwards [scale_pos W,hu'.second,hv'.second,hu'.fourth,hv'.incident] with n hn h₁ h₂ h₃ h₄
  exact Network.size_scaled (R n).graph hn.le (zero_le_one.trans hC) (scale_one_mass W n)
    h₁ h₂ h₃ h₄ a d

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! Passing from fourth moments to directional estimates. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε C : ℝ} {K : Set Plane} {φ : Plane → ℝ}
    {H : ∀ n, Board (sites n) (W n) → ℝ}

theorem tight_marks (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hk : IsCompact K) (hu : K ⊆ liquid) (hφ : ∀ y, |φ y| ≤ 1)
    (hs : ∀ y, φ y ≠ 0 → y ∈ K) :
    TightMarks l (fun n => (R n).graph) diffusive (scale W) (labels R φ) := by
  obtain ⟨A,D,c,hA,hD,_,hr⟩ := IsCompact_runs hk (fun _ hz => SmoothGrid.liquid_regular (hu hz))
  intro η hη
  let L := 1 + (8*budgetCost A 4 D c*4)/η
  have hd := budgetCost_nonneg A 4 hD.le c
  have hL : 0 < L := by unfold L; positivity
  have hs' : 8*budgetCost A 4 D c*(4/L) < η := by
    rw [← mul_div_assoc,div_lt_iff₀ hL]
    unfold L
    rw [mul_add,mul_one,mul_div_cancel₀ _ hη.ne']
    exact lt_add_of_pos_left _ hη
  refine ⟨L,hL,?_⟩
  filter_upwards [h,hr.filter_mono hl,(eventually_gt_atTop 0).filter_mono hl] with n hn hn' hn₀
  let T := (sites n).filter fun p => meshPoint n p ∈ K
  exact (hn.toLocalRule.tail_le hn₀ (show T ⊆ sites n from filter_subset _ _) hA
    (fun p hp => hn' p (mem_filter.mp hp).2 (W n)) hD.le hφ
    (fun p hp hz => mem_filter.mpr ⟨hp,hs _ hz⟩) hL).trans hs'.le

theorem direction_control (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hk : IsCompact K) (hu : K ⊆ liquid) (hφ : ∀ y, |φ y| ≤ 1)
    (hs : ∀ y, φ y ≠ 0 → y ∈ K) (hc : 1 ≤ C)
    (hm : MarkControl l (fun n => (R n).graph) diffusive (scale W) (labels R φ) C)
    (hr : ∀ s, 0 < s → RegularDirection l (fun n => (R n).graph) diffusive (scale W)
      (labels R φ) (regularized (fun n => (R n).graph) diffusive H s)) :
    DirectionControl l (fun n => (R n).graph) diffusive (scale W) H (labels R φ) (C+1) := by
  refine ⟨?_,?_,tight_marks hl h hk hu hφ hs,hr⟩
  · filter_upwards [h] with n hn e
    exact (hn.toLocalRule.sample_abs hφ e).trans (by linarith)
  filter_upwards [hm.incident,scale_pos W (l := l),diffusion_pos hl] with n hn hS hN
  let d := (R n).graph.density (diffusive n) (labels R φ n)
  have hd (x) : scale W n * d x ^ 3 ≤ scale W n * d x ^ 4 + scale W n := by
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ hS.le
    rcases le_total (d x) 1 with h₀|h₀
    · have h₁ : d x ^ 3 ≤ 1 :=
        pow_le_one₀ ((R n).graph.density_nonneg hN _ _) h₀
      linarith only [h₁,show 0 ≤ d x ^ 4 by positivity]
    · exact le_add_of_le_of_nonneg (pow_le_pow_right₀ h₀ (by decide)) zero_le_one
  refine (sum_le_sum (s := univ) fun x _ => hd x).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,scale_one_mass]
  exact add_le_add hn le_rfl

end AlternatingHeight.Heat.Edge
