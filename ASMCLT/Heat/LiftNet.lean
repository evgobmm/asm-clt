module

public import ASMCLT.Heat.SpatialBoardAssembly

@[expose] public section

noncomputable section
/-! Comparison of the empirical measure of the descendant labels with
its coarse approximation, uniformly over bounded Lipschitz tests. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge

variable {n N : ℕ} {W : ASM n} {K : Set Plane} {B E C α ε δ : ℝ}
    {u : Edge (Board (sites n) W) → ℝ} {f : Plane → ℝ}
local notation "V" => Board (sites n) W

def coarse (K : Set Plane) (N : ℕ) (α : ℝ) (u : Edge (Board (sites n) W) → ℝ)
    (x : V) (f : Plane → ℝ) :=
  ∑ i ∈ meshRegion N K, (1/(N:ℝ)^2) * f (meshPoint N i) * rep N α u x i

def fine (u : Edge (Board (sites n) W) → ℝ) (x : V) (f : Plane → ℝ) :=
  (∑ p ∈ sites n, f (meshPoint n p) * label u x p) / (n:ℝ)^2

def hatMass (N n : ℕ) (i : Lattice) := (∑ p ∈ sites n, cell N n i p)/(n:ℝ)^2

private theorem at_site (hn : 0 < n) (hN : 0 < N) (ha : 0 < α)
    (he : 0 < ε) (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (hb : ∀ z, |f z| ≤ C) (hl : ∀ z y, |f z - f y| ≤ C * dist z y)
    (hd : K ⊆ liquid) (hs : ∀ z, f z ≠ 0 → cthickening (1/(N:ℝ)) {z} ⊆ K)
    (x : V) (p : Lattice) :
    |f (meshPoint n p) * label u x p - ∑ i ∈ meshRegion N K, cell N n i p *
      (f (meshPoint N i) * rep N α u x i)| ≤
    (ε + C * (1/(N:ℝ)) * B) + C^2 / ε * cellError K N α B u x p := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hh : f (meshPoint n p) ≠ 0 → ∑ i ∈ meshRegion N K, cell N n i p = 1 := by
    intro hp
    apply SquareHats.partition hN
    intro i hi
    have hm := hs _ hp (mem_cthickening_of_dist_le _ _ _ _ (Set.mem_singleton _)
      ((dist_comm _ _).trans_le (SquareHats.hat_loc hN hi)))
    exact mem_filter.mpr ⟨mesh_open_site hN (hd hm).1,hm⟩
  have h := test_error (hb _) he hh u x α B
  rw [add_right_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hw := mul_le_mul_of_nonneg_right (cell_sum (n := n) hN (meshRegion N K) p)
    (by positivity : 0 ≤ C * (1/(N:ℝ)) * B)
  rw [one_mul,sum_mul] at hw
  refine (sum_le_sum fun i _ => ?_).trans hw
  by_cases hi : cell N n i p = 0
  · simp [hi]
  rw [mul_comm (f _),mul_assoc,← mul_sub,← sub_mul,abs_mul,
    abs_of_nonneg (cell_bound ..).1,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (cell_bound ..).1
  exact mul_le_mul ((hl _ _).trans
    (mul_le_mul_of_nonneg_left (SquareHats.hat_loc hN hi) hC))
      (rep_bound hn hN ha hB hu x i) (abs_nonneg _) (by positivity)

private theorem empirical_error (hn : 0 < n) (hN : 0 < N) (ha : 0 < α)
    (he : 0 < ε) (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (hb : ∀ z, |f z| ≤ C) (hl : ∀ z y, |f z - f y| ≤ C * dist z y)
    (hd : K ⊆ liquid) (hs : ∀ z, f z ≠ 0 → cthickening (1/(N:ℝ)) {z} ⊆ K)
    (x : V) :
    |fine u x f - coarse K N α u x f| ≤
      ε + C * (1/(N:ℝ)) * B + C^2 / ε * (∑ p ∈ sites n, cellError K N α B u x p) /
        (n:ℝ)^2 + (∑ i ∈ meshRegion N K, |hatMass N n i - 1/(N:ℝ)^2| * (C*B)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let v (i : Lattice) := f (meshPoint N i) * rep N α u x i
  refine (abs_sub_le _ (∑ i ∈ meshRegion N K, hatMass N n i * v i) _).trans
    (add_le_add ?_ ?_)
  · have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := sites n)
      fun p _ => at_site hn hN ha he hB hu hb hl hd hs x p)
    rw [sum_sub_distrib,sum_comm (s := sites n) (t := meshRegion N K),
      sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
    simp only [fine,hatMass,div_mul_eq_mul_div,Finset.sum_mul,← sum_div,← sub_div,abs_div,
      abs_of_pos (show 0 < (n:ℝ)^2 by positivity)]
    apply (div_le_div_of_nonneg_right h (sq_nonneg _)).trans
    rw [add_div]
    exact add_le_add ((div_le_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (by positivity)).trans_eq
        (mul_comm ..))) (by rw [div_mul_eq_mul_div])
  rw [coarse,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  unfold v
  rw [mul_assoc (1/(N:ℝ)^2),← sub_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb _) (rep_bound hn hN ha hB hu x i) (abs_nonneg _) hC) (abs_nonneg _)

private theorem fine_bound (hn : 0 < n) (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (hb : ∀ z, |f z| ≤ C) (x : V) :
    |fine u x f| ≤ C * B := by
  have hC := (abs_nonneg _).trans (hb 0)
  rw [fine,abs_div,abs_of_pos (show 0 < (n:ℝ)^2 by positivity),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (C * B) ?_).trans ?_)
  · intro p _
    rw [abs_mul]
    exact mul_le_mul (hb _) (label_bound hu hB x p) (abs_nonneg _) hC
  rw [nsmul_eq_mul,mul_comm (C*B)]
  exact mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (by positivity)

private theorem coarse_bound (hn : 0 < n) (hN : 0 < N) (ha : 0 < α)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (hb : ∀ z, |f z| ≤ C) (x : V) :
    |coarse K N α u x f| ≤ C * B := by
  have hC := (abs_nonneg _).trans (hb 0)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (1/(N:ℝ)^2 * (C*B)) ?_).trans ?_)
  · intro i _
    rw [mul_assoc,abs_mul,abs_mul,abs_of_pos (show 0 < 1/(N:ℝ)^2 by positivity)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hb _) (rep_bound hn hN ha hB hu x i) (abs_nonneg _) hC) (by positivity)
  have hi : (meshRegion N K).card ≤ (sites N).card := card_le_card (filter_subset ..)
  rw [nsmul_eq_mul,← mul_assoc,mul_one_div]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
    ((Nat.cast_le.mpr hi).trans (Outer.card_sites_le N)))

private theorem hats_limit (K : Set Plane) (N : ℕ) (B C : ℝ) :
    Tendsto (fun n : ℕ => ∑ i ∈ meshRegion N K, |hatMass N n i - 1/(N:ℝ)^2| * (C*B))
      atTop (𝓝 0) := by
  have ht (i) (hi : i ∈ meshRegion N K) :
      Tendsto (fun n : ℕ => |hatMass N n i - 1/(N:ℝ)^2| * (C*B)) atTop (𝓝 0) := by
    have hi' : i ∈ sites N := (mem_filter.mp hi).1
    have h : Tendsto (fun n => hatMass N n i) atTop (𝓝 (1/(N:ℝ)^2)) := hat_sum hi'
    have hv : Tendsto (fun n => hatMass N n i - 1/(N:ℝ)^2) atTop (𝓝 0) := by
      have hv := h.sub (tendsto_const_nhds (x := 1/(N:ℝ)^2))
      rw [sub_self] at hv
      exact hv
    simpa using hv.abs.mul_const (C*B)
  simpa using tendsto_finsetSum _ ht

theorem GoodThreshold.coarse_fine (ha : GoodThreshold K α) (hk : IsCompact K)
    (hd : K ⊆ liquid) (hB : 0 ≤ B) (he : 0 ≤ E) (hC : 0 ≤ C)
    (W : ∀ n, ASM n) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ n in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ,
      (∀ e, |u e| ≤ B) → markedEnergy u ≤ E → ∀ f : Plane → ℝ, (∀ z, |f z| ≤ C) →
      (∀ z y, |f z - f y| ≤ C * dist z y) →
      (∀ z, f z ≠ 0 → cthickening (1/(N:ℝ)) {z} ⊆ K) →
      (𝔼 x, (fine u x f - coarse K N α u x f)^2) ≤ ε := by
  let D := C*B + C*B
  let b := ε / (4 * (D+1))
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : 0 < b := by unfold b; positivity
  let L := C^2/b
  have hL : 0 ≤ L := by unfold L; positivity
  have hδ : 0 < b/(L+1) := by positivity
  have ht : Tendsto (fun N : ℕ => C * (1/(N:ℝ)) * B) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_mul C).mul_const B
  filter_upwards [ha.error hk hd hB he W hδ,ht.eventually_lt_const hb,eventually_gt_atTop 0]
    with N hN' hN'' hN
  filter_upwards [hN',(hats_limit K N B C).eventually_lt_const hb,eventually_gt_atTop 0]
    with n hn' hm hn
  intro u hu hE f hf hl hs
  have hbd (x) : |fine u x f - coarse K N α u x f| ≤ D :=
    (abs_sub ..).trans (add_le_add (fine_bound hn hB hu hf x)
      (coarse_bound hn hN ha.1 hB hu hf x))
  have herr := expect_le_expect (s := univ)
    (fun x _ => empirical_error hn hN ha.1 hb hB hu hf hl hd hs x)
  simp only [expect_add_distrib,Fintype.expect_const,← expect_div,← mul_expect,
    expect_sum_comm] at herr
  have hs' : L * (∑ p ∈ sites n, 𝔼 x, cellError K N α B u x p) / (n:ℝ)^2 ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hn' u hu hE) hL).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h₁ := herr.trans (add_le_add (add_le_add (add_le_add le_rfl hN''.le) hs') hm.le)
  have h₂ : D * (b+b+b+b) ≤ ε := by
    calc
      _ ≤ (D+1) * (b+b+b+b) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by unfold b; field_simp; ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ hD).trans h₂)
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Transfer spatial approximation on boards to L¹ approximation on marks.
A short mark pays its mismatch and the spatial error at each of its sites.
Long marks are covered by the local length moment. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge MassLaw

variable {n k a : ℕ} {W : ASM n} {L : MassLaw.Rule} {K : Set Plane}
    {p : Lattice} {B b c ε δ : ℝ} {χ : Plane → ℝ}
local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
variable {q : Edge (Board (sites n) W) → ℝ} {J : Board (sites n) W → Plane → ℝ}
    {R : Rank (Board (sites n) W)}

private def defect (χ : Plane → ℝ) (q : E → ℝ) (J : V → Plane → ℝ) (x : V) (p : Lattice) :=
  χ (meshPoint n p) * label q x p - J x (meshPoint n p)

private def readDiff (L : MassLaw.Rule) (χ : Plane → ℝ) (q : E → ℝ)
    (J : V → Plane → ℝ) (x : V) (p : Lattice) :=
  ∑ e ∈ through x p, if e.lo = x then
    L.val e * |χ (meshPoint n p) * q e - J e.lo (meshPoint n p)| else 0

private theorem lift_read (h : L.Realizes R) (χ : Plane → ℝ) (q : E → ℝ) (J : V → Plane → ℝ) :
    (∑ e, scaledMass R e * |sampled R χ e * q e - sampled R (J e.lo) e|) ≤
      (∑ p ∈ sites n, 𝔼 x, readDiff L χ q J x p) / (n:ℝ)^2 := by
  let F (e : E) (p : Lattice) := L.val e * |χ (meshPoint n p) * q e - J e.lo (meshPoint n p)|
  refine le_trans (b := normalizer (sites n) W / (n:ℝ)^2 * ∑ e, ∑ p ∈ e.support, F e p) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    have hc : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
    rw [h.sample,h.sample,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hc,
      sum_mul,← sum_sub_distrib]
    simp only [scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul,Network.mass,h.len,
      h.mult,F,← mul_sum]
    rw [mul_assoc,mul_assoc (L.val _),mul_div_cancel₀ _ hc.ne']
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (L.nonneg e))
      (div_nonneg (normalizer_pos ..).le (sq_nonneg _))
  · apply le_of_eq
    rw [by_site,div_mul_eq_mul_div,mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    rfl

private theorem mark_cut (L : MassLaw.Rule) (hk : 0 < k) (hB : 0 ≤ B)
    (hχ : ∀ z, |χ z| ≤ 1) (hq : ∀ e, |q e| ≤ B) (hJ : ∀ x z, |J x z| ≤ B)
    (x : V) (p : Lattice) :
    readDiff L χ q J x p ≤ L.top *
      (four.markRead (mismatch k q) x p +
        (2*B/k * (∑ e ∈ through x p, (#e.support:ℝ)^1) +
          #(through x p) * |defect χ q J x p|)) := by
  have ht := L.top_pos
  rw [readDiff,← nsmul_eq_mul,← sum_const,Rule.markRead,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [pow_one]
  by_cases hx : e.lo = x
  · subst x
    simp only [ite_true]
    have h₄ : 1 ≤ four.val e :=
      ((bulk_four W).lower e).trans_eq ((realizes_four _ _).mult e)
    refine mul_le_mul (L.le_top _) ?_ (abs_nonneg _) ht.le
    by_cases hl : #e.support ≤ k
    · apply (abs_sub_le _ (χ (meshPoint n p) * label q e.lo p) _).trans
      rw [← mul_sub,abs_mul]
      refine add_le_add ?_ (le_add_of_nonneg_left (by positivity))
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ _)).trans
        ((mismatch_le q e (mem_through.mp he).2 hl).trans
          (le_mul_of_one_le_left (mismatch_nonneg ..) h₄))
    apply le_add_of_nonneg_of_le (mul_nonneg (four.nonneg _) (mismatch_nonneg ..))
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hχ _)).trans (hq e))
      (hJ _ _)).trans
    rw [← two_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hl)) (by positivity)
  simp only [hx,ite_false]
  positivity

private def tailCost (a : ℕ) (b c B : ℝ) :=
  2 * B * (8 * budgetCost a 3 b c) + 8^2 * budgetCost a 4 b c

private theorem tailCost_nonneg (a : ℕ) (hb : 0 ≤ b) (c : ℝ) (hB : 0 ≤ B) :
    0 ≤ tailCost a b c B :=
  add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (budgetCost_nonneg _ _ hb _))) (mul_nonneg (by positivity) (budgetCost_nonneg _ _ hb _))

private theorem error_cross (hk : 0 < k) (hr : RunTail (sites n) W p a b c)
    (Y : V → ℝ) :
    (𝔼 x : V, #(through x p) * |Y x|) ≤
      (8^2 * budgetCost a 4 b c)/k + k * (𝔼 x, Y x^2) := by
  have h (x : V) : #(through x p) * |Y x| ≤
      (#(through x p):ℝ)^2/k + k*(Y x^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    have hv := sq_nonneg ((#(through x p):ℝ) - k * |Y x|)
    rw [sub_sq,mul_pow,sq_abs] at hv
    linarith only [hv,mul_nonneg (by positivity : 0 ≤ (k:ℝ)^2) (sq_nonneg (Y x)),sq_nonneg (#(through x p):ℝ)]
  apply (expect_le_expect fun x _ => h x).trans
  rw [expect_add_distrib,← expect_div,← mul_expect]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  simpa using hr.through_moment 0 2

private theorem mean_cut (L : MassLaw.Rule) (hk : 0 < k) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hχ : ∀ z, |χ z| ≤ 1) (hq : ∀ e, |q e| ≤ B) (hJ : ∀ x z, |J x z| ≤ B)
    (hs : tsupport χ ⊆ K) (ht : ∀ x, tsupport (J x) ⊆ K)
    (hr : meshPoint n p ∈ K → RunTail (sites n) W p a b c) :
    (𝔼 x, readDiff L χ q J x p) ≤ L.top *
      ((𝔼 x, four.markRead (mismatch k q) x p) +
        (tailCost a b c B/k + k * (𝔼 x, defect χ q J x p ^ 2))) := by
  by_cases hp : meshPoint n p ∈ K
  · apply (expect_le_expect fun x _ => mark_cut L hk hB hχ hq hJ x p).trans
    rw [← mul_expect,expect_add_distrib,expect_add_distrib,← mul_expect]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) L.top_pos.le
    rw [tailCost,add_div,add_assoc,← div_mul_eq_mul_div (2*B)]
    exact add_le_add (mul_le_mul_of_nonneg_left (moment_bound (hr hp) 1) (by positivity))
      (error_cross hk (hr hp) (fun x => defect χ q J x p))
  have hzero (x : V) : readDiff L χ q J x p = 0 := by
    have hh (y : V) : J y (meshPoint n p) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => hp (ht y hy)
    simp [readDiff,image_eq_zero_of_notMem_tsupport (mt (@hs _) hp),hh]
  simp only [hzero,Fintype.expect_const]
  have hm (x : V) : 0 ≤ four.markRead (mismatch k q) x p := by
    refine sum_nonneg fun e _ => ?_
    split
    · exact mul_nonneg (four.nonneg _) (mismatch_nonneg ..)
    exact le_rfl
  exact mul_nonneg L.top_pos.le (add_nonneg (expect_nonneg fun x _ => hm x)
    (add_nonneg (div_nonneg (tailCost_nonneg _ hb _ hB) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _))))

private theorem lift_estimate (h : L.Realizes R) (hn : 0 < n) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hr : ∀ p, meshPoint n p ∈ K → RunTail (sites n) W p a b c)
    (hs : tsupport χ ⊆ K) (hχ : ∀ z, |χ z| ≤ 1) (hq : ∀ e, |q e| ≤ B)
    (he : markedEnergy q ≤ B) (hJ : ∀ x z, |J x z| ≤ B) (ht : ∀ x, tsupport (J x) ⊆ K)
    (hd : (∑ p ∈ sites n, 𝔼 x, defect χ q J x p ^ 2)/(n:ℝ)^2 ≤ δ) :
    (∑ e, scaledMass R e * |sampled R χ e * q e - sampled R (J e.lo) e|) ≤
      L.top * ((6+64*B)*((k:ℝ)^2/n) + (tailCost a b c B/k + k*δ)) := by
  let R₀ := Board.rank (sites n) W
  have hm : pair (scaledMass R₀) q (operator R₀ q) ≤ B := by
    rw [scaledMass,operator,Network.scaled_form _ _ _ (by positivity)]
    exact he
  refine (lift_read h χ q J).trans ((div_le_div_of_nonneg_right
    (sum_le_sum fun p _ => mean_cut L hk hB hb hχ hq hJ hs ht (hr p)) (sq_nonneg _)).trans ?_)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    mul_div_assoc,add_div,add_div,mul_div_assoc (k:ℝ)]
  refine mul_le_mul_of_nonneg_left (add_le_add (mismatch_mean k q hn hB hm)
    (add_le_add ?_ (mul_le_mul_of_nonneg_left hd (by positivity)))) L.top_pos.le
  rw [div_le_iff₀ (by positivity),mul_comm _ ((n:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right (Outer.card_sites_le n)
    (div_nonneg (tailCost_nonneg _ hb _ hB) (by positivity))

theorem lift_close (L : MassLaw.Rule) (hk : IsCompact K) (hu : K ⊆ liquid)
    (hχ : tsupport χ ⊆ K) (hχ' : ∀ z, |χ z| ≤ 1) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ (W : ASM n) (R : Rank (Board (sites n) W)),
      L.Realizes R → ∀ q, (∀ e, |q e| ≤ B) → markedEnergy q ≤ B →
      ∀ J : Board (sites n) W → Plane → ℝ, (∀ x z, |J x z| ≤ B) → (∀ x, tsupport (J x) ⊆ K) →
      (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label q x p - J x (meshPoint n p))^2) /
        (n:ℝ)^2 ≤ δ →
      (∑ e, scaledMass R e * |sampled R χ e * q e - sampled R (J e.lo) e|) ≤ ε := by
  obtain ⟨a,b,c,_,hb,_,hr⟩ := IsCompact_runs hk (fun _ hz => SmoothGrid.liquid_regular (hu hz))
  have ht := L.top_pos
  have hε : 0 < ε / 3 := by positivity
  obtain ⟨k,hk',h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (L.top * tailCost a b c B)).eventually_lt_const hε)).exists
  let δ := (ε/3)/(L.top * k)
  have h₂ : L.top * k * δ = ε/3 := by unfold δ; field_simp
  refine ⟨δ,by unfold δ; positivity,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (L.top * (6+64*B) * k^2)).eventually_lt_const hε]
    with n hn hn' h₃
  intro W R hR q hq hE J hJ hK hd
  refine (lift_estimate hR hn' hk' hB hb.le (fun p hp => hn p hp W)
    hχ hχ' hq hE hJ hK hd).trans ?_
  convert add_le_add h₃.le (add_le_add h₁.le h₂.le) using 1 <;> ring

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Embed Edge

section
/-! Finite degree and tail bounds for local budget averages. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend
variable {g : Plane → ℝ}

def shortAverage (A r : ℕ) (g : Plane → ℝ) (x : Board (sites n) W) :=
  (∑ p ∈ sites n, shortBudget A r x.val p * g (meshPoint n p))/(n:ℝ)^2

theorem short_witness (g : Plane → ℝ) (x : Board (sites n) W) (hr : 6*r ≤ n/A)
    (hn : r ≤ 2*n) :
    shortAverage A r g x = weightedLocal (budgetTile A r) (mid r) g x.val := by
  unfold shortAverage weightedLocal
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have h := budget_read x.val (p-mid r) hr hn
  rw [sub_add_cancel] at h
  rw [h,mul_comm]

theorem all_sites (hs : tsupport g ⊆ K) (x : Board (sites n) W) (A : ℕ) :
    weightedBudget K A g x =
      (∑ p ∈ sites n, (budget A x.val p:ℝ)^62 * g (meshPoint n p))/(n:ℝ)^2 := by
  unfold weightedBudget
  congr 1
  refine sum_subset (filter_subset _ _) ?_
  intro p hp he
  exact mul_eq_zero_of_right _ (by_contra fun hn => he
    (mem_filter.mpr ⟨hp,hs (subset_tsupport _ hn)⟩))

theorem shortAverage_le (hs : tsupport g ⊆ K) (hp : ∀ z, 0 ≤ g z)
    (x : Board (sites n) W) (A r : ℕ) :
    shortAverage A r g x ≤ weightedBudget K A g x := by
  rw [all_sites hs,shortAverage]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (short_le ..) (hp _)) (sq_nonneg _)

theorem budget_mean (hr : ∀ p, meshPoint n p ∈ K → RunTail (sites n) W p A C c)
    (hs : tsupport g ⊆ K) (hp : ∀ z, 0 ≤ g z) :
    (𝔼 x : Board (sites n) W, weightedBudget K A g x) ≤ budgetCost A 62 C c * meshMass g n := by
  simp only [all_sites hs,← expect_div,expect_sum_comm,← expect_mul,meshMass,
    ← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  by_cases hz : g (meshPoint n p) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right ((hr p (hs (subset_tsupport _ hz))).moment 62) (hp _)

theorem short_tail (hA : 0 < A)
    (hr : ∀ p, meshPoint n p ∈ K → RunTail (sites n) W p A C c)
    (hs : tsupport g ⊆ K) (hp : ∀ z, 0 ≤ g z) (r : ℕ) :
    (r:ℝ) * (𝔼 x : Board (sites n) W, (weightedBudget K A g x - shortAverage A r g x)) ≤
      budgetCost A 63 C c * meshMass g n := by
  simp only [all_sites hs,shortAverage,← sub_div,← sum_sub_distrib,← sub_mul,← expect_div,
    expect_sum_comm,← expect_mul,meshMass,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  by_cases hz : g (meshPoint n p) = 0
  · simp [hz]
  rw [← mul_assoc,mul_expect]
  exact mul_le_mul_of_nonneg_right
    ((expect_le_expect fun x _ => short_error hA x.val p r).trans
      ((hr p (hs (subset_tsupport _ hz))).moment 63)) (hp _)

theorem budget_one (hr : ∀ p, meshPoint n p ∈ K → RunTail (sites n) W p A C c) :
    (𝔼 x : Board (sites n) W, weightedBudget K A (fun _ => 1) x) ≤
      |budgetCost A 62 C c| := by
  simp only [weightedBudget,mul_one,← expect_div,expect_sum_comm]
  have h : (#(meshRegion n K):ℝ) ≤ (n:ℝ)^2 := le_trans
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (Outer.card_sites_le n)
  apply div_le_of_le_mul₀ (sq_nonneg _) (abs_nonneg _)
  refine (sum_le_sum (fun p hp => ((hr p (mem_filter.mp hp).2).moment 62).trans
    (le_abs_self _))).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
end

section
/-! A local moment bound persists against bounded board-dependent weights.
The short truncation concentrates in mean, and its tail is uniformly integrable. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend

private theorem excess_le {X : Type} [Fintype X] [Nonempty X]
    {U V : X → ℝ} {D : ℝ} (a : ℝ) (h : ∀ x, V x ≤ U x) (hu : (𝔼 x, U x) ≤ D) :
    (𝔼 x, max (U x - D) 0) ≤ (𝔼 x, (U x - V x)) + 2 * (𝔼 x, |V x - a|) := by
  have hv : (𝔼 x, V x) ≤ D := (expect_le_expect fun x _ => h x).trans hu
  have hm : a - D ≤ 𝔼 x, |V x - a| := by
    refine le_trans ?_ (expect_le_expect (fun x _ => neg_le_abs (V x - a)))
    rw [expect_neg_distrib,expect_sub_distrib,Fintype.expect_const]
    linarith
  have hn : 0 ≤ 𝔼 x, |V x - a| := expect_nonneg fun _ _ => abs_nonneg _
  have hh (x : X) : max (U x - D) 0 ≤ U x - V x + |V x - a| + (𝔼 x, |V x - a|) :=
    max_le (by linarith only [hm,le_abs_self (V x-a)]) (by
      linarith only [hn,h x,abs_nonneg (V x-a)])
  refine (expect_le_expect (s := univ) fun x _ => hh x).trans_eq ?_
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const]
  ring

theorem budget_pospart {g : Plane → ℝ} (hk : IsCompact K) (hu : K ⊆ liquid)
    (hA : 0 < A) (hr : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
      RunTail (sites n) W p A C c)
    (hg : Continuous g) (hs : tsupport g ⊆ K) (hp : ∀ z, 0 ≤ g z) (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      max (weightedBudget K A g x - budgetCost A 62 C c * meshMass g n) 0)
      atTop (𝓝 0) := by
  have hc : HasCompactSupport g := hk.of_isClosed_subset isClosed_closure hs
  have hd := hs.trans hu
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr'⟩ := exists_nat_gt (budgetCost A 63 C c * (∫ z, g z)/(ε/2))
  rw [div_lt_iff₀ (half_pos he)] at hr'
  have he' := ((meshMass_limit hg hc hd).const_mul (budgetCost A 63 C c)).eventually_lt_const hr'
  let a := ∫ z, g z * spatialLimit (budgetTile A r) z
  have hh := (weightedLocal_board (budgetTile A r) (mid r) hg hc hd W).eventually_lt_const
    (show (0:ℝ) < ε/4 by positivity)
  filter_upwards [hr,he',hh,eventually_ge_atTop (6*r*A),eventually_ge_atTop r]
    with n hn h₁ h₂ h₃ h₄
  have hrun (p) (hv : meshPoint n p ∈ K) := hn p hv (W n)
  have ht : (𝔼 x : Board (sites n) (W n),
      (weightedBudget K A g x - shortAverage A r g x)) < ε/2 :=
    lt_of_mul_lt_mul_left ((short_tail hA hrun hs hp r).trans_lt h₁) (Nat.cast_nonneg _)
  have hv : (𝔼 x : Board (sites n) (W n), |shortAverage A r g x - a|) < ε/4 := by
    simp_rw [fun x => short_witness g x ((Nat.le_div_iff_mul_le hA).mpr h₃) (by omega)]
    exact h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg fun _ _ => le_max_right _ _)]
  exact (excess_le a (fun x => shortAverage_le hs hp x A r)
    (budget_mean hrun hs hp)).trans_lt (by linarith only [ht,hv])
end

section
/-! Uniform approximation of squared gradients from a bounded finite family. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend Metric
variable {ι : Type} [Fintype ι] {g h : Plane → ℝ} {D b L : ℝ}

def gradSq (f : ι → Plane → ℝ) (t : ι → ℝ) (z : Plane) :=
  ‖fderiv ℝ (∑ i, t i • f i) z‖^2

theorem gradSq_eq (f : ι → Plane → ℝ) (hf : ∀ i, Effective.Test K (f i))
    (t : ι → ℝ) (z : Plane) :
    gradSq f t z = ‖∑ i, t i • fderiv ℝ (f i) z‖^2 := by
  have hd (i) : DifferentiableAt ℝ (f i) z := (hf i).1.differentiable (by simp) z
  unfold gradSq
  rw [fderiv_sum (fun i _ => (hd i).const_smul (t i))]
  simp_rw [fun i => fderiv_const_smul (hd i) (t i)]

theorem gradSq_continuous (f : ι → Plane → ℝ) (hf : ∀ i, Effective.Test K (f i)) :
    Continuous (fun x : (ι → ℝ) × Plane => gradSq f x.1 x.2) := by
  simp_rw [gradSq_eq f hf]
  have hc (i) : Continuous (fderiv ℝ (f i)) := (hf i).1.continuous_fderiv (by simp)
  exact (continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_fst).smul
    ((hc i).comp continuous_snd))).norm.pow _

theorem gradSq_supported (hk : IsCompact K) (f : ι → Plane → ℝ)
    (hf : ∀ i, Effective.Test K (f i)) (t : ι → ℝ) :
    tsupport (gradSq f t) ⊆ K := by
  apply closure_minimal _ hk.isClosed
  intro z hz
  by_contra h
  apply hz
  rw [gradSq_eq f hf]
  have he (i) : fderiv ℝ (f i) z = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => h ((hf i).2.2 (tsupport_fderiv_subset ℝ hx)))
  simp [he]

theorem gradSq_net (hk : IsCompact K) (f : ι → Plane → ℝ)
    (hf : ∀ i, Effective.Test K (f i)) (L : ℝ) (hb : 0 < b) :
    ∃ U : Finset (ι → ℝ), ∀ t : ι → ℝ, (∀ i, |t i| ≤ L) →
      ∃ y ∈ U, ∀ z, |gradSq f t z - gradSq f y z| ≤ b := by
  let D := closedBall (0 : ι → ℝ) |L|
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((hD.prod hk).uniformContinuousOn_of_continuous (gradSq_continuous f hf).continuousOn) b hb
  obtain ⟨U,hU,ht,hcover⟩ := finite_cover_balls_of_compact hD hδ
  refine ⟨ht.toFinset,fun t ht' => ?_⟩
  have hm : t ∈ D := mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]; exact (ht' i).trans (le_abs_self _))
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcover hm)
  obtain ⟨hy,hd⟩ := Set.mem_iUnion.mp hy
  refine ⟨y,ht.mem_toFinset.mpr hy,fun z => ?_⟩
  by_cases hz : z ∈ K
  · rw [← Real.dist_eq]
    exact h (t,z) ⟨hm,hz⟩ (y,z) ⟨hU hy,hz⟩
      (by simpa [Prod.dist_eq,dist_nonneg] using (mem_ball.mp hd).le)
  have he (v) : gradSq f v z = 0 := image_eq_zero_of_notMem_tsupport
    (fun hu => hz (gradSq_supported hk f hf v hu))
  rw [he,he,sub_zero,abs_zero]
  exact hb.le
end

section
/-! The positive-part law applies to bounded combinations of finitely many tests. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend
variable {ι : Type} [Fintype ι] {g h : Plane → ℝ} {D b L : ℝ}

private theorem mass_close (hb : 0 ≤ b) (he : ∀ z, h z ≤ g z + b) :
    meshMass h n ≤ meshMass g n + b := by
  unfold meshMass
  calc
    _ ≤ (∑ p ∈ sites n, (g (meshPoint n p) + b))/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ => he _) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_div]
      exact add_le_add le_rfl (div_le_of_le_mul₀ (sq_nonneg _) hb
        ((mul_le_mul_of_nonneg_right (Outer.card_sites_le n) hb).trans_eq (mul_comm ..)))

theorem weight_close (x : Board (sites n) W) (he : ∀ z, g z ≤ h z + b) :
    weightedBudget K A g x ≤ weightedBudget K A h x + b * weightedBudget K A (fun _ => 1) x := by
  unfold weightedBudget
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (sq_nonneg _)
  rw [mul_one,mul_comm b,← mul_add]
  exact mul_le_mul_of_nonneg_left (he _) (by positivity)

private theorem compare_gradient (x : Board (sites n) W) (hD : 0 ≤ D) (hb : 0 < b)
    (he : ∀ z, |g z - h z| ≤ b) {E : ℝ} (hE : E ≤ b) {X : ℝ}
    (hX : weightedBudget K A h x - D * meshMass h n ≤ X) :
    weightedBudget K A (fun z => g z + E) x ≤ D * meshMass g n +
      (D*b + 2*b*weightedBudget K A (fun _ => 1) x + X) := by
  have ha : weightedBudget K A (fun z => g z + E) x ≤
      weightedBudget K A h x + 2*b * weightedBudget K A (fun _ => 1) x :=
    weight_close x (fun z => by linarith only [(abs_le.mp (he z)).2,hE])
  have hm : meshMass h n ≤ meshMass g n + b := mass_close hb.le fun z => by
    linarith only [(abs_le.mp (he z)).1]
  linarith only [ha,hX,mul_le_mul_of_nonneg_left hm hD]

theorem budget_gradient (hk : IsCompact K) (hu : K ⊆ liquid)
    (hA : 0 < A) (hC : 0 < C) (hr : ∀ᶠ n in atTop, ∀ p, meshPoint n p ∈ K → ∀ W : ASM n,
      RunTail (sites n) W p A C c)
    (f : ι → Plane → ℝ) (hf : ∀ i, Effective.Test K (f i)) (W : ∀ n, ASM n)
    (H : ι → ∀ n, Board (sites n) (W n) → ℝ)
    (hH : ∀ᶠ n in atTop, ∀ i x, |H i n x| ≤ L) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop,
      (𝔼 x : Board (sites n) (W n), ∑ p ∈ meshRegion n K, (budget A x.val p:ℝ)^62 *
        (‖fderiv ℝ (∑ i, H i n x • f i) (meshPoint n p)‖^2 + B/(n:ℝ)^2))/(n:ℝ)^2 ≤
      budgetCost A 62 C c * (𝔼 x : Board (sites n) (W n),
        ∑ p ∈ sites n, ‖fderiv ℝ (∑ i, H i n x • f i) (meshPoint n p)‖^2)/(n:ℝ)^2 + δ := by
  let D := budgetCost A 62 C c
  have hD : 0 ≤ D := budgetCost_nonneg _ _ hC.le _
  let b := δ/(6*D+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b*(6*D+1) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨U,hU⟩ := gradSq_net hk f hf L hb
  let E (n : ℕ) (x : Board (sites n) (W n)) (y : ι → ℝ) :=
    max (weightedBudget K A (gradSq f y) x - D*meshMass (gradSq f y) n) 0
  have he : Tendsto (fun n => 𝔼 x, ∑ y ∈ U, E n x y) atTop (𝓝 0) := by
    have hv (y : ι → ℝ) : Tendsto (fun n => 𝔼 x, E n x y) atTop (𝓝 0) := by
      have hcc : Continuous (fun z : Plane => (y,z)) := continuous_const.prodMk continuous_id
      have ha : Continuous (gradSq f y) := by
        simpa only [Function.comp_def] using (gradSq_continuous f hf).comp hcc
      exact budget_pospart hk hu hA hr ha (gradSq_supported hk f hf y)
        (fun z => sq_nonneg _) W
    simpa only [expect_sum_comm,sum_const_zero] using tendsto_finsetSum U (fun y _ => hv y)
  have ht : Tendsto (fun n : ℕ => B/(n:ℝ)^2) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [hr,hH,he.eventually_lt_const (half_pos hd),ht.eventually_lt_const hb]
    with n hn hH' he' ht'
  let G (x : Board (sites n) (W n)) := gradSq f (fun i => H i n x)
  have h (x : Board (sites n) (W n)) :
      weightedBudget K A (fun z => G x z + B/(n:ℝ)^2) x ≤ D * meshMass (G x) n +
        (D*b + 2*b*weightedBudget K A (fun _ => 1) x + ∑ y ∈ U, E n x y) := by
    obtain ⟨y,hy,hz⟩ := hU (fun i => H i n x) (fun i => hH' i x)
    have hz' : weightedBudget K A (gradSq f y) x - D*meshMass (gradSq f y) n ≤
        ∑ y ∈ U, E n x y := le_trans (le_max_left _ _)
      (single_le_sum (f := E n x) (fun _ _ => le_max_right _ _) hy)
    exact compare_gradient x hD hb hz ht'.le hz'
  have hu' := expect_le_expect (s := univ) fun x _ => h x
  rw [expect_add_distrib,← mul_expect,expect_add_distrib,expect_add_distrib,
    Fintype.expect_const,← mul_expect] at hu'
  have ho : (𝔼 x : Board (sites n) (W n), weightedBudget K A (fun _ => 1) x) ≤ D :=
    (budget_one (fun p hp => hn p hp (W n))).trans_eq (abs_of_nonneg hD)
  rw [expect_div,mul_div_assoc,expect_div]
  refine hu'.trans (add_le_add le_rfl ?_)
  linarith only [hb',hb,he',hd,mul_le_mul_of_nonneg_left ho hb.le]
end

section
/-! Uniform approximation of squared functions from a bounded finite family. -/

variable {n A r k : ℕ} {W : ASM n} {K : Set Plane} {C c : ℝ} {p : Lattice}
open Descend Metric
variable {ι : Type} [Fintype ι] {f : ι → Plane → ℝ} {b : ℝ}

def fieldSq (f : ι → Plane → ℝ) (t : ι → ℝ) (z : Plane) := (∑ i, t i * f i z)^2
def control (f : ι → Plane → ℝ) (z : Plane) := ∑ i, (f i z)^2

theorem field_cont (hf : ∀ i, Effective.Test K (f i)) (t : ι → ℝ) : Continuous (fieldSq f t) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).1.continuous).pow _

theorem control_cont (hf : ∀ i, Effective.Test K (f i)) : Continuous (control f) :=
  continuous_finsetSum _ fun i _ => (hf i).1.continuous.pow _

theorem field_nonneg (f : ι → Plane → ℝ) (t : ι → ℝ) (z : Plane) : 0 ≤ fieldSq f t z :=
  sq_nonneg _

theorem control_nonneg (f : ι → Plane → ℝ) (z : Plane) : 0 ≤ control f z :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem supported (hf : ∀ i, Effective.Test K (f i)) {g : Plane → ℝ}
    (h : ∀ z, (∀ i, f i z = 0) → g z = 0) : tsupport g ⊆ K := by
  refine Set.Subset.trans (b := ⋃ i, tsupport (f i))
    (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _))
      (Set.iUnion_subset fun i => (hf i).2.2)
  intro z hz
  by_contra hn
  exact hz (h z fun i => image_eq_zero_of_notMem_tsupport
    (fun h' => hn (Set.mem_iUnion.mpr ⟨i,h'⟩)))

theorem field_support (hf : ∀ i, Effective.Test K (f i)) (t : ι → ℝ) :
    tsupport (fieldSq f t) ⊆ K := supported hf fun z h => by simp [fieldSq,h]

theorem control_support (hf : ∀ i, Effective.Test K (f i)) :
    tsupport (control f) ⊆ K := supported hf fun z h => by simp [control,h]

theorem control_bound (hk : IsCompact K) (hf : ∀ i, Effective.Test K (f i)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, meshMass (control f) n ≤ M := by
  have hc : HasCompactSupport (control f) :=
    hk.of_isClosed_subset isClosed_closure (control_support hf)
  obtain ⟨M,hM⟩ := (control_cont hf).bounded_above_of_compact_support hc
  have hm := (norm_nonneg _).trans (hM 0)
  refine ⟨M,hm,fun n => div_le_of_le_mul₀ (sq_nonneg _) hm ?_⟩
  refine le_trans (b := ∑ _p ∈ sites n, M)
    (sum_le_sum fun p _ => (le_abs_self _).trans (by simpa using hM (meshPoint n p))) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Outer.card_sites_le n) hm

private theorem sum_control (f : ι → Plane → ℝ) (t : ι → ℝ) (z : Plane)
    (ht : ∀ i, |t i| ≤ b) : |∑ i, t i * f i z| ≤ b * ∑ i, |f i z| := by
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)))

theorem field_net (f : ι → Plane → ℝ) (hb : 0 < b) :
    ∃ U : Finset (ι → ℝ), ∀ t : ι → ℝ, (∀ i, |t i| ≤ 1) →
      ∃ y ∈ U, ∀ z, |fieldSq f t z - fieldSq f y z| ≤ b * control f z := by
  let δ := b / (2*(Fintype.card ι:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨U,hU,ht,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : ι → ℝ) 1) hδ
  refine ⟨ht.toFinset,fun t ht' => ?_⟩
  have hm : t ∈ closedBall (0 : ι → ℝ) 1 := mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simpa using ht' i)
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcover hm)
  obtain ⟨hy,hd⟩ := Set.mem_iUnion.mp hy
  refine ⟨y,ht.mem_toFinset.mpr hy,fun z => ?_⟩
  have hsum (i) : |t i+y i| ≤ 2 := by
    have hi := mem_closedBall.mp (hU hy)
    rw [dist_zero_right] at hi
    have hh : |y i| ≤ 1 := by simpa using (pi_norm_le_iff_of_nonneg zero_le_one).mp hi i
    exact (abs_add_le _ _).trans (by linarith only [ht' i,hh])
  have hsub (i) : |t i-y i| ≤ δ := by
    have hi := (mem_ball.mp hd).le
    rw [dist_eq_norm] at hi
    simpa using (pi_norm_le_iff_of_nonneg hδ.le).mp hi i
  have h := mul_le_mul (sum_control f (fun i => t i + y i) z hsum)
    (sum_control f (fun i => t i - y i) z hsub) (abs_nonneg _) (by positivity)
  simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib] at h
  rw [fieldSq,fieldSq,sq_sub_sq,abs_mul]
  refine h.trans ?_
  have hs : (∑ i, |f i z|)^2 ≤ (Fintype.card ι:ℝ) * control f z := by
    simpa only [sq_abs,control,card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |f i z|))
  have he : δ * (2 * (Fintype.card ι:ℝ)+1) = b := div_mul_cancel₀ _ (by positivity)
  rw [mul_mul_mul_comm,← sq]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*δ)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (control_nonneg _ _))
end

end AlternatingHeight.Heat.SpatialBoard
