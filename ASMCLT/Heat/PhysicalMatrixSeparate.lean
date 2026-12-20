module

public import ASMCLT.Heat.PhysicalMatrixCells
public import ASMCLT.Heat.DescendLawBound

@[expose] public section

noncomputable section
/-! Global tensor-product hats, localized to the four neighboring nodes. -/

open ASM.Paper.Surface hiding tent
open Finset
open scoped Classical

namespace AlternatingHeight.Heat.SquareHats
open Moves
variable {N : ℕ} {i : Lattice} {x y : Plane} {T : Finset Lattice}

def hat (N : ℕ) (i : Lattice) (x : Plane) : ℝ := basis N i x

theorem hat_nonneg : 0 ≤ hat N i x := mul_nonneg (le_max_left ..) (le_max_left ..)

private theorem tent_le (N : ℕ) (j : ℤ) (t : ℝ) : tent N j t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem hat_bound : |hat N i x| ≤ 1 := by
  rw [abs_of_nonneg hat_nonneg]
  exact (mul_le_of_le_one_left (le_max_left ..) (tent_le N i.1 x.1)).trans (tent_le ..)

private theorem tent_lip (N : ℕ) (j : ℤ) (s t : ℝ) :
    |tent N j s - tent N j t| ≤ N * dist s t := by
  unfold tent
  rw [max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left]
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,Nat.abs_cast,abs_sub_comm,Real.dist_eq]

theorem hat_lip : |hat N i x - hat N i y| ≤ 2*(N:ℝ)*dist x y := by
  have hx : |tent N i.1 x.1 - tent N i.1 y.1| ≤ N * dist x y := by
    rw [Prod.dist_eq]
    exact (tent_lip ..).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
  have hy : |tent N i.2 x.2 - tent N i.2 y.2| ≤ N * dist x y := by
    rw [Prod.dist_eq]
    exact (tent_lip ..).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  unfold hat basis
  refine (abs_sub_le _ (tent N i.1 y.1 * tent N i.2 x.2) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ tent N i.2 x.2 from le_max_left ..),
    abs_of_nonneg (show 0 ≤ tent N i.1 y.1 from le_max_left ..)]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (tent_le ..)).trans hx)
    ((mul_le_of_le_one_left (abs_nonneg _) (tent_le ..)).trans hy)).trans_eq (by ring)

theorem hat_loc (hN : 0 < N) (hx : hat N i x ≠ 0) :
    dist x (meshPoint N i) ≤ 1 / (N:ℝ) := basis_near hN hx

def pair (N : ℕ) (t : ℝ) : Finset ℤ := {⌊N*t⌋,⌊N*t⌋+1}

def nodes (N : ℕ) (x : Plane) : Finset Lattice :=
  pair N x.1 ×ˢ pair N x.2

theorem card_nodes (N : ℕ) (x : Plane) : #(nodes N x) = 4 := by
  have h (t : ℝ) : #(pair N t) = 2 := by simp [pair]
  rw [nodes,card_product,h,h]

private theorem near_pair {t : ℝ} {j : ℤ} (h : tent N j t ≠ 0) : j ∈ pair N t := by
  have hh : |N*t-j| < 1 := by_contra fun hn => h (max_eq_left (by linarith))
  have hl : ⌊N*t⌋ < j+1 := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    linarith [(abs_lt.mp hh).2,Int.floor_le (N*t)]
  have hu : j < ⌊N*t⌋+2 := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    linarith [(abs_lt.mp hh).1,Int.lt_floor_add_one (N*t)]
  simp only [pair,mem_insert,mem_singleton]
  omega

theorem near_nodes (h : hat N i x ≠ 0) : i ∈ nodes N x :=
  mem_product.mpr ⟨near_pair (left_ne_zero_of_mul h),near_pair (right_ne_zero_of_mul h)⟩

private theorem pair_sum (hN : 0 < N) (t : ℝ) :
    (∑ j ∈ pair N t, tent N j t) = 1 ∧
    (∑ j ∈ pair N t, ((j:ℝ)/N) * tent N j t) = t := by
  have h₁ := Int.floor_le (N*t)
  have h₂ := Int.lt_floor_add_one (N*t)
  have h₃ : tent N ⌊N*t⌋ t = 1 - (N*t-⌊N*t⌋) := by
    rw [tent,abs_of_nonneg (by linarith),max_eq_right (by linarith)]
  have h₄ : tent N (⌊N*t⌋+1) t = N*t-⌊N*t⌋ := by
    rw [tent,Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith),max_eq_right (by linarith)]
    ring
  simp [pair,h₃,h₄,-Int.self_sub_floor]
  field_simp
  ring

theorem transfer {f : Lattice → ℝ} {U : Finset Lattice}
    (h : ∀ i, f i ≠ 0 → i ∈ T) (h' : ∀ i, f i ≠ 0 → i ∈ U) :
    ∑ i ∈ T, f i = ∑ i ∈ U, f i := by
  rw [sum_subset (subset_union_left (s₂ := U)) (f := f)
    (fun i _ hi => by_contra fun hn => hi (h i hn))]
  exact (sum_subset subset_union_right (fun i _ hi => by_contra fun hn => hi (h' i hn))).symm

theorem partition (hN : 0 < N) (h : ∀ i, hat N i x ≠ 0 → i ∈ T) :
    ∑ i ∈ T, hat N i x = 1 := by
  rw [transfer h (fun _ => near_nodes),nodes,sum_product]
  simp only [hat,basis,← mul_sum,(pair_sum hN _).1,mul_one]

theorem hat_sq (hN : 0 < N) : ∑ i ∈ T, (hat N i x)^2 ≤ 1 := by
  let U := T ∪ nodes N x
  have h : ∑ i ∈ U, hat N i x = 1 :=
    partition hN fun _ hi => mem_union_right _ (near_nodes hi)
  calc
    _ ≤ ∑ i ∈ T, hat N i x := sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_of_le_one_right hat_nonneg ((le_abs_self _).trans hat_bound)
    _ ≤ ∑ i ∈ U, hat N i x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hat_nonneg
    _ = 1 := h

theorem barycenter (hN : 0 < N) {U : Finset Lattice} (h : ∀ i, hat N i x ≠ 0 → i ∈ U)
    (L : Plane →L[ℝ] ℝ) : ∑ i ∈ U, L (meshPoint N i) * hat N i x = L x := by
  rw [transfer (U := nodes N x) (f := fun i => L (meshPoint N i) * hat N i x)
    (fun i hi => h i (right_ne_zero_of_mul hi)) (fun _ hi => near_nodes (right_ne_zero_of_mul hi))]
  have hl (y : Plane) : L y = L (1,0)*y.1 + L (0,1)*y.2 := by
    have he : y = y.1 • ((1,0):Plane) + y.2 • ((0,1):Plane) := by ext <;> simp
    conv_lhs => rw [he,map_add,map_smul,map_smul]
    simp [mul_comm]
  have he (i j : ℤ) : L (meshPoint N (i,j)) * hat N (i,j) x =
      L (1,0) * (((i:ℝ)/N) * tent N i x.1) * tent N j x.2 +
      (L (0,1) * tent N i x.1) * (((j:ℝ)/N) * tent N j x.2) := by
    rw [hl]
    simp only [meshPoint,hat,basis]
    ring
  rw [nodes,sum_product]
  simp only [he,sum_add_distrib,← mul_sum,← sum_mul,(pair_sum hN _).1,
    (pair_sum hN _).2,mul_one]
  exact (hl x).symm

def residual (N : ℕ) (T : Finset Lattice) (f : Plane → ℝ) :=
  f - ∑ i ∈ T, (f (meshPoint N i)) • (hat N i)

theorem residual_apply (f : Plane → ℝ) (x : Plane) :
    residual N T f x = f x - ∑ i ∈ T, f (meshPoint N i) * hat N i x := by
  simp [residual,Finset.sum_apply]

end AlternatingHeight.Heat.SquareHats

end

noncomputable section
/-! Subtract the tangent at one test point before interpolating. -/

open ASM.Paper.Surface
open Finset
open scoped Classical

namespace AlternatingHeight.Heat.SquareHats
open Moves
variable {N : ℕ} {i : Lattice} {x y : Plane} {T : Finset Lattice}

variable {f : Plane → ℝ} {C : ℝ}

private def rem (f : Plane → ℝ) (x z : Plane) :=
  f x - f z - fderiv ℝ f x (x-z)

private theorem residual_rem (hN : 0 < N)
    (h : ∀ i, f (meshPoint N i) ≠ 0 → i ∈ T) (x : Plane)
    {U : Finset Lattice} (hu : ∀ i, hat N i y ≠ 0 → i ∈ U) :
    residual N T f y =
      (∑ i ∈ U, rem f x (meshPoint N i) * hat N i y) - rem f x y := by
  rw [residual_apply,transfer (U := U) (f := fun i => f (meshPoint N i) * hat N i y)
    (fun i hi => h i (left_ne_zero_of_mul hi)) (fun i hi => hu i (right_ne_zero_of_mul hi))]
  simp only [rem,map_sub,sub_mul,sum_sub_distrib,← mul_sum,partition hN hu,barycenter hN hu]
  ring

theorem residual_bound (hN : 0 < N)
    (h : ∀ i, f (meshPoint N i) ≠ 0 → i ∈ T) (hf : Effective.Regular f C) (x : Plane) :
    |residual N T f x| ≤ C * (1/(N:ℝ))^2 := by
  have hu : ∀ i, hat N i x ≠ 0 → i ∈ nodes N x := fun _ => near_nodes
  have he : rem f x x = 0 := by simp [rem]
  rw [residual_rem hN h x hu,he,sub_zero]
  apply (abs_sum_le_sum_abs _ _).trans
  suffices h : ∀ i, |rem f x (meshPoint N i) * hat N i x| ≤
      C * (1/(N:ℝ))^2 * hat N i x by
    refine (sum_le_sum fun i _ => h i).trans_eq ?_
    rw [← mul_sum,partition hN hu,mul_one]
  intro i
  by_cases hi : hat N i x = 0
  · simp [hi]
  rw [abs_mul,abs_of_nonneg (hat_nonneg (N := N) (i := i) (x := x))]
  apply mul_le_mul_of_nonneg_right _ hat_nonneg
  apply (hf.taylor _ _).trans
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hat_loc hN hi) 2) hf.pos

private theorem pair_error (hN : 0 < N) (hf : Effective.Regular f C)
    (hd : dist x y ≤ 1/(N:ℝ)) (i : Lattice) :
    |rem f x (meshPoint N i) * (hat N i x - hat N i y)| ≤
      8*C/(N:ℝ) * dist x y := by
  have hC := hf.pos
  by_cases hz : hat N i x = 0 ∧ hat N i y = 0
  · rw [hz.1,hz.2,sub_zero,mul_zero,abs_zero]
    positivity
  have hh : dist x (meshPoint N i) ≤ 2/(N:ℝ) := by
    by_cases hi : hat N i x = 0
    · apply (dist_triangle _ y _).trans
      refine (add_le_add hd (hat_loc hN (fun hn => hz ⟨hi,hn⟩))).trans_eq ?_
      ring
    · exact (hat_loc hN hi).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rw [abs_mul]
  have h : |rem f x (meshPoint N i)| ≤ C * (2/(N:ℝ))^2 := by
    apply (hf.taylor _ _).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hh 2) hC
  refine (mul_le_mul h hat_lip (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem near_error (hN : 0 < N)
    (h : ∀ i, f (meshPoint N i) ≠ 0 → i ∈ T) (hf : Effective.Regular f C)
    (hd : dist x y ≤ 1/(N:ℝ)) :
    |residual N T f x - residual N T f y| ≤ (1000*C/(N:ℝ))*dist x y := by
  let U := nodes N x ∪ nodes N y
  have hx (i) (hi : hat N i x ≠ 0) : i ∈ U := mem_union_left _ (near_nodes hi)
  have hy (i) (hi : hat N i y ≠ 0) : i ∈ U := mem_union_right _ (near_nodes hi)
  have hC := hf.pos
  have hu : (#U:ℝ) ≤ 8 := by
    have h := card_union_le (nodes N x) (nodes N y)
    rw [card_nodes,card_nodes] at h
    exact_mod_cast h
  have he : rem f x x = 0 := by simp [rem]
  rw [residual_rem hN h x hx,residual_rem hN h x hy,he,sub_zero,sub_sub_eq_add_sub,add_sub_right_comm,
    ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (abs_add_le _ _).trans
  have hb : |rem f x y| ≤ C/(N:ℝ)*dist x y := by
    apply (hf.taylor _ _).trans
    rw [← dist_eq_norm,sq]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd dist_nonneg) hC).trans_eq (by ring)
  refine (add_le_add ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i _ => pair_error hN hf hd i)) hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hv : 0 ≤ C/(N:ℝ)*dist x y := by positivity
  have hw := mul_le_mul_of_nonneg_right hu hv
  linear_combination 8 * hw + 935 * hv

theorem error (hN : 0 < N)
    (h : ∀ i, f (meshPoint N i) ≠ 0 → i ∈ T) (hf : Effective.Regular f C) :
    (∀ x, |residual N T f x| ≤ 1000*C/(N:ℝ)) ∧
    ∀ x y, |residual N T f x - residual N T f y| ≤ (1000*C/(N:ℝ))*dist x y := by
  have hC := hf.pos
  have hc : 0 ≤ C/(N:ℝ) := by positivity
  constructor
  · intro x
    have hn : 1/(N:ℝ) ≤ 1 := (div_le_one (by positivity : 0 < (N:ℝ))).mpr
      (by exact_mod_cast hN)
    apply (residual_bound hN h hf x).trans
    linear_combination mul_le_mul_of_nonneg_left hn hc + 999 * hc
  intro x y
  rcases le_total (dist x y) (1/(N:ℝ)) with hd|hd
  · exact near_error hN h hf hd
  apply (abs_sub _ _).trans
  apply (add_le_add (residual_bound hN h hf x) (residual_bound hN h hf y)).trans
  linear_combination 2 * mul_le_mul_of_nonneg_left hd hc +
    998 * mul_nonneg hc (dist_nonneg (x := x) (y := y))

end AlternatingHeight.Heat.SquareHats

end

noncomputable section
/-! Spatial hats viewed as marked labels. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Edge
open Moves SquareHats

variable {W : ∀ n, ASM n} (R : ∀ n, Rank (Board (sites n) (W n)))
    {N : ℕ} {K : Set Plane}

def hats (N : ℕ) (K : Set Plane) (i : Grid N K) := labels R (SquareHats.hat N i.val)

theorem interpolate_labels {I : Type} [Fintype I] (a : I → ℝ) (g : I → Plane → ℝ) :
    Network.interpolate a (fun i => labels R (g i)) = labels R (∑ i, a i • g i) := by
  funext n e
  simp only [Network.interpolate,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]

theorem interpolate_hats (φ : Plane → ℝ) :
    labels R φ - Network.interpolate (Effective.nodes SquareHats.node φ) (hats R N K) =
      labels R (SquareHats.residual N (meshRegion N K) φ) := by
  unfold hats
  rw [interpolate_labels,SquareHats.residual,map_sub]
  congr 2
  exact Finset.sum_attach (meshRegion N K) (fun i => φ (meshPoint N i) • SquareHats.hat N i)

theorem interpolate_one (N : ℕ) (K : Set Plane) :
    Network.interpolate 1 (hats R N K) =
      labels R (∑ i ∈ meshRegion N K, SquareHats.hat N i) := by
  unfold hats
  rw [interpolate_labels]
  simp only [Pi.one_apply,one_smul]
  exact congrArg _ (Finset.sum_attach (meshRegion N K) (SquareHats.hat N))

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Margins for the grid, hat supports, and exact reproduction of the
constant test near nodes in the test region. -/

open ASM.Paper.Surface Filter Finset Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.SquareHats
open Moves

variable {K Ω : Set Plane} {ρ : ℝ} {N : ℕ}

theorem expansion (hk : IsCompact K) (hU : K ⊆ liquid) :
    ∃ P : Set Plane, IsCompact P ∧ P ⊆ liquid ∧ K ⊆ P ∧
      ∀ᶠ N in atTop, ∀ i : Grid N K, closedBall (node i) (2*step N) ⊆ P := by
  obtain ⟨d,hd,ht⟩ := hk.exists_cthickening_subset_open open_liquid hU
  refine ⟨cthickening d K,hk.cthickening,ht,self_subset_cthickening _,?_⟩
  filter_upwards [step_limit.eventually_lt_const (half_pos hd)] with N hN i x hx
  exact mem_cthickening_of_dist_le x (node i) d K (node_mem i)
    ((mem_closedBall.mp hx).trans (by linarith))

theorem full (hn : 0 < N) (hU : K ⊆ liquid)
    (hu : ∀ x ∈ Ω, ∀ y, dist y x ≤ ρ → y ∈ K) (hN : 3*step N ≤ ρ)
    (i : Grid N K) (hi : node i ∈ Ω) (x : Plane) (hx : x ∈ ball (node i) (2*step N)) :
    (∑ j ∈ Edge.meshRegion N K, hat N j) x = 1 := by
  rw [Finset.sum_apply]
  apply partition hn
  intro j hj
  have hd : dist (meshPoint N j) (node i) ≤ ρ := by
    apply (dist_triangle _ x _).trans
    rw [dist_comm _ x]
    have ht : dist x (meshPoint N j) ≤ step N := hat_loc hn hj
    linarith only [hN,ht,mem_ball.mp hx]
  have hs := hu _ hi _ hd
  exact mem_filter.mpr ⟨mesh_open_site hn (hU hs).1,hs⟩

theorem missing (hn : 0 < N) {i j : Grid N K} (h : (i,j) ∉ neighbors N K)
    (x : Plane) (hx : x ∈ ball (node j) (2*step N)) : hat N i.val x = 0 := by
  by_contra hu
  apply (apart h).not_ge
  apply (dist_triangle _ x _).trans
  rw [dist_comm _ x]
  have hh : dist x (node i) ≤ step N := hat_loc hn hu
  have ht : 0 < step N := by unfold step; positivity
  linarith only [mem_ball.mp hx,hh,ht]

theorem grid_bracket {f g : Plane → ℝ} {A B : ℝ}
    (hf : Effective.Regular f A) (hg : Effective.Regular g B)
    (p : Grid N K × Grid N K) (hp : p ∈ neighbors N K) :
    |Effective.bracket (Effective.nodes node f) (Effective.nodes node g) p| ≤
      (16*A*B) * step N^2 := by
  have ht := close hp
  rw [dist_eq_norm] at ht
  unfold Effective.bracket Effective.nodes
  rw [abs_mul]
  have h₁ := (hf.lip _ _).trans (mul_le_mul_of_nonneg_left ht hf.pos)
  have h₂ := (hg.lip _ _).trans (mul_le_mul_of_nonneg_left ht hg.pos)
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq (by ring)

end AlternatingHeight.Heat.SquareHats

end

noncomputable section
/-! Taking the mean before differencing the descendant label pays
only the first moment of the path weight. -/

open ASM.Paper.Surface Finset Filter Metric MeasureTheory Module
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves Edge Embed
variable {n D : ℕ} {W : ASM n} {B C : ℝ} {K Ω : Set Plane}
local notation "Mark" => Edge (Board (sites n) W)
local notation "R₄" => Board.rank (sites n) W

def meanSite (q : Mark → ℝ) (p : Lattice) : ℝ := 𝔼 x, label q x p

theorem meanRead_abs {q : Mark → ℝ} (hB : 0 ≤ B) (hq : ∀ e, |q e| ≤ B) (z : Plane) :
    |meanRead q z| ≤ B :=
  (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ => SpatialBoard.label_bound hq hB x _)

theorem meanRead_meas (q : Mark → ℝ) : Measurable (meanRead q) :=
  (measurable_of_countable (meanSite q)).comp (measurable_locator n)

theorem meanRead_bound (q : Mark → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |meanRead q z| ≤ B := by
  obtain ⟨b,hb⟩ := Finite.bddAbove_range fun e => |q e|
  exact ⟨max 0 b,le_max_left _ _,meanRead_abs (le_max_left _ _)
    fun e => (hb ⟨e,rfl⟩).trans (le_max_right _ _)⟩

theorem meanRead_mem {μ : Measure Plane} [IsFiniteMeasure μ] (q : Mark → ℝ) :
    MemLp (meanRead q) 2 μ := by
  obtain ⟨B,_,hB⟩ := meanRead_bound q
  exact MemLp.of_bound (meanRead_meas q).aestronglyMeasurable B
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hB z))

private theorem meanSite_sq (q : Mark → ℝ) (p r : Lattice) (k : ℕ) :
    (meanSite q r - meanSite q p)^2 ≤
      (𝔼 x, expense q p r k x) * (𝔼 x : Board (sites n) W, costWeight k x.val p r) := by
  rw [meanSite,meanSite,← expect_sub_distrib]
  simp only [Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm,← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => expense_nonneg ..) (fun _ _ => (weight_pos ..).le)
    (fun x _ => le_of_eq (div_mul_cancel₀ _ (weight_pos k x.val p r).ne').symm)

private theorem meanSite_sum (he : WeightEstimate K D C n) (q : Mark → ℝ)
    (d : Lattice) (hd : UnitDir d) :
    ∑ p ∈ meshRegion n K, (meanSite q (p+d) - meanSite q p)^2 ≤
      (∑ p ∈ meshRegion n K, 𝔼 x, expense q p (p+d) (n/D) x) * (2*C) := by
  rw [sum_mul]
  refine sum_le_sum fun p hp => (meanSite_sq q p _ (n/D)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (expect_nonneg fun _ _ => expense_nonneg ..)
  have hx := he p (mem_filter.mp hp).2
  simp only [costWeight,expect_add_distrib,two_mul]
  exact add_le_add (by simpa using (hx 0 (.inl rfl) W).1) (hx d (.inr hd) W).1

def direction (i : Fin 2) : Lattice := if i = 0 then ex else ey

theorem direction_unit (i : Fin 2) : UnitDir (direction i) := by
  unfold direction
  split <;> simp [UnitDir]

theorem mesh_direction (i : Fin 2) (n : ℕ) :
    meshPoint n (direction i) = (1 / (n:ℝ)) • (Basis.finTwoProd ℝ i) := by
  fin_cases i <;> ext <;> simp [meshPoint,direction,ex,ey]

def weakDiff (q : Mark → ℝ) (z : Plane) (i : Fin 2) :=
  (n:ℝ)*(meanRead q (z + meshPoint n (direction i)) - meanRead q z)

theorem weakDiff_mem {μ : Measure Plane} [IsFiniteMeasure μ] (q : Mark → ℝ) :
    Effective.Fields μ (weakDiff q) := by
  intro i
  obtain ⟨B,_,hB⟩ := meanRead_bound q
  have hs : Measurable (fun z => weakDiff q z i) :=
    measurable_const.mul (((meanRead_meas q).comp (measurable_id.add measurable_const)).sub
      (meanRead_meas q))
  apply MemLp.of_bound hs.aestronglyMeasurable ((n:ℝ)*(B+B))
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,weakDiff,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (hB _) (hB _))) (by positivity)

private theorem weakDiff_sum (hn : 0 < n) (ho : IsOpen Ω)
    (hk : ∀ z ∈ Ω, locator n z ∈ meshRegion n K) (q : Mark → ℝ) (i : Fin 2) :
    (∫ z in Ω, weakDiff q z i ^ 2) ≤
      ∑ p ∈ meshRegion n K, (meanSite q (p+direction i) - meanSite q p)^2 := by
  let f (p : Lattice) := if meshPoint n p ∈ K then
    ((n:ℝ)*(meanSite q (p+direction i) - meanSite q p))^2 else 0
  let g (p : Lattice) := if p ∈ sites n then f p else 0
  obtain ⟨hi,hs⟩ := locator_sum hn g (fun _ h => ite_eq_right h)
  have he : (∫ z in Ω, weakDiff q z i ^ 2) = ∫ z in Ω, g (locator n z) := by
    apply setIntegral_congr_fun ho.measurableSet
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hk z hz)
    simp only [g,f,h₁,h₂,ite_true,weakDiff,meanRead,meanSite,locator_translate hn]
  rw [he]
  refine (setIntegral_le_integral hi ?_).trans_eq (hs.trans ?_)
  · refine Eventually.of_forall fun z => ?_
    change 0 ≤ g _
    unfold g f
    split_ifs <;> positivity
  rw [div_eq_iff (by positivity),mul_comm,mul_sum,meshRegion,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  simp only [g,f,ite_eq_left hp,mul_pow]

theorem gradient_estimate (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hu : closure Ω ⊆ liquid) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, 0 ≤ B →
    ∀ᶠ n in atTop, ∀ (W : ASM n) (q : Edge (Board (sites n) W) → ℝ), (∀ e, |q e| ≤ B) →
    ∀ i, (∫ z in Ω, weakDiff q z i ^ 2) ≤
      (2^27 * pair (scaledMass (Board.rank (sites n) W)) q
        (operator (Board.rank (sites n) W) q) + 1)*C := by
  obtain ⟨ρ,hρ,hU⟩ := hk.exists_cthickening_subset_open open_liquid hu
  let K := cthickening ρ (closure Ω)
  have hc : IsCompact K := hk.cthickening
  obtain ⟨A,C,_,hC,hw⟩ := weight_bound hc hU
  obtain ⟨D,_,hg⟩ := gradient hc (fun _ hz => SmoothGrid.liquid_regular (hU hz))
  refine ⟨2*C,by positivity,?_⟩
  intro B hB
  filter_upwards [hw (max A D) (le_max_left _ _),hg _ (le_max_right A D) B hB,
    eventually_gt_atTop 0,SquareHats.step_limit.eventually_lt_const hρ] with n he hm hn hs W q hq i
  have ht (z : Plane) (hz : z ∈ Ω) : locator n z ∈ meshRegion n K := by
    have h₀ : (0:Lattice) ∈ Moves.box 1 := by simp [Moves.in_box]
    have hd : dist (meshPoint n (locator n z)) z ≤ 1/(n:ℝ) := by
      simpa using dist_locator hn one_pos h₀ z
    have h := mem_cthickening_of_dist_le _ _ _ _ (subset_closure hz) (hd.trans hs.le)
    exact mem_filter.mpr ⟨mesh_open_site hn (hU h).1,h⟩
  refine (weakDiff_sum hn ho ht q i).trans ((meanSite_sum he q _ (direction_unit i)).trans ?_)
  rw [scaledMass,operator,(Board.rank (sites n) W).graph.scaled_form _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (hm W q hq _ (direction_unit i)) (by positivity)

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Weak derivatives of mean readings. Transfer the difference quotient
to a smooth compactly supported test, with a uniform Taylor error. -/

open ASM.Paper.Surface Finset Filter Metric MeasureTheory Module
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves
variable {n : ℕ} {W : ASM n} {B C : ℝ} {Ω : Set Plane} {φ : Plane → ℝ}
local notation "Mark" => Edge (Board (sites n) W)
local notation "e₂" => Basis.finTwoProd ℝ

private theorem shift_norm (i : Fin 2) (n : ℕ) :
    ‖meshPoint n (direction i)‖ = 1/(n:ℝ) := by
  rw [mesh_direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  fin_cases i <;> simp [Prod.norm_def]

private theorem point_error (hn : 0 < n) (hf : Effective.Regular φ C) (x : Plane) (i : Fin 2) :
    |(n:ℝ)*(φ (x - meshPoint n (direction i)) - φ x) + Effective.grad e₂ φ x i| ≤ C/n := by
  let h := meshPoint n (direction i)
  have hd := hf.taylor x (x-h)
  rw [sub_sub_cancel,show ‖h‖ = _ from shift_norm i n] at hd
  have he : fderiv ℝ φ x h = (1/(n:ℝ)) * Effective.grad e₂ φ x i := by
    rw [show h = _ from mesh_direction i n,map_smul,smul_eq_mul,Effective.grad]
  rw [he] at hd
  have ht := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
  rw [← Nat.abs_cast (R := ℝ) n,← abs_mul,← abs_neg] at ht
  refine le_trans (le_of_eq (congrArg abs ?_)) (ht.trans_eq ?_)
  · unfold h
    rw [Nat.abs_cast]
    field_simp
    ring
  rw [Nat.abs_cast]
  field_simp

private theorem test_integrable (h : Effective.Test Ω φ) (q : Mark → ℝ) (d : Plane) :
    Integrable (fun z => φ z * meanRead q (z+d)) := by
  obtain ⟨B,_,hB⟩ := meanRead_bound q
  apply ((h.1.continuous.integrable_of_hasCompactSupport h.2.1).norm.mul_const B).mono'
  · exact h.1.continuous.aestronglyMeasurable.mul
      ((meanRead_meas q).comp (measurable_id.add measurable_const)).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [norm_mul,Real.norm_eq_abs (meanRead q _)]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem parts_error (hn : 0 < n) (hf : Effective.Test Ω φ)
    (hc : Effective.Regular φ C) (i : Fin 2) (q : Mark → ℝ) (hq : ∀ z, |meanRead q z| ≤ B) :
    |(∫ z in Ω, φ z * weakDiff q z i) + (∫ z in Ω, Effective.grad e₂ φ z i * meanRead q z)| ≤
      C/n * B * volume.real (cthickening 1 (tsupport φ)) := by
  let h := meshPoint n (direction i)
  let D := cthickening 1 (tsupport φ)
  have hg := hf.grad e₂ i
  have hu : Integrable (fun z => φ z * meanRead q z) := by
    simpa only [add_zero] using test_integrable hf q 0
  have hv : Integrable (fun z => φ (z-h) * meanRead q z) := by
    simpa only [← sub_eq_add_neg,sub_add_cancel] using (test_integrable hf q h).comp_add_right (-h)
  have hw : Integrable (fun z => Effective.grad e₂ φ z i * meanRead q z) := by
    simpa only [add_zero] using test_integrable hg q 0
  have he : (∫ z, φ z * meanRead q (z+h)) = ∫ z, φ (z-h) * meanRead q z := by
    rw [← integral_add_right_eq_self (fun z => φ (z-h) * meanRead q z) h]
    simp only [add_sub_cancel_right]
  let F := fun z => (n:ℝ) * (φ (z-h)*meanRead q z - φ z*meanRead q z) +
    Effective.grad e₂ φ z i * meanRead q z
  have hs : (∫ z in Ω, φ z * weakDiff q z i) + (∫ z in Ω, Effective.grad e₂ φ z i * meanRead q z) =
      ∫ z, F z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hf.out hz]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hg.out hz])]
    unfold F
    rw [integral_add ((hv.sub' hu).const_mul _) hw,integral_const_mul,integral_sub hv hu,← he,
      ← integral_sub (test_integrable hf q h) hu,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by unfold weakDiff h; ring
  have hz (z : Plane) (hz : z ∉ D) : F z = 0 := by
    have h₁ : z ∉ tsupport φ := fun he => hz (self_subset_cthickening _ he)
    have h₂ : z-h ∉ tsupport φ := by
      intro hs
      apply hz
      apply mem_cthickening_of_dist_le _ _ _ _ hs
      rw [dist_eq_norm,sub_sub_cancel,shift_norm]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
    have h₃ : z ∉ tsupport (fun z => Effective.grad e₂ φ z i) :=
      fun hs => h₁ (tsupport_fderiv_apply_subset ℝ (e₂ i) hs)
    simp [F,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,
      image_eq_zero_of_notMem_tsupport h₃]
  rw [hs,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) hz,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (IsCompact.cthickening hf.2.1).measure_lt_top
  intro z _
  unfold F
  rw [← sub_mul,← mul_assoc,← add_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have hC := hc.pos
  exact mul_le_mul (point_error hn hc z i) (hq z) (abs_nonneg _) (by positivity)

open Effective

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {T : ∀ i, ASM (N i)}
  {q : ∀ i, Edge (Board (sites (N i)) (T i)) → ℝ}
  {u : Plane → ℝ} {V : Plane → Fin 2 → ℝ}

theorem read_derivative [l.NeBot] [IsFiniteMeasure (volume.restrict Ω)]
    (hn : Tendsto N l atTop) (hb : 0 ≤ B)
    (hq : ∀ᶠ i in l, ∀ e, |q i e| ≤ B)
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : Fields (volume.restrict Ω) V)
    (ht : Weak (volume.restrict Ω) l (fun i => meanRead (q i)) u)
    (hs : WeakField (volume.restrict Ω) l (fun i => weakDiff (q i)) V) :
    Sobolev e₂ (volume.restrict Ω) Ω u V := by
  refine ⟨hu,hv,?_⟩
  intro f hf j
  obtain ⟨C,hc⟩ := hf.regular
  have hh := ((hs j _ hf.mem).add (ht _ (hf.grad e₂ j).mem)).abs
  have hd := (((tendsto_const_div_atTop_nhds_zero_nat C).comp hn).mul_const B).mul_const
    (volume.real (cthickening 1 (tsupport f)))
  rw [zero_mul,zero_mul] at hd
  apply eq_neg_of_add_eq_zero_left
  apply abs_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto hh hd <| by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hq] with i hi hi'
    exact parts_error hi hf hc j (q i) (meanRead_abs hb hi')) (abs_nonneg _)

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Sobolev regularity and a quantitative gradient estimate for a weak
reading. The auxiliary ultrafilter may be chosen after the marked labels. -/

open ASM.Paper.Surface Finset Filter Metric MeasureTheory Module
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves Edge Effective

variable {B C E : ℝ} {Ω : Set Plane} {u a : Plane → ℝ}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {W : ∀ j, ASM (N j)}
    {q : ∀ j, Edge (Board (sites (N j)) (W j)) → ℝ}

local notation "e₂" => Basis.finTwoProd ℝ
local notation "R₄" => fun j => Board.rank (sites (N j)) (W j)

def GradientBound (Ω : Set Plane) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ᶠ n in atTop, ∀ (W : ASM n) (q : Edge (Board (sites n) W) → ℝ),
    (∀ e, |q e| ≤ B) → ∀ i, (∫ z in Ω, weakDiff q z i ^ 2) ≤
      (2^27 * pair (scaledMass (Board.rank (sites n) W)) q
        (operator (Board.rank (sites n) W) q) + 1)*C

theorem read_gradient [l.NeBot] (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hC : 0 ≤ C) (hc : GradientBound Ω C) (hn : Tendsto N l atTop)
    (hb : 0 ≤ B) (hq : ∀ᶠ j in l, ∀ e, |q j e| ≤ B)
    (he : ∀ᶠ j in l, pair (scaledMass (R₄ j)) (q j) (operator (R₄ j) (q j)) ≤ E)
    (hr : Reads (volume.restrict Ω) Ω l a (fun j => meanRead (q j)) u)
    (hu : MemLp u 2 (volume.restrict Ω)) :
    ∃ V, Sobolev e₂ (volume.restrict Ω) Ω u V ∧
      ∀ i, (∫ z in Ω, V z i ^ 2) ≤ (2^27 * E + 1)*C := by
  let U := Ultrafilter.of l
  have hU : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  let μ := volume.restrict Ω
  have hm : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hk.measure_lt_top
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h₀ : ∀ᶠ j in (U : Filter ι), (∫ z in Ω, meanRead (q j) z ^ 2) ≤ B^2 * volume.real Ω := by
    filter_upwards [hq.filter_mono hU] with j hj
    apply (le_trans (le_abs_self _))
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hm
    intro z _
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (meanRead_abs hb hj _) 2
  have h₁ (i : Fin 2) : ∀ᶠ j in (U : Filter ι),
      (∫ z in Ω, weakDiff (q j) z i ^ 2) ≤ (2^27 * E + 1)*C := by
    filter_upwards [(hn.eventually (hc B hb)).filter_mono hU,hq.filter_mono hU,he.filter_mono hU]
      with j hj hj' he'
    exact (hj (W j) (q j) hj' i).trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left he' (by positivity)) le_rfl) hC)
  obtain ⟨y,hy,hy',_⟩ := weak_extract (μ := μ) (fun j => meanRead_mem (q j)) h₀
  obtain ⟨V,hV,hV',hv⟩ := weak_field_extract (μ := μ) (fun j => weakDiff_mem (q j)) h₁
  have hru : Reads μ Ω (U : Filter ι) a (fun j => meanRead (q j)) u :=
    ⟨hr.weight,hr.pos,fun f hf => (hr.tests f hf).mono_left hU⟩
  have hEq := hru.identify ho (ae_restrict_mem ho.measurableSet) hu hy hy'
  refine ⟨V,read_derivative (hn.mono_left hU) hb (hq.filter_mono hU) hu hV ?_ hV',hv⟩
  intro g hg
  rw [← integral_congr_ae (f := fun z => g z * y z) (g := fun z => g z * u z)
    (hEq.mono fun z hz => congrArg (g z * ·) hz)]
  exact hy' g hg

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Separation for hats. A long mark can reach a hat from outside its
support. The resulting leakage tends to zero in marked mass. -/

open ASM.Paper.Surface Filter Finset Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves

section Escape

variable {n A : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {g : Plane → ℝ}
  {D : Set Plane} {L C c : ℝ}
local notation "Mark" => Edge (Board (sites n) W)

def offSet (D : Set Plane) (e : Mark) : ℝ := if e.sitePoint ∈ D then 0 else 1

private theorem escape_bound (hn : 0 < n) (h : LocalRule R)
    (hg : ∀ x, g x ≠ 0 → x ∈ D) (hL : ∀ x y, |g x - g y| ≤ L*dist x y)
    (hA : 0 < A) (hC : 0 ≤ C) (ht : ∀ p, meshPoint n p ∈ D → RunTail (sites n) W p A C c) :
    let u := offSet D * sampled R g
    pair (scaledMass R) u u ≤ 8 * (4 * L^2) * budgetCost A (3+2) C c / (n:ℝ)^2 := by
  have hl : 0 ≤ L := by
    have ha := hL 0 1
    simpa using (abs_nonneg _).trans ha
  let u := offSet D * sampled R g
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (b := (normalizer (sites n) W / (n:ℝ)^2) *
    ∑ e, R.graph.mass e * ((n:ℝ)*u e)^2) ?_
    (charge_bound hn hA hC (by positivity) ht 3 _ ?_)
  · simp only [pair,scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_le_sum fun e _ => le_of_eq (by ring)
  intro e he
  have hx : e.sitePoint ∉ D := fun hd => he (by simp [u,offSet,hd])
  have hz : g e.sitePoint = 0 := by_contra fun h => hx (hg _ h)
  obtain ⟨p,hp,hk⟩ : ∃ p ∈ e.support, meshPoint n p ∈ D := by
    by_contra! hne
    have hu : sampled R g e = 0 := by
      rw [sampled,h.avg_eq,sum_eq_zero,zero_div]
      exact fun p hp => by_contra fun h => hne p hp (hg _ h)
    exact he (by simp [u,hu])
  refine ⟨p,hp,hk,?_⟩
  have hd : |sampled R g e - g e.sitePoint| ≤ L * (#e.support/(n:ℝ)) := by
    apply h.avg_bound
    intro q hq
    apply (hL _ _).trans
    rw [dist_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    rw [le_div_iff₀ (by positivity)]
    exact mesh_range hn (small_diam e.anchor_mem hq).mem
  rw [hz,sub_zero,← mul_div_assoc,le_div_iff₀' (by positivity)] at hd
  have hu : ((n:ℝ)*u e)^2 ≤ (L * #e.support)^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul,Nat.abs_cast]
    simpa only [u,Pi.mul_apply,offSet,ite_eq_right hx,one_mul] using hd.trans (le_abs_self _)
  have hm : R.graph.mass e ≤ 4 * #e.support := by
    rw [Network.mass,h.len]
    exact mul_le_mul_of_nonneg_right (h.mult e) (by positivity)
  refine (mul_le_mul hm hu (sq_nonneg _) (by positivity)).trans ?_
  rw [show 4 * (#e.support:ℝ) * (L * #e.support)^2 = 4 * L^2 * (#e.support:ℝ)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (length_budget hA hp) 3) (by positivity)

end Escape

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {δ L B a : ℝ} {D U : Set Plane} {f g : Plane → ℝ}

theorem separate (hl : l ≤ atTop) (he : 0 < δ) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hD : IsCompact D) (ho : IsOpen U) (hu : D ⊆ U) (hr : U ⊆ liquid)
    (hb : ∀ x, |f x| ≤ B) (hf : ∀ x ∈ U, f x = a)
    (hg : ∀ x, g x ≠ 0 → x ∈ D) (hL : ∀ x y, |g x - g y| ≤ L*dist x y) :
    Network.Separated l (fun n => (R n).graph) diffusive (scale W) (labels R f) (labels R g) := by
  refine ⟨fun _ => offSet D, (label_evolves hl h _).exterior ?_,?_⟩
  · apply interior_localized hl he h hD ho hu (fun x hx => SmoothGrid.liquid_regular (hr hx)) hb hf
    refine Eventually.of_forall fun _ e => ?_
    simp only [Pi.sub_apply,Pi.one_apply,offSet]
    split <;> simp_all
  obtain ⟨A,C,c,hA,hC,_,ht⟩ := IsCompact_runs hD (fun _ hx => SmoothGrid.liquid_regular (hr (hu hx)))
  have ht' : Tendsto (fun n : ℕ => 8 * (4 * L^2) * budgetCost A (3+2) C c / (n:ℝ)^2)
      l (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.mono_left hl))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' ?_ ?_
  · filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with n hn hn'
    exact (hn.links hn').reversible.sq_nonneg _
  filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl,ht.filter_mono hl] with n hn hn' ht''
  exact escape_bound hn' hn.toLocalRule hg hL hA hC.le (fun p hp => ht'' p hp _)

end AlternatingHeight.Heat.Edge
