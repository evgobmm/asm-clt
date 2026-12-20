module

public import ASMCLT.Heat.PhysicalFactorDirection
public import ASMCLT.Heat.PhysicalReadSmooth

@[expose] public section

noncomputable section
/-! The smoothed scores of either hat in an overlapping pair are localized
by the same logarithmic cutoff. -/

open ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network SquareHats

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε C ρ : ℝ} {K D : Set Plane} {m N : ℕ}

theorem hat_box (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hu : D ⊆ liquid) (hKD : ∀ x ∈ K, ∀ y, dist y x ≤ ρ → y ∈ D)
    (hC : 6 ≤ C) (hm : 0 < m) (hN : 0 < N) (hρ : 6*SquareHats.step N ≤ ρ)
    (p : ↥(neighbors N K)) (i : Grid N K) (hi : (p.val.1,i) ∈ neighbors N K)
    (hc : MarkControl l (fun n => (R n).graph) diffusive (scale W) (hats R N K i) C) :
    BoxTest l (fun n => (R n).graph) diffusive (scale W) (screens W m p)
      (smoothed (boardOp (fun n => (R n).graph) diffusive)
        (source (fun n => (R n).graph) (hats R N K i))) C := by
  refine (label_evolves hl h (SquareHats.hat N i.val)).box (diffusion_pos hl) (scale_pos W) ?_ hc ?_ ?_
  · filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with n hn hn'
    exact (hn.links hn').reversible
  · filter_upwards [h] with n hn e
    exact (hn.toLocalRule.sample_abs (fun _ => hat_bound) e).trans (by linarith)
  have hs : 0 < SquareHats.step N := by unfold SquareHats.step; positivity
  have hball := closedBall_subset_ball (x := SquareHats.node p.val.1)
    (show 5*SquareHats.step N < 6*SquareHats.step N by linarith)
  refine exterior_localized hl he h (isCompact_closedBall _ _) isOpen_ball
    hball ?_ (fun _ => hat_bound) ?_ ?_
  · intro x hx
    exact SmoothGrid.liquid_regular (hu (hKD _ (node_mem _) _ ((mem_ball.mp hx).le.trans hρ)))
  · intro x hx
    have hv : dist x (SquareHats.node i) ≤ SquareHats.step N := hat_loc hN hx
    have hj := SquareHats.close hi
    rw [dist_comm] at hj
    exact mem_closedBall.mpr ((dist_triangle _ (SquareHats.node i) _).trans (by linarith))
  · apply Eventually.of_forall
    intro n e
    change |1 - mask m p e.sitePoint| ≤ 1 ∧ (1 - mask m p e.sitePoint ≠ 0 → _)
    constructor
    · unfold mask
      have h₀ := MeshCut.cutoff_range hm (6*SquareHats.step N)
        (dist e.sitePoint (SquareHats.node p.val.1))
      rw [abs_le]
      constructor <;> linarith
    · intro hne hx
      exact hne (sub_eq_zero.mpr
        (MeshCut.cutoff_one hm (by positivity) (mem_ball.mp hx).le).symm)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Uniform marked control and separation of a retained partition of hats. -/

open ASM.Paper.Surface Filter Finset Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves SquareHats

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {δ ρ : ℝ} {Ω K : Set Plane} {f g : Plane → ℝ}

theorem hats_control (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hk : IsCompact K) (hU : K ⊆ liquid) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ i : Grid N K,
      Network.MarkControl l (fun n => (R n).graph) diffusive (scale W) (hats R N K i) C := by
  obtain ⟨P,hP,hP',_,ht⟩ := expansion hk hU
  obtain ⟨C,hC,hc⟩ := mark_control hl h hP hP'
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with N htN hn i
  apply hc N hn (SquareHats.node i) _ (fun _ => hat_bound) (fun _ _ => hat_lip)
  intro y hy
  have ha : dist y (SquareHats.node i) ≤ SquareHats.step N := hat_loc hn hy
  have h₀ : 0 ≤ SquareHats.step N := dist_nonneg.trans ha
  exact ⟨htN i (mem_closedBall.mpr (ha.trans (by linarith))),ha⟩

theorem partition_test (hl : l ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hk : IsCompact K) (hU : K ⊆ liquid) (hρ : 0 < ρ)
    (hu : ∀ x ∈ Ω, ∀ y, dist y x ≤ ρ → y ∈ K)
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ C ≥ (6 : ℝ),
      Network.PartitionTest l (fun n => (R n).graph) diffusive (scale W)
        (hats R N K) (neighbors N K) (Effective.nodes SquareHats.node f)
        (Effective.nodes SquareHats.node g) (SquareHats.step N ^ 2) B C := by
  obtain ⟨P,hP,hP',_,ht⟩ := expansion hk hU
  obtain ⟨A,hA⟩ := hf.regular
  obtain ⟨B,hB⟩ := hg.regular
  refine ⟨max (16*A*B) 81,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0,
    step_limit.eventually_lt_const (by positivity : 0 < ρ/3)] with N htN hn hN C hC
  have hs : 0 < SquareHats.step N := by unfold SquareHats.step; positivity
  have hball (i : Grid N K) := closedBall_subset_ball (x := SquareHats.node i)
    (show SquareHats.step N < 2*SquareHats.step N by linarith)
  have hh (i : Grid N K) := (ball_subset_closedBall.trans (htN i)).trans hP'
  refine ⟨?_,?_,?_,fun p hp => (grid_bracket hA hB p hp).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    (neighbor_weight hn K).trans (le_max_right _ _),sq_nonneg _⟩
  · intro i
    filter_upwards [h,diffusion_pos hl,scale_pos W] with n hr hn' hw
    refine le_trans ?_ (hr.mass_bound.trans hC)
    apply sum_le_sum
    intro e _
    rw [← sq]
    have he : |hats R N K i n e| ≤ 1 := hr.sample_abs (fun _ => hat_bound) e
    exact mul_le_of_le_one_right ((R n).graph.markWeight_pos hn' hw e).le
      (by simpa using sq_le_sq.mpr (he.trans (le_abs_self _)))
  · intro i j hij
    exact separate hl hδ h (isCompact_closedBall _ _) isOpen_ball (hball j) (hh j)
      (fun _ => hat_bound) (missing hn hij) (fun _ hx => mem_closedBall.mpr (hat_loc hn hx))
      (fun _ _ => hat_lip)
  intro i hi
  have hi' : SquareHats.node i ∈ Ω := hf.2.2 (subset_tsupport _ (left_ne_zero_of_mul hi))
  rw [interpolate_one]
  apply separate hl hδ h (isCompact_closedBall _ _) isOpen_ball (hball i) (hh i)
    (B := (#(meshRegion N K) : ℝ)) _ (full hn hU hu (by linarith) i hi')
    (fun _ hx => mem_closedBall.mpr (hat_loc hn hx)) (fun _ _ => hat_lip)
  intro x
  rw [Finset.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => hat_bound).trans_eq (by simp))

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! First choose the number of geometric layers, then the mesh. -/

open ASM.Paper.Surface Filter Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Network SquareHats

theorem screen_error (B M C A J : ℝ) {δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ N in atTop,
      2^m*(6*SquareHats.step N) ≤ ρ ∧
      meshError C A (screenCost B M m N) (SquareHats.step N ^ 2 * J) ≤ δ := by
  let cost := fun m : ℕ => 2 * ((6*(81*81)/(m:ℝ))*M)
  have hcost : Tendsto cost atTop (𝓝 0) := by
    simpa only [cost,zero_mul,mul_zero] using
      (((tendsto_const_div_atTop_nhds_zero_nat (6*(81*81))).mul_const M).const_mul 2)
  have herr := meshError_limit hcost (tendsto_const_nhds (x := (0:ℝ))) C A
  obtain ⟨m,hm,hmd⟩ := ((eventually_gt_atTop 0).and (herr.eventually_lt_const hd)).exists
  refine ⟨m,hm,?_⟩
  have hrad : Tendsto (fun N => 2^m*(6*SquareHats.step N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (step_limit.const_mul 6).const_mul ((2:ℝ)^m)
  have hB : Tendsto (screenCost B M m) atTop (𝓝 (cost m)) := by
    unfold screenCost
    simpa only [screenCost,cost,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] using
      (((((hrad.pow 2).const_mul (81*81)).mul_const B).add_const ((6*(81*81)/(m:ℝ))*M)).const_mul 2)
  have hJ : Tendsto (fun N => SquareHats.step N ^ 2 * J) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using (step_limit.pow 2).mul_const J
  have hv := ((((hB.const_mul C).const_mul 4).add
    (((hJ.const_mul (C^3)).const_mul A).sqrt)).const_mul 2).const_mul (A^3)
  filter_upwards [hrad.eventually_lt_const hr,hv.eventually_lt_const hmd] with N hN h
  exact ⟨hN.le,h.le⟩

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! The two-sided interpolation error in the gradient pairing. -/

open ASM.Paper.Surface Filter Finset Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves SquareHats

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {U L : Ultrafilter ℕ} {δ ρ : ℝ} {Ω K P : Set Plane} {f g : Plane → ℝ}

private theorem cap (hU : K ⊆ liquid) (hρ : 0 < ρ)
    (hu : ∀ x ∈ Ω, ∀ y, dist y x ≤ ρ → y ∈ K) (hf : Effective.Test Ω f)
    (hP : K ⊆ P) (ht : ∀ᶠ N in atTop, ∀ i : Grid N K,
      closedBall (SquareHats.node i) (2*SquareHats.step N) ⊆ P) :
    ∃ a : ℝ, TestCap P a f ∧ ∀ᶠ N : ℕ in atTop,
      TestCap P (a/N) (SquareHats.residual N (meshRegion N K) f) := by
  obtain ⟨C,hC⟩ := hf.regular
  obtain ⟨B,hB,hb⟩ := test_bound hf
  have hc := hC.pos
  have hs (x) (hx : f x ≠ 0) : x ∈ K :=
    hu x (hf.2.2 (subset_tsupport _ hx)) x ((dist_self x).trans_le hρ.le)
  let a := 1+B+1000*C
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,⟨ha,fun _ hx => hP (hs _ hx),fun x => (hb x).trans (by unfold a; linarith),?_⟩,?_⟩
  · intro x y
    rw [dist_eq_norm]
    exact (hC.lip x y).trans (mul_le_mul_of_nonneg_right (by unfold a; linarith) (norm_nonneg _))
  filter_upwards [ht,eventually_gt_atTop 0] with N hN hn
  have ht' (i : Lattice) (hi : f (meshPoint N i) ≠ 0) : i ∈ meshRegion N K :=
    mem_filter.mpr ⟨mesh_open_site hn (hU (hs _ hi)).1,hs _ hi⟩
  obtain ⟨he,he'⟩ := SquareHats.error hn ht' hC
  have hd : 1000*C/N ≤ a/N := div_le_div_of_nonneg_right (by unfold a; linarith) (by positivity)
  refine ⟨by positivity,?_,fun x => (he x).trans hd,fun x y => (he' x y).trans
    (mul_le_mul_of_nonneg_right hd dist_nonneg)⟩
  intro x hx
  by_contra h
  apply hx
  rw [residual_apply,show f x = 0 from by_contra fun h' => h (hP (hs x h')),zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro i hi
  have hz : SquareHats.hat N i x = 0 := by
    by_contra hz
    have hk : dist x (meshPoint N i) ≤ SquareHats.step N := hat_loc hn hz
    exact h (hN ⟨i,hi⟩ (mem_closedBall.mpr (hk.trans (by linarith [dist_nonneg.trans hk]))))
  rw [hz,mul_zero]

theorem interpolation_cost (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) δ)
    (hk : IsCompact K) (hU : K ⊆ liquid) (hρ : 0 < ρ)
    (hu : ∀ x ∈ Ω, ∀ y, dist y x ≤ ρ → y ∈ K)
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ᶠ n in l,
      (R n).graph.size (diffusive n) (scale W n)
        ((labels R f - Network.interpolate (Effective.nodes SquareHats.node f) (hats R N K)) n)
          (labels R g n) ≤ d N ∧
      (R n).graph.size (diffusive n) (scale W n)
        (Network.interpolate (Effective.nodes SquareHats.node f) (hats R N K) n)
        ((labels R g - Network.interpolate (Effective.nodes SquareHats.node g) (hats R N K)) n)
          ≤ d N := by
  obtain ⟨P,hP,hP',hKP,ht⟩ := expansion hk hU
  obtain ⟨C,hC,hc⟩ := size_test hl h hP hP'
  obtain ⟨a,ha,ha'⟩ := cap hU hρ hu hf hKP ht
  obtain ⟨b,hb,hb'⟩ := cap hU hρ hu hg hKP ht
  let d (N : ℕ) := Network.pairCost C (a/N*b) + Network.pairCost C ((a+a/N)*(b/N))
  refine ⟨d,?_,?_⟩
  · have hh {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
        Tendsto (fun n => Network.pairCost C (f n)) atTop (𝓝 0) := by
      simpa only [Network.pairCost,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 4 ≠ 0),
        mul_zero,add_zero] using (((hf.pow 2).const_mul (C*C)).add
          ((hf.pow 4).const_mul (C*(1+C))))
    have ht₁ := tendsto_const_div_atTop_nhds_zero_nat a
    have ht₂ := tendsto_const_div_atTop_nhds_zero_nat b
    have ht₃ := ht₁.mul_const b
    have ht₄ := (ht₁.const_add a).mul ht₂
    rw [zero_mul] at ht₃
    rw [mul_zero] at ht₄
    simpa only [zero_add] using (hh ht₃).add (hh ht₄)
  filter_upwards [ha',hb'] with N h₁ h₂
  have he : Network.interpolate (Effective.nodes SquareHats.node f) (hats R N K) =
      labels R (f - SquareHats.residual N (meshRegion N K) f) := by
    rw [map_sub,← interpolate_hats,sub_sub_cancel]
  rw [interpolate_hats,interpolate_hats,he]
  filter_upwards [hc h₁ hb,hc (ha.sub h₁) h₂] with n hv hv'
  have hp (x : ℝ) : 0 ≤ Network.pairCost C x := by unfold Network.pairCost; positivity
  exact ⟨hv.trans (le_add_of_nonneg_right (hp _)),hv'.trans (le_add_of_nonneg_left (hp _))⟩

theorem approx_interpolants (hl : (U : Filter ℕ) ≤ atTop) (hL : (L : Filter ℕ) ≤ atTop)
    (h : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) δ)
    (hk : IsCompact K) (hU : K ⊆ liquid) (hρ : 0 < ρ)
    (hu : ∀ x ∈ Ω, ∀ y, dist y x ≤ ρ → y ∈ K)
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    Network.ApproxInterpolants U L (fun n => (R n).graph) diffusive (scale W) (labels R)
      (fun N => hats R N K) (fun _ => SquareHats.node) f g := by
  obtain ⟨d,hd,ht⟩ := interpolation_cost hl h hk hU hρ hu hf hg
  exact ⟨d,hd.mono_left hL,(ht.filter_mono hL).mono fun _ hn => hn.mono fun _ h => h.1,
    (ht.filter_mono hL).mono fun _ hn => hn.mono fun _ h => h.2⟩

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Matrix representation of the physical limiting resolvent forms,
for either orientation law on the boards. -/

open ASM.Paper.Surface Filter Finset Metric MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat

theorem liquid_exhaustion :
    ∃ Λ : ℕ → Set Plane, (∀ n, IsOpen (Λ n)) ∧ Monotone Λ ∧ liquid = ⋃ n, Λ n ∧
      ∀ n, IsCompact (closure (Λ n)) ∧ closure (Λ n) ⊆ liquid := by
  let Λ (n : ℕ) := {x | 1 / ((n:ℝ)+1) < infDist x liquidᶜ}
  have hc := (lipschitz_infDist_pt liquidᶜ).continuous
  have hs (n) : closure (Λ n) ⊆ liquid := by
    have ht : closure (Λ n) ⊆ {x | 1 / ((n:ℝ)+1) ≤ infDist x liquidᶜ} :=
      closure_minimal (fun x hx => show 1 / ((n:ℝ)+1) ≤ infDist x liquidᶜ from
        le_of_lt (show 1 / ((n:ℝ)+1) < infDist x liquidᶜ from hx)) (isClosed_le continuous_const hc)
    intro x hx
    by_contra h
    have hp : 1 / ((n:ℝ)+1) ≤ infDist x liquidᶜ := ht hx
    rw [infDist_zero_of_mem (show x ∈ liquidᶜ from h)] at hp
    exact (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)).not_ge hp
  refine ⟨Λ,fun _ => isOpen_lt continuous_const hc,?_,?_,fun n =>
    ⟨compact_square.of_isClosed_subset isClosed_closure ((hs n).trans liquid_subset),hs n⟩⟩
  · intro i j hij x hx
    change 1 / ((j:ℝ)+1) < infDist x liquidᶜ
    change 1 / ((i:ℝ)+1) < infDist x liquidᶜ at hx
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) _)) hx
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun n => subset_closure.trans (hs n))
  intro x hx
  have hn : (liquidᶜ : Set Plane).Nonempty := ⟨0,fun h => lt_irrefl (0:ℝ) h.1.1.1⟩
  exact Set.mem_iUnion.mpr (exists_nat_one_div_lt
    ((open_liquid.isClosed_compl.notMem_iff_infDist_pos hn).mp (fun h => h hx)))

namespace Edge
open Moves SquareHats
variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ : ℝ} {Ω : Set Plane}

local instance : IsFiniteMeasure (volume.restrict AlternatingHeight.square) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact compact_square.measure_lt_top⟩

theorem on_region (hl : (U : Filter ℕ) ≤ atTop) (hδ : 0 < δ)
    (h : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) δ)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hs : closure Ω ⊆ liquid) :
    ∃ A C, Effective.OnRegion (Basis.finTwoProd ℝ) (volume.restrict AlternatingHeight.square)
      Ω A (physicalForm U R) C := by
  obtain ⟨ρ,hρ,hU⟩ := hk.exists_cthickening_subset_open open_liquid hs
  let K := cthickening ρ (closure Ω)
  have hu (x) (hx : x ∈ Ω) (y) (hy : dist y x ≤ ρ) : y ∈ K :=
    mem_cthickening_of_dist_le y x ρ _ (subset_closure hx) hy
  have hK : IsCompact K := hk.cthickening
  have hr (x) (hx : x ∈ Ω) := SmoothGrid.liquid_regular (hs (subset_closure hx))
  obtain ⟨C,hC,hc⟩ := hats_control hl h hK hU
  have hC' : 1 ≤ max C 6 := hC.trans (le_max_left _ _)
  suffices ht : ∃ A, Effective.OnRegion (Basis.finTwoProd ℝ)
      (volume.restrict AlternatingHeight.square) Ω A (physicalForm U R)
      (81 * ((1/2) * max C 6 * (81*81))) from ht.imp fun _ h => ⟨_,h⟩
  refine Network.local_matrix (l := U) (U := U) (e := Basis.finTwoProd ℝ)
    (Ω := Ω) (μ := volume.restrict AlternatingHeight.square) (C := max C 6) (L := 81)
    (V := fun n => Board (sites n) (W n)) (E := fun n => Edge (Board (sites n) (W n)))
    (b := diffusive) (c := scale W)
    (G := fun n => (R n).graph) (F := labels R) (I := fun N => Grid N K)
    (r := SquareHats.step) (P := fun N => SquareHats.cells N K) (p := fun _ => SquareHats.node)
    (z := fun _ => coord) (S := fun N => neighbors N K) (u := fun N => hats R N K)
    ho (by norm_num) hC' (diffusion_pos hl) (scale_pos W) ?_ ?_ (step_limit.mono_left hl)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (scale_one_mass W n).trans_le hC'
  · exact fun _ => score_bound hl h hr
  · exact (grid_filled hU hρ hu).filter_mono hl
  · exact ((eventually_gt_atTop 0).filter_mono hl).mono fun _ hn => grid_sites hn K
  · apply Eventually.of_forall
    intro N i
    refine ⟨?_,(degree_coord i).2⟩
    apply le_trans _ (degree i)
    apply Nat.cast_le.mpr
    exact le_of_eq (congrArg card (Finset.filter_congr_decidable _ _ _))
  · exact (hc.filter_mono hl).mono fun _ hn j => (hn j).mono (le_max_left _ _)
  · intro f g hf hg
    obtain ⟨B,hB⟩ := partition_test hl hδ h hK hU hρ hu hf hg
    exact ⟨B,(hB.filter_mono hl).mono fun _ hn => hn _ (le_max_right _ _)⟩
  · exact fun _ _ => approx_interpolants hl hl h hK hU hρ hu

theorem represents (hl : (U : Filter ℕ) ≤ atTop) (hδ : 0 < δ)
    (h : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) δ) :
    ∃ A, Effective.Represents (Basis.finTwoProd ℝ) (volume.restrict AlternatingHeight.square)
      liquid A (physicalForm U R) := by
  obtain ⟨Λ,ho,hm,hu,hk⟩ := liquid_exhaustion
  exact Effective.glue ho hm hu fun n => on_region hl hδ h (ho n) (hk n).1 (hk n).2

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! Remove the bounded additive discrepancy in the trace estimate
by scaling the smooth test. -/

open ASM.Paper.Surface Finset Filter Metric MeasureTheory Module
open scoped Classical Topology ContDiff

namespace AlternatingHeight.Heat.Effective

variable {Ω : Set Plane} {A : Plane → Fin 2 → Fin 2 → ℝ}
    {P : (Plane → ℝ) → (Plane → ℝ) → ℝ} {B L : ℝ}

local notation "e₂" => Basis.finTwoProd ℝ
local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict AlternatingHeight.square

private theorem no_cost {x y b : ℝ} (h : ∀ t : ℝ, t^2 * x ≤ t^2 * y + b) : x ≤ y := by
  by_contra! hd
  obtain ⟨t,ht⟩ := exists_gt (max 1 (b/(x-y)))
  have hp : 1 < t := (le_max_left _ _).trans_lt ht
  have hu := (div_lt_iff₀ (sub_pos.mpr hd)).mp ((le_max_right _ _).trans_lt ht)
  have hv := mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith only [hp]) (sub_pos.mpr hd).le
  linarith only [hu,hv,h t]

theorem Represents.controls_of_cost (h : Represents e₂ ν liquid A P)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hb : ∀ f, Test Ω f → ∀ i, (∫ z in Ω, grad e₂ f z i ^ 2) ≤ L * P f f + B) :
    Controls μ A L := by
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact compact_square.measure_lt_top⟩
  have hs : Ω ⊆ liquid := subset_closure.trans hu
  have he : (ν).restrict Ω = μ := by
    rw [Measure.restrict_restrict ho.measurableSet,Set.inter_eq_self_of_subset_left (hs.trans liquid_subset)]
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  obtain ⟨_,hc⟩ := h.coeff ho hk hu
  rw [he] at hc
  have hEval (f) (hf : Test Ω f) : P f f = energy e₂ μ A f := by
    have hh : mixed e₂ ((ν).restrict Ω) A f f = mixed e₂ ν A f f := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [fun i => (hf.grad e₂ i).out hx]
    rw [he,h.eval _ _ (hf.mono hs) (hf.mono hs)] at hh
    exact hh.symm
  refine controls_of_energy (e := e₂) ho (ae_restrict_mem ho.measurableSet)
    (fun i j => (hc.mem i j).integrable (by norm_num)) ?_
  intro f hf i
  apply no_cost (b := B)
  intro t
  let g : Plane → ℝ := fun _ => t
  have hg := hf.mul (ψ := g) contDiff_const
  have h₁ (z : Plane) (j : Fin 2) : grad e₂ (f*g) z j = t * grad e₂ f z j := by
    rw [grad_mul e₂ hf.1 (show ContDiff ℝ ∞ g from contDiff_const)]
    simp [grad,g]
  have h₂ (z : Plane) : quad (A z) (grad e₂ (f*g) z) = t^2 * quad (A z) (grad e₂ f z) := by
    simp only [quad,mul_sum,h₁]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hh := hb _ hg i
  rw [hEval _ hg] at hh
  simp only [energy,h₁,h₂,mul_pow,integral_const_mul] at hh
  unfold energy
  exact hh.trans_eq (by ring)

end AlternatingHeight.Heat.Effective

end

noncomputable section
/-! The activity, energy and equation inputs to recovery on a liquid patch. -/

open ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Descend
open Moves Edge Effective

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {J L δ : ℝ} {Ω : Set Plane} {a : Plane → ℝ}
    {M : Plane → Fin 2 → Fin 2 → ℝ}

local notation "e₂" => Basis.finTwoProd ℝ
local notation "m" => fun n => scaledMass (R n)
local notation "A" => fun n => operator (R n)
local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "l" => (U : Filter ℕ)

theorem MeanLaw.controls (h : MeanLaw l R Ω a) (hl : l ≤ atTop)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in l, Compares (R n) J)
    (ha : Activity μ Ω a L l m (labels R)) (hδ : ∀ᶠ n in l, Bulk (R n) δ)
    (hM : Represents e₂ ν liquid M (physicalForm U R)) : ∃ b, 0 ≤ b ∧ Effective.Controls μ M b := by
  obtain ⟨C,hC,hc⟩ := gradient_estimate ho hk hu
  refine ⟨2^27*J*C,by positivity,hM.controls_of_cost (B := (2^27*J + 1)*C) ho hk hu ?_⟩
  intro f hf i
  exact (h.smooth_cost hl ho hk hu hC hc hJ hR ha hδ hf i).trans_eq (by ring)

theorem MeanLaw.patch (h : MeanLaw l R Ω a) (hl : l ≤ atTop)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in l, Compares (R n) J)
    (ha : Activity μ Ω a L l m (labels R)) (hδ : ∀ᶠ n in l, Bulk (R n) δ)
    (hM : Represents e₂ ν liquid M (physicalForm U R))
    (he : Equation e₂ μ Ω a M l m A (labels R)) :
    Effective.Patch e₂ ν Ω a M (physicalForm U R) l m A (labels R) := by
  have hr (z) (hz : z ∈ Ω) := SmoothGrid.liquid_regular (hu (subset_closure hz))
  have ht : (ν).restrict Ω = μ := by
    rw [Measure.restrict_restrict ho.measurableSet,Set.inter_eq_self_of_subset_left
      ((subset_closure.trans hu).trans liquid_subset)]
  refine ⟨⟨L,?_⟩,fun _ => label_bound hl hδ hr,fun _ _ => mass_close hl hδ hr,
    fun _ _ => label_both hl hδ hr,?_,?_,?_⟩ <;> rw [ht]
  · exact ha
  · exact h.controls hl ho hk hu hJ hR ha hδ hM
  · exact h.regular hl ho hk hu hJ hR ha
  · exact he

theorem MeanLaw.rule_patch (D : MassLaw.Rule) (h : MeanLaw l R Ω D.activity)
    (hl : l ≤ atTop) (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in l, Compares (R n) J)
    (ha : ∀ n, D.Realizes (R n)) (hδ : ∀ᶠ n in l, Bulk (R n) δ)
    (hM : Represents e₂ ν liquid M (physicalForm U R))
    (he : Equation e₂ μ Ω D.activity M l m A (labels R)) :
    Effective.Patch e₂ ν Ω D.activity M (physicalForm U R) l m A (labels R) := by
  obtain ⟨_,hd⟩ := D.effective W ha ho hk hu hl
  exact h.patch hl ho hk hu hJ hR hd hδ hM he

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Symmetry of two directional derivatives, up to pairs of nearby moves.
For distant pairs the two mixed differences agree around each square. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Edge

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

local notation "Mark" => Edge (Board S W)

structure Crossing (far : Mark → Mark → Prop) where
  e : Mark
  f : Mark
  g : Mark
  k : Mark
  i : Bool
  j : Bool
  sq : Square e f g k i j
  sep : far e f

namespace Crossing

variable {far : Edge (Board S W) → Edge (Board S W) → Prop}

def key (s : Crossing far) := (s.e,s.f,s.i,s.j)

theorem key_inj : Function.Injective (key (far := far)) := by
  rintro ⟨e,f,g,k,i,j,h,a⟩ ⟨e',f',g',k',i',j',h',a'⟩ ht
  simp only [key,Prod.mk.injEq] at ht
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := h.unique h'
  rfl

instance : Fintype (Crossing far) := Fintype.ofInjective _ key_inj

variable (R : Rank (Board S W)) (F : Board S W → ℝ)

variable (d : Separation far) {a b : Edge (Board S W) → ℝ} (ha : Transported far a) (hb : Transported far b)
include ha hb d

end Crossing

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! A parallel link pays for at most one distant crossing per endpoint. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Edge.Crossing

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
    {far : Edge (Board S W) → Edge (Board S W) → Prop}

local notation "Mark" => Edge (Board S W)

private theorem side_recovers {f g : Mark} {i j : Bool} (h : f.side i = g.side j)
    (k : f.side (!i) = g.side (!j)) : f = g ∧ i = j := by
  cases i <;> cases j <;> simp only [side_true,side_false,Bool.not_false,Bool.not_true] at h k
  · exact ⟨Edge.ext h k,rfl⟩
  · exact (f.lt.not_ge (by rw [h,k]; exact g.lt.le)).elim
  · exact (f.lt.not_ge (by rw [h,k]; exact g.lt.le)).elim
  exact ⟨Edge.ext k h,rfl⟩

theorem recover {s t : Crossing far} (he : s.e = t.e) (hg : s.g = t.g) (hi : s.i = t.i) :
    s = t := by
  have h : s.f.side s.j = t.f.side t.j := by rw [← s.sq.common,← t.sq.common,he,hi]
  have k : s.f.side (!s.j) = t.f.side (!t.j) := by rw [s.sq.col,t.sq.col,hg,hi]
  obtain ⟨hf,hj⟩ := side_recovers h k
  apply key_inj
  rw [key,key,he,hf,hi,hj]

theorem sum_parallel (R : Rank (Board S W)) (q : Mark → ℝ) (i : Bool) :
    (∑ s : Crossing far with s.i = i,
      R.graph.mass s.e * R.graph.mult s.f / R.graph.len s.f * (q s.e - q s.g)^2) ≤
    ∑ e, ∑ g, R.graph.link R.z R.coeff e g * (q e - q g)^2 := by
  let w (p : Mark × Mark) := R.graph.link R.z R.coeff p.1 p.2 * (q p.1 - q p.2)^2
  rw [← show (∑ p, w p) = _ from Fintype.sum_prod_type w]
  apply sum_le_sum_of_injOn (fun s => (s.e,s.g))
  · intro s hs t ht h
    exact recover (congrArg Prod.fst h) (congrArg Prod.snd h)
      ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)
  · exact subset_univ _
  · intro s _
    unfold w
    rw [s.sq.link R]
  · intro p _ _
    exact mul_nonneg (R.link_nonneg _ _) (sq_nonneg _)

theorem parallel_cost (R : Rank (Board S W)) (q : Mark → ℝ) (i : Bool)
    (hr : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e) :
    (∑ s : Crossing far with s.i = i,
      R.graph.mass s.e * R.graph.mult s.f / R.graph.len s.f * (q s.e - q s.g)^2) ≤
    2 * R.graph.form R.z R.coeff q := by
  refine (sum_parallel R q i).trans ?_
  rw [Network.form_dirichlet]
  have hn : 0 ≤ ∑ e, R.graph.kappa R.z R.coeff e * q e ^ 2 :=
    sum_nonneg fun e _ => mul_nonneg (hr e) (sq_nonneg _)
  linarith only [hn]

end AlternatingHeight.Heat.Edge.Crossing
