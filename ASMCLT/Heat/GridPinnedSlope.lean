module

public import ASMCLT.Heat.GridPinned
public import ASMCLT.Heat.RunMomentAverage

@[expose] public section

noncomputable section
/-! A long monotone interval through a point forces one of four centered
displacements to be large. The mean slope is only needed on those axes. -/

open ASM.Paper ASM.Paper.Surface Finset Real
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Contour Sweep

variable {n r k R : ℕ} {S : Finset Lattice} {W : ASM n} {M : ASM n}
  {p d : Lattice} {a ρ : ℝ} {v : Plane}

theorem RawRun.half (h : RawRun M p k) (hr : r ≤ k/2) :
    ∃ d, UnitDir d ∧ |signed M (p+r • d) - signed M p| = (r:ℤ) := by
  obtain ⟨q,d,hd,hp,hs⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hp
  by_cases hi' : i+r < k
  · refine ⟨d,hd,?_⟩
    rw [add_assoc,← add_smul,hs _ hi',hs _ hi]
    rw [abs_of_nonneg (by omega)]
    omega
  refine ⟨-d,hd.neg,?_⟩
  have he : q+i • d+r • (-d) = q+(i-r) • d := by
    rw [smul_neg,← sub_eq_add_neg,sub_eq_iff_eq_add,add_assoc,← add_smul,Nat.sub_add_cancel (by omega)]
  rw [he,hs _ (by omega : i-r < k),hs _ hi]
  rw [abs_of_nonpos (by omega)]
  omega

private theorem signed_plane (hv : 2*a ≤ depth v) (hd : UnitDir d) (r : ℕ) :
    |2*planeAt v.1 v.2 (r • d) - ((↑(r • d).1:ℝ) + (r • d).2)| ≤ (1-4*a)*r := by
  change 2*a ≤ min (min v.1 (1-v.1)) (min v.2 (1-v.2)) at hv
  simp only [le_min_iff] at hv
  have h₁ := mul_le_mul_of_nonneg_right hv.1.1 (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right hv.1.2 (Nat.cast_nonneg r)
  have h₃ := mul_le_mul_of_nonneg_right hv.2.1 (Nat.cast_nonneg r)
  have h₄ := mul_le_mul_of_nonneg_right hv.2.2 (Nat.cast_nonneg r)
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp [planeAt,ex,ey,abs_le] <;> constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem disp_extreme (x : Board S W) (hv : 2*a ≤ depth v) (hd : UnitDir d)
    (hs : |signed x.val (p+r • d) - signed x.val p| = (r:ℤ)) :
    2*a*r ≤ |Board.disp p (p+r • d) x - planeAt v.1 v.2 (r • d)| := by
  let b : ℝ := (↑(r • d).1:ℝ) + (r • d).2
  have he : |2 * Board.disp p (p+r • d) x - b| = (r:ℝ) := by
    have hz : 2 * (table x.val (p+r • d) - table x.val p) -
        ((r • d).1 + (r • d).2) = signed x.val (p+r • d) - signed x.val p := by
      simp only [signed,Prod.fst_add,Prod.snd_add]
      ring
    unfold Board.disp Board.anchored b
    exact_mod_cast ((congrArg abs hz).trans hs)
  have ht := abs_sub_le (2 * Board.disp p (p+r • d) x) (2 * planeAt v.1 v.2 (r • d)) b
  rw [he,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  unfold b at ht
  linarith only [ht,signed_plane hv hd r]

private theorem centered_mean (x : Board S W) (p q : Lattice) :
    Board.centered p q x = Board.disp p q x - (Board.mean S W 0 q - Board.mean S W 0 p) := by
  have he := Board.centered_add 0 p q x
  simp only [Board.mean,zero_add,Board.centered,Board.disp,Board.anchored,Int.cast_sub] at he ⊢
  linarith only [he]

private theorem tax_axis (p : Lattice) (hd : UnitDir d) (r : ℕ) :
    tax p (p+r • d) = r := by
  rcases hd with rfl|rfl|rfl|rfl <;> simp [tax,ex,ey]

private def axes : Finset Lattice := {ex,ey,-ex,-ey}

theorem rawRun_at_scale (S : Finset Lattice) (W : ASM n) (p : Lattice)
    (ha : 0 < a) (hv : 2*a ≤ depth v) (hr : r ≤ k/2)
    (hm : ∀ d, UnitDir d →
      |Board.mean S W 0 (p+r • d) - Board.mean S W 0 p - planeAt v.1 v.2 (r • d)| ≤ a*r) :
    (𝔼 x : Board S W, if RawRun x.val p k then (1:ℝ) else 0) ≤
      8 * exp (-(a^2/4)*r) := by
  let f (x : Board S W) (d : Lattice) : ℝ :=
    if a*r ≤ |Board.centered p (p+r • d) x| then 1 else 0
  have hf (x) (d) : 0 ≤ f x d := by unfold f; split <;> norm_num
  have hb (x : Board S W) :
      (if RawRun x.val p k then (1:ℝ) else 0) ≤ ∑ d ∈ axes, f x d := by
    split
    next h =>
      obtain ⟨d,hd,hs⟩ := h.half hr
      have he := (disp_extreme x hv hd hs).trans (abs_sub_le _
        (Board.mean S W 0 (p+r • d) - Board.mean S W 0 p) _)
      have hc : a*r ≤ |Board.centered p (p+r • d) x| := by
        rw [centered_mean]
        linarith only [he,hm d hd]
      have hg : d ∈ axes := by simpa [axes,UnitDir] using hd
      exact le_trans (by simp only [f,ite_eq_left hc,le_refl]) (single_le_sum (f := f x) (fun y _ => hf x y) hg)
    exact sum_nonneg (fun d _ => hf x d)
  refine (expect_le_expect fun x _ => hb x).trans ?_
  rw [expect_sum_comm]
  have ht : a/2 ≤ 1 := by
    change 2*a ≤ min (min v.1 (1-v.1)) (min v.2 (1-v.2)) at hv
    simp only [le_min_iff] at hv
    linarith only [hv.1.1,hv.1.2]
  have hu (d) (hd : d ∈ axes) : (𝔼 x, f x d) ≤ 2 * exp (-(a^2/4)*r) := by
    have hh : UnitDir d := by simpa [axes,UnitDir] using hd
    refine (Board.deviation S W p (p+r • d) (a*r) (by positivity) ht).trans_eq ?_
    rw [tax_axis p hh,Int.cast_natCast]
    congr 2
    ring
  refine (sum_le_sum hu).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show #axes = 4 by decide]
  push_cast
  ring

theorem rawRun_tail_truncated (ha : 0 < a) (hρ : 0 < ρ) (R₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n : ℕ} (S : Finset Lattice) (W : ASM n) (p : Lattice) (v : Plane) (R N : ℕ),
      2*a ≤ depth v → ρ*N ≤ R →
      (∀ d, UnitDir d → ∀ r : ℕ, R₀ ≤ r → r ≤ R →
        |Board.mean S W 0 (p+r • d) - Board.mean S W 0 p - planeAt v.1 v.2 (r • d)| ≤ a*r) →
      ∀ k : ℕ, (𝔼 x : Board S W, if RawRun x.val p k then (1:ℝ) else 0) ≤
        C * exp (-c*(min k (2*N):ℕ)) := by
  let θ := min (1/2) (ρ/2)
  let b := a^2/4
  have hb : 0 < b := by unfold b; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨8*exp (b*(R₀+1)),b*θ,by positivity,by positivity,?_⟩
  intro n S W p v R N hv hR hm k
  let r := min (k/2) R
  let t := min k (2*N)
  have h₁ : θ*t ≤ (k/2:ℕ) + (1:ℝ) := by
    have ht : (t:ℝ) ≤ 2*(k/2:ℕ)+(2:ℝ) := by
      exact_mod_cast (show t ≤ 2*(k/2)+2 by unfold t; omega)
    linarith only [ht,mul_le_mul_of_nonneg_right (show θ ≤ 1/2 from min_le_left _ _)
      (Nat.cast_nonneg t)]
  have h₂ : θ*t ≤ (R:ℝ) := by
    have ht : (t:ℝ) ≤ 2*N := by exact_mod_cast (min_le_right k (2*N))
    linarith only [hR,mul_le_mul_of_nonneg_left ht hθ.le,
      mul_le_mul_of_nonneg_right (show θ ≤ ρ/2 from min_le_right _ _) (Nat.cast_nonneg N)]
  have he : θ*t ≤ (r:ℝ)+1 := by
    unfold r
    rw [Nat.cast_min (k/2) R,← min_add_add_right]
    exact le_min h₁ (by linarith only [h₂])
  rw [mul_assoc,← exp_add]
  by_cases hr : R₀ ≤ r
  · refine (rawRun_at_scale S W p ha hv (show r ≤ k/2 from min_le_left _ _)
      (fun d hd => hm d hd r hr (min_le_right _ _))).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    change -b*r ≤ b*(R₀+1) + -(b*θ)*t
    linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_nonneg hb.le (Nat.cast_nonneg R₀)]
  have hn : 0 ≤ b*(R₀+1) + -(b*θ)*t := by
    have hr' : (r:ℝ) ≤ R₀ := by exact_mod_cast (le_of_not_ge hr)
    linarith only [mul_le_mul_of_nonneg_left (he.trans (add_le_add hr' le_rfl)) hb.le]
  apply le_trans _ (show (1:ℝ) ≤ 8 * exp (b*(R₀+1) + -(b*θ)*t) by
    linarith only [one_le_exp hn])
  apply expect_le univ_nonempty
  intro x _
  split <;> norm_num

theorem rawRun_tail_all (ha : 0 < a) (hρ : 0 < ρ) (R₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n : ℕ} (S : Finset Lattice) (W : ASM n) (p : Lattice) (v : Plane) (R : ℕ),
      2*a ≤ depth v → ρ*n ≤ R →
      (∀ d, UnitDir d → ∀ r : ℕ, R₀ ≤ r → r ≤ R →
        |Board.mean S W 0 (p+r • d) - Board.mean S W 0 p - planeAt v.1 v.2 (r • d)| ≤ a*r) →
      ∀ k : ℕ, (𝔼 x : Board S W, if RawRun x.val p k then (1:ℝ) else 0) ≤
        C * exp (-c*(min k (2*n):ℕ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := rawRun_tail_truncated ha hρ R₀
  exact ⟨C,c,hC,hc,fun {n} S W p v R => h S W p v R n⟩

theorem rawRun_tail (ha : 0 < a) (hρ : 0 < ρ) (R₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n : ℕ} (S : Finset Lattice) (W : ASM n) (p : Lattice) (v : Plane) (R : ℕ),
      2*a ≤ depth v → ρ*n ≤ R →
      (∀ d, UnitDir d → ∀ r : ℕ, R₀ ≤ r → r ≤ R →
        |Board.mean S W 0 (p+r • d) - Board.mean S W 0 p - planeAt v.1 v.2 (r • d)| ≤ a*r) →
      ∀ k : ℕ, k ≤ 2*n → (𝔼 x : Board S W, if RawRun x.val p k then (1:ℝ) else 0) ≤
        C * exp (-c*k) := by
  obtain ⟨C,c,hC,hc,h⟩ := rawRun_tail_all ha hρ R₀
  refine ⟨C,c,hC,hc,?_⟩
  intro n S W p v R hv hR hm k hk
  simpa only [min_eq_left hk] using h S W p v R hv hR hm k

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Exponential tails for every lattice point in a fixed neighborhood.
The constants are uniform on compact sets of regular points. -/

open ASM.Paper ASM.Paper.Surface Filter Metric Finset
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat
open Moves SmoothGrid

variable {n A B : ℕ} {p q : Lattice} {W : ASM n} {S : Finset Lattice}
  {C c D d : ℝ} {U V : Set Plane}

theorem Edge.RunTail.mono (h : Edge.RunTail S W p A C c)
    (ha : A ≤ B) (hC : C ≤ D) (hd : 0 < d) (hc : d ≤ c) :
    Edge.RunTail S W p B D d := by
  refine ⟨h.margin.trans_le ha,h.const_pos.trans_le hC,hd,?_⟩
  intro q hq k hk
  have hs := smaller_square (z := p) (Nat.div_le_div_left ha h.margin) hq
  refine (h.tail q hs k hk).trans ?_
  have := h.const_pos
  gcongr
  exact this.le.trans hC

def HasRuns (U : Set Plane) : Prop :=
  ∃ (A : ℕ) (C c : ℝ), 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ p : Lattice, meshPoint n p ∈ U → ∀ W : ASM n, Edge.RunTail (sites n) W p A C c

theorem HasRuns.subset (h : HasRuns V) (hu : U ⊆ V) : HasRuns U := by
  obtain ⟨A,C,c,ha,hC,hc,h⟩ := h
  exact ⟨A,C,c,ha,hC,hc,h.mono fun _ he p hp => he p (hu hp)⟩

theorem HasRuns.union (hu : HasRuns U) (hv : HasRuns V) : HasRuns (U ∪ V) := by
  obtain ⟨A,C,c,ha,hC,hc,h⟩ := hu
  obtain ⟨B,D,d,_,_,hd,h'⟩ := hv
  refine ⟨max A B,max C D,min c d,ha.trans_le (le_max_left _ _),
    hC.trans_le (le_max_left _ _),lt_min hc hd,?_⟩
  filter_upwards [h,h'] with n hn hn'
  rintro p (hp|hp) W
  · exact (hn p hp W).mono (le_max_left _ _) (le_max_left _ _) (lt_min hc hd) (min_le_left _ _)
  exact (hn' p hp W).mono (le_max_right _ _) (le_max_right _ _) (lt_min hc hd) (min_le_right _ _)

theorem mesh_close (hn : 0 < n) (hA : 0 < A) (hq : q ∈ Sweep.square p (n/A)) :
    dist (meshPoint n q) (meshPoint n p) ≤ 1/(A:ℝ) := by
  have hs : (↑(n/A):ℝ) ≤ 1/(A:ℝ)*n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n A
  have hh : |(q.1:ℝ)-p.1| ≤ (↑(n/A):ℝ) ∧ |(q.2:ℝ)-p.2| ≤ (↑(n/A):ℝ) := by
    generalize n/A = k at hq ⊢
    exact_mod_cast Sweep.mem_square.mp hq
  simp only [meshPoint,Prod.dist_eq,Real.dist_eq,← sub_div,abs_div,Nat.abs_cast,
    max_le_iff,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact ⟨hh.1.trans hs,hh.2.trans hs⟩

theorem SmoothGrid.Regular.runs {z : Plane} (h : SmoothGrid.Regular z) :
    ∃ ρ : ℝ, 0 < ρ ∧ HasRuns (ball z ρ) := by
  let v := AlternatingHeight.grad candidate z
  have ha : 0 < depth v := Tension.depth_iff.mpr h.2.2
  obtain ⟨ρ,hρ,r₀,_,hm⟩ := h.mean (half_pos ha)
  obtain ⟨C,c,hC,hc,he⟩ := Edge.rawRun_tail (half_pos ha) (half_pos hρ) r₀
  obtain ⟨A,hA⟩ := exists_nat_gt (2/ρ)
  have hA' : 0 < A := Nat.cast_pos.mp (lt_trans (by positivity) hA)
  have hδ : 1/(A:ℝ) < ρ/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hρ).mp hA]
  refine ⟨ρ/2,half_pos hρ,A,C,c,hA',hC,hc,?_⟩
  filter_upwards [hm,eventually_ge_atTop A] with n hn hn'
  intro p hp W
  have ht : 0 < n := hA'.trans_le hn'
  refine ⟨hA',hC,hc,?_⟩
  intro q hq
  have hq' : dist (meshPoint n q) z < ρ := by
    apply (dist_triangle _ (meshPoint n p) _).trans_lt
    linarith only [mem_ball.mp hp,mesh_close ht hA' hq,hδ]
  apply he (sites n) W q v ⌊ρ*n⌋₊ (by linarith) _ (fun d hd r hr hR =>
    (hn q hq' W r hr hR).axis hd)
  have h₀ : (2:ℝ)/ρ < n := hA.trans_le (Nat.cast_le.mpr hn')
  linarith only [(div_lt_iff₀ hρ).mp h₀,Nat.lt_floor_add_one (ρ*n)]

theorem IsCompact_runs (hk : IsCompact U) (hu : ∀ z ∈ U, SmoothGrid.Regular z) : HasRuns U := by
  refine hk.induction_on ?_ (fun _ _ hs h => h.subset hs) (fun _ _ => HasRuns.union) ?_
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,Eventually.of_forall fun _ _ h => h.elim⟩
  intro z hz
  obtain ⟨ρ,hρ,h⟩ := (hu z hz).runs
  exact ⟨ball z ρ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ),h⟩

end AlternatingHeight.Heat

end

noncomputable section
/-! Uniform divergence bounds for all bounded linear tests supported
in a compact region with run tails. -/

open ASM.Paper ASM.Paper.Surface Filter Metric Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat
open Moves

variable {n A : ℕ} {p : Lattice} {U : Set Plane} {L : ℝ}

theorem mesh_open_site (hn : 0 < n) (hp : meshPoint n p ∈ openSquare) : p ∈ sites n := by
  have h (j : ℤ) (hj : (j:ℝ)/n ∈ Set.Ioo (0:ℝ) 1) : 0 < j ∧ j < (n:ℤ) := by
    have ha := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hj.1
    have hb := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hj.2
    exact_mod_cast (show (0:ℝ) < j ∧ (j:ℝ) < n by constructor <;> linarith)
  have hx := h p.1 hp.1
  have hy := h p.2 hp.2
  rw [Moves.interior]
  omega

theorem HasRuns.interior (h : HasRuns U) (hk : IsCompact U) (hu : U ⊆ openSquare) :
    ∃ (A : ℕ) (C c : ℝ), 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ p, meshPoint n p ∈ U → Sweep.square p (n/A) ⊆ sites n ∧
        ∀ W : ASM n, Edge.RunTail (sites n) W p A C c := by
  obtain ⟨a,C,c,ha,hC,hc,he⟩ := h
  obtain ⟨d,hd,hm⟩ := Tension.compact_margin hk hu
  obtain ⟨b,hb⟩ := exists_nat_gt (2/d)
  let A := max a b
  have hA : 0 < A := ha.trans_le (le_max_left _ _)
  have hδ : 2*(1/(A:ℝ)) ≤ d := by
    have h₁ := hb.trans_le (Nat.cast_le.mpr (le_max_right a b))
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hd).mp h₁]
  refine ⟨A,C,c,hA,hC,hc,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro p hp
  refine ⟨?_,fun W => (hn p hp W).mono (le_max_left _ _) le_rfl hc le_rfl⟩
  intro q hq
  have h₁ := mesh_close hn' hA hq
  rw [dist_eq_norm] at h₁
  have h₂ := hd.trans_le (hm _ hp)
  have h₃ := (depth_shift h₂
    ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (hδ.trans (hm _ hp)))).2
  rw [add_sub_cancel] at h₃
  exact mesh_open_site hn' (Tension.depth_iff.mp (by linarith))

private theorem adjusted_slope (ha : 0 < A) (hL : 0 ≤ L) :
    max L ((A:ℝ)/n) ≤ A*(L+1/n) := by
  rw [mul_add,mul_one_div]
  have h₁ : (1:ℝ) ≤ A := by exact_mod_cast ha
  exact max_le (le_add_of_le_of_nonneg (le_mul_of_one_le_left hL h₁) (by positivity))
    (le_add_of_nonneg_left (by positivity))

theorem HasRuns.linear_moments (h : HasRuns U) (hk : IsCompact U) (hu : U ⊆ openSquare) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ R : Rank (Board (sites n) W),
      Edge.LocalRule R → ∀ T : Finset Lattice, (∀ p ∈ T, meshPoint n p ∈ U) →
      ∀ L : ℝ, 0 ≤ L → L ≤ 1 → ∀ w : Lattice → ℝ, (∀ p ∉ T, w p = 0) →
      (∀ p, |w p| ≤ 1) → (∀ p q, |w p-w q| ≤ L * (Sweep.tax p q:ℝ)) →
      (𝔼 x : Board (sites n) W, R.graph.lap (Board.linear w) x ^ 2) ≤
          K * (#T * (L+1/n)^2) ∧
      (𝔼 x : Board (sites n) W, R.graph.lap (Board.linear w) x ^ 4) ≤
          1 + K * (#T * (L+1/n)^2)^2 := by
  obtain ⟨A,C,c,hA,hC,_,he⟩ := h.interior hk hu
  let D := 125128 * Edge.budgetCost A (12*7) C c
  let F := 2*125128^2 * Edge.budgetCost A (12*14) C c
  have hd : 0 ≤ D := mul_nonneg (by norm_num) (Edge.budgetCost_nonneg _ _ hC.le _)
  have hf : 0 ≤ F := mul_nonneg (by norm_num) (Edge.budgetCost_nonneg _ _ hC.le _)
  refine ⟨max (D*A^2) (F*(A:ℝ)^4),by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop A] with n hs hn
  intro W R hR T ht L hl hl' w hw hb hv
  have h₀ := hA.trans_le hn
  have ha : (A:ℝ) ≤ max L ((A:ℝ)/n)*n :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hu' := max_le hl' ((div_le_one (by positivity : (0:ℝ) < n)).mpr (Nat.cast_le.mpr hn))
  have hx (p q : Lattice) : 0 ≤ (Sweep.tax p q:ℝ) := by unfold Sweep.tax; positivity
  obtain ⟨a,b⟩ := hR.linear_moments (fun p hp => (hs p (ht p hp)).2 W)
    (fun p hp => (hs p (ht p hp)).1) ha hu' hw hb
    (fun p q => (hv p q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx p q)))
  have hM := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (adjusted_slope (n := n) hA hl) 2) (Nat.cast_nonneg T.card)
  constructor
  · refine a.trans ((mul_le_mul_of_nonneg_left hM hd).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))
  refine b.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hM 2) hf).trans ?_))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (by positivity))

end AlternatingHeight.Heat

end

noncomputable section
/-! The size in the run bound is the side of the free square.
The ambient board may be arbitrarily larger. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Finset
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Embed Moves

variable {p : Plane} {α : ℝ}

theorem pinned_slope (hp : p ∈ openSquare) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ᶠ s : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {a c : Lattice}, Fits n s a → CoreBox a s c →
      NearTrace (plane p.1 p.2) (Embed.restrict s a W) (η*s) →
      ∀ r : ℕ, r₀ ≤ r → r ≤ s/8 → MeanNear (region s a) W c p α r := by
  obtain ⟨η,hη,r₀,hr₀,h⟩ := flat_displacement hp hα
  refine ⟨η/16,by positivity,r₀,hr₀,?_⟩
  filter_upwards [pinned_flat hη] with s hs
  intro n W a c fit hb ht
  exact h (hb.fits fit) hb.subregion (hs fit hb hp ht)

theorem pinned_runs (hp : p ∈ openSquare) :
    ∃ η C b : ℝ, 0 < η ∧ 0 < C ∧ 0 < b ∧ ∀ᶠ s : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {a c : Lattice}, Fits n s a → CoreBox a s c →
      NearTrace (plane p.1 p.2) (Embed.restrict s a W) (η*s) →
      ∀ k : ℕ, (𝔼 x : Board (region s a) W,
        if Edge.RawRun x.val c k then (1:ℝ) else 0) ≤ C * Real.exp (-b*(min k (2*s):ℕ)) := by
  have hα := half_pos (Tension.depth_iff.mpr hp)
  obtain ⟨η,hη,r₀,_,hm⟩ := pinned_slope hp hα
  obtain ⟨C,b,hC,hb,he⟩ := Edge.rawRun_tail_truncated hα
    (by norm_num : 0 < (1:ℝ)/16) r₀
  refine ⟨η,C,b,hη,hC,hb,?_⟩
  filter_upwards [hm,eventually_ge_atTop 16] with s hs hl
  intro n W a c fit hc ht
  have h₀ : (s:ℝ) ≤ 16*↑(s/8) := by exact_mod_cast (show s ≤ 16*(s/8) by omega)
  exact he (region s a) W c p (s/8) s (by linarith) (by linarith only [h₀])
    (fun _ hd r hr hR => (hs fit hc ht r hr hR).axis hd)

end AlternatingHeight.Heat.SmoothGrid
