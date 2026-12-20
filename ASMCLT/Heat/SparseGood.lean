module

public import ASMCLT.Heat.SparseUpperTaylor

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Sparse
open Moves Sweep Contour

section
/-! Truncation in the sparse regime uses one higher raw-run moment.
Neither the cutoff nor its error is required to be uniform in slope. -/

variable {n j k A : ℕ} {p q d : Lattice} {M : ASM n} {r : ℝ}

theorem Bad.budget (h : Bad p M k) (hk : 2 ≤ k) (hA : 0 < A) (hB : k ≤ n/A/6) :
    k ≤ Edge.budget A M p := by
  obtain ⟨q,hq,d,hd,he⟩ := h
  have hv : q ∈ Sweep.square p (n/A) := by
    rw [mem_square] at hq ⊢
    omega
  have hu : Edge.RawRun M q k := by
    refine ⟨q,d,Or.inr (Or.inr hd),segment_start (by omega),?_⟩
    intro i hi
    have ho : q+k • d ≤ q+i • d ∧ q+i • d ≤ q := by
      rcases hd with rfl|rfl <;> simp [ex,ey,Prod.le_def] <;> omega
    have hf : table M (q+i • d) = table M q :=
      le_antisymm (ordered M ho.2) (he ▸ ordered M ho.1)
    unfold signed
    rw [hf]
    rcases hd with rfl|rfl <;> simp [ex,ey] <;> omega
  have hn : k ≤ 2*n := by have := Nat.div_le_self n A; omega
  exact (Edge.le_span hv hq hn hu).trans ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

def cost (j : ℕ) (M : ASM n) (p : Lattice) (k : ℕ) :=
  if Bad p M k then (k:ℝ)^j else 0

theorem cost_nonneg (j : ℕ) (M : ASM n) (p : Lattice) (k : ℕ) : 0 ≤ cost j M p k := by
  unfold cost
  split <;> positivity

theorem badCost_cut (hA : 0 < A) (j : ℕ) (M : ASM n) (p : Lattice) {L : ℕ} (hL : 0 < L) :
    badCost A j M p ≤ (∑ k ∈ Icc 2 L, cost j M p k) +
      (Edge.budget A M p:ℝ)^(j+2) / L := by
  let b := Edge.budget A M p
  let t := Icc 2 (n/A/6)
  have ht (k) (hk : k ∈ t) : cost j M p k ≤
      (if k ≤ L then cost j M p k else 0) +
      (if k ≤ b then (b:ℝ)^(j+1) / L else 0) := by
    split
    · exact le_add_of_nonneg_right (by split <;> positivity)
    next h =>
      rw [zero_add]
      unfold cost
      split
      · next hh =>
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
        have hb : k ≤ b := hh.budget h₁ hA h₂
        rw [ite_eq_left hb,le_div_iff₀ (by positivity),pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _)
          (by exact_mod_cast (le_of_not_ge h).trans hb) (by positivity) (by positivity)
      split <;> positivity
  have hh := sum_le_sum ht
  rw [sum_add_distrib,← sum_filter,← sum_filter] at hh
  apply hh.trans
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => cost_nonneg ..)) ?_
  · intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hl⟩
  have hb : #(t.filter (· ≤ b)) ≤ b := by
    have hf : t.filter (· ≤ b) ⊆ Icc 1 b := by
      intro i hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨one_le_two.trans (mem_Icc.mp hi).1,hl⟩
    simpa using card_le_card hf
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (#(t.filter (· ≤ b)):ℝ) ≤ b by exact_mod_cast hb)
    (by positivity : 0 ≤ (b:ℝ)^(j+1) / L)).trans_eq (by dsimp [b]; ring)
end

section
/-! Uniform sparse defects in the interior local law. A run of k flat
steps on either backward ray has probability at most the kth power
of the corresponding fraction of flat steps. -/

variable {n j k A : ℕ} {p q d : Lattice} {M : ASM n} {r : ℝ}

open Embed

namespace Defect

def centre (k : ℕ) : Lattice := ((7*k:ℕ),(7*k:ℕ))

def tile (j k : ℕ) (T : Tile (14*k)) :=
  if ∃ q ∈ Sweep.square 0 (6*k), ∃ d, (d = -ex ∨ d = -ey) ∧
      T.valAt (centre k + q + k • d) = T.valAt (centre k + q)
    then (k:ℝ)^j else 0

private theorem inside (hq : q ∈ Sweep.square 0 (6*k)) (hd : d = -ex ∨ d = -ey) :
    centre k + q + k • d ∈ Moves.box (14*k) ∧ centre k + q ∈ Moves.box (14*k) := by
  rcases hd with rfl|rfl <;>
    simp [in_box,mem_square,centre,ex,ey,abs_le] at hq ⊢ <;> omega

theorem read (j k : ℕ) (M : ASM n) (p : Lattice) :
    tile j k (restrict (14*k) (p-centre k) M) = cost j M p k := by
  unfold tile cost Bad
  congr 1
  apply propext
  constructor
  · rintro ⟨q,hq,d,hd,h⟩
    obtain ⟨ha,hb⟩ := inside hq hd
    rw [restrict_read M _ ha,restrict_read M _ hb,← add_assoc,← add_assoc,
      sub_add_cancel] at h
    exact ⟨p+q,by simp [mem_square] at hq ⊢; omega,d,hd,sub_left_inj.mp h⟩
  rintro ⟨q,hq,d,hd,h⟩
  have ht : q-p ∈ Sweep.square 0 (6*k) := by simpa [mem_square] using hq
  obtain ⟨ha,hb⟩ := inside ht hd
  refine ⟨q-p,ht,d,hd,?_⟩
  rw [restrict_read M _ ha,restrict_read M _ hb,← add_assoc,← add_assoc,
    sub_add_cancel,show p+(q-p) = q by abel,h]

variable {N : ℕ} {v : Lattice}

private theorem sample_bound (j k : ℕ) (u : Period N v) :
    tile j k (sample (14*k) u) ≤ (k:ℝ)^j *
    ∑ q ∈ Sweep.square 0 (6*k), (Period.full (-ex) 0 k (Period.shift (centre k + q) u) +
      Period.full (-ey) 0 k (Period.shift (centre k + q) u)) := by
  have h (d q : Lattice) :
      0 ≤ Period.full d 0 k (Period.shift (centre k + q) u) := by
    unfold Period.full
    split <;> norm_num
  have hz (q) (_ : q ∈ Sweep.square 0 (6*k)) := add_nonneg (h (-ex) q) (h (-ey) q)
  unfold tile
  split
  · next ht =>
    obtain ⟨q,hq,d,hd,he⟩ := ht
    obtain ⟨ha,hb⟩ := inside hq hd
    rw [sample_read u ha,sample_read u hb] at he
    have hf : Period.full d 0 k (Period.shift (centre k + q) u) = 1 := by
      rw [Period.full,Period.shift_H,he,sub_self,mul_zero,ite_eq_left le_rfl]
    apply le_mul_of_one_le_right (by positivity)
    refine le_trans ?_ (single_le_sum hz hq)
    rcases hd with rfl|rfl
    · exact hf.ge.trans (le_add_of_nonneg_right (h _ _))
    exact hf.ge.trans (le_add_of_nonneg_left (h _ _))
  exact mul_nonneg (by positivity) (sum_nonneg hz)

variable [NeZero N] [Nonempty (Period N v)]

private theorem per_run (hx : 1-4*r ≤ (v.1:ℝ)/N) (hy : 1-4*r ≤ (v.2:ℝ)/N)
    (hd : d = -ex ∨ d = -ey) (p : Lattice) (k : ℕ) :
    (𝔼 u : Period N v, Period.full d 0 k (Period.shift p u)) ≤ (4*r)^k := by
  rw [Period.stationary p (Period.full d 0 k)]
  apply (Period.saturated N v d 0 (Period.backward_step hd) k).trans
  apply pow_le_pow_left₀
  · have hl : (0:ℝ)-1 ≤ Period.mean N v d := le_expect univ_nonempty fun u _ => by
      exact_mod_cast (Period.backward_step hd u).1
    push_cast
    linarith
  rcases hd with rfl|rfl <;> simp [Period.mean_plane,ex,ey] <;> linarith

def envelope (j k : ℕ) (r : ℝ) :=
  (k:ℝ)^j * ((2*(6*(k:ℝ))+1)^2 * ((4*r)^k + (4*r)^k))

theorem torus_bound (hx : 1-4*r ≤ (v.1:ℝ)/N) (hy : 1-4*r ≤ (v.2:ℝ)/N)
    (j k : ℕ) : torus (tile j k) N v ≤ envelope j k r := by
  refine (expect_le_expect (fun u _ => sample_bound j k u)).trans ?_
  rw [← mul_expect,expect_sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _q ∈ Sweep.square 0 (6*k), ((4*r)^k+(4*r)^k) := by
      refine sum_le_sum fun q _ => ?_
      rw [expect_add_distrib]
      exact add_le_add (per_run hx hy (Or.inl rfl) _ _) (per_run hx hy (Or.inr rfl) _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Triangle.card_square]; push_cast; rfl

theorem limit_bound (hr : 0 < r) {z : Plane} (hz : z ∈ openSquare)
    (hx : 1-2*r ≤ z.1) (hy : 1-2*r ≤ z.2) (j k : ℕ) :
    localLimit (tile j k) z.1 z.2 ≤ envelope j k r := by
  obtain ⟨σ,hs,ha,hb⟩ := interior_margin hz.1 hz.2
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,i,hi⟩ := torus_localLimit (tile j k) hs hε
  have ht : Tendsto (fun n : ℕ => min r δ * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (lt_min hr hδ)
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop i).and (ht.eventually (eventually_ge_atTop 2))).exists
  have hn₀ : 0 < n := by omega
  obtain ⟨v,hv,hv'⟩ := winding_exists hn₀ (Set.Ioo_subset_Icc_self hz.1)
    (Set.Ioo_subset_Icc_self hz.2)
  let : NeZero n := ⟨hn₀.ne'⟩
  have h : slopeError n v z.1 z.2 ≤ min r δ :=
    le_of_mul_le_mul_right (hv'.trans hn') (by positivity : (0:ℝ)<n)
  have hc := (abs_le.mp (hi (N := n) (k := v) hn.le ha hb (h.trans (min_le_right ..)))).1
  have h' := h.trans (min_le_left ..)
  unfold slopeError at h'
  have h₁ : 1-4*r ≤ (v.1:ℝ)/n := by
    linarith [(neg_le_abs ((v.1:ℝ)/n-z.1)), abs_nonneg ((v.2:ℝ)/n-z.2)]
  have h₂ : 1-4*r ≤ (v.2:ℝ)/n := by
    linarith [(neg_le_abs ((v.2:ℝ)/n-z.2)), abs_nonneg ((v.1:ℝ)/n-z.1)]
  linarith only [hc,torus_bound h₁ h₂ j k]

end Defect
end

section
/-! The mass of any finite collection of defective lengths is at most
a universal moment constant times the square of the slope deficit.
The estimate is integrated against arbitrary nonnegative spatial tests. -/

variable {n j k A : ℕ} {p q d : Lattice} {M : ASM n} {r : ℝ}

open Embed MeasureTheory

namespace Defect

def majorant (j k : ℕ) := 21632 * ((k:ℝ)^(j+2) * (1/2:ℝ)^k)

def factor (j : ℕ) := ∑' k, majorant j k

theorem factor_nonneg (j : ℕ) : 0 ≤ factor j :=
  tsum_nonneg fun _ => by unfold majorant; positivity

theorem envelope_le (hr : 0 < r) (h : r ≤ 1/8) (j : ℕ) (hk : 2 ≤ k) :
    envelope j k r ≤ majorant j k * r^2 := by
  have hc : (4*r)^k ≤ 64 * (1/2:ℝ)^k * r^2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,pow_add]
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 4*r) (by linarith : 4*r ≤ 1/2) i)
      (sq_nonneg (4*r))).trans_eq
    ring
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hd := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*(6*(k:ℝ))+1)
    (by linarith : 2*(6*(k:ℝ))+1 ≤ 13*k) 2
  unfold envelope majorant
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hd (add_le_add hc hc) (by positivity) (by positivity))
    (by positivity : 0 ≤ (k:ℝ)^j)).trans_eq
  ring

variable {g : Plane → ℝ}

theorem integral_le (hr : 0 < r) (h : r ≤ 1/8)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (hp : ∀ z, 0 ≤ g z)
    (hs : ∀ z ∈ tsupport g, 1-2*r ≤ (grad candidate z).1 ∧ 1-2*r ≤ (grad candidate z).2)
    (j : ℕ) (hk : 2 ≤ k) :
    (∫ z, g z * spatialLimit (tile j k) z) ≤ majorant j k * r^2 * (∫ z, g z) := by
  rw [← integral_const_mul]
  by_cases hi : Integrable (fun z => g z * spatialLimit (tile j k) z) volume
  · apply integral_mono hi ((hg.integrable_of_hasCompactSupport hc).const_mul _)
    intro z
    dsimp only
    rw [mul_comm (g z)]
    by_cases hz : z ∈ tsupport g
    · exact mul_le_mul_of_nonneg_right
        ((limit_bound hr (SmoothGrid.liquid_regular (hd hz)).2.2 (hs z hz).1 (hs z hz).2 j k).trans
          (envelope_le hr h j hk)) (hp z)
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  rw [integral_undef hi]
  exact integral_nonneg fun z => mul_nonneg (by unfold majorant; positivity) (hp z)

theorem cutoff_bound (hr : 0 < r) (h : r ≤ 1/8)
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid)
    (hp : ∀ z, 0 ≤ g z)
    (hs : ∀ z ∈ tsupport g, 1-2*r ≤ (grad candidate z).1 ∧ 1-2*r ≤ (grad candidate z).2)
    (j L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 2 L, (∑ p ∈ sites n, g (meshPoint n p) *
      𝔼 M : ASM n, cost j M p k) / (n:ℝ)^2) ≤ factor j * r^2 * (∫ z, g z) + δ := by
  have ht := tendsto_finsetSum (Icc 2 L) fun k _ =>
    pointMean_sum (tile j k) (centre k) hg hc hd
  simp only [read] at ht
  refine (ht.eventually_lt_const ?_).mono fun _ hn => hn.le
  refine lt_add_of_le_of_pos ((sum_le_sum (fun k hk =>
    integral_le hr h hg hc hd hp hs j (mem_Icc.mp hk).1)).trans ?_) hδ
  rw [← sum_mul,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hp)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  have hσ : Summable (fun k : ℕ => (k:ℝ)^(j+2) * (1/2:ℝ)^k) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    norm_num
  exact (hσ.mul_left 21632).sum_le_tsum _ (fun k _ => by change 0 ≤ majorant j k; unfold majorant; positivity)

end Defect
end

section
/-! Weighted polynomial tail estimate for long flat marks and nearby
defects. Only the threshold board size depends on the support and on
the raw-run constants. -/

variable {n j k A : ℕ} {p q d : Lattice} {M : ASM n} {r : ℝ}

open MeasureTheory

namespace Defect

variable {g : Plane → ℝ} {B C c δ : ℝ}

theorem point_cut (W : ASM n) {L : ℕ} (hL : 0 < L)
    (ht : meshPoint n p ∈ tsupport g → Edge.RunTail (sites n) W p A C c)
    (hp : 0 ≤ g (meshPoint n p)) (hg : g (meshPoint n p) ≤ B)
    (hd : 0 ≤ δ) (he : B * Edge.budgetCost A (j+2) C c / L ≤ δ) :
    g (meshPoint n p) * (𝔼 x : Board (sites n) W, badCost A j x.val p) ≤
      (∑ k ∈ Icc 2 L, g (meshPoint n p) * 𝔼 M : ASM n, cost j M p k) + δ := by
  by_cases hz : meshPoint n p ∈ tsupport g
  · have h := ht hz
    have h₀ := expect_le_expect (s := univ) (fun x (_ : x ∈ (univ : Finset (Board (sites n) W))) =>
      badCost_cut h.margin j x.val p hL)
    rw [expect_add_distrib,expect_sum_comm,← expect_div] at h₀
    apply (mul_le_mul_of_nonneg_left h₀ hp).trans
    rw [mul_add,mul_sum]
    refine add_le_add (le_of_eq (sum_congr rfl fun k _ => ?_)) (le_trans ?_ he)
    · exact congrArg (g (meshPoint n p) * ·)
        (Fintype.expect_equiv (Board.full W) _ _ fun x => rfl)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul hg (h.moment (j+2))
      (expect_nonneg fun _ _ => by positivity) (hp.trans hg)) (by positivity)
  simp [image_eq_zero_of_notMem_tsupport hz,hd]

end Defect

theorem badCost_mean (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r : ℝ} {A : ℕ} {C c : ℝ} {g : Plane → ℝ}, 0 < r → r ≤ 1/8 →
    Continuous g → HasCompactSupport g → tsupport g ⊆ liquid → (∀ z, 0 ≤ g z) →
    (∀ z ∈ tsupport g, 1-2*r ≤ (grad candidate z).1 ∧ 1-2*r ≤ (grad candidate z).2) →
    (∀ᶠ n : ℕ in atTop, ∀ p, meshPoint n p ∈ tsupport g →
      ∀ W : ASM n, Edge.RunTail (sites n) W p A C c) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ W : ASM n,
      (∑ p ∈ sites n, g (meshPoint n p) * 𝔼 x : Board (sites n) W, badCost A j x.val p) /
        (n:ℝ)^2 ≤ D * r^2 * (∫ z, g z) + δ := by
  refine ⟨Defect.factor j,Defect.factor_nonneg j,?_⟩
  intro r A C c g hr h hg hc hd hp hs ht δ hδ
  obtain ⟨B,hB⟩ := hg.bounded_above_of_compact_support hc
  have he := tendsto_const_div_atTop_nhds_zero_nat (B * Edge.budgetCost A (j+2) C c)
  obtain ⟨L,hL,hb⟩ := ((eventually_gt_atTop 0).and
    (he.eventually_lt_const (half_pos hδ))).exists
  filter_upwards [eventually_gt_atTop 0,ht,
    Defect.cutoff_bound hr h hg hc hd hp hs j L (half_pos hδ)] with n hn hu hv
  intro W
  have hsum := sum_le_sum (s := sites n) fun p _ =>
    Defect.point_cut W hL (fun hz => hu p hz W) (hp _)
      ((Real.le_norm_self _).trans (hB _)) (half_pos hδ).le hb.le
  apply (div_le_div_of_nonneg_right hsum (sq_nonneg (n:ℝ))).trans
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,add_div,sum_div]
  have herr : (#(sites n):ℝ) * (δ/2) / (n:ℝ)^2 ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm (δ/2)]
    exact mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (half_pos hδ).le
  exact (add_le_add hv herr).trans_eq (by ring)
end

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! The one-rule upper bound near slope (1,1). Only the constant multiplying
the squared-gradient error has to be independent of the test and the slopes. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Sparse
open Moves FlatEdge

namespace UpperBound

variable {n A : ℕ} {g f : Plane → ℝ} {δ : ℝ}

private theorem diagonal (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (he : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, (Side.rule .id).sum n W g ≤
      (∫ z, m z * g z) + δ := by
  have h (n : ℕ) : ∃ W : ASM n, ∀ X : ASM n, (Side.rule .id).sum n X g ≤
      (Side.rule .id).sum n W g := by
    obtain ⟨W,_,hW⟩ := exists_max_image univ
      (fun W : ASM n => (Side.rule .id).sum n W g) univ_nonempty
    exact ⟨W,fun X => hW X (mem_univ _)⟩
  choose W hW using h
  have ht := (Side.rule .id).sum_diagonal hg hc hd W
  simp_rw [m,mul_comm ((Side.rule .id).activity _)]
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ he)] with n hn X
  exact (hW n X).trans hn.le

private theorem wall (hA : 0 < A) (ha : A ≤ n)
    (h : ∀ p, meshPoint n p ∈ tsupport f → Sweep.square p (n/A) ⊆ sites n) :
    Wall n (f ∘ meshPoint n) := by
  intro p _ hp
  change f (meshPoint n p) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  have hd : 1 ≤ n/A := (Nat.le_div_iff_mul_le hA).mpr (by simpa)
  have he := Moves.interior.mp (h p hs (show p-ex ∈ Sweep.square p (n/A) by
    simp [Sweep.mem_square,ex]; omega))
  have hf := Moves.interior.mp (h p hs (show p-ey ∈ Sweep.square p (n/A) by
    simp [Sweep.mem_square,ey]; omega))
  simp only [Prod.fst_sub,Prod.snd_sub,ex,ey] at he hf
  omega

private theorem diff_support (f : Plane → ℝ) :
    tsupport (fun z => ‖fderiv ℝ f z‖^2) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [fderiv_of_notMem_tsupport ℝ hn])

theorem leading {r δ : ℝ} (hf : Effective.Test (region r) f) (he : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, (Side.rule .id).sum n W (G f) ≤
      (∫ z, m z * G f z) + δ := by
  have hk : IsCompact (tsupport f) := hf.2.1
  exact diagonal (G_cont hf) (hk.of_isClosed_subset (isClosed_tsupport _) (G_support f))
    ((G_support f).trans (hf.2.2.trans (region_liquid r))) he

end UpperBound
open UpperBound

theorem upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1/8 →
    ∀ f, Effective.Test (region r) f → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ W : ASM n,
        (𝔼 x : Board (sites n) W, Z (f ∘ meshPoint n) x ^ 2) ≤
          (∫ z, m z * max ((grad f z).1 ^ 2) ((grad f z).2 ^ 2)) +
          C*r^2 * (∫ z, ‖fderiv ℝ f z‖^2) + ε := by
  obtain ⟨D,hD,ht⟩ := badCost_mean 7
  refine ⟨10000000*D,by positivity,?_⟩
  intro r hr hr' f hf ε he
  let δ := ε/50000000
  have hd : 0 < δ := by unfold δ; positivity
  let H := fun z => ‖fderiv ℝ f z‖^2
  have hH : Continuous H := (hf.1.continuous_fderiv (by simp)).norm.pow 2
  have hk : IsCompact (tsupport f) := hf.2.1
  have hH' : HasCompactSupport H := hk.of_isClosed_subset (isClosed_tsupport _) (diff_support f)
  have hu := hf.2.2.trans (region_liquid r)
  have hx := IsCompact_runs hk (fun z hz => SmoothGrid.liquid_regular (hu hz))
  obtain ⟨A,B,b,hA,hB,hb,hx⟩ := hx.interior hk (fun z hz => (hu hz).1)
  have hs : ∀ z ∈ tsupport H, 1-2*r ≤ (grad candidate z).1 ∧ 1-2*r ≤ (grad candidate z).2 := by
    intro z hz
    have h := hf.2.2 (diff_support f hz)
    constructor <;> linarith only [h.2.1.2,h.2.2.2]
  have hy := ht (A := A) (C := B) (c := b) hr hr' hH hH' ((diff_support f).trans hu)
    (fun _ => sq_nonneg _) hs (hx.mono fun n hn p hp => (hn p (diff_support f hp)).2) δ hd
  obtain ⟨C,hC,hf',hg⟩ := taylor hf
  have he' : Tendsto (fun n : ℕ => error A C B b / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hx,hy,leading hf hd,(tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hd,
    he'.eventually_lt_const hd,eventually_ge_atTop A] with n hn ht' hl hs' he' hn' W
  have hn₀ := hA.trans_le hn'
  obtain ⟨h₁,h₂⟩ := hg hn₀
  let T := (sites n).filter fun p => meshPoint n p ∈ tsupport f
  have hw := wall hA hn' (fun p hp => (hn p hp).1)
  have hf₀ : ∀ p ∈ sites n, p ∉ T → (f ∘ meshPoint n) p = 0 :=
    fun p hp hp' => show f (meshPoint n p) = 0 from
      image_eq_zero_of_notMem_tsupport (fun h => hp' (mem_filter.mpr ⟨hp,h⟩))
  have ha := moment (T := T) (W := W) (h := H) hn₀ hA hB.le hC hw
    (filter_subset _ _) hf₀ (fun p hp => (hn p (mem_filter.mp hp).2).2 W)
    (G_nonneg f) (fun _ => sq_nonneg _) hf' h₁ h₂
  apply ha.trans
  change _ ≤ (∫ z, m z * G f z) + 10000000*D*r^2*(∫ z, H z) + ε
  have hd' : δ = ε/50000000 := rfl
  linarith only [ht' W,hl W,hs',he',hd',he]

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Oriented plateau steps in a physical board and the two spatial readings. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

def pairs (S : Finset Lattice) (W : ASM n) : Finset (Slot S W × Slot S W) :=
  univ.filter fun st => st.1.R = Reflection.id ∧ st.1.step = some st.2

theorem mem_pairs {s t : Slot S W} :
    (s,t) ∈ pairs S W ↔ s.R = Reflection.id ∧ s.step = some t := by simp [pairs]

def atSlot (g : Plane → ℝ) (s : Slot S W) : ℝ := g (meshPoint n s.u.pos)

def flow (h : Plane → ℝ) (q : Slot S W → ℝ) :=
  Edge.normalizer S W * ∑ st ∈ pairs S W, (atSlot h st.1 / n) * (q st.2 - q st.1)

end AlternatingHeight.Heat.Sparse

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Sparse
open Moves Contour

section
/-! Site bookkeeping for id slots. On the full board the only omitted
successors are at the first row. -/

variable {n : ℕ} {W : ASM n} {S : Finset Lattice} {s t : Slot S W}
    {e : Edge (Board S W)} {p q : Lattice}

theorem id_asm (M : ASM n) : Reflection.id.asm M = M := by
  simp [Reflection.asm]

theorem slot_lo (hr : s.R = Reflection.id) : s.u.lo = s.e.lo.val := by
  simp [s.lo,hr,Reflection.lower,Reflection.neg,id_asm]

theorem slot_hi (hr : s.R = Reflection.id) : s.u.hi = s.e.hi.val := by
  simp [s.hi,hr,Reflection.upper,Reflection.neg,id_asm]

theorem slot_linked (hr : s.R = Reflection.id) :
    Linked s.e.lo.val s.u.start s.e.hi.val s.u.finish := by
  rw [← slot_lo hr,← slot_hi hr]
  exact s.u.link

theorem slot_flat (hr : s.R = Reflection.id) : FlatRule s.e :=
  ⟨_,_,slot_linked hr⟩

theorem support_reach (h : Linked e.lo.val p e.hi.val q) : e.support = reach e.lo.val p := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    rw [h.change _ hz] at ht
    split at ht
    · assumption
    omega
  intro hz
  have hb := (mem_filter.mp hz).1
  refine mem_filter.mpr ⟨hb,?_⟩
  rw [h.change _ hb,ite_eq_left hz]
  omega

theorem slot_support (hr : s.R = Reflection.id) : s.e.support = reach s.u.lo s.u.start := by
  rw [support_reach (slot_linked hr),slot_lo hr]

theorem slot_mem (hr : s.R = Reflection.id) : s.u.pos ∈ s.e.support :=
  (slot_support hr).symm ▸ s.u.mem

theorem slot_start (hr : s.R = Reflection.id) : s.u.start ∈ s.e.support := by
  rw [slot_support hr,s.u.link.same]
  exact s.u.start_mem

theorem slot_finish (hr : s.R = Reflection.id) : s.u.finish ∈ s.e.support :=
  (slot_support hr).symm ▸ s.u.finish_mem

theorem pair_near (hp : (s,t) ∈ pairs S W) :
    ∃ p ∈ s.e.support, t.u.pos ∈ Sweep.square p 1 := by
  obtain ⟨hr,ha⟩ := mem_pairs.mp hp
  rcases (Slot.step_eq.mp ha).2.1 with h|h
  · cases h with
    | contact _ _ _ _ he => exact ⟨_,slot_start hr,by simp [he,Sweep.mem_square,ex]⟩
    | pair _ _ _ _ _ he => exact ⟨_,slot_finish hr,by simp [he,Sweep.mem_square,ex]⟩
    | corner _ _ _ _ _ _ he => exact ⟨_,slot_mem hr,by simp [he,Sweep.mem_square,ex,ey]⟩
  cases h with
  | contact _ _ _ _ he => exact ⟨_,slot_finish hr,by simp [he,Sweep.mem_square,ey]⟩
  | pair _ _ _ _ _ he => exact ⟨_,slot_start hr,by simp [he,Sweep.mem_square,ey]⟩
  | corner _ _ _ _ _ _ he => exact ⟨_,slot_mem hr,by simp [he,Sweep.mem_square,ex,ey]⟩

theorem pair_domain {s : Slot (sites n) W}
    (hr : s.R = Reflection.id) (ha : s.u.pos.1 ≠ 1) :
    ∃ t, (s,t) ∈ pairs (sites n) W := by
  cases hs : s.step with
  | some t => exact ⟨t,mem_pairs.mpr ⟨hr,hs⟩⟩
  | none =>
    exfalso
    obtain ⟨u,hu⟩ := s.u.step_exists ha
    have hn := (Slot.step_none s).mp hs u hu
    have he : s.R.free n (sites n) = sites n := by
      rw [hr,Reflection.free]
      exact image_id
    unfold Slot.Allowed at hn
    rw [he] at hn
    have ht := s.fixed_lo.symm.trans s.fixed_hi
    rw [he] at ht
    have h (p : Lattice) : ¬PinGain (sites n) s.u.lo s.u.hi p := by
      rintro (⟨⟨a,b⟩,_⟩ | ⟨⟨a,b⟩,_⟩)
      · exact b (reach_inside a)
      exact b (past_inside a)
    rcases hu with hu|hu
    · have hsite : s.u.pos-ex ∈ sites n := by
        have := interior.mp s.u.site
        simp only [interior,ex,Prod.fst_sub,Prod.snd_sub]
        omega
      exact h _ (hu.pin hsite ht hn)
    exact h _ (hu.pin ht hn)

theorem exists_slot (h : FlatRule e) (hp : p ∈ e.support) :
    ∃ s : Slot S W, s.R = Reflection.id ∧ s.e = e ∧ s.u.pos = p := by
  rw [support_reach h.linked] at hp
  let u : FlatSlot n := ⟨_,_,_,_,p,h.linked,hp⟩
  have ha : u.lo = (Reflection.id.edge S W e).lo.val := by
    simp [u,Reflection.lower,Reflection.neg,id_asm]
  have hb : u.hi = (Reflection.id.edge S W e).hi.val := by
    simp [u,Reflection.upper,Reflection.neg,id_asm]
  exact ⟨⟨e,.id,by simp [Reflection.rules],u,ha,hb⟩,rfl,rfl,rfl⟩

theorem slot_sum (g : Edge (Board S W) → Lattice → ℝ) :
    ∑ s : Slot S W, (if s.R = Reflection.id then g s.e s.u.pos else 0) =
      ∑ e : Edge (Board S W), if FlatRule e then ∑ p ∈ e.support, g e p else 0 := by
  rw [← sum_filter,← sum_filter]
  let A := (univ : Finset (Edge (Board S W))).filter FlatRule
  let G (a : (e : Edge (Board S W)) × Lattice) := g a.1 a.2
  trans ∑ a ∈ A.sigma (fun e => e.support), G a
  · refine sum_bij (fun s _ => ⟨s.e,s.u.pos⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      have hr := (mem_filter.mp hs).2
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,slot_flat hr⟩,slot_mem hr⟩
    · intro s hs t ht he
      have hp : s.u.pos = t.u.pos := congrArg (fun a : (_ : Edge (Board S W)) × Lattice => a.2) he
      exact Slot.ext_pos (congrArg Sigma.fst he)
        ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm) hp
    · rintro ⟨e,p⟩ ha
      obtain ⟨he,hp⟩ := mem_sigma.mp ha
      obtain ⟨s,hr,rfl,rfl⟩ := exists_slot (mem_filter.mp he).2 hp
      exact ⟨s,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩
  exact sum_sigma _ _ _
end

section
/-! Good plateau steps are unit moves of full conductance. -/

variable {n : ℕ} {W : ASM n} {S : Finset Lattice}
    {s t a b : Slot S W}

def Good (s : Slot S W) : Prop :=
  #s.e.support = 1 ∧ ¬Bad s.u.pos s.e.lo.val 2 ∧ ¬Bad s.u.pos s.e.hi.val 2

theorem Good.single (h : Good s) (hr : s.R = Reflection.id) :
    s.e.support = {s.u.pos} := by
  obtain ⟨q,hq⟩ := card_eq_one.mp h.1
  have hp := slot_mem hr
  rw [hq,mem_singleton] at hp
  exact hq.trans (by rw [hp])

theorem Good.ends (h : Good s) (hr : s.R = Reflection.id) :
    s.u.start = s.u.pos ∧ s.u.finish = s.u.pos := by
  have ha := slot_start hr
  have hb := slot_finish hr
  rw [h.single hr,mem_singleton] at ha hb
  exact ⟨ha,hb⟩

private theorem bad_down (hr : s.R = Reflection.id) (hb : backFlat s.u.lo (s.u.pos-ex)) :
    Bad s.u.pos s.e.lo.val 2 := by
  refine ⟨s.u.pos,by simp [Sweep.mem_square],-ex,.inl rfl,?_⟩
  rw [← slot_lo hr,show s.u.pos + 2 • -ex = s.u.pos-ex-ex by
    simp [two_smul,sub_eq_add_neg,add_assoc],hb.1,s.u.back.1]

private theorem bad_up (hr : s.R = Reflection.id) (ht : frontFlat s.u.hi (s.u.pos+ey)) :
    Bad s.u.pos s.e.hi.val 2 := by
  refine ⟨s.u.pos+ey+ey,by simp [Sweep.mem_square,ey,abs_le]; omega,-ey,.inr rfl,?_⟩
  rw [← slot_hi hr,show s.u.pos+ey+ey + 2 • -ey = s.u.pos by
    simp [two_smul,← add_assoc],ht.2,s.u.front.2]

theorem Good.contact (h : Good s) (hp : (s,t) ∈ pairs S W) :
    1 ≤ link s.e t.e ∧ (t.u.pos = s.u.pos-ex ∨ t.u.pos = s.u.pos+ey) := by
  obtain ⟨hr,hs⟩ := mem_pairs.mp hp
  have ht := (Slot.step_eq.mp hs).1.symm.trans hr
  have h₁ : (Reflection.id.edge S W s.e).lo.val = s.u.lo := by rw [← hr]; exact s.lo.symm
  have h₂ : (Reflection.id.edge S W s.e).hi.val = s.u.hi := by rw [← hr]; exact s.hi.symm
  have h₃ : (Reflection.id.edge S W t.e).lo.val = t.u.lo := by rw [← ht]; exact t.lo.symm
  have h₄ : (Reflection.id.edge S W t.e).hi.val = t.u.hi := by rw [← ht]; exact t.hi.symm
  obtain ⟨hu,hv⟩ := h.ends hr
  rcases (Slot.step_eq.mp hs).2.1 with g|g
  · cases g with
    | contact _ _ a b c =>
      exact ⟨contact_either (Reflection.id.south_contact h₁ h₂ h₃ h₄ a b),.inl (by rw [c,hu])⟩
    | pair _ a | corner _ a => exact (h.2.1 (bad_down hr a)).elim
  cases g with
  | contact _ _ a b c =>
    exact ⟨contact_either (Reflection.id.west_contact h₁ h₂ h₃ h₄ a b),.inr (by rw [c,hv])⟩
  | pair _ a | corner _ a => exact (h.2.2 (bad_up hr a)).elim

theorem Good.unique (h : Good s) (hp : (s,t) ∈ pairs S W)
    (hq : (a,b) ∈ pairs S W) (he : s.e = a.e) : s = a ∧ t = b := by
  obtain ⟨hr,hs⟩ := mem_pairs.mp hp
  obtain ⟨hu,ha⟩ := mem_pairs.mp hq
  have hou := slot_mem hu
  rw [← he,h.single hr,mem_singleton] at hou
  have eq := Slot.ext_pos he (hr.trans hu.symm) hou.symm
  subst a
  exact ⟨rfl,Option.some.inj (hs.symm.trans ha)⟩

theorem Good.no_reverse (h : Good s) (g : Good a) (hp : (s,t) ∈ pairs S W)
    (hq : (a,b) ∈ pairs S W) (he : s.e = b.e) (hf : t.e = a.e) : False := by
  have hm := slot_mem ((Slot.step_eq.mp (mem_pairs.mp hp).2).1.symm.trans (mem_pairs.mp hp).1)
  have hn := slot_mem ((Slot.step_eq.mp (mem_pairs.mp hq).2).1.symm.trans (mem_pairs.mp hq).1)
  rw [hf,g.single (mem_pairs.mp hq).1,mem_singleton] at hm
  rw [← he,h.single (mem_pairs.mp hp).1,mem_singleton] at hn
  have h₁ := (h.contact hp).2
  have h₂ := (g.contact hq).2
  rw [hm] at h₁
  rw [hn] at h₂
  simp only [Prod.ext_iff,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,ex,ey] at h₁ h₂
  omega
end

end AlternatingHeight.Heat.Sparse
