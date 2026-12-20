module

public import ASMCLT.Heat.ResolventLocalGeometry

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Edge.LinkCount

section
/-! Test the matrix on the indicator of the original support. Every remote
square has zero circulation, independently of the multiplicities. -/

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)

variable {R : Rank (Board S W)} {e f g k : Edge (Board S W)} {i : Diagram (Board S W)}

def same (e f : E) : ℝ := if f.support = e.support then 1 else 0

def flow (R : Rank V) (e : E) (x v y : V) :=
  ∑ f, R.pass x v y f * same e f

def term (R : Rank V) (e : E) (i : Diagram V) :=
  R.coeff i * R.z i e * ∑ f, R.z i f * same e f

theorem stepFlow (hef : e.hi = f.lo) :
    flow R g e.lo e.hi f.hi =
      R.graph.len e * same g e + R.graph.len f * same g f := by
  have ht : e ≠ f := by rintro rfl; exact e.lt.ne hef.symm
  have ha (k : E) : Across e.lo e.hi f.hi k ↔ k = e ∨ k = f := by
    constructor
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact Or.inl (Edge.ext a b)
      · exact Or.inr (Edge.ext (a.trans hef) b)
    rintro (rfl|rfl)
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨hef.symm,rfl⟩
  have hb (k : E) (_hk : k ∈ (univ : Finset E)) (hne : k ∉ ({e,f} : Finset E)) :
      R.pass e.lo e.hi f.hi k * same g k = 0 := by
    simp only [mem_insert,mem_singleton] at hne
    simp [Rank.pass,ha k,hne]
  rw [flow,← sum_subset (subset_univ {e,f}) hb,sum_pair ht]
  simp [Rank.pass,ha]

theorem curl_eq (R : Rank V) (e : E) (i : Diagram V) :
    ∑ f, R.z i f * same e f = flow R e i.x i.v i.y - flow R e i.x i.w i.y := by
  simp only [Rank.z,sub_mul,sum_sub_distrib,flow]

theorem square_flow (h : Square e f g k false false) (R : Rank V) (a : E) :
    flow R a e.lo e.hi g.hi = flow R a e.lo g.lo g.hi := by
  have hx : e.lo = f.lo := h.common
  have hy : g.hi = k.hi := h.endpt
  have hr : e.hi = k.lo := h.row
  have hc : f.hi = g.lo := h.col
  have h₁ := stepFlow (R := R) (g := a) hr
  have h₂ := stepFlow (R := R) (g := a) hc
  rw [← hy] at h₁
  rw [← hx,hc] at h₂
  rw [h₁,h₂,(h.same_rank R).1,(h.transpose.same_rank R).1]
  simp only [same,h.horiz.support,h.vert.support,add_comm]

theorem far_flow (R : Rank V) (a : E) (h : i.Step e f) (hf : e.Far f) :
    ∑ b, R.z i b * same a b = 0 := by
  obtain ⟨g,k,hs⟩ := hf.square (i := true) (j := false) h.1
  have hT : Square e k g f false false := hs.swap_col
  have hy : g.hi = f.hi := hT.endpt
  have hF := square_flow hT R a
  rw [hy] at hF
  have hd := hT.diamond
  rw [hy] at hd
  have hb : ChainPartner e.lo e.hi f.hi g.lo := Or.inr hd
  rw [curl_eq]
  obtain ⟨_,hx,hy,hv|hw⟩ := h
  · have hp := i.valid
    rw [hx,hy,hv] at hp
    rw [hx,hy,hv,hp.unique hb,hF,sub_self]
  have hp := i.reverse (by rw [hw,hx]; exact e.lt.ne.symm)
  rw [hx,hy,hw] at hp
  rw [hx,hy,hw,hp.unique hb,hF,sub_self]

theorem flow_bound (h : LocalRule R) (e : E) (x v y : V) :
    0 ≤ flow R e x v y ∧ flow R e x v y ≤ 2 * R.graph.len e := by
  let J := univ.filter fun f : E => Across x v y f
  have hj : #J ≤ 2 := by
    let F (a b : V) := univ.filter fun f : E => f.lo = a ∧ f.hi = b
    have ha (a b) : #(F a b) ≤ 1 := by
      refine card_le_one.mpr fun f hf g hg => ?_
      obtain ⟨hf,hf'⟩ := (mem_filter.mp hf).2
      obtain ⟨hg,hg'⟩ := (mem_filter.mp hg).2
      exact Edge.ext (hf.trans hg.symm) (hf'.trans hg'.symm)
    have hsub : J ⊆ F x v ∪ F v y := by
      intro k hk
      exact mem_union.mpr ((mem_filter.mp hk).2.imp
        (fun h => mem_filter.mpr ⟨mem_univ _,h⟩) (fun h => mem_filter.mpr ⟨mem_univ _,h⟩))
    apply (card_le_card hsub).trans
    exact (card_union_le _ _).trans (add_le_add (ha x v) (ha v y))
  have he : flow R e x v y = ∑ f ∈ J, R.graph.len f * same e f := by
    simp [J,flow,Rank.pass,sum_filter,ite_mul]
  rw [he]
  have hl := R.graph.len_pos e
  constructor
  · exact sum_nonneg fun f _ => mul_nonneg (R.graph.len_pos _).le (by unfold same; split <;> simp)
  apply (sum_le_sum (g := fun _ => R.graph.len e) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl.le
  intro f _
  unfold same
  split
  · next hq => rw [mul_one,h.len,h.len,hq]
  rw [mul_zero]
  exact hl.le

theorem term_bound (h : LocalRule R) (e : E) (i : Diagram V) :
    term R e i ≤ 32 * R.graph.len e ^ 2 := by
  have lower {x y : V} (hx : ChainBetween x y) : 1/4 ≤ R.r x y := by
    let a := Edge.mk hx
    change 1/4 ≤ R.graph.len a / R.graph.mult a
    rw [le_div_iff₀ (R.graph.mult_pos a),h.len]
    have hl : (1:ℝ) ≤ #a.support := by exact_mod_cast (show 1 ≤ #a.support from a.support_pos)
    linarith only [hl,h.mult a]
  have hd : 1/16 ≤ R.denom i :=
    le_trans (by norm_num : (1:ℝ)/16 ≤ 1/4 * (1/4)) ((mul_le_mul (lower i.path.1)
      (lower i.path.2) (by norm_num) (le_trans (by norm_num) (lower i.path.1))).trans
      (le_max_left _ _))
  have hc : R.coeff i ≤ 16 := by
    rw [Rank.coeff,inv_eq_one_div,div_le_iff₀ (R.denom_pos i)]
    linarith only [hd]
  have hl := R.graph.len_pos e
  have hz : |R.z i e| ≤ R.graph.len e := by
    rcases R.z_trichotomy i e with ⟨_,hh⟩|⟨_,hh⟩|hh <;> simp [hh,abs_of_pos hl,hl.le]
  have hf : |flow R e i.x i.v i.y - flow R e i.x i.w i.y| ≤ 2*R.graph.len e := by
    have ha := flow_bound h e i.x i.v i.y
    have hb := flow_bound h e i.x i.w i.y
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  rw [term,curl_eq]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (R.coeff_pos i)]
  exact (mul_le_mul (mul_le_mul hc hz (abs_nonneg _) (by norm_num)) hf
    (abs_nonneg _) (by positivity)).trans_eq (by ring)
end

section
/-! Index the remaining corrections by a nearby interval and one of
three positions. Each such pair determines at most one diagram. -/

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)

variable {R : Rank (Board S W)} {e f : Edge (Board S W)} {i : Diagram (Board S W)}

def Touch (e f : E) := (Incident e.lo f ∨ Incident e.hi f) ∧ ¬ e.Far f

def Uses (e f : E) (i : Diagram V) :=
  i.Step e f ∨ i.Step f e ∨ (e.lo < f.hi ∧ i.Has e.lo f.hi e.hi)

theorem step_touch (h : i.Step e f) (hn : term R e i ≠ 0) : Touch e f := by
  refine ⟨Or.inr (Or.inl h.1.symm),fun hf => hn ?_⟩
  rw [term,far_flow R e h hf,mul_zero]

theorem path_near {v : V} (hv : i.v = v ∨ i.w = v) (h : ChainPath i.x v i.y)
    (ha : Across i.x v i.y e) (hn : term R e i ≠ 0) : ∃ f, Touch e f ∧ Uses e f i := by
  rcases ha with ⟨a,b⟩|⟨a,b⟩
  · let f := Edge.mk h.2
    have hd : i.Step e f := ⟨b,a.symm,rfl,b.symm ▸ hv⟩
    exact ⟨f,step_touch hd hn,Or.inl hd⟩
  let f := Edge.mk h.1
  have hd : i.Step f e := ⟨a.symm,rfl,b.symm,hv⟩
  refine ⟨f,⟨Or.inl (Or.inr a.symm),fun hf => hn ?_⟩,Or.inr (Or.inl hd)⟩
  rw [term,far_flow R e hd hf.symm,mul_zero]

theorem near_of_term (hn : term R e i ≠ 0) : ∃ f, Touch e f ∧ Uses e f i := by
  have hz : R.z i e ≠ 0 := fun h => hn (by simp [term,h])
  rcases R.z_trichotomy i e with ⟨ha,_⟩|⟨ha,_⟩|hh
  · exact path_near (Or.inl rfl) i.path ha hn
  · rcases i.other with ⟨hw,_⟩|hb
    · rw [hw] at ha
      rcases ha with ⟨a,b⟩|⟨a,b⟩
      · exact (e.lt.ne (a.trans b.symm)).elim
      let f := Edge.mk i.path.1
      refine ⟨f,⟨Or.inl (Or.inl a.symm),?_⟩,Or.inr (Or.inr
        ⟨by rw [a]; exact i.path.1.1,a.symm,b.symm,Or.inl rfl⟩)⟩
      intro hf
      obtain ⟨q,hq⟩ := card_pos.mp f.support_pos
      apply hf.symm.disjoint hq
      have hq' := Moves.subset (f.support_site hq)
      by_contra h
      have t := e.outside hq' h
      rw [a,b] at t
      have hu := i.path.2.1.le q hq'
      have he := f.change hq'
      rw [ite_eq_left hq] at he
      change Contour.table i.v.val q = Contour.table i.x.val q + 1 at he
      omega
    exact path_near (Or.inr rfl) hb ha hn
  exact (hz hh).elim

def diagrams (e f : E) := univ.filter (Uses e f)

theorem card_diagrams (e f : E) : #(diagrams e f) ≤ 3 := by
  let B := univ.filter (fun i : Diagram V => i.Step e f)
  let C := univ.filter (fun i : Diagram V => i.Step f e)
  let D := univ.filter (fun i : Diagram V => e.lo < f.hi ∧ i.Has e.lo f.hi e.hi)
  have hb : #B ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => Diagram.same (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hc : #C ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => Diagram.same (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hd : #D ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
    Diagram.unique (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  have hs : diagrams e f ⊆ B ∪ (C ∪ D) := by
    intro i hi
    rcases (mem_filter.mp hi).2 with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (add_le_add hb ((card_union_le _ _).trans (add_le_add hc hd))))

def neighbors (e : E) := univ.filter (Touch e)

theorem cluster_touch (hp : p ∈ e.support) (hA : 0 < A) :
    neighbors e ⊆ cluster e.lo p (budget A e.lo.val p) ∪
      cluster e.hi p (budget A e.lo.val p) := by
  have he : e ∈ cluster e.lo p 1 :=
    mem_cluster.mpr ⟨Or.inl rfl,p,hp,by simp [Sweep.mem_square]⟩
  intro f hf
  obtain ⟨hi,hn⟩ := (mem_filter.mp hf).2
  rcases hi with hi | hi
  · exact mem_union_left _ (by simpa using next_cluster he hA one_pos hn hi)
  exact mem_union_right _ (by simpa using next_cluster he hA one_pos hn hi)

theorem neighbors_bound (hp : p ∈ e.support) (hA : 0 < A) :
    (#(neighbors e):ℝ) ≤ 2*load A e.lo.val p := by
  have hx : Close e.lo e.hi :=
    Incident.close (e := e) (Or.inl rfl) (Or.inr rfl)
  have h₁ : 1 ≤ budget A e.lo.val p := le_trans (by decide) (budget_lower hA _ _)
  have h₂ := le_self_pow₀ h₁ (by decide : 2 ≠ 0)
  apply (Nat.cast_le.mpr ((card_le_card (cluster_touch hp hA)).trans (card_union_le _ _))).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add ((Close.refl _).card_load hA h₁ h₂) (hx.card_load hA h₁ h₂)

theorem terms (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A) :
    ∑ i, term R e i ≤ 192 * load A e.lo.val p * R.graph.len e ^ 2 := by
  let J := (neighbors e).biUnion (diagrams e)
  have hs (i) (hn : term R e i ≠ 0) : i ∈ J := by
    obtain ⟨f,hf,hu⟩ := near_of_term hn
    exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hj : #J ≤ #(neighbors e) * 3 :=
    card_biUnion_le.trans ((sum_le_sum fun f _ => card_diagrams e f).trans_eq
      (by rw [sum_const,smul_eq_mul]))
  have hc : (#J:ℝ) ≤ 2 * load A e.lo.val p * 3 := by
    refine le_trans (b := (#(neighbors e):ℝ)*3) (by exact_mod_cast hj) ?_
    exact mul_le_mul_of_nonneg_right (neighbors_bound hp hA) (by norm_num)
  rw [← sum_subset (subset_univ J) (fun i _ hn => Classical.byContradiction fun h => hn (hs i h))]
  apply (sum_le_sum (fun i _ => term_bound h e i)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
end

end AlternatingHeight.Heat.Edge.LinkCount

end

noncomputable section
/-! The total rate of links changing the support has moments of every
order on compact liquid regions. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge.LinkCount

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)

variable {R : Rank (Board S W)} {e f : Edge (Board S W)} {i : Diagram (Board S W)}

theorem same_div (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A)
    {x : V} (hx : Close e.lo x) :
    |R.graph.div (same e) x| ≤ 4 * load A e.lo.val p := by
  let T := cluster x p 1
  have ht : (#T:ℝ) ≤ load A e.lo.val p :=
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

theorem link_sum (R : Rank V) (e : E) :
    (∑ f : E, if f.support = e.support then (0:ℝ) else R.graph.link R.z R.coeff e f) =
      R.graph.Mmul R.z R.coeff (same e) e - R.graph.kappa R.z R.coeff e := by
  rw [R.graph.Mmul_link,show same e e = 1 by simp [same],mul_one,add_sub_cancel_left]
  refine sum_congr rfl fun f _ => ?_
  unfold same
  split <;> simp

theorem base (h : LocalRule R) (hp : p ∈ e.support) (hA : 0 < A) :
    R.graph.Mmul R.z R.coeff (same e) e - R.graph.kappa R.z R.coeff e ≤
      64 * load A e.lo.val p + 192 * load A e.lo.val p * R.graph.len e ^ 2 := by
  have hx : Close e.lo e.hi := Incident.close (e := e) (Or.inl rfl) (Or.inr rfl)
  have hl : (#e.support:ℝ) ≤ load A e.lo.val p := by
    have h₁ : (1:ℝ) ≤ budget A e.lo.val p := by
      exact_mod_cast (show 1 ≤ budget A e.lo.val p from le_trans (by decide) (budget_lower hA _ _))
    exact le_trans (Nat.cast_le.mpr (length_le_budget hA
      (mem_through.mpr ⟨Or.inl rfl,hp⟩))) (le_self_pow₀ h₁ (by decide))
  have hh := abs_le.mp (same_div h hp hA hx)
  have hb := abs_le.mp (same_div h hp hA (Close.refl _))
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

end AlternatingHeight.Heat.Edge.LinkCount

namespace AlternatingHeight.Heat.Edge

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}
local notation "E" => Edge (Board S W)
variable {R : Rank (Board S W)} {e : Edge (Board S W)}

theorem LocalRule.link_mass (h : LocalRule R) (hA : 0 < A) (hp : p ∈ e.support) :
    (∑ f : E, if f.support = e.support then (0:ℝ) else R.graph.link R.z R.coeff e f) ≤
      512 * (budget A e.lo.val p:ℝ)^36 := by
  rw [LinkCount.link_sum]
  apply (LinkCount.base h hp hA).trans
  have hl : R.graph.len e ≤ (budget A e.lo.val p:ℝ) := by
    rw [h.len]
    exact Nat.cast_le.mpr (length_le_budget hA (mem_through.mpr ⟨Or.inl rfl,hp⟩))
  have h₁ : (1:ℝ) ≤ budget A e.lo.val p := by
    exact_mod_cast (show 1 ≤ budget A e.lo.val p from le_trans (by decide) (budget_lower hA _ _))
  have h₂ : R.graph.len e ≤ load A e.lo.val p := hl.trans (le_self_pow₀ h₁ (by decide))
  have h₃ : 1 ≤ load A e.lo.val p := one_le_pow₀ h₁
  have h₄ := le_self_pow₀ h₃ (by decide : 3 ≠ 0)
  rw [show (budget A e.lo.val p:ℝ)^36 = load A e.lo.val p ^ 3 by rw [load,← pow_mul]]
  linarith only [h₄, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R.graph.len_pos e).le h₂ 2)
    (show 0 ≤ load A e.lo.val p by unfold load; positivity),
    show 0 ≤ load A e.lo.val p ^ 3 by unfold load; positivity]

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Fourth moments of the normalized cutoff energy, and leakage across a
collar of positive width. For a distant jump from an uncontrolled root,
the other endpoint has a budget large enough to absorb every size loss. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Edge

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {R : Rank (Board S W)}
    {K : Set Plane} {φ ψ χ : Plane → ℝ} {a L C c ε : ℝ} {e f : Edge (Board S W)}
local notation "Mark" => Edge (Board S W)

def scaleAt (A : ℕ) (e : Mark) : ℝ := budget A e.lo.val e.anchor

theorem scale_one (hA : 0 < A) (e : Mark) : 1 ≤ scaleAt A e := budget_one hA _ _

theorem scale_dist (hn : 0 < n) (h : LocalRule R) (hA : 0 < A)
    (hl : 0 < R.graph.link R.z R.coeff e f) :
    dist e.sitePoint f.sitePoint * n ≤ scaleAt A e ^ 2 := by
  have hh := h.link_range_side hA e.anchor_mem (Or.inl rfl) hl f.anchor_mem
  simpa only [Nat.cast_pow,scaleAt,sitePoint] using mesh_range hn hh

private theorem link_scaled (hn : 0 < n) (h : LocalRule R) (hA : 0 < A)
    (hc : SpatialCollar K φ ψ χ a L) (e : Mark) :
    (n:ℝ)^2 * linkCost (R.graph.link R.z R.coeff) (sampleMark χ) e ≤
      (512*L^2) * scaleAt A e ^ 40 := by
  let w (f : Mark) := if f.support = e.support then 0 else R.graph.link R.z R.coeff e f
  let d := L * scaleAt A e ^ 2
  have hf (f : Mark) : (n:ℝ)^2 * (R.graph.link R.z R.coeff e f *
      (sampleMark χ e - sampleMark χ f)^2) ≤ w f * d^2 := by
    by_cases hf : f.support = e.support
    · simp [w,hf,sampleMark,sitePoint_eq hf]
    rw [show w f = R.graph.link R.z R.coeff e f by simp [w,hf]]
    rcases (R.link_nonneg e f).eq_or_lt with hz|hl
    · simp [← hz]
    have hh := mul_le_mul_of_nonneg_right (hc.lip e.sitePoint f.sitePoint)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [mul_assoc] at hh
    have ha := hh.trans (mul_le_mul_of_nonneg_left (scale_dist hn h hA hl) hc.pos.le)
    rw [mul_left_comm,mul_comm ((n:ℝ)^2),← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hl.le
    rw [sq_le_sq,abs_mul,Nat.abs_cast]
    exact ha.trans (le_abs_self _)
  rw [linkCost,← mul_div_assoc,mul_sum]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun f _ => hf f)) (by norm_num)).trans ?_
  rw [← sum_mul]
  have hm : ∑ f, w f ≤ 512 * scaleAt A e ^ 36 := h.link_mass hA e.anchor_mem
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg d))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (div_le_self (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
    (sq_nonneg d)) (by norm_num)).trans_eq ?_
  unfold d
  ring

def loadFactor (A : ℕ) (L ε : ℝ) :=
  ((512*L^2 / ε) * (1 + 384*(A:ℝ)*L)^40)^3 + L

theorem loadFactor_nonneg (A : ℕ) (hl : 0 < L) (he : 0 < ε) : 0 ≤ loadFactor A L ε := by
  unfold loadFactor
  positivity

private theorem bill_bound (hn : 0 < n) (h : LocalRule R) (hA : 0 < A)
    (hc : SpatialCollar K φ ψ χ a L) (he : 0 < ε) (hm : ε ≤ R.graph.mult e)
    {z : ℝ} (hz : 1 ≤ z)
    (hz₁ : scaleAt A e ≤ (1 + 384*(A:ℝ)*L)*z^2)
    (hz₂ : (n:ℝ) * (1 - sampleMark ψ e ^ 2) ≤ L*z^2) :
    R.graph.bill ((n:ℝ)^2) n (R.graph.link R.z R.coeff) (sampleMark ψ)
      (sampleMark χ) e ≤ loadFactor A L ε * z ^ 240 := by
  have hL := hc.pos
  have h₁ : ε ≤ R.graph.mass e := by
    rw [Network.mass,h.len]
    exact hm.trans (le_mul_of_one_le_right (R.graph.mult_pos e).le
      (by exact_mod_cast e.support_pos))
  have h₂ := link_scaled hn h hA hc e
  have h₃ : 0 ≤ scaleAt A e := zero_le_one.trans (scale_one hA _)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₃ hz₁ 40) (by positivity))
  unfold Network.bill loadFactor
  rw [add_mul]
  refine add_le_add ?_ (hz₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (by decide)) hL.le))
  have hj := (div_le_div_of_nonneg_right h₄ (R.graph.mass_pos e).le).trans
    (div_le_div_of_nonneg_left (by positivity) he h₁)
  rw [show z^240 = (z^80)^3 by rw [← pow_mul],← mul_pow]
  apply Odd.strictMono_pow (by decide : Odd 3) |>.monotone
  exact hj.trans_eq (by rw [mul_pow _ _ 40,← pow_mul]; ring)

private def account (A : ℕ) (L ε : ℝ) (K : Set Plane) (e : Mark) :=
  if e.sitePoint ∈ K then loadFactor A L ε * scaleAt A e ^ 240 else 0

private theorem account_nonneg (hL : 0 < L) (he : 0 < ε) (e : Mark) :
    0 ≤ account A L ε K e := by
  have := loadFactor_nonneg A hL he
  unfold account
  split <;> positivity

private theorem charge_pair (hn : 0 < n) (h : LocalRule R) (hA : 0 < A)
    (hc : SpatialCollar K φ ψ χ a L) (he : 0 < ε) (hm : ε ≤ R.graph.mult e)
    (hl : 0 < R.graph.link R.z R.coeff e f)
    (hd : sampleMark χ e ≠ sampleMark χ f) :
    R.graph.bill ((n:ℝ)^2) n (R.graph.link R.z R.coeff) (sampleMark ψ)
      (sampleMark χ) e ≤ account A L ε K e + account A L ε K f := by
  have hL := hc.pos
  have hh (e f : Mark) (h₁ : 0 < R.graph.link R.z R.coeff e f)
      (h₂ : 1 ≤ L * dist e.sitePoint f.sitePoint) : (n:ℝ) ≤ L * scaleAt A e ^ 2 := by
    have hx := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)
    rw [one_mul,mul_assoc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (scale_dist hn h hA h₁) hL.le)
  have hk : (n:ℝ)*(1-sampleMark ψ e^2) ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _)
    (sub_le_self _ (sq_nonneg _))
  rcases hc.cover _ _ hd with h₁|⟨h₁,h₂⟩
  · apply le_add_of_le_of_nonneg _ (account_nonneg hL he _)
    rw [account,ite_eq_left h₁]
    apply bill_bound hn h hA hc he hm (scale_one hA _)
    · exact (le_self_pow₀ (scale_one hA e) (by decide : 2 ≠ 0)).trans
        (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
    by_cases hψ : ψ e.sitePoint = 1
    · simp only [sampleMark,hψ,one_pow,sub_self,mul_zero]
      positivity
    exact hk.trans (hh e f hl (hc.leak _ _ hd hψ))
  rw [dist_comm] at h₂
  rw [R.graph.link_symm] at hl
  have hx := hh f e hl h₂
  apply le_add_of_nonneg_of_le (account_nonneg hL he _)
  rw [account,ite_eq_left h₁]
  refine bill_bound hn h hA hc he hm (scale_one hA _) ?_ (hk.trans hx)
  rw [add_mul,one_mul,mul_assoc]
  exact (budget_upper hn A e.lo.val e.anchor).trans (le_add_of_nonneg_of_le
    (sq_nonneg _) (mul_le_mul_of_nonneg_left hx (by positivity)))

theorem moment_escape (hn : 0 < n) (h : LocalRule R) (hc : SpatialCollar K φ ψ χ a L)
    (hA : 0 < A) (hC : 0 ≤ C) (ht : ∀ p, meshPoint n p ∈ K → RunTail S W p A C c)
    (he : 0 < ε) (hm : ∀ e, ε ≤ R.graph.mult e) :
    linkMoment (R.graph.markWeight ((n:ℝ)^2) (normalizer S W))
      (normalizer S W • R.graph.link R.z R.coeff) (sampleMark χ) +
      n * escape (normalizer S W • R.graph.link R.z R.coeff) (sampleMark ψ) (sampleMark χ) ≤
      2 * (8 * (512*L^2 * loadFactor A L ε) * budgetCost A (280+2) C c) := by
  refine (R.graph.charge_links (by positivity) (normalizer_pos S W)
    (R.graph.link_symm _ _) R.link_nonneg (account A L ε K)
    (fun e _ => charge_pair hn h hA hc he (hm e))).trans ?_
  have hp := loadFactor_nonneg A hc.pos he
  refine mul_le_mul_of_nonneg_left (charge_bound hn hA hC (by positivity) ht 280 _ ?_) (by norm_num)
  intro e hne
  have hk : e.sitePoint ∈ K := by
    by_contra hg
    exact hne (by simp [account,hg])
  refine ⟨_,e.anchor_mem,hk,?_⟩
  rw [account,ite_eq_left hk]
  refine (mul_le_mul_of_nonneg_right (link_scaled hn h hA hc e) (by positivity)).trans_eq ?_
  change _ = _ * scaleAt A e ^ 280
  ring

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Three spatial collars suffice on any compact liquid region with
uniform run tails, for the four directions or a fixed perturbation. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {n : ℕ} {ε : ℝ}

structure Bulk {W : ASM n} (R : Rank (Board (sites n) W)) (ε : ℝ) : Prop
    extends LocalRule R where
  lower : ∀ e, ε ≤ R.graph.mult e
  kill : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e
  total : R.graph.totalMass ((n:ℝ)^2) ≤ 6

theorem bulk_four (W : ASM n) : Bulk (Board.rank (sites n) W) 1 := by
  let R := Board.rank (sites n) W
  refine ⟨four_rule (Subset.refl _),?_,Board.kappa_nonneg _ _ R.curl,
    (Board.totalMass_le W).trans (by norm_num)⟩
  intro e
  change 1 ≤ if Board.area e.hi - Board.area e.lo ≤ 1 then (2:ℝ) else 1
  split <;> norm_num

theorem bulk_mix (W : ASM n) (T : Reflection) (hε : 0 < ε) (he : ε ≤ 1) :
    Bulk (Board.mixRank (sites n) W T.allowed hε) ε := by
  let R := Board.mixRank (sites n) W T.allowed hε
  have hρ : ∀ d, UnitDir d → (T.allowed d ↔ T.allowed d) := fun _ _ => Iff.rfl
  refine ⟨mix_rule (Subset.refl _) T hε he,?_,Board.mix_kappa_nonneg hε hρ _ _ R.curl,
    (Board.mix_totalMass_le W hε hρ).trans (by linarith)⟩
  intro e
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  change ε ≤ R.copies e.lo e.hi
  unfold R
  rw [h.mix_copies]
  split_ifs <;> linarith

section Single

variable {W : ASM n} {R : Rank (Board (sites n) W)} {K : Set Plane}
    {φ ψ χ : Plane → ℝ} {a L C c : ℝ} {A : ℕ}

def scaledMass (R : Rank (Board (sites n) W)) :=
  R.graph.markWeight ((n:ℝ)^2) (normalizer (sites n) W)

def scaledLink (R : Rank (Board (sites n) W)) :=
  normalizer (sites n) W • R.graph.link R.z R.coeff

def scaledKill (R : Rank (Board (sites n) W)) :=
  normalizer (sites n) W • R.graph.kappa R.z R.coeff

def operator (R : Rank (Board (sites n) W)) :=
  R.graph.K R.z R.coeff ((n:ℝ)^2)

theorem Bulk.links (h : Bulk R ε) (hn : 0 < n) :
    Links (scaledMass R) (operator R) (scaledLink R) (scaledKill R) :=
  R.graph.scaled_links R.z R.coeff (by positivity) (normalizer_pos _ _) R.M_nonpos h.kill

theorem Bulk.mass_bound (h : Bulk R ε) : ∑ e, scaledMass R e ≤ 6 := by
  refine le_trans ?_ h.total
  simp only [scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul,← mul_sum,normalizer,
    Network.totalMass,div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (mul_comm _ _)

def momentBound (A : ℕ) (L ε C c : ℝ) :=
  2 * (8 * (512*L^2 * loadFactor A L ε) * budgetCost A (280+2) C c)

def defectBound (A : ℕ) (L C c : ℝ) :=
  8 * (36*L*((A:ℝ)+L)^3) * budgetCost A (4+2) C c

theorem Bulk.estimates (h : Bulk R ε) (he : 0 < ε) (hn : 0 < n)
    (hc : SpatialCollar K φ ψ χ a L) (hA : 0 < A) (hC : 0 ≤ C)
    (ht : ∀ p, meshPoint n p ∈ K →
      Sweep.square p (n/A) ⊆ sites n ∧ RunTail (sites n) W p A C c) :
    linkMoment (scaledMass R) (scaledLink R) (sampleMark χ) ≤ momentBound A L ε C c ∧
    defect (scaledMass R) (scaledKill R) (sampled R φ) (sampleMark χ) a ∈
      Set.Icc 0 (defectBound A L C c / n) ∧
    escape (scaledLink R) (sampleMark ψ) (sampleMark χ) ∈
      Set.Icc 0 (momentBound A L ε C c / n) := by
  have hx := h.links hn
  have h₁ := moment_escape hn h.toLocalRule hc hA hC (fun p hp => (ht p hp).2) he h.lower
  have h₂ : 0 ≤ linkMoment (scaledMass R) (scaledLink R) (sampleMark χ) :=
    sum_nonneg fun e _ => mul_nonneg (hx.mass_pos e).le (by positivity)
  have h₃ : 0 ≤ escape (scaledLink R) (sampleMark ψ) (sampleMark χ) := by
    refine sum_nonneg fun e _ => mul_nonneg (sub_nonneg.mpr ?_) (hx.linkCost_nonneg _ _)
    simpa [sampleMark] using sq_le_sq.mpr ((hc.old e.sitePoint).trans (le_abs_self _))
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) h₃)).trans h₁,⟨?_,?_⟩,h₃,?_⟩
  · exact sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (hx.mass_pos e).le (abs_nonneg _)) (mul_nonneg (hx.kill e) (abs_nonneg _)))
  · rw [le_div_iff₀' (by positivity)]
    exact defect_estimate hn h.toLocalRule hc hA hC ht
  rw [le_div_iff₀' (by positivity)]
  exact (le_add_of_nonneg_left h₂).trans h₁

end Single

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {K : Set Plane} {φ ψ χ χ₁ χ₂ χ₃ : Plane → ℝ} {a L B : ℝ} {l : Filter ℕ}

theorem collar_limit (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hk : IsCompact K) (hr : ∀ x ∈ K, SmoothGrid.Regular x)
    (hc : SpatialCollar K φ ψ χ a L) :
    ∃ M : ℝ, ∀ B ≥ M, CollarLimit l (fun n => scaledMass (R n))
      (fun n => scaledLink (R n)) (fun n => scaledKill (R n)) (fun n => sampled (R n) φ)
      (fun _ => sampleMark ψ) (fun _ => sampleMark χ) (fun _ => a) B := by
  obtain ⟨A,C,c,hA,hC,_,ht⟩ :=
    (IsCompact_runs hk hr).interior hk (fun x hx => (hr x hx).1)
  have hd := (((eventually_gt_atTop 0).filter_mono hl).and ((ht.filter_mono hl).and h)).mono
    (fun n hh => hh.2.2.estimates he hh.1 hc hA hC.le
      (fun p hp => ⟨(hh.2.1 p hp).1,(hh.2.1 p hp).2 (W n)⟩))
  refine ⟨momentBound A L ε C c,fun B hB => ⟨Eventually.of_forall fun n e => hc.new _,
    hd.mono fun _ hn => hn.1.trans hB,?_,?_⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_div_atTop_nhds_zero_nat (defectBound A L C c)).mono_left hl)
      (hd.mono fun _ hh => hh.2.1.1) (hd.mono fun _ hh => hh.2.1.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_div_atTop_nhds_zero_nat (momentBound A L ε C c)).mono_left hl)
    (hd.mono fun _ hh => hh.2.2.1) (hd.mono fun _ hh => hh.2.2.2)

private theorem gather {T : ℕ → Type} [∀ i, Fintype (T i)]
    {m : ∀ i, T i → ℝ} {J : ∀ i, Module.End ℝ (T i → ℝ)}
    {w : ∀ i, T i → T i → ℝ} {k F X Y Z : ∀ i, T i → ℝ} {d : ℕ → ℝ}
    (h : ∀ᶠ i in l, Links (m i) (J i) (w i) (k i))
    (hm : ∀ᶠ i in l, ∑ x, m i x ≤ 6)
    (hf : ∀ᶠ i in l, ∀ x, |F i x| + |d i| ≤ L)
    (h₁ : ∃ M : ℝ, ∀ B ≥ M, CollarLimit l m w k F 1 X d B)
    (h₂ : ∃ M : ℝ, ∀ B ≥ M, CollarLimit l m w k F X Y d B)
    (h₃ : ∃ M : ℝ, ∀ B ≥ M, CollarLimit l m w k F Y Z d B) :
    Localized l m J F Z := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨w,hw⟩ := h₃
  let B := max (max L 6) (max u (max v w))
  have hb : 6 ≤ B := le_max_of_le_left (le_max_right _ _)
  refine tendsto_localized (by linarith : 0 ≤ B) h (hm.mono fun _ hn => hn.trans hb)
    (hf.mono fun _ hn e => (hn e).trans (le_max_of_le_left (le_max_left _ _)))
    (hu B ?_) (hv B ?_) (hw B ?_)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

theorem spatial_localized (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hk : IsCompact K) (hr : ∀ x ∈ K, SmoothGrid.Regular x)
    (h₁ : SpatialCollar K φ 1 χ₁ a L)
    (h₂ : SpatialCollar K φ χ₁ χ₂ a L)
    (h₃ : SpatialCollar K φ χ₂ χ₃ a L) :
    Localized l (fun n => scaledMass (R n)) (fun n => operator (R n))
      (fun n => sampled (R n) φ) (fun _ => sampleMark χ₃) := by
  have hi := collar_limit hl he h hk hr h₁
  have ho : (fun n => sampleMark (W := W n) (S := sites n) (1 : Plane → ℝ)) = 1 := by
    funext n e
    rfl
  rw [ho] at hi
  exact gather (L := L) (d := fun _ => a)
    ((h.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ hn => hn.1.links hn.2)
    (h.mono fun _ hn => hn.mass_bound)
    (h.mono fun _ hn => hn.sample_bound h₁.bound) hi
    (collar_limit hl he h hk hr h₂) (collar_limit hl he h hk hr h₃)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Small-time localization on the full board. The output mask can vary
with the size and with the board at the marked transition. -/

open ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge
open Moves SpatialCollar

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {D U K : Set Plane} {φ s : Plane → ℝ} {a B L ε : ℝ} {l : Filter ℕ}
    {χ : ∀ n, Edge (Board (sites n) (W n)) → ℝ}

abbrev LocalOn (l : Filter ℕ) (R : ∀ n, Rank (Board (sites n) (W n)))
    (φ : Plane → ℝ) (χ : ∀ n, Edge (Board (sites n) (W n)) → ℝ) :=
  Localized l (fun n => scaledMass (R n)) (fun n => operator (R n))
    (fun n => sampled (R n) φ) χ

private theorem by_ramps (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hc : IsCompact K) (hr : ∀ x ∈ K, SmoothGrid.Regular x)
    (hL : 0 < L) (hb : ∀ x, |φ x| + |a| ≤ L)
    (hd : ∀ x y, |s x-s y| ≤ L * dist x y)
    (hk : (∀ x, 0 ≤ s x → x ∈ K) ∨ (a = 0 ∧ ∀ x, s x ≤ 7 → x ∈ K))
    (hf : ∀ x, φ x ≠ a → s x ≤ 0)
    (hm : ∀ᶠ n in l, ∀ e, |χ n e| ≤ 1 ∧ (χ n e ≠ 0 → 6 ≤ s e.sitePoint)) :
    LocalOn l R φ χ := by
  obtain ⟨h₁,h₂,h₃⟩ := SpatialCollar.three hL hb hd hk hf
  refine (spatial_localized hl he h hc hr h₁ h₂ h₃).mono ?_ ?_
  · filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with n hn hn' e
    exact ((hn.links hn').mass_pos e).le
  filter_upwards [hm] with n hn e
  by_cases hz : χ n e = 0
  · rw [hz,abs_zero]
    exact abs_nonneg _
  have ha := SpatialCollar.ramp_one (s := s) (x := e.sitePoint) (t := 5) (by linarith only [(hn e).2 hz])
  rw [sampleMark,ha,abs_one]
  exact (hn e).1

/-- The field need only be bounded, and exactly constant near D. -/
theorem interior_localized (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hD : IsCompact D) (ho : IsOpen U) (hu : D ⊆ U)
    (hr : ∀ x ∈ U, SmoothGrid.Regular x) (hb : ∀ x, |φ x| ≤ B)
    (hf : ∀ x ∈ U, φ x = a)
    (hm : ∀ᶠ n in l, ∀ e, |χ n e| ≤ 1 ∧ (χ n e ≠ 0 → e.sitePoint ∈ D)) :
    LocalOn l R φ χ := by
  obtain ⟨K,hK,hU,s,L,hL,hB,hd,hz,hk⟩ := distance hD ho hu (B+|a|)
  refine by_ramps (s := fun x => 7 - s x) (a := a) hl he h hK (fun x hx => hr x (hU hx))
    hL (fun x => (add_le_add_left (hb x) _).trans hB) ?_ (Or.inl ?_) ?_ ?_
  · intro x y
    rw [show 7 - s x - (7 - s y) = s y - s x by ring,abs_sub_comm]
    exact hd x y
  · exact fun x hx => hk x (sub_nonneg.mp hx)
  · intro x hx
    exact sub_nonpos.mpr (le_of_not_gt fun hu => hx (hf x (hU (hk _ hu.le))))
  filter_upwards [hm] with n hn e
  refine ⟨(hn e).1,fun hne => ?_⟩
  simp only [hz _ ((hn e).2 hne)]
  norm_num

/-- A mask outside any given regular neighborhood of the support,
including the entire frozen region. -/
theorem exterior_localized (hl : l ≤ atTop) (he : 0 < ε) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hD : IsCompact D) (ho : IsOpen U) (hu : D ⊆ U)
    (hr : ∀ x ∈ U, SmoothGrid.Regular x) (hb : ∀ x, |φ x| ≤ B)
    (hf : ∀ x, φ x ≠ 0 → x ∈ D)
    (hm : ∀ᶠ n in l, ∀ e, |χ n e| ≤ 1 ∧ (χ n e ≠ 0 → e.sitePoint ∉ U)) :
    LocalOn l R φ χ := by
  obtain ⟨K,hK,hU,s,L,hL,hB,hd,hz,hk⟩ := distance hD ho hu B
  refine by_ramps hl he h hK (fun x hx => hr x (hU hx))
    hL (fun x => by simpa using (hb x).trans hB) hd (Or.inr ⟨rfl,hk⟩)
    (fun x hx => (hz _ (hf _ hx)).le) ?_
  filter_upwards [hm] with n hn e
  refine ⟨(hn e).1,fun hne => ?_⟩
  have ha : 7 < s e.sitePoint := lt_of_not_ge fun hx => (hn e).2 hne (hU (hk _ hx))
  linarith

end AlternatingHeight.Heat.Edge
