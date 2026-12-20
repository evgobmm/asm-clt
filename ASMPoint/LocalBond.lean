module

public import ASMPoint.Junction

/-! Remove precisely the commuting-square links from each row. The remaining
conductance has moments of every order, even for moves with the same support.
This adapts the support-indicator estimate in Heat.ResolventLocal. -/

@[expose] public section
noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Heat.Edge Heat.Edge.LinkCount

variable {n A : ℕ} {W : ASM n} {p : Lattice}
local notation "V" => States W
local notation "E" => Rises W
variable {R : Rank (States W)} {e f g k : Rises W} {i : Diagram (States W)}

namespace LocalBond

def atHome (e f : E) : Prop := e = f ∨ Remote e f
def same (e f : E) : ℝ := if atHome e f then 1 else 0

theorem same_mem (h : atHome e f) : f.support = e.support := h.elim
  (fun h => congrArg Edge.support h.symm) (fun h => h.support.symm)

theorem same_off (h : e.Far f) : same e f = 0 := by
  apply ite_eq_right
  intro hf
  obtain ⟨p,hp⟩ := card_pos.mp e.support_pos
  exact h.disjoint hp (by rw [same_mem hf]; exact hp)

theorem same_self (e : E) : same e e = 1 := ite_eq_left (Or.inl rfl)
theorem same_remote (h : Remote e f) : same e f = 1 := ite_eq_left (Or.inr h)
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

theorem square_flow (h : Square e f g k false false) (R : Rank V) (a : E) (ha : a = e ∨ a = k) :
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

  have hg : Remote e g := ⟨f,k,false,h⟩
  have hk : Remote f k := ⟨e,g,false,h.transpose⟩
  have he : e.Far k := h.swap_col.far
  have hf : k.Far g := h.swap_both.far.symm
  rcases ha with rfl|rfl
  · rw [same_self,same_remote hg,same_off he,same_off h.far]
    ring
  rw [same_self,same_remote hk.symm,same_off he.symm,same_off hf]
  ring
theorem far_flow (R : Rank V) (a : E) (h : i.Step e f) (hf : e.Far f) (ha : a = e ∨ a = f) :
    ∑ b, R.z i b * same a b = 0 := by
  obtain ⟨g,k,hs⟩ := hf.square (i := true) (j := false) h.1
  have hT : Square e k g f false false := hs.swap_col
  have hy : g.hi = f.hi := hT.endpt
  have hF := square_flow hT R a ha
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
  have hl (f : E) : 0 ≤ R.pass x v y f := by
    unfold Rank.pass
    split
    · exact (R.graph.len_pos _).le
    exact le_rfl
  constructor
  · exact sum_nonneg fun f _ => mul_nonneg (hl f) (by unfold same; split <;> simp)
  apply le_trans _ (Edge.LinkCount.flow_bound h e x v y).2
  apply sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_left _ (hl _)
  unfold same Edge.LinkCount.same
  split
  · next g => rw [ite_eq_left (same_mem g)]
  split <;> norm_num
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

theorem step_touch (h : i.Step e f) (hn : term R e i ≠ 0) : Touch e f := by
  refine ⟨Or.inr (Or.inl h.1.symm),fun hf => hn ?_⟩
  rw [term,far_flow R e h hf (.inl rfl),mul_zero]

theorem path_near {v : V} (hv : i.v = v ∨ i.w = v) (h : ChainPath i.x v i.y)
    (ha : Across i.x v i.y e) (hn : term R e i ≠ 0) : ∃ f, Touch e f ∧ Uses e f i := by
  rcases ha with ⟨a,b⟩|⟨a,b⟩
  · let f := Edge.mk h.2
    have hd : i.Step e f := ⟨b,a.symm,rfl,b.symm ▸ hv⟩
    exact ⟨f,step_touch hd hn,Or.inl hd⟩
  let f := Edge.mk h.1
  have hd : i.Step f e := ⟨a.symm,rfl,b.symm,hv⟩
  refine ⟨f,⟨Or.inl (Or.inr a.symm),fun hf => hn ?_⟩,Or.inr (Or.inl hd)⟩
  rw [term,far_flow R e hd hf.symm (.inr rfl),mul_zero]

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

end LocalBond
end AlternatingHeight.Point.Cell
