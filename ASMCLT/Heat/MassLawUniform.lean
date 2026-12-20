module

public import ASMCLT.Heat.GridPinnedSlope
public import ASMCLT.Heat.TiltRead
public import ASMCLT.Heat.TraceLocal

@[expose] public section

noncomputable section
/-! Admissible intermediate marks in a two-link slot route. -/

namespace AlternatingHeight.Heat

def Via {V : Type} [DistribLattice V] (e f g : Edge V) : Prop :=
  g = e ∨ g = f ∨
    (e.hi = f.lo ∧ f.hi = e.hi ⊔ g.hi ∧ e.lo = f.lo ⊓ g.lo) ∨
    (f.hi = e.lo ∧ e.hi = f.hi ⊔ g.hi ∧ f.lo = e.lo ⊓ g.lo)

end AlternatingHeight.Heat

end

noncomputable section
/-! Quantitative link estimates for the contact move.
Only the direct split and the three-site fork need an intermediate edge. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

variable {V : Type} [DistribLattice V] [Fintype V]
    {e f g : Edge V} {i : Diagram V} (R : Rank V)

def Route (e f : Edge V) : Prop :=
  ∃ g, Via e f g ∧ (e = g ∨ 1 ≤ R.graph.link R.z R.coeff e g) ∧
    (g = f ∨ 1 ≤ R.graph.link R.z R.coeff g f)

theorem Route.one (h : 1 ≤ R.graph.link R.z R.coeff e f) : Route R e f :=
  ⟨e,Or.inl rfl,Or.inl rfl,Or.inr h⟩

theorem Route.symm (h : Route R e f) : Route R f e := by
  obtain ⟨g,h,a,b⟩ := h
  refine ⟨g,?_,?_,?_⟩
  · unfold Via at *
    tauto
  · rw [Network.link_symm]
    exact b.imp Eq.symm id
  rw [Network.link_symm]
  exact a.imp Eq.symm id

theorem Rank.opposite_bound (h : Rank.Opposed e f i) (hl : e.lo ≠ f.lo) (hh : e.hi ≠ f.hi)
    (a : e.hi ≠ f.lo) (b : f.hi ≠ e.lo) :
    R.graph.len e * R.graph.len f / R.denom i ≤ R.graph.link R.z R.coeff e f := by
  have hn : e ≠ f := fun k => hl (k ▸ rfl)
  rw [Network.link,ite_eq_right hn,Network.M,R.incidence,ite_eq_right hl,ite_eq_right hh,
    ite_eq_right a,ite_eq_right b.symm,sub_zero,sub_zero,zero_add]
  have ht := Rank.sum_le_term _ i (fun j _ => R.update_nonpos hn a b j)
  rw [R.opposed_eval h] at ht
  exact le_neg.mpr ht

theorem Diagram.mate {x v y : V} (h : i.Has x v y) (hv : x < v) :
    ∃ w, ChainPartner x v y w ∧
      R.denom i = max (R.r x v * R.r v y) (R.r x w * R.r w y) ∧
      ∀ e g : Edge V, Across x v y e → Across x w y g → Rank.Opposed e g i := by
  rcases h with ⟨rfl,rfl,rfl|rfl⟩
  · exact ⟨i.w,i.valid,rfl,fun _ _ a b => Or.inl ⟨a,b⟩⟩
  exact ⟨i.v,i.reverse hv.ne.symm,max_comm _ _,fun _ _ a b => Or.inr ⟨a,b⟩⟩

namespace Contact

class Rates {V : Type} [DistribLattice V] (A : Rank V) : Prop where
  sizes : ∀ {x y}, ChainBetween x y → A.dist x y = 1 ∨ 2 ≤ A.dist x y
  count : ∀ x y, A.copies x y = if A.dist x y ≤ 1 then 2 else 1

instance {n : ℕ} (S : Finset Lattice) (W : ASM n) : Rates (Board.rank S W) where
  count _ _ := rfl
  sizes := by
    intro x y h
    obtain ⟨p,d,l,g⟩ := h.straight
    rw [g.dist]
    have := g.pos
    rcases show l = 1 ∨ 2 ≤ l by omega with he|he
    · exact Or.inl (by exact_mod_cast he)
    exact Or.inr (by exact_mod_cast he)

variable {A : Rank V} [Rates A] {x v y w : V}

omit [Fintype V] in
theorem one_le (A : Rank V) [Rates A] (h : ChainBetween x y) : 1 ≤ A.dist x y :=
  (Rates.sizes (A := A) h).elim (·.ge) (fun h => by linarith)

omit [Fintype V] in
theorem unit (h : A.dist x y = 1) : A.copies x y = 2 ∧ A.r x y = 1/2 := by
  have e : A.copies x y = 2 := (Rates.count (A := A) x y).trans (ite_eq_left h.le)
  exact ⟨e,by rw [Rank.r,h,e]⟩

omit [Fintype V] in
theorem long (h : 2 ≤ A.dist x y) : A.copies x y = 1 ∧ A.r x y = A.dist x y := by
  have e : A.copies x y = 1 := (Rates.count (A := A) x y).trans (ite_eq_right (by linarith))
  exact ⟨e,by rw [Rank.r,e,div_one]⟩

theorem common (h : Rank.Opposed e g i) (hne : e ≠ g)
    (a : e.lo = g.lo ∨ e.hi = g.hi) (h₂ : A.dist g.lo g.hi = 2)
    (hD : A.denom i ≤ 1/4 ∨ (A.dist e.lo e.hi = 2 ∧ A.denom i ≤ 1)) :
    1 ≤ A.graph.link A.z A.coeff e g := by
  apply le_trans _ (A.link_opposed hne a h)
  change 1 ≤ A.dist e.lo e.hi * A.dist g.lo g.hi / A.denom i -
    A.copies e.lo e.hi * A.copies g.lo g.hi
  rw [le_sub_iff_add_le,le_div_iff₀ (A.denom_pos i), (long h₂.ge).1, h₂]
  rcases hD with hD|⟨he,hD⟩
  · rcases Rates.sizes (A := A) e.chain with t|t
    · rw [(unit t).1,t]
      linarith
    rw [(long t).1]
    linarith
  rw [(long he.ge).1,he]
  linarith

theorem separate (h : Rank.Opposed e g i)
    (hl : e.lo ≠ g.lo) (hh : e.hi ≠ g.hi) (a : e.hi ≠ g.lo) (b : g.hi ≠ e.lo)
    (h₂ : A.dist g.lo g.hi = 2) (hD : A.denom i ≤ 1) :
    1 ≤ A.graph.link A.z A.coeff e g := by
  apply le_trans _ (A.opposite_bound h hl hh a b)
  change 1 ≤ A.dist e.lo e.hi * A.dist g.lo g.hi / A.denom i
  rw [le_div_iff₀ (A.denom_pos i),h₂]
  linarith [one_le A e.chain]

theorem large (h : i.Step e f)
    (hp : (A.dist e.lo e.hi = 1 ∧ 3 ≤ A.dist f.lo f.hi) ∨
      (3 ≤ A.dist e.lo e.hi ∧ A.dist f.lo f.hi = 1))
    (hd : A.dist e.lo e.hi * A.dist f.lo f.hi ≤ A.denom i) : Route A e f := by
  apply Route.one A
  apply le_trans _ (A.step_loss h)
  change 1 ≤ A.copies e.lo e.hi * A.copies f.lo f.hi -
    A.dist e.lo e.hi * A.dist f.lo f.hi / A.denom i
  have hq := (div_le_one (A.denom_pos i)).mpr hd
  rcases hp with ⟨a,b⟩|⟨a,b⟩
  · rw [(unit a).1,(long (show 2 ≤ A.dist f.lo f.hi by linarith only [a,b])).1]
    linarith only [hq]
  rw [(long (show 2 ≤ A.dist e.lo e.hi by linarith only [a,b])).1,(unit b).1]
  linarith only [hq]

omit [Fintype V] [Rates A] in
private theorem add (A : Rank V) (x v y : V) : A.dist x v + A.dist v y = A.dist x y := by
  unfold Rank.dist
  ring

theorem direct (h : ChainPath x v y) (k : ChainBetween x y) (hs : A.dist x y = 2) :
    Route A (Edge.mk h.1) (Edge.mk h.2) := by
  let i := Diagram.direct h k
  have ha : A.dist x v = 1 := by
    linarith only [hs,add A x v y,one_le A h.1,one_le A h.2]
  have hb : A.dist v y = 1 := by linarith only [ha,hs,add A x v y]
  have hD : A.denom i ≤ 1/4 := by
    unfold i
    rw [Rank.direct_denom,(unit ha).2,(unit hb).2]
    exact le_of_eq (by norm_num : (1:ℝ)/2*(1/2)=1/4)
  refine ⟨Edge.mk k,Or.inr (Or.inr (Or.inl ⟨rfl,?_,?_⟩)),Or.inr ?_,Or.inr ?_⟩
  · exact (sup_eq_right.mpr h.2.1.le).symm
  · exact (inf_eq_right.mpr h.1.1.le).symm
  · exact common (i := i) (e := Edge.mk h.1) (g := Edge.mk k) (Or.inl ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩)
      (fun he => h.2.1.ne (congrArg Edge.hi he)) (Or.inl rfl) hs (Or.inl hD)
  · rw [Network.link_symm _ _ _ (Edge.mk k) (Edge.mk h.2)]
    exact common (i := i) (e := Edge.mk h.2) (g := Edge.mk k) (Or.inl ⟨Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩)
      (fun he => h.1.1.ne.symm (congrArg Edge.lo he)) (Or.inr rfl) hs (Or.inl hD)

omit [Fintype V] in
private theorem dist_join (h : ChainDiamond x v y w) (hu : v ⊔ w = y)
    (h₂ : A.dist x w = 2) (hm : v ⊓ w ≠ x) : A.dist v y = 1 := by
  have d := A.mono ((le_inf h.1.1.1.le h.2.1.1.1.le).lt_of_ne hm.symm)
  have e := A.modular v w
  rw [hu] at e
  refine (Rates.sizes (A := A) h.1.2).resolve_right fun k => ?_
  unfold Rank.dist at h₂ k
  linarith only [e,h₂,d,k]

omit [Fintype V] in
private theorem dist_meet (h : ChainDiamond x v y w) (hm : v ⊓ w = x)
    (h₂ : A.dist w y = 2) (hu : v ⊔ w ≠ y) : A.dist x v = 1 := by
  have d := A.mono ((sup_le h.1.2.1.le h.2.1.2.1.le).lt_of_ne hu)
  have e := A.modular v w
  rw [hm] at e
  refine (Rates.sizes (A := A) h.1.1).resolve_right fun k => ?_
  unfold Rank.dist at h₂ k
  linarith only [e,h₂,d,k]

omit [Fintype V] in
private theorem far_case {a b c d : V}
    (h : A.dist a b = A.dist c d + 1) (h₂ : 2 ≤ A.dist c d) :
    3 ≤ A.dist a b ∧ A.dist a b ≤ 2 * A.r c d := by
  rw [(long h₂).2]
  constructor <;> linarith only [h,h₂]

private theorem join_route (h : ChainDiamond x v y w) (hs : v ⊔ w = y)
    (ha : A.dist x w = 2) (hb : A.dist v y = 1)
    (hi : i.Has x v y)
    (hd : A.denom i = max (A.r x v * A.r v y) (A.r x w * A.r w y))
    (ho : ∀ e g, Across x v y e → Across x w y g → Rank.Opposed e g i) :
    Route A (Edge.mk h.1.1) (Edge.mk h.1.2) := by
  have hj : A.dist x v = A.dist w y + 1 := by
    linarith only [add A x v y,add A x w y,ha,hb]
  rw [(long ha.ge).2,ha,(unit hb).2] at hd
  rcases Rates.sizes (A := A) h.2.1.2 with hw|hw
  · have he : A.dist x v = 2 := by linarith only [hj,hw]
    have hD : A.denom i ≤ 1 := by
      rw [hd,(long he.ge).2,he,(unit hw).2]
      norm_num
    let g := Edge.mk h.2.1.1
    refine ⟨g,Or.inr (Or.inr (Or.inl ⟨rfl,hs.symm,(inf_eq_right.mpr h.1.1.1.le).symm⟩)),
      Or.inr ?_,Or.inr ?_⟩
    · have o := ho (Edge.mk h.1.1) g (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
      exact common o (fun a => h.ne (congrArg Edge.hi a)) (Or.inl rfl) ha
        (Or.inr ⟨he,hD⟩)
    rw [Network.link_symm]
    have o := ho (Edge.mk h.1.2) g (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
    exact separate o h.1.1.1.ne.symm h.2.1.2.1.ne.symm h.1.lt.ne.symm h.ne.symm ha hD
  have z := far_case hj hw
  refine large (i := i) ⟨rfl,hi⟩ (Or.inr ⟨z.1,hb⟩) ?_
  simp only [Edge.lo_mk,Edge.hi_mk,hb,mul_one,hd]
  exact z.2.trans (le_max_right _ _)

private theorem meet_route (h : ChainDiamond x v y w) (hs : v ⊓ w = x)
    (ha : A.dist w y = 2) (hb : A.dist x v = 1)
    (hi : i.Has x v y)
    (hd : A.denom i = max (A.r x v * A.r v y) (A.r x w * A.r w y))
    (ho : ∀ e g, Across x v y e → Across x w y g → Rank.Opposed e g i) :
    Route A (Edge.mk h.1.1) (Edge.mk h.1.2) := by
  have hj : A.dist v y = A.dist x w + 1 := by
    linarith only [add A x v y,add A x w y,ha,hb]
  rw [(long ha.ge).2,ha,(unit hb).2] at hd
  rcases Rates.sizes (A := A) h.2.1.1 with hw|hw
  · have he : A.dist v y = 2 := by linarith only [hj,hw]
    have hD : A.denom i ≤ 1 := by
      rw [hd,(long he.ge).2,he,(unit hw).2]
      norm_num
    let g := Edge.mk h.2.1.2
    refine ⟨g,Or.inr (Or.inr (Or.inl ⟨rfl,(sup_eq_right.mpr h.1.2.1.le).symm,hs.symm⟩)),
      Or.inr ?_,Or.inr ?_⟩
    · have o := ho (Edge.mk h.1.1) g (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
      exact separate o h.2.1.1.1.ne h.1.2.1.ne h.ne h.1.lt.ne.symm ha hD
    rw [Network.link_symm]
    have o := ho (Edge.mk h.1.2) g (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
    exact common o (fun a => h.ne (congrArg Edge.lo a)) (Or.inr rfl) ha
      (Or.inr ⟨he,hD⟩)
  have z := far_case hj hw
  refine large (i := i) ⟨rfl,hi⟩ (Or.inl ⟨hb,z.1⟩) ?_
  simp only [Edge.lo_mk,Edge.hi_mk,hb,one_mul,hd]
  rw [mul_comm (A.r x w)]
  exact z.2.trans (le_max_right _ _)

theorem traverse (h : ChainPath x v y)
    (straight : ChainBetween x y → A.dist x y = 2)
    (join : ∀ w, ChainDiamond x v y w → v ⊔ w = y → A.dist x w = 2 ∧ v ⊓ w ≠ x)
    (meet : ∀ w, ChainDiamond x v y w → v ⊓ w = x → A.dist w y = 2 ∧ v ⊔ w ≠ y) :
    Route A (Edge.mk h.1) (Edge.mk h.2) := by
  by_cases hn : ∃ i : Diagram V, i.Has x v y
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨w,g,hd,ho⟩ := Diagram.mate A hi h.1.1
    rcases g with ⟨_,k,_⟩|k
    · exact direct h k (straight k)
    rcases k.2.2.2 with hs|hs
    · obtain ⟨ha,hb⟩ := join w k hs
      exact join_route k hs ha (dist_join k hs ha hb) hi hd ho
    obtain ⟨ha,hb⟩ := meet w k hs
    exact meet_route k hs ha (dist_meet k hs ha hb) hi hd ho
  apply Route.one A
  refine le_trans ?_ (A.no_step rfl (fun i hi => hn ⟨i,hi.2⟩))
  change 1 ≤ A.copies x v * A.copies v y
  rw [Rates.count (A := A),Rates.count (A := A)]
  split_ifs <;> norm_num

end Contact

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {ρ : Lattice → Prop}

theorem Contact.route {e f : Edge (Board S W)}
    (h : e.hi = f.lo) (hc : Contact ρ e.lo f.hi)
    (he : Board.Admits ρ e.lo e.hi) (hf : Board.Admits ρ f.lo f.hi) :
    Route (Board.rank S W) e f := by
  rcases e with ⟨⟨x,v⟩,hu⟩
  rcases f with ⟨⟨u,y⟩,hw⟩
  change v = u at h
  subst u
  change Contact ρ x y at hc
  change Board.Admits ρ x v at he
  change Board.Admits ρ v y at hf
  apply Contact.traverse (x := x) (v := v) (y := y) ⟨hu,hw⟩
  · exact fun k => hc.two le_rfl le_rfl he hf k
  · intro w k hs
    have a := hc.left he hs
    refine ⟨a.two le_rfl k.2.1.2.1.le he hf k.2.1.1,fun hm => a.forbidden ?_⟩
    exact hf.arm (k.2.1.2.1.le.trans le_sup_right) (le_of_eq ((inf_comm w v).trans hm))
  · intro w k hs
    have a := hc.right hf hs
    refine ⟨a.two k.2.1.1.1.le le_rfl he hf k.2.1.2,fun hu => a.forbidden ?_⟩
    exact he.arm (le_of_eq (hu.symm.trans (sup_comm v w))) (inf_le_right.trans k.2.1.1.1.le)

end AlternatingHeight.Heat

end

noncomputable section
/-! Connectivity in the network restricted to an interval of fillings. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.MarkComponent

open Moves Contour

variable {V : Type} [DistribLattice V]

def Within (x y : V) (e : Edge V) : Prop := x ≤ e.lo ∧ e.hi ≤ y

def Hop [Fintype V] (R : Rank V) (B : ℝ) (x y : V) (e f : Edge V) : Prop :=
  Within x y e ∧ Within x y f ∧ 1 / B ≤ R.graph.link R.z R.coeff e f

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

def Varies (x y : Board S W) (p : Lattice) : Prop :=
  p ∈ Moves.box n ∧ table x.val p < table y.val p

def Adjacent (x y : Board S W) (p q : Lattice) : Prop :=
  UnitDir (q-p) ∧ Varies x y q

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! A strictly interior plane leaves room for two consecutive integer
values at every site far enough from a nearly planar boundary. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Active
open Embed SmoothGrid Moves Contour MarkComponent

variable {s n : ℕ} {p : Plane} {a c u : Lattice} {W : ASM n} {d : ℝ}

theorem core_iff : CoreBox a s c ↔
    (s/8:ℕ) ≤ c.1-a.1 ∧ c.1-a.1 ≤ (s:ℤ)-(s/8:ℕ) ∧
    (s/8:ℕ) ≤ c.2-a.2 ∧ c.2-a.2 ≤ (s:ℤ)-(s/8:ℕ) := by
  constructor
  · intro h
    have h₁ := box_membership.mp (h (c.1-(s/8:ℕ),c.2-(s/8:ℕ))
      (by simp [Sweep.mem_square, abs_le]; omega))
    have h₂ := box_membership.mp (h (c.1+(s/8:ℕ),c.2+(s/8:ℕ))
      (by simp [Sweep.mem_square, abs_le]; omega))
    omega
  intro h z hz
  rw [Sweep.mem_square,abs_le,abs_le] at hz
  rw [box_membership,Prod.fst_sub,Prod.snd_sub]
  omega

theorem margin (p : Plane) : interiorMargin p.1 p.2 (depth p) := by
  have h : depth p ≤ min p.1 (1-p.1) ∧ depth p ≤ min p.2 (1-p.2) :=
    ⟨min_le_left ..,min_le_right ..⟩
  obtain ⟨⟨a,b⟩,c,d⟩ := (and_congr le_min_iff le_min_iff).mp h
  exact ⟨a,by linarith,c,by linarith⟩

private theorem trace_value {T : Tile s}
    (ht : NearTrace (plane p.1 p.2) T d)
    (hl : ∀ q ∈ latticeBoundary s s, d + 1 ≤ depth p * taxicab u q)
    {k : ℤ} (hk : |(k:ℝ) - plane p.1 p.2 u| ≤ 1) (hu : u ∈ Moves.box s) :
    ∃ X : boundaryClass T, X.val.valAt u = k := by
  have hcross (q) (hq : q ∈ latticeBoundary s s) :
      k ≤ T.valAt q + distanceCost u q ∧ T.valAt q ≤ k + distanceCost q u := by
    have h₁ := affine_slack (margin p) u q
    have h₂ := affine_slack (margin p) q u
    rw [show taxicab q u = taxicab u q by simp [taxicab,abs_sub_comm]] at h₂
    have h₃ := hl q hq
    have h₄ := abs_le.mp (ht q hq)
    have h₅ := abs_le.mp hk
    change -d ≤ (T.valAt q:ℝ) - planeAt p.1 p.2 q ∧ _ ≤ d at h₄
    simp only [plane] at h₄ h₅
    simp only [planeAt] at h₁ h₂ h₄
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;>
      linarith only [h₁,h₂,h₃,h₄,h₅]
  have hconst : compatible {u} (fun _ => k) := fun x _ y _ => le_add_of_nonneg_right (cost_nonneg x y)
  have hb : compatible (latticeBoundary s s) T.valAt :=
    compatible_restrict T.compat (fun _ h => h.1)
  obtain ⟨F,hF,hk',ht'⟩ := collage hconst hb (by
    rintro x hx q hq
    rw [Set.mem_singleton_iff.mp hx]
    exact hcross q hq) ⟨u,.inl rfl⟩
  have ho : F 0 = 0 := (ht' (show (0:Lattice) ∈ latticeBoundary s s from
    ⟨box_origin ..,.inl rfl⟩)).trans T.origin
  refine ⟨⟨tile s F hF,fun q hq => ?_⟩,?_⟩
  · rw [tile_read hF (box_iff.mpr hq.1), ho, sub_zero, ht' hq]
  · change (tile s F hF).valAt u = k
    rw [tile_read hF hu,ho,sub_zero]
    exact hk' rfl

theorem two_values (fit : Fits n s a) (hp : p ∈ openSquare)
    (ht : NearTrace (plane p.1 p.2) (Embed.restrict s a W) d) (hc : CoreBox a s c)
    (hl : d + 1 ≤ depth p * (s/8:ℕ)) :
    ∃ x y : Board (region s a) W, table x.val c < table y.val c := by
  have hq := core_iff.mp hc
  have hu : c-a ∈ Moves.box s := by rw [in_box,Prod.fst_sub,Prod.snd_sub]; omega
  have hs (q) (h : q ∈ latticeBoundary s s) : d + 1 ≤ depth p * taxicab (c-a) q := by
    apply hl.trans
    refine mul_le_mul_of_nonneg_left ?_ (Tension.depth_iff.mpr hp).le
    have h₀ := h.2
    simp only [taxicab,Prod.fst_sub,Prod.snd_sub]
    have he : ((s/8:ℕ):ℤ) ≤ |c.1-a.1-q.1| + |c.2-a.2-q.2| := by
      simp only [abs_eq_max_neg]
      omega
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_abs,Int.cast_sub] using
      (Int.cast_le (R := ℝ)).mpr he
  let r := plane p.1 p.2 (c-a)
  have hval (k : ℤ) (hk : |(k:ℝ)-r| ≤ 1) : ∃ x : Board (region s a) W,
      table x.val c = table W a + k := by
    obtain ⟨X,hX⟩ := trace_value ht hs hk hu
    obtain ⟨x,hx⟩ := fit.read_surj W X
    have he := fit.read_at x hu
    rw [add_sub_cancel, hx, hX] at he
    exact ⟨x,he⟩
  obtain ⟨x,hx⟩ := hval ⌊r⌋ (by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le r,Int.lt_floor_add_one r])
  obtain ⟨y,hy⟩ := hval (⌊r⌋+1) (by
    rw [abs_le]
    push_cast
    constructor <;> linarith [Int.floor_le r,Int.lt_floor_add_one r])
  exact ⟨x,y,by omega⟩

end AlternatingHeight.Heat.Active

end

noncomputable section
/-! Connectivity throughout the inner rectangle of a flat pinned square. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Relation
open scoped Classical Topology

namespace AlternatingHeight.Heat.Active
open Embed SmoothGrid Moves Contour MarkComponent

variable {s n : ℕ} {p : Plane} {a c c' : Lattice} {M W : ASM n} {d : ℝ}
  {S : Finset Lattice} {x y : Board S W}

theorem core_mem (fit : Fits n s a) (hc : CoreBox a s c) : c ∈ Moves.box n := by
  have h := fit _ (box_iff.mpr (hc c (by simp [Sweep.mem_square]; omega)))
  rwa [add_sub_cancel] at h

theorem room (hp : p ∈ openSquare) :
    ∀ᶠ s : ℕ in atTop, depth p/32*s + 1 ≤ depth p * (s/8:ℕ) := by
  have hd := Tension.depth_iff.mpr hp
  have ht : Tendsto (fun s : ℕ => depth p/32*(s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop 16, ht.eventually (eventually_ge_atTop 1)] with s hs h
  have h₁ : (s:ℝ) ≤ 16*↑(s/8) := by exact_mod_cast (show s ≤ 16*(s/8) by omega)
  linarith only [h,mul_le_mul_of_nonneg_left h₁ hd.le]

end AlternatingHeight.Heat.Active

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators
namespace AlternatingHeight.Heat.Active
open Embed SmoothGrid Moves Contour

section
/-! A site varying across completions carries a singleton move somewhere
on a path of covers. A fixed-size window gives a uniform counting bound. -/

variable {s n : ℕ} {p : Plane} {a c : Lattice} {W : ASM n} {d : ℝ}
  {S : Finset Lattice} {x y : Board S W}

theorem single_pit (h : Single x y c) : c ∈ pits x.val := by
  apply Sweep.pit_of_low _ h.site
  intro v hv
  have hq : c+v ∈ Moves.box n := by
    have := interior.mp h.site
    rcases hv with rfl|rfl|rfl|rfl <;> simp [in_box,ex,ey] <;> omega
  have hne : c+v ≠ c := by
    rcases hv with rfl|rfl|rfl|rfl <;> simp [ex,ey,Prod.ext_iff]
  have h₁ := (abs_le.mp (signed_step y.val c hv).le).1
  simp only [signed,h.change _ hq,ite_eq_right hne,h.at_site] at h₁
  unfold signed
  omega

theorem pit_of_two (hc : c ∈ Moves.box n) (h : table x.val c < table y.val c) :
    ∃ w : Board S W, c ∈ pits w.val := by
  by_contra! hn
  have he {u v : Board S W} (huv : u ≤ v) : table u.val c = table v.val c := by
    have hh := single_connected huv
    clear huv
    induction hh with
    | refl => rfl
    | @tail u v h₀ h₁ ih =>
      obtain ⟨q,hq⟩ := h₁
      have hne : c ≠ q := by
        rintro rfl
        exact hn u (single_pit hq)
      rw [hq.change c hc,ite_eq_right hne,add_zero]
      exact ih
  have hx := he (le_sup_left : x ≤ x ⊔ y)
  have hy := he (le_sup_right : y ≤ x ⊔ y)
  exact h.ne (hx.trans hy.symm)

def count (s : ℕ) : ℝ := Fintype.card (Tile s)

theorem count_pos (s : ℕ) : 0 < count s := by
  let T : Tile s := tile s (fun _ => 0) fun p _ q _ =>
    le_add_of_nonneg_right (cost_nonneg p q)
  let : Nonempty (Tile s) := ⟨T⟩
  unfold count
  exact_mod_cast Fintype.card_pos (α := Tile s)

theorem pit_count (fit : Fits n s a) (hp : p ∈ openSquare)
    (ht : NearTrace (plane p.1 p.2) (Embed.restrict s a W) d)
    (hl : d + 1 ≤ depth p * (s/8:ℕ)) (hc : CoreBox a s c) :
    1 ≤ count s * (𝔼 x : Board (region s a) W, if c ∈ pits x.val then (1:ℝ) else 0) := by
  obtain ⟨x,y,hxy⟩ := two_values fit hp ht hc hl
  obtain ⟨w,hw⟩ := pit_of_two (core_mem fit hc) hxy
  let f (u : Board (region s a) W) := if c ∈ pits u.val then (1:ℝ) else 0
  have hlo : 1 ≤ ∑ u, f u := by
    rw [show (1:ℝ) = f w by simp [f,hw]]
    exact single_le_sum (f := f) (fun _ _ => by unfold f; split <;> norm_num) (mem_univ w)
  have hsize : (Fintype.card (Board (region s a) W):ℝ) ≤ count s := by
    unfold count
    exact_mod_cast Fintype.card_le_of_injective (fun u => (fit.read (W := W) u).val)
      fun _ _ he => fit.read_inj W (Subtype.ext he)
  change 1 ≤ count s * (𝔼 u, f u)
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact hsize.trans (le_mul_of_one_le_right (count_pos s).le hlo)
end

section
/-! Conditioning on the outside of a fixed window, the mean slope and
the displacement concentration give a lower bound on the pit probability. -/

variable {s n r : ℕ} {p : Plane} {a c : Lattice} {W : ASM n}
  {S : Finset Lattice} {α : ℝ}

theorem window_core (c : Lattice) (r : ℕ) : CoreBox (lowerCorner c r) (2*r) c := by
  rw [core_iff]
  simp only [lowerCorner]
  omega

theorem window_fits (fit : Fits n s a) (hc : CoreBox a s c) (hr : r ≤ s/8) :
    Fits n (2*r) (lowerCorner c r) := by
  rw [core_iff] at hc
  rw [fits_iff] at fit ⊢
  simp only [lowerCorner]
  omega

theorem window_free (hc : CoreBox a s c) (hr : r ≤ s/8) :
    region (2*r) (lowerCorner c r) ⊆ region s a := by
  rw [core_iff] at hc
  intro q hq
  simp only [mem_region,Moves.interior,lowerCorner,Prod.fst_sub,Prod.snd_sub] at hq ⊢
  omega

private theorem trace_near (hm : MeanNear S W c p α r)
    (x : Board S W) (he : Board.maxError (lowerCorner c r) (2*r) x ≤ 2*α*r) :
    NearTrace (plane p.1 p.2) (Embed.restrict (2*r) (lowerCorner c r) x.val) (4*α*r) := by
  intro z hz
  let a := lowerCorner c r
  have hx := abs_le.mp ((Board.restrict_error x a hz.1).trans he)
  have hu := abs_le.mp (hm (a+z) (corner_box.mpr hz.1))
  have ha := abs_le.mp (hm a (by
    simpa only [Prod.mk_zero_zero,add_zero] using
      (corner_box (c := c) (r := r)).mpr (box_origin (2*r) (2*r))))
  have hplane : planeAt p.1 p.2 (a+z-c) =
      planeAt p.1 p.2 (a-c) + plane p.1 p.2 z := by simp [planeAt,plane]; ring
  rw [hplane] at hu
  rw [mean_reanchor] at hx
  change |((Embed.restrict (2*r) a x.val).valAt z : ℝ) - plane p.1 p.2 z| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hx,hu,ha]

theorem pit_resample (fit : Fits n (2*r) (lowerCorner c r))
    (hS : region (2*r) (lowerCorner c r) ⊆ S)
    (hp : p ∈ openSquare) (hr : 0 < r) (hα : 0 < α)
    (hm : MeanNear S W c p α r)
    (hl : 4*α*r + 1 ≤ depth p * (2*r/8:ℕ))
    (he : (𝔼 x : Board S W, Board.maxError (lowerCorner c r) (2*r) x) ≤ α*r) :
    1/(2 * count (2*r)) ≤ 𝔼 x : Board S W, if c ∈ pits x.val then (1:ℝ) else 0 := by
  let a := lowerCorner c r
  let f (M : ASM n) := if c ∈ pits M then (1:ℝ) else 0
  have ht : 0 < 2*α*r := by positivity
  have hN := count_pos (2*r)
  have h (x : Board S W) : 2*α*r ≤ Board.maxError a (2*r) x +
      (2*α*r*count (2*r)) * (𝔼 y : Board (region (2*r) a) x.val, f y.val) := by
    rcases le_total (2*α*r) (Board.maxError a (2*r) x) with hu|hu
    · refine le_add_of_le_of_nonneg hu (mul_nonneg (by positivity) ?_)
      exact expect_nonneg fun y _ => by unfold f; split <;> norm_num
    have hx := pit_count fit hp (trace_near hm x hu) hl (window_core c r)
    have hn : 0 ≤ Board.maxError a (2*r) x :=
      (abs_nonneg _).trans (Board.restrict_error x _ (box_origin ..))
    rw [mul_assoc (2*α*r)]
    exact le_add_of_nonneg_of_le hn (le_mul_of_one_le_right ht.le hx)
  have ha := expect_le_expect (s := univ) (fun x _ => h x)
  rw [Fintype.expect_const, expect_add_distrib, ← mul_expect, Board.resample hS W f] at ha
  change 1 / (2 * count (2*r)) ≤ 𝔼 x : Board S W, f x.val
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < α*r by positivity)
  change (𝔼 x : Board S W, Board.maxError a (2*r) x) ≤ α*r at he
  linarith only [ha,he]
end

section
/-! A uniform positive density of singleton rises in the interior of a
square with a nearly planar pinned trace. -/

variable {p : Plane}

theorem pinned_pits (hp : p ∈ openSquare) :
    ∃ η b : ℝ, 0 < η ∧ 0 < b ∧ ∀ᶠ s : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {a c : Lattice}, Fits n s a → CoreBox a s c →
      NearTrace (plane p.1 p.2) (Embed.restrict s a W) (η*s) →
      b ≤ 𝔼 x : Board (region s a) W, if c ∈ pits x.val then (1:ℝ) else 0 := by
  let α := depth p/64
  have hα : 0 < α := div_pos (Tension.depth_iff.mpr hp) (by norm_num)
  obtain ⟨η,hη,r₀,hr₀,hm⟩ := pinned_slope hp hα
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (room hp)
  have hu : Tendsto (fun k : ℕ => α * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hα
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop (max r₀ s₀)).and
    (hu.eventually (eventually_ge_atTop 36))).exists
  let r := k^3
  have hkr : k ≤ r := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hr := (le_max_left r₀ s₀).trans (hk.trans hkr)
  have hl : 4*α*r + 1 ≤ depth p * (2*r/8:ℕ) := by
    have h := hs₀ (2*r) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    unfold α
    linarith
  have hb : 0 < 1/(2 * count (2*r)) := by have := count_pos (2*r); positivity
  refine ⟨η,_,hη,hb,?_⟩
  filter_upwards [hm,eventually_ge_atTop (8*r)] with s hs hsr
  intro n W a c fit hc ht
  have hR : r ≤ s/8 := by omega
  refine pit_resample (window_fits fit hc hR) (window_free hc hR) hp (hr₀.trans_le hr)
    hα (hs fit hc ht _ hr hR) hl ?_
  have hk0 : 0 < k := by omega
  have hside : 2*r ≤ (2*k)^3 := by unfold r; rw [mul_pow]; omega
  refine (Board.maxError_cube _ _ _ (by positivity) hside).trans ?_
  unfold r
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hk' (sq_nonneg (k:ℝ))]
end

end AlternatingHeight.Heat.Active

end

noncomputable section
/-! Uniformly positive activity around each regular point. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MassLaw
open Moves Edge SmoothGrid Embed

variable {z : Plane}

theorem positive_pits (hz : SmoothGrid.Regular z) :
    ∃ ρ b : ℝ, 0 < ρ ∧ 0 < b ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ p, dist (meshPoint n p) z < ρ → ∀ W : ASM n,
      Fits n (2*k) (lowerCorner p k) ∧
      b ≤ 𝔼 x : Board (sites n) W, if p ∈ pits x.val then (1:ℝ) else 0 := by
  let v := AlternatingHeight.grad candidate z
  have hv : v ∈ openSquare := hz.2.2
  let α := depth v/64
  have hα : 0 < α := div_pos (Tension.depth_iff.mpr hv) (by norm_num)
  obtain ⟨η,hη,r₀,hr₀,hm⟩ := flat_displacement hv hα
  obtain ⟨ρ,hρ,hs⟩ := initial_flatness hz.1 hz.2.1 hη
  have ht : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2*r by omega) tendsto_id
  obtain ⟨r,⟨hr,he⟩,hd⟩ := (((eventually_ge_atTop r₀).and (small_mean_error hα)).and
    (ht.eventually (Active.room hv))).exists
  have hl : 4*α*r + 1 ≤ depth v * (2*r/8:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at hd
    unfold α
    linarith
  have hb : 0 < 1/(2 * Active.count (2*r)) := by have := Active.count_pos (2*r); positivity
  refine ⟨ρ,_,hρ,hb,fun k => ?_⟩
  have hu : Tendsto (fun n : ℕ => ρ*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [hs,hu.eventually (eventually_ge_atTop (↑(max k r):ℝ))] with n hn hn'
  intro p hp W
  have hi := Nat.le_floor hn'
  obtain ⟨fit,hf⟩ := hn p hp W
  have hr' := (le_max_right k r).trans hi
  have hfit := nested_fits hr' fit
  exact ⟨nested_fits ((le_max_left k r).trans hi) fit,Active.pit_resample hfit
    hfit.region_subset hv (hr₀.trans_le hr) hα
    (hm fit fit.region_subset hf r hr hr') hl (he _ _ _)⟩

theorem Rule.regular_bounds (L : Rule) (hz : SmoothGrid.Regular z) :
    ∃ ρ b D : ℝ, 0 < ρ ∧ 0 < b ∧ ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
      ∀ p, dist (meshPoint n p) z < ρ → ∀ W : ASM n, Fits n (2*k) (lowerCorner p k) ∧
      (𝔼 x : Board (sites n) W, L.read k x p) ∈ Set.Icc b D := by
  obtain ⟨ρ,b,hρ,hb,hp⟩ := positive_pits hz
  obtain ⟨τ,hτ,A,C,c,_,_,_,hr⟩ := hz.runs
  refine ⟨min ρ τ,L.top*b,L.top*(8*budgetCost A 2 C c),lt_min hρ hτ,
    mul_pos L.top_pos hb,fun k hk => ?_⟩
  filter_upwards [hp k,hr] with n hn hn'
  intro p h W
  obtain ⟨fit,ht⟩ := hn p (lt_min_iff.mp h).1 W
  refine ⟨fit,?_,L.read_upper (hn' p (mem_ball.mpr (lt_min_iff.mp h).2) W) k⟩
  refine (mul_le_mul_of_nonneg_left ht L.top_pos.le).trans ?_
  rw [mul_expect]
  exact expect_le_expect fun x _ => L.pit hk x p

end AlternatingHeight.Heat.MassLaw
