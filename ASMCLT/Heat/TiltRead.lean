module

public import ASMCLT.Heat.RunMomentAverage
public import ASMCLT.Heat.LiquidRegularMirror
public import ASMCLT.Heat.TiltLengthSums

@[expose] public section

noncomputable section
/-! Site activity counts every rising mark with its multiplicity
at each site in the support. The truncated reading is local. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves

structure Rule where
  base : ℝ
  extra : ℝ
  allow : Lattice → Prop
  base_nonneg : 0 ≤ base
  extra_nonneg : 0 ≤ extra
  positive : 0 < 2*base + extra

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

def Rule.val (L : Rule) (e : Edge (Board S W)) : ℝ :=
  L.base * (Board.rank S W).copies e.lo e.hi +
    if Board.Admits L.allow e.lo e.hi then L.extra else 0

def Rule.read (L : Rule) (k : ℕ) (x : Board S W) (p : Lattice) : ℝ :=
  ∑ e ∈ Edge.through x p, if e.lo = x ∧ #e.support ≤ k then L.val e else 0

def four : Rule :=
  ⟨1,0,fun _ => False,zero_le_one,le_rfl,by norm_num⟩

def mix (ρ : Lattice → Prop) (ε : ℝ) (h : 0 ≤ ε) : Rule :=
  ⟨ε,1,ρ,h,zero_le_one,by linarith⟩

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! Transport of short rising marks between two translated squares
with the same normalized height patch. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Contour Embed

variable {n m k r l : ℕ} {a b p d : Lattice} {S T : Finset Lattice}
    {W : ASM n} {V : ASM m} {x : Board S W} {y : Board T V}
    {e : Edge (Board S W)} {f : Edge (Board T V)}

private theorem translate_segment (a p d q : Lattice) (l : ℕ) :
    a+q ∈ segment (a+p) d l ↔ q ∈ segment p d l := by
  simp only [mem_segment,add_assoc,add_right_inj]

private theorem transfer (ha : Fits n r a) (hb : Fits m r b)
    (hy : region r b ⊆ T) (hh : restrict r a x.val = restrict r b y.val)
    {z : Board S W} (hs : StraightMark x z (a+p) d l)
    (hi : segment p d l ⊆ sites r) :
    ∃ v : Board T V, StraightMark y v (b+p) d l := by
  have hfixed : Fixed (region r a) x.val z.val := by
    intro q hq h
    have ho : q ∉ segment (a+p) d l := by
      intro hm
      obtain ⟨i,hi',rfl⟩ := mem_segment.mp hm
      rw [add_assoc] at h
      exact h (add_mem_region.mpr (hi (mem_segment.mpr ⟨i,hi',rfl⟩)))
    rw [hs.change q hq,ite_eq_right ho,add_zero]
  let z₀ : Board (region r a) x.val := ⟨z.val,hfixed⟩
  let C : boundaryClass (restrict r b y.val) :=
    ⟨(ha.read z₀).val,by rw [← hh]; exact (ha.read z₀).property⟩
  obtain ⟨v,hv⟩ := hb.read_surj y.val C
  let w : Board T V := ⟨v.val,y.fixed.trans fun q hq ho =>
    v.fixed q hq (mt (@hy q) ho)⟩
  have he (q : Lattice) (hq : q ∈ Moves.box r) :
      table x.val (a+q) - table x.val a = table y.val (b+q) - table y.val b := by
    rw [← restrict_read _ _ hq,← restrict_read _ _ hq,hh]
  have step (i : ℕ) (h : i < l) := hi (mem_segment.mpr ⟨i,h,rfl⟩)
  refine ⟨w,hs.pos,hs.dir,?_,?_,?_⟩
  · intro i h
    rw [add_assoc]
    exact hb.region_subset (add_mem_region.mpr (step i h))
  · intro q hq
    change table v.val q = _
    by_cases h : q ∈ region r b
    · obtain ⟨q,hq',rfl⟩ := mem_image.mp h
      have ha' := ha.read_at z₀ (Moves.subset hq')
      change table z.val _ = _ at ha'
      rw [hs.change _ (ha q (Moves.subset hq'))] at ha'
      have hb' := hb.read_at v (Moves.subset hq')
      rw [hv] at hb'
      change table v.val _ = table y.val b + (ha.read z₀).val.valAt q at hb'
      simp only [translate_segment] at ha' ⊢
      have := he q (Moves.subset hq')
      omega
    have ho : q ∉ segment (b+p) d l := by
      intro hm
      obtain ⟨i,hi',rfl⟩ := mem_segment.mp hm
      rw [add_assoc] at h
      exact h (add_mem_region.mpr (step i hi'))
    rw [ite_eq_right ho,add_zero]
    exact (v.fixed q hq h).symm
  · intro i h
    have hx := hs.slope i h
    have h₁ := he _ (Moves.subset (hi (segment_start hs.pos)))
    have h₂ := he _ (Moves.subset (step i h))
    simp only [add_assoc,signed,Prod.fst_add,Prod.snd_add] at hx ⊢
    omega

def small (k : ℕ) (x : Board S W) (p : Lattice) :=
  (Edge.through x p).filter fun e => e.lo = x ∧ #e.support ≤ k

theorem mem_small : e ∈ small k x p ↔ e.lo = x ∧ p ∈ e.support ∧ #e.support ≤ k := by
  simp only [small,mem_filter,Edge.mem_through]
  tauto

def shifted (a b : Lattice) (e : Edge (Board S W)) (f : Edge (Board T V)) :=
  ∀ q, a+q ∈ e.support ↔ b+q ∈ f.support

theorem small_shift (L : Rule) (ha : Fits n (2*k) a) (hb : Fits m (2*k) b)
    (hy : region (2*k) b ⊆ T)
    (hh : restrict (2*k) a x.val = restrict (2*k) b y.val)
    (he : e ∈ small k x (a+((k:ℤ),(k:ℤ)))) :
    ∃ f ∈ small k y (b+((k:ℤ),(k:ℤ))), shifted a b e f ∧ L.val e = L.val f := by
  obtain ⟨rfl,hp,hk⟩ := mem_small.mp he
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  obtain ⟨p,rfl⟩ := show ∃ u : Lattice, a+u=p from ⟨p-a, by abel⟩
  have hi : segment p d l ⊆ sites (2*k) := by
    intro q hq
    have hm : a+q ∈ e.support := by rw [Edge.support_eq h,translate_segment]; exact hq
    have := Edge.small_diam hp hm
    simp only [Sweep.Inside,Prod.fst_add,Prod.snd_add,abs_lt] at this
    rw [Moves.interior]
    omega
  obtain ⟨v,hv⟩ := transfer ha hb hy hh h hi
  let f := Edge.mk hv.chain
  have hf : StraightMark f.lo f.hi (b+p) d l := hv
  have hs : shifted a b e f := by
    intro q
    rw [Edge.support_eq h, Edge.support_eq hf,translate_segment,translate_segment]
  refine ⟨f,mem_small.mpr ⟨rfl,(hs _).mp hp,?_⟩,hs,?_⟩
  · rw [Edge.support_eq h,h.dir.card_segment] at hk
    rw [Edge.support_eq hf,hf.dir.card_segment]
    exact hk
  unfold Rule.val
  simp only [h.copies,hf.copies,h.admits,hf.admits]

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! Site activities of length at most k are functions of the tile
of side 2k centred at that site, also for pinned exteriors. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Contour Embed SmoothGrid

variable {n m k : ℕ} {a b p : Lattice} {S T : Finset Lattice}
    {W : ASM n} {V : ASM m} {x : Board S W} {y : Board T V}
    {e g : Edge (Board S W)} {f : Edge (Board T V)}

theorem shifted.symm (h : shifted a b e f) : shifted b a f e :=
  fun q => (h q).symm

theorem shifted.unique (he : e ∈ small k x p) (hg : g ∈ small k x p)
    (h : shifted a b e f) (h' : shifted a b g f) : e = g := by
  apply Edge.eq_of_support (j := false)
    ((mem_small.mp he).1.trans (mem_small.mp hg).1.symm)
  ext q
  simpa only [add_sub_cancel] using (h (q-a)).trans (h' (q-a)).symm

theorem Rule.read_small (L : Rule) (x : Board S W) (p : Lattice) (k : ℕ) :
    L.read k x p = ∑ e ∈ small k x p, L.val e := by
  rw [small,sum_filter,Rule.read]

theorem Rule.read_shift (L : Rule) (ha : Fits n (2*k) a) (hb : Fits m (2*k) b)
    (hx : region (2*k) a ⊆ S) (hy : region (2*k) b ⊆ T)
    (hh : restrict (2*k) a x.val = restrict (2*k) b y.val) :
    L.read k x (a+((k:ℤ),(k:ℤ))) = L.read k y (b+((k:ℤ),(k:ℤ))) := by
  rw [L.read_small,L.read_small]
  choose t ht hm using fun e => small_shift (e := e) L ha hb hy hh
  refine sum_bij t ht ?_ ?_ (fun e he => (hm e he).2)
  · intro e he g hg h
    have hs := (hm e he).1
    rw [h] at hs
    exact shifted.unique he hg hs (hm g hg).1
  intro f hf
  obtain ⟨e,he,hs,_⟩ := small_shift L hb ha hx hh.symm hf
  exact ⟨e,he,shifted.unique (ht e he) hf (hm e he).1.symm hs⟩

def Rule.tile (L : Rule) (k : ℕ) (T : Tile (2*k)) : ℝ :=
  L.read k (⟨board T,Fixed.refl _ _⟩ : Fill T) (Embed.corner (2*k)+((k:ℤ),(k:ℤ)))

theorem Rule.read_patch (L : Rule) (x : Board S W)
    (hf : Fits n (2*k) (lowerCorner p k)) (hs : region (2*k) (lowerCorner p k) ⊆ S) :
    L.read k x p = L.tile k (Embed.restrict (2*k) (lowerCorner p k) x.val) := by
  let T := restrict (2*k) (lowerCorner p k) x.val
  let y : Fill T := ⟨board T,Fixed.refl _ _⟩
  have hb : Fits (size (2*k)) (2*k) (Embed.corner (2*k)) := fun _ h => Moves.subset (inside h)
  have h := L.read_shift (x := x) (y := y) hf hb hs (Finset.Subset.refl _) (restrict_board T).symm
  rw [show lowerCorner p k + ((k:ℤ),(k:ℤ)) = p by ext <;> simp [lowerCorner]] at h
  exact h

theorem Rule.read_tile (L : Rule) {k : ℕ} (_hk : 0 < k) {W : ASM n}
    (x : Board (sites n) W) {p : Lattice} (hf : Fits n (2*k) (lowerCorner p k)) :
    L.read k x p = L.tile k (Embed.restrict (2*k) (lowerCorner p k) x.val) :=
  L.read_patch x hf hf.region_subset

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! A singleton supplies positive intensity. The expected number of
marks and its length-weighted analogue are bounded by the run estimates. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Contour Edge

variable {n k l A : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}
    {C c : ℝ} {x : Board S W} (L : Rule)

local notation "Mark" => Edge (Board S W)

def Rule.top : ℝ := 2*L.base + L.extra

theorem Rule.top_pos : 0 < L.top := L.positive

theorem Rule.nonneg (e : Mark) : 0 ≤ L.val e := by
  unfold val
  refine add_nonneg (mul_nonneg L.base_nonneg ((Board.rank S W).copies_pos ..).le) ?_
  split
  · exact L.extra_nonneg
  · exact le_rfl

theorem Rule.le_top (e : Mark) : L.val e ≤ L.top := by
  unfold val top
  rw [mul_comm 2]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ L.base_nonneg) ?_
  · change (if Board.area e.hi - Board.area e.lo ≤ 1 then (2:ℝ) else 1) ≤ 2
    split <;> norm_num
  · split
    · exact le_rfl
    · exact L.extra_nonneg

theorem Rule.read_nonneg (k : ℕ) (x : Board S W) (p : Lattice) : 0 ≤ L.read k x p := by
  apply sum_nonneg
  intro e _
  split
  · exact L.nonneg e
  · exact le_rfl

theorem Rule.read_mono (h : k ≤ l) (x : Board S W) (p : Lattice) :
    L.read k x p ≤ L.read l x p := by
  refine sum_le_sum fun e _ => ?_
  split
  next he => rw [ite_eq_left (And.intro he.1 (he.2.trans h))]
  split
  · exact L.nonneg e
  · exact le_rfl

theorem Rule.single_le {e : Mark} (ht : e ∈ through x p) (ha : e.lo = x)
    (hl : #e.support ≤ k) : L.val e ≤ L.read k x p := by
  unfold read
  have hn (f : Mark) (_ : f ∈ through x p) :
      0 ≤ if f.lo = x ∧ #f.support ≤ k then L.val f else 0 := by
    split
    · exact L.nonneg _
    · exact le_rfl
  simpa only [ite_eq_left (And.intro ha hl)] using single_le_sum hn ht

theorem Rule.pit (hk : 0 < k) (x : Board (sites n) W) (p : Lattice) :
    L.top * (if p ∈ pits x.val then (1:ℝ) else 0) ≤ L.read k x p := by
  by_cases hp : p ∈ pits x.val
  · rw [ite_eq_left hp,mul_one]
    obtain ⟨N,hN⟩ := forced_raise (pit_rise hp)
    simp only [pit_reach hp,mem_singleton] at hN
    have hf : Fixed (sites n) W N := by
      intro z hz hs
      have hu : z ≠ p := by rintro rfl; exact hs (pit_rise hp).1
      rw [hN z hz,ite_eq_right hu,add_zero,x.fixed z hz hs]
    let y : Board (sites n) W := ⟨N,hf⟩
    have j : Single x y p := ⟨(pit_rise hp).1,hN⟩
    have h := j.straight (d := ex) (.inl rfl)
    let e := Edge.mk h.chain
    have he : p ∈ e.support := mem_filter.mpr ⟨Moves.subset j.site,
      show table x.val p < table y.val p by rw [j.at_site]; omega⟩
    have hl : #e.support = 1 := by rw [support_eq (e := e) h,h.dir.card_segment]
    have ht : e ∈ through x p := mem_through.mpr ⟨.inl rfl,he⟩
    refine le_trans ?_ (L.single_le ht rfl (hl.trans_le hk))
    change L.top ≤ L.base * (Board.rank _ _).copies x y +
      if Board.Admits L.allow x y then L.extra else 0
    rw [h.copies,h.admits]
    simp [top,mul_comm]
  rw [ite_eq_right hp,mul_zero]
  exact L.read_nonneg ..

theorem moment_bound (h : RunTail S W p A C c) (j : ℕ) :
    (𝔼 x : Board S W, ∑ e ∈ through x p, (#e.support:ℝ)^j) ≤
      8 * budgetCost A (2+j) C c := by
  simpa using h.through_moment j 1

theorem Rule.read_upper (h : RunTail S W p A C c) (k : ℕ) :
    (𝔼 x : Board S W, L.read k x p) ≤ L.top * (8 * budgetCost A 2 C c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_bound h 0) L.top_pos.le)
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [pow_zero,mul_one]
  split
  · exact L.le_top e
  · exact L.top_pos.le

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! The bulk expectations of the tile readings increase with the
cutoff. To compare two cutoffs use a common torus and a common center. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MassLaw
open Moves SmoothGrid Embed

variable {k l N : ℕ} {v : Lattice} {z : Plane} (L : Rule)

def Rule.level (k : ℕ) (z : Plane) := spatialLimit (L.tile k) z

def Rule.activity (z : Plane) := ⨆ k, L.level k z

def mid (l : ℕ) : Lattice := Embed.corner (6*l) + ((3*l:ℤ),(3*l:ℤ))

def observed [NeZero N] (u : Period N v) (l : ℕ) :=
  let M := board (sample (6*l) u)
  (⟨M,Fixed.refl _ _⟩ : Board (sites (size (6*l))) M)

theorem Rule.torus_mid [NeZero N] (v : Lattice) (hk : k ≤ l) :
    torus (L.tile k) N v =
      𝔼 u : Period N v, L.read k (observed u l) (mid l) := by
  let c := lowerCorner (mid l) k
  have hd : Trace.Deep (6*l) (Embed.corner (6*l)) (2*k) c := by
    simp only [Trace.Deep,c,lowerCorner,mid,Prod.fst_add,Prod.snd_add]
    omega
  have hf : Fits (size (6*l)) (2*k) c := by
    simp only [fits_iff,c,lowerCorner,mid,size,Embed.corner,Prod.fst_add,Prod.snd_add]
    omega
  rw [torus,← Period.stationary (c - Embed.corner (6*l))]
  refine expect_congr rfl fun u _ => ?_
  rw [L.read_patch _ hf hf.region_subset]
  exact congrArg (L.tile k) (restrict_sample u hd).symm

theorem Rule.torus_mono [NeZero N] (v : Lattice) (hk : k ≤ l) :
    torus (L.tile k) N v ≤ torus (L.tile l) N v := by
  rw [L.torus_mid v hk,L.torus_mid v le_rfl]
  exact expect_le_expect fun u _ => L.read_mono hk _ _

theorem Rule.level_mono (hz : AlternatingHeight.grad candidate z ∈ openSquare) :
    Monotone (fun k => L.level k z) := by
  let a := (AlternatingHeight.grad candidate z).1
  let b := (AlternatingHeight.grad candidate z).2
  have ha : a ∈ Set.Ioo (0:ℝ) 1 := hz.1
  have hb : b ∈ Set.Ioo (0:ℝ) 1 := hz.2
  obtain ⟨σ,hs,ha',hb'⟩ := interior_margin ha hb
  intro k l hk
  change localLimit (L.tile k) a b ≤ localLimit (L.tile l) a b
  by_contra! hn
  let ε := (localLimit (L.tile k) a b - localLimit (L.tile l) a b)/4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨δ,hd,i,hi⟩ := torus_localLimit (L.tile k) hs he
  obtain ⟨η,hη,j,hj⟩ := torus_localLimit (L.tile l) hs he
  have ht : Tendsto (fun n : ℕ => min δ η * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (lt_min hd hη)
  obtain ⟨N,hN,hN'⟩ := ((eventually_gt_atTop (max i j)).and
    (ht.eventually (eventually_ge_atTop 2))).exists
  have hp : 0 < N := by omega
  obtain ⟨v,hv,he'⟩ := winding_exists hp (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
  let : NeZero N := ⟨hp.ne'⟩
  have h : slopeError N v a b ≤ min δ η :=
    le_of_mul_le_mul_right (he'.trans hN') (by positivity : (0:ℝ)<N)
  have h₁ := abs_le.mp (hi (N := N) (k := v) (by omega) ha' hb' (h.trans (min_le_left ..)))
  have h₂ := abs_le.mp (hj (N := N) (k := v) (by omega) ha' hb' (h.trans (min_le_right ..)))
  unfold ε at h₁ h₂
  linarith only [hn,h₁.1,h₂.2,L.torus_mono (N := N) v hk]

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Torus
open Embed Contour
open Moves (ex ey reach sites UpReady)

section
/-! Centered tile readings for flat rises and their displacement. -/

variable {N K : ℕ} {k x y z : Lattice} {u : Period N k}

def frontTile (T : Tile 2) : ℝ :=
  if T.valAt (2,1) = T.valAt (1,1) ∧ T.valAt (1,2) = T.valAt (1,1) then 1 else 0

def dyTile (T : Tile 2) : ℝ := (T.valAt (1,2) : ℝ) - T.valAt (1,1)

def tileCenter (K : ℕ) : Lattice := (K,K)

def moveTile (K : ℕ) (F : ℕ → Lattice → ℝ) (T : Tile (2*K)) :=
  let M := board T
  let a := Embed.corner (2*K) + tileCenter K
  if UpReady (free (2*K)) a K M then
    F #(reach M a) (Heat.Trace.upTip M a - a) else 0

def lengthTile (K : ℕ) := moveTile K (fun l _ => (l:ℝ))

private theorem read_two (u : Period N k) (x : Lattice) (i j : ℤ)
    (hi : 0 ≤ i ∧ i ≤ 2) (hj : 0 ≤ j ∧ j ≤ 2) :
    (sample 2 (Period.shift (x-(1,1)) u)).valAt (i,j) =
      u.H (x + (i-1,j-1)) - u.H (x-(1,1)) := by
  rw [sample_read _ (Moves.in_box.mpr (by dsimp; omega)),Period.shift_H]
  congr 2
  ext <;> simp <;> omega

theorem frontTile_sample (u : Period N k) (x : Lattice) :
    frontTile (sample 2 (Period.shift (x-(1,1)) u)) = B u x := by
  rw [frontTile,read_two _ _ 2 1 (by decide) (by decide),read_two _ _ 1 1 (by decide) (by decide),
    read_two _ _ 1 2 (by decide) (by decide)]
  norm_num [B,Front,ex,ey]
  rw [show x + ((0,0):Lattice) = x from add_zero _]
  congr 1

theorem dyTile_sample (u : Period N k) (x : Lattice) :
    dyTile (sample 2 (Period.shift (x-(1,1)) u)) = dy u x := by
  rw [dyTile,read_two _ _ 1 2 (by decide) (by decide),read_two _ _ 1 1 (by decide) (by decide)]
  norm_num [dy,ey]
  rw [show x + ((0,0):Lattice) = x from add_zero _]

theorem rise_translate (u : Period N k) (a x : Lattice) :
    Rise (Period.shift a u) x ↔ Rise u (a+x) := by
  simp [Rise,Back,Front,add_sub_assoc,add_assoc]

theorem tip_translate (hk : Positive k) (u : Period N k) (a x : Lattice) :
    tip hk (Period.shift a u,x) = tip hk (u,a+x) - a := by
  by_cases h : Rise u (a+x)
  · have hs : Span u (a+x) (tip hk (u,a+x)) := tip_span hk (a := (u,a+x)) h
    apply tip_eq hk
    have h₁ := hs.le
    have h₂ := hs.width
    refine ⟨(rise_translate u a x).mpr h,?_,?_,?_,?_⟩
    · simp only [Prod.le_def,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at h₁ ⊢
      omega
    · simp [hs.flat]
    · rw [Period.shift_H,Period.shift_H,Period.shift_H,← add_assoc,← add_assoc,
        add_sub_cancel,hs.stop.1,hs.stop.2]
      omega
    · simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at h₂ ⊢
      omega
  have h' := mt (rise_translate u a x).mp h
  simp [tip,h,h']

theorem length_translate (hk : Positive k) (u : Period N k) (a x : Lattice)
    (hr : Rise u (a+x)) :
    length hk (Period.shift a u,x) = length hk (u,a+x) := by
  have h := tip_span hk (a := (Period.shift a u,x)) ((rise_translate u a x).mpr hr)
  have g := tip_span hk (a := (u,a+x)) hr
  rw [length,length,h.length,g.length,tip_translate]
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  omega
end

section
/-! A short positive-winding interval is exactly a legal clockwise
update in the embedded patch. Only its endpoints need to be read. -/

variable {N K : ℕ} {k x y z : Lattice} {u : Period N k}

namespace Window
variable {r : ℕ}
local notation "c" => Embed.corner r
local notation "M" => board (sample r u)

private theorem tran_le (a b d : Lattice) : a+b ≤ a+d ↔ b ≤ d := by
  simp [Prod.le_def]

theorem rise (hx : x ∈ sites r) :
    Moves.Rise M (c+x) ↔ Rise u x := by
  obtain ⟨ha,hb,hc,hd⟩ := Moves.neighbors hx
  have h (p : Lattice) (hp : p ∈ Moves.box r) :
      table M (c+p) = Embed.base r + u.H p := period_read u hp
  simp only [Moves.Rise,Moves.backFlat,Moves.frontFlat,inside (Moves.subset hx),true_and,
    add_sub_assoc,add_assoc,h _ ha,h _ hb,h _ hc,h _ hd,h _ (Moves.subset hx),add_right_inj,
    Rise,Back,Front]

theorem reach_stop (h : Span u x y) (hx : x ∈ sites r) (hy : y ∈ sites r) :
    reach M (c+x) = Icc (c+x) (c+y) ∧ Heat.Trace.upTip M (c+x) = c+y := by
  have hm := (rise (u := u) hx).mpr h.root
  have ha := inside (Moves.subset hx)
  have hb := inside (Moves.subset hy)
  have ht (p : Lattice) (hp : p ∈ Moves.box r) :
      table M (c+p) = Embed.base r + u.H p := period_read u hp
  have hv : table M (c+y) = table M (c+x) := by
    rw [ht _ (Moves.subset hx),ht _ (Moves.subset hy),h.flat]
  have hq : c+y ∈ reach M (c+x) :=
    mem_filter.mpr ⟨Moves.subset hb,(tran_le ..).mpr h.le,hv⟩
  obtain ⟨hu,hu'⟩ := Heat.Trace.up_spec hm
  obtain ⟨_,_,hu₀⟩ := mem_filter.mp hu
  have h₁ := hu' _ hq
  have he : Heat.Trace.upTip M (c+x) = c+y := by
    have hr : ¬c+y+ex ≤ Heat.Trace.upTip M (c+x) := by
      intro hl
      have hw := Moves.ordered M hl
      rw [add_assoc,ht _ (Moves.neighbors hy).2.2.1,h.stop.1,hu₀,← hv,
        ht _ (Moves.subset hy)] at hw
      omega
    have hs : ¬c+y+ey ≤ Heat.Trace.upTip M (c+x) := by
      intro hl
      have hw := Moves.ordered M hl
      rw [add_assoc,ht _ (Moves.neighbors hy).2.2.2,h.stop.2,hu₀,← hv,
        ht _ (Moves.subset hy)] at hw
      omega
    simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,ex,ey] at h₁ hr hs
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega
  refine ⟨?_,he⟩
  ext z
  rw [mem_Icc]
  constructor
  · intro hz
    exact ⟨(mem_filter.mp hz).2.1,(hu' z hz).trans_eq he⟩
  rintro ⟨hl,hr⟩
  have hbox := Icc_subset_Icc (mem_Icc.mp (Moves.subset ha)).1 (mem_Icc.mp (Moves.subset hb)).2
  exact mem_filter.mpr ⟨hbox (mem_Icc.mpr ⟨hl,hr⟩),hl,
    le_antisymm ((Moves.ordered M hr).trans_eq hv) (Moves.ordered M hl)⟩

theorem span_of_ready (hk : Positive k) (hx : x ∈ sites r)
    (ha : UpReady (free r) (c+x) K M) :
    ∃ y ∈ sites r, Span u x y := by
  obtain ⟨hu,hu'⟩ := Heat.Trace.up_spec ha.1
  obtain ⟨y,hy,he⟩ := mem_image.mp (ha.2.1 hu)
  rw [← he] at hu hu'
  have ht (p : Lattice) (hp : p ∈ Moves.box r) :
      table M (c+p) = Embed.base r + u.H p := period_read u hp
  obtain ⟨_,hl,hv⟩ := mem_filter.mp hu
  rw [ht _ (Moves.subset hx),ht _ (Moves.subset hy),add_right_inj] at hv
  have hxy : x ≤ y := (tran_le ..).mp hl
  have hr := (rise (u := u) hx).mp ha.1
  refine ⟨y,hy,hr,hxy,hv,?_,hr.1.short hk hxy hv⟩
  have hw (d : Lattice) (hd : y+d ∈ Moves.box r) (hlt : y < y+d) :
      u.H (y+d) ≠ u.H y := by
    intro hh
    apply hlt.not_ge
    apply (tran_le c _ _).mp
    apply hu'
    exact mem_filter.mpr ⟨Moves.subset (inside hd),(tran_le ..).mpr (hxy.trans hlt.le),
      by rw [ht _ hd,ht _ (Moves.subset hx),hh,hv]⟩
  have h₁ := hw ex (Moves.neighbors hy).2.2.1 (by simp [lt_iff_le_not_ge,ex,Prod.le_def])
  have h₂ := hw ey (Moves.neighbors hy).2.2.2 (by simp [lt_iff_le_not_ge,ey,Prod.le_def])
  have := steps u y
  omega

end Window
end

section
/-! Recover every truncated torus observable from the same centered tile. -/

variable {N K : ℕ} {k x y z : Lattice} {u : Period N k}

namespace Window

local notation "c" => Embed.corner (2*K)
local notation "M" => board (sample (2*K) u)

theorem count (h : Span u x y) (hx : x ∈ sites (2*K)) (hy : y ∈ sites (2*K)) :
    #(reach M (c+x)) = #(band N x y) := by
  rw [(reach_stop h hx hy).1,band_card h.displacement,card_Icc_prod,card_Icc_prod,
    Int.card_Icc,Int.card_Icc,Int.card_Icc,Int.card_Icc]
  simp [add_assoc,add_sub_add_left_eq_sub]

theorem end_inside (h : Span u x y) (hx : x ∈ sites (2*K)) (hx' : x ≤ tileCenter K)
    (hl : #(band N x y) ≤ K) : y ∈ sites (2*K) := by
  have he := h.le
  rw [h.length] at hl
  simp only [Moves.interior,tileCenter,Prod.le_def] at hx hx' he ⊢
  omega

theorem ready (hk : Positive k) (hx : x ∈ sites (2*K)) (hx' : x ≤ tileCenter K) :
    UpReady (free (2*K)) (c+x) K M ↔ Rise u x ∧ length hk (u,x) ≤ K := by
  constructor
  · intro ha
    obtain ⟨y,hy,h⟩ := span_of_ready hk hx ha
    refine ⟨h.root,?_⟩
    rw [length,tip_eq hk h,← count h hx hy]
    exact ha.2.2
  rintro ⟨hr,hl⟩
  have h := tip_span hk (a := (u,x)) hr
  have hy := end_inside h hx hx' hl
  refine ⟨(rise hx).mpr hr,?_,by rw [count h hx hy]; exact hl⟩
  rw [(reach_stop h hx hy).1]
  intro z hz
  rw [free,mem_region]
  simp only [Moves.interior,mem_Icc,Prod.le_def,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub] at hx hy hz ⊢
  omega

end Window

theorem moveTile_origin (hk : Positive k) (u : Period N k) (K : ℕ)
    (F : ℕ → Lattice → ℝ) :
    moveTile K F (sample (2*K) u) =
      if Rise u (tileCenter K) ∧ length hk (u,tileCenter K) ≤ K then
        F (length hk (u,tileCenter K)) (tip hk (u,tileCenter K) - tileCenter K) else 0 := by
  by_cases hK : 0 < K
  · have hx : tileCenter K ∈ sites (2*K) := by simp only [Moves.interior,tileCenter]; omega
    simp only [moveTile,Window.ready hk hx le_rfl]
    split
    · rename_i h
      have hs := tip_span hk (a := (u,tileCenter K)) h.1
      have hy := Window.end_inside hs hx le_rfl h.2
      rw [(Window.reach_stop hs hx hy).2,Window.count hs hx hy,add_sub_add_left_eq_sub]
      rfl
    rfl
  have he : K = 0 := by omega
  subst K
  have h₁ : ¬UpReady (free (2*0)) (Embed.corner (2*0)+tileCenter 0) 0
      (board (sample (2*0) u)) := by
    intro ha
    have hp := ha.free
    simp [Moves.interior,tileCenter] at hp
  have h₂ : ¬(Rise u (tileCenter 0) ∧ length hk (u,tileCenter 0) ≤ 0) := by
    rintro ⟨hr,hl⟩
    have hs := tip_span hk (a := (u,tileCenter 0)) hr
    rw [length,hs.length] at hl
    have he := hs.le
    rw [Prod.le_def] at he
    omega
  simp only [moveTile,ite_eq_right h₁,ite_eq_right h₂]

theorem moveTile_sample (hk : Positive k) (u : Period N k) (x : Lattice)
    (K : ℕ) (F : ℕ → Lattice → ℝ) :
    moveTile K F (sample (2*K) (Period.shift (x-((K:ℤ),(K:ℤ))) u)) =
      if Rise u x ∧ length hk (u,x) ≤ K then
        F (length hk (u,x)) (tip hk (u,x) - x) else 0 := by
  change moveTile K F (sample _ (Period.shift (x-tileCenter K) u)) = _
  rw [moveTile_origin hk,rise_translate,sub_add_cancel]
  by_cases hx : Rise u x
  · have h : Rise u (x-tileCenter K + tileCenter K) := by simpa using hx
    rw [length_translate hk u _ _ h,tip_translate,sub_add_cancel,
      sub_sub,sub_add_cancel]
  simp only [hx,false_and,ite_false]

theorem lengthTile_sample (hk : Positive k) (u : Period N k) (x : Lattice) (K : ℕ) :
    lengthTile K (sample (2*K) (Period.shift (x-((K:ℤ),(K:ℤ))) u)) =
      if Rise u x ∧ length hk (u,x) ≤ K then (length hk (u,x):ℝ) else 0 :=
  moveTile_sample hk _ _ _ _
end

end AlternatingHeight.Heat.Torus
