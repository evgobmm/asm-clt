module

public import ASMCLT.Heat.Chains

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat

section
/-! Straight interval marks in a pinned height lattice. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y z : Board S W}
    {p d q e : Lattice} {l k i j : ℕ}

def UnitDir (d : Lattice) : Prop := d = ex ∨ d = ey ∨ d = -ex ∨ d = -ey

def segment (p d : Lattice) (l : ℕ) : Finset Lattice :=
  (range l).image fun i => p + i • d

structure StraightMark (x y : Board S W) (p d : Lattice) (l : ℕ) : Prop where
  pos : 0 < l
  dir : UnitDir d
  inside : ∀ k < l, p + k • d ∈ sites n
  change : ∀ q ∈ Moves.box n, table y.val q = table x.val q + if q ∈ segment p d l then 1 else 0
  slope : ∀ k < l, signed x.val (p + k • d) = signed x.val p + k

theorem UnitDir.neg (hd : UnitDir d) : UnitDir (-d) := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [UnitDir]

theorem signed_step (M : ASM n) (p : Lattice) (hd : UnitDir d) :
    |signed M (p+d) - signed M p| = 1 := by
  have hs := steps M p
  have hx := steps M (p-ex)
  have hy := steps M (p-ey)
  rw [sub_add_cancel] at hx hy
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [signed, ← sub_eq_add_neg, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, abs_eq_max_neg] <;> norm_num [ex,ey] at * <;> omega

theorem signed_walk_le (M : ASM n) (p : Lattice) (hd : UnitDir d) (i : ℕ) :
    signed M (p + i • d) ≤ signed M p + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step := le_abs_self (signed M (p + i • d + d) - signed M (p + i • d))
    rw [signed_step M _ hd] at step
    rw [succ_nsmul, ← add_assoc]
    omega

theorem mem_segment : q ∈ segment p d l ↔ ∃ i < l, p + i • d = q := by
  simp only [segment, mem_image, mem_range]

theorem segment_start (hl : 0 < l) : p ∈ segment p d l :=
  mem_segment.mpr ⟨0, hl, by simp⟩

theorem UnitDir.inj (hd : UnitDir d) (p : Lattice) :
    Function.Injective (fun i : ℕ => p + i • d) := by
  intro i j h
  have he : i • d = j • d := add_left_cancel h
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [ex, ey, Prod.ext_iff] at he <;> exact he

theorem UnitDir.card_segment (hd : UnitDir d) (p : Lattice) (l : ℕ) :
    #(segment p d l) = l := by
  rw [segment, card_image_of_injective _ (hd.inj p), card_range]

namespace StraightMark

variable (h : StraightMark x y p d l)
include h

theorem segment_subset : segment p d l ⊆ sites n := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_segment.mp hq
  exact h.inside i hi

theorem at_site (hq : q ∈ segment p d l) : table y.val q = table x.val q + 1 := by
  rw [h.change q (Moves.subset (h.segment_subset hq)), ite_eq_left hq]

theorem segment_free : segment p d l ⊆ S := by
  intro q hq
  by_contra hs
  have := (x.fixed.symm.trans y.fixed) q (Moves.subset (h.segment_subset hq)) hs
  have := h.at_site hq
  omega

theorem lt : x < y := by
  apply lt_of_le_not_ge
  · intro q hq
    rw [h.change q hq]
    split <;> omega
  · intro hle
    have hp : p ∈ segment p d l := segment_start h.pos
    have := hle p (Moves.subset (h.segment_subset hp))
    have := h.at_site hp
    omega

theorem mem_iff (hq : q ∈ Moves.box n) :
    q ∈ segment p d l ↔ table x.val q < table y.val q := by
  rw [h.change q hq]
  split <;> simp [*]

/-- The height gained relative to the lower board decreases along the segment. -/
theorem gain (M : ASM n) (hij : i ≤ j) (hj : j < l) :
    table M (p + j • d) - table x.val (p + j • d) ≤
    table M (p + i • d) - table x.val (p + i • d) := by
  have hs := signed_walk_le M (p + i • d) h.dir (j-i)
  rw [add_assoc, ← add_smul, Nat.add_sub_of_le hij] at hs
  have hi := h.slope i (hij.trans_lt hj)
  have hj' := h.slope j hj
  unfold signed at hs hi hj'
  omega

/-- The intermediate boards are ordered because every raise is a prefix. -/
theorem chain : ChainBetween x y := by
  have witness : ∀ {v w : Board S W}, x ≤ w → v ≤ y → ¬ v ≤ w →
      ∃ i < l, table w.val (p + i • d) = table x.val (p + i • d) ∧
               table v.val (p + i • d) = table x.val (p + i • d) + 1 := by
    intro v w hx hy hn
    rw [Board.le_iff] at hn
    push Not at hn
    obtain ⟨q, hq, hl⟩ := hn
    have hw := hx q hq
    have hv := hy q hq
    have hm := (h.mem_iff hq).mpr (hw.trans_lt (hl.trans_le hv))
    have ha := h.at_site hm
    obtain ⟨i, hi, rfl⟩ := mem_segment.mp hm
    exact ⟨i, hi, by omega, by omega⟩
  refine ⟨h.lt, ?_⟩
  intro v w hxv hvy hxw hwy
  by_contra! hn
  obtain ⟨i, hi, wi, vi⟩ := witness hxw hvy hn.1
  obtain ⟨j, hj, vj, wj⟩ := witness hxv hwy hn.2
  rcases le_total i j with hij | hji
  · have := h.gain w.val hij hj
    omega
  · have := h.gain v.val hji hi
    omega

theorem sum_delta (f : Lattice → ℝ) :
    ∑ q ∈ sites n, f q * deltaAt x.val y.val q = ∑ q ∈ segment p d l, f q := by
  have he : (sites n).filter (· ∈ segment p d l) = segment p d l := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp fun hq => h.segment_subset hq)
  conv_rhs => rw [← he, sum_filter]
  apply sum_congr rfl
  intro q hq
  rw [deltaAt, h.change q (Moves.subset hq)]
  split <;> simp

theorem area : totalArea y.val - totalArea x.val = l := by
  have hs := h.sum_delta (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, h.dir.card_segment] at hs
  simpa only [totalArea, ← sum_sub_distrib, deltaAt] using hs

theorem same_segment (g : StraightMark x y q e k) : segment p d l = segment q e k := by
  apply Subset.antisymm
  · intro a ha
    have hb := Moves.subset (h.segment_subset ha)
    exact (g.mem_iff hb).mpr ((h.mem_iff hb).mp ha)
  · intro a ha
    have hb := Moves.subset (g.segment_subset ha)
    exact (h.mem_iff hb).mpr ((g.mem_iff hb).mp ha)

theorem unique (g : StraightMark x y q e k) :
    p = q ∧ l = k ∧ (1 < l → d = e) := by
  have hs := h.same_segment g
  have hl : l = k := by
    rw [← h.dir.card_segment p l, hs, g.dir.card_segment]
  obtain ⟨i, hi, hi'⟩ := mem_segment.mp (show q ∈ segment p d l by
    rw [hs]; exact segment_start g.pos)
  obtain ⟨j, hj, hj'⟩ := mem_segment.mp (show p ∈ segment q e k by
    rw [← hs]; exact segment_start h.pos)
  have hp := h.slope i hi
  have hq := g.slope j hj
  rw [hi'] at hp
  rw [hj'] at hq
  have he : p = q := by simpa [show i = 0 by omega] using hi'
  refine ⟨he, hl, ?_⟩
  intro h1
  rw [← he] at g hs
  obtain ⟨a, ha, he'⟩ := mem_segment.mp (show p + (1 : ℕ) • d ∈ segment p e k by
    rw [← hs]; exact mem_segment.mpr ⟨1, h1, rfl⟩)
  have ht := g.slope a ha
  rw [he', h.slope 1 h1] at ht
  simpa [show a = 1 by omega] using (add_left_cancel he').symm

theorem single (hl : l = 1) : Single x y p := by
  refine ⟨h.segment_subset (segment_start h.pos), ?_⟩
  intro q hq
  simpa [segment, hl] using h.change q hq

end StraightMark

theorem Single.straight (h : Single x y p) (hd : UnitDir d) : StraightMark x y p d 1 := by
  refine ⟨Nat.zero_lt_one, hd, ?_, ?_, ?_⟩
  · intro i hi
    simpa [show i = 0 by omega] using h.site
  · intro q hq
    simpa [segment] using h.change q hq
  · intro i hi
    simp [show i = 0 by omega]
end

section
/-! In a chain interval every changed site forces a cone of other changes.
Comparing the cones makes the signed height an isometry on the changed sites. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {x y : Board S W} {p q r : Lattice}

def changed (x y : Board S W) :=
  (Moves.box n).filter fun p => table x.val p < table y.val p

theorem changed_site (hp : p ∈ changed x y) : p ∈ sites n := by
  obtain ⟨hb,ht⟩ := mem_filter.mp hp
  have := limits x.val hb
  have := limits y.val hb
  exact interior.mpr (by omega)

private theorem cone (h : x ≤ y) (hp : p ∈ changed x y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ ∀ r ∈ Moves.box n,
      table z.val r = max (table x.val r) (table x.val p + 1 - distanceCost p r) := by
  let g r := max (table x.val r) (table x.val p + 1 - distanceCost p r)
  have hg : compatible Set.univ g := by
    intro r _ s _
    have := cost_triangle p r s
    have := valid_table x.val r (Set.mem_univ _) s (Set.mem_univ _)
    unfold g
    omega
  obtain ⟨M,hM⟩ := realize n g hg
  have hm (r : Lattice) (hr : r ∈ Moves.box n) :
      table M r = g r ∧ table x.val r ≤ table M r ∧ table M r ≤ table y.val r := by
    obtain ⟨a,b,c,d⟩ := in_box.mp hr
    have he := hM r.1.toNat (by omega) r.2.toNat (by omega)
    simp only [H,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b,Prod.mk.eta,Contour.trim,g] at he
    have := (mem_filter.mp hp).2
    have := valid_table y.val p (Set.mem_univ _) r (Set.mem_univ _)
    have := limits x.val hr
    have := limits y.val hr
    have := h r hr
    unfold g
    omega
  have hf : Fixed S W M := by
    intro r hr hs
    have := hm r hr
    have := x.fixed r hr hs
    have := y.fixed r hr hs
    omega
  exact ⟨⟨M,hf⟩,fun r hr => (hm r hr).2.1,fun r hr => (hm r hr).2.2,
    fun r hr => (hm r hr).1⟩

private def taxi (p q : Lattice) := |p.1 - q.1| + |p.2 - q.2|

private theorem taxi_comm (p q : Lattice) : taxi p q = taxi q p := by
  unfold taxi
  rw [abs_sub_comm p.1 q.1,abs_sub_comm p.2 q.2]

private theorem signed_le (M : ASM n) (p q : Lattice) :
    signed M p ≤ signed M q + taxi p q := by
  have := valid_table M p (Set.mem_univ _) q (Set.mem_univ _)
  simp only [signed,taxi,abs_eq_max_neg,distanceCost] at *
  omega

private theorem aligned (h : ChainBetween x y) (hp : p ∈ changed x y)
    (hq : q ∈ changed x y) :
    signed x.val p + taxi p q = signed x.val q ∨
    signed x.val q + taxi p q = signed x.val p := by
  obtain ⟨a,hxa,hay,ha⟩ := cone h.1.le hp
  obtain ⟨b,hxb,hby,hb⟩ := cone h.1.le hq
  rcases h.2 hxa hay hxb hby with hab|hba
  · left
    have ht := (mem_filter.mp hp).1
    have hl := hab p ht
    rw [ha p ht,hb p ht,cost_self] at hl
    have := signed_le x.val q p
    rw [taxi_comm q] at this
    simp only [signed,taxi,abs_eq_max_neg,distanceCost] at hl this ⊢
    omega
  · right
    have ht := (mem_filter.mp hq).1
    have hl := hba q ht
    rw [ha q ht,hb q ht,cost_self] at hl
    have := signed_le x.val p q
    simp only [signed,taxi,abs_eq_max_neg,distanceCost] at hl this ⊢
    omega

private theorem between (hq : q ∈ changed x y)
    (he : signed x.val p + taxi p q = signed x.val q)
    (hr : r ∈ Moves.box n) (hd : taxi p r + taxi r q = taxi p q) :
    r ∈ changed x y ∧ signed x.val r = signed x.val p + taxi p r := by
  have hu := signed_le x.val r p
  rw [taxi_comm r] at hu
  have hv := signed_le x.val q r
  rw [taxi_comm q] at hv
  have hw := signed_le y.val q r
  rw [taxi_comm q] at hw
  have := (mem_filter.mp hq).2
  refine ⟨mem_filter.mpr ⟨hr,?_⟩,by omega⟩
  unfold signed at *
  omega

private theorem same_axis (h : ChainBetween x y) (hp : p ∈ changed x y)
    (hq : q ∈ changed x y) (he : signed x.val p + taxi p q = signed x.val q) :
    p.1 = q.1 ∨ p.2 = q.2 := by
  have a := in_box.mp (mem_filter.mp hp).1
  have b := in_box.mp (mem_filter.mp hq).1
  obtain ⟨hr,hr'⟩ := between hq he (r := (q.1,p.2)) (in_box.mpr (by omega))
    (by simp [taxi])
  obtain ⟨hs,hs'⟩ := between hq he (r := (p.1,q.2)) (in_box.mpr (by omega))
    (by simp [taxi,add_comm])
  have ht := aligned h hr hs
  rw [hr',hs'] at ht
  simp only [taxi,abs_eq_max_neg] at ht
  omega

theorem ChainBetween.axis (h : ChainBetween x y) (hp : p ∈ changed x y)
    (hq : q ∈ changed x y) : p.1 = q.1 ∨ p.2 = q.2 := by
  rcases aligned h hp hq with he|he
  · exact same_axis h hp hq he
  · rw [taxi_comm] at he
    exact (same_axis h hq hp he).imp Eq.symm Eq.symm

theorem ChainBetween.unit (h : ChainBetween x y) (hp : p ∈ changed x y) :
    table y.val p = table x.val p + 1 := by
  have := (mem_filter.mp hp).2
  by_contra hne
  obtain ⟨_,_,ha,hb⟩ := neighbors (changed_site hp)
  have := steps x.val p
  have := steps y.val p
  have ht := h.axis (mem_filter.mpr ⟨ha,by omega⟩) (mem_filter.mpr ⟨hb,by omega⟩)
  simp [ex,ey] at ht

private theorem axis_walk (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (ha : p.1 = q.1 ∨ p.2 = q.2) :
    ∃ d, UnitDir d ∧ ∀ k : ℕ, (k : ℤ) ≤ taxi p q →
      p + k • d ∈ Moves.box n ∧ taxi p (p + k • d) = k ∧
      taxi p (p + k • d) + taxi (p + k • d) q = taxi p q := by
  rw [in_box] at hp hq
  rcases ha with h|h
  · rcases le_total p.2 q.2 with g|g
    · refine ⟨ey,Or.inr (Or.inl rfl),?_⟩
      intro k hk
      simp [in_box,taxi,ey,abs_eq_max_neg] at hk ⊢
      omega
    · refine ⟨-ey,Or.inr (Or.inr (Or.inr rfl)),?_⟩
      intro k hk
      simp [in_box,taxi,ey,abs_eq_max_neg] at hk ⊢
      omega
  · rcases le_total p.1 q.1 with g|g
    · refine ⟨ex,Or.inl rfl,?_⟩
      intro k hk
      simp [in_box,taxi,ex,abs_eq_max_neg] at hk ⊢
      omega
    · refine ⟨-ex,Or.inr (Or.inr (Or.inl rfl)),?_⟩
      intro k hk
      simp [in_box,taxi,ex,abs_eq_max_neg] at hk ⊢
      omega

theorem ChainBetween.straight (h : ChainBetween x y) :
    ∃ p d l, StraightMark x y p d l := by
  obtain ⟨z,r,hr,hzy⟩ := exists_single_of_lt h.1
  have hb := Moves.subset hr.site
  have hn : (changed x y).Nonempty := by
    refine ⟨r,mem_filter.mpr ⟨hb,lt_of_lt_of_le ?_ (hzy r hb)⟩⟩
    rw [hr.at_site]
    omega
  obtain ⟨p,hp,hmin⟩ := exists_min_image _ (signed x.val) hn
  obtain ⟨q,hq,hmax⟩ := exists_max_image _ (signed x.val) hn
  have he : signed x.val p + taxi p q = signed x.val q := by
    have := hmin q hq
    have ht : 0 ≤ taxi p q := by unfold taxi; positivity
    rcases aligned h hp hq with e|e <;> omega
  obtain ⟨d,hd,hw⟩ := axis_walk (mem_filter.mp hp).1 (mem_filter.mp hq).1 (h.axis hp hq)
  let l := (taxi p q).toNat + 1
  have hi (k : ℕ) (hk : k < l) :
      p + k • d ∈ changed x y ∧ signed x.val (p + k • d) = signed x.val p + k := by
    obtain ⟨ha,hb,hc⟩ := hw k (by have := hmin q hq; unfold l at hk; omega)
    rw [← hb]
    exact between hq he ha hc
  refine ⟨p,d,l,by unfold l; omega,hd,fun k hk => changed_site (hi k hk).1,?_,
    fun k hk => (hi k hk).2⟩
  intro u hu
  split
  · rename_i hm
    obtain ⟨k,hk,rfl⟩ := mem_segment.mp hm
    exact h.unit (hi k hk).1
  · rename_i hm
    rw [add_zero]
    apply le_antisymm _ (h.1.le u hu)
    by_contra! ht
    have hau : u ∈ changed x y := mem_filter.mpr ⟨hu,ht⟩
    have := hmin u hau
    have := hmax u hau
    let k := (signed x.val u - signed x.val p).toNat
    have hk : k < l := by unfold k l; omega
    obtain ⟨hk',hv⟩ := hi k hk
    have hev : signed x.val (p + k • d) = signed x.val u := by unfold k at *; omega
    apply hm
    refine mem_segment.mpr ⟨k,hk,?_⟩
    have ht := aligned h hk' hau
    rw [hev] at ht
    simp only [taxi,abs_eq_max_neg] at ht
    exact Prod.ext (by omega) (by omega)
end

end AlternatingHeight.Heat

end

noncomputable section
/-! A bounded word of singleton rises produces the upper cone extension in a
square with two pins. The same propagation argument applies to a pair of
boards if their pointwise maximum commutes with the updates. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sweep

open Moves Contour

def tax (p q : Lattice) : ℤ := |p.1-q.1| + |p.2-q.2|

def square (c : Lattice) (R : ℕ) : Finset Lattice :=
  Icc (c.1-R,c.2-R) (c.1+R,c.2+R)

def Inside (c : Lattice) (R : ℕ) (p : Lattice) :=
  |p.1-c.1| < R ∧ |p.2-c.2| < R

def Free (c : Lattice) (R : ℕ) (a b p : Lattice) :=
  Inside c R p ∧ p ≠ a ∧ p ≠ b

def offsets (R : ℕ) (a b : Lattice) :=
  ((square 0 R).filter (Free 0 R a b)).toList

def pass (c : Lattice) (R : ℕ) (a b : Lattice) :=
  (offsets R (a-c) (b-c)).map (c + ·)

def repeatPass (w : List Lattice) : ℕ → List Lattice
  | 0 => []
  | i+1 => repeatPass w i ++ w

def word (c : Lattice) (R : ℕ) (a b : Lattice) :=
  repeatPass (pass c R a b) (8*R+1)

variable {n R : ℕ} {p q a b c d : Lattice} {S : Finset Lattice}

theorem mem_square : p ∈ square c R ↔ |p.1-c.1| ≤ R ∧ |p.2-c.2| ≤ R := by
  simp only [square, mem_Icc, Prod.le_def, abs_le]
  omega

theorem Inside.mem (hp : Inside c R p) : p ∈ square c R :=
  mem_square.mpr ⟨hp.1.le,hp.2.le⟩

theorem Inside.step (hp : Inside c R p) (hd : UnitDir d) : p+d ∈ square c R := by
  rw [mem_square]
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp only [Inside,ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
      abs_lt,abs_le] at hp ⊢ <;> omega

theorem diam (hp : p ∈ square c R) (hq : q ∈ square c R) : tax p q ≤ 4*R := by
  simp only [mem_square,tax,abs_eq_max_neg] at hp hq ⊢
  omega

theorem tax_step (p q : Lattice) (hd : UnitDir d) : tax p q ≤ tax (p+d) q + 1 := by
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp only [tax,ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
      abs_eq_max_neg] <;> omega

theorem lipschitz (M : ASM n) (p q : Lattice) :
    signed M p ≤ signed M q + tax p q := by
  have := valid_table M p (Set.mem_univ _) q (Set.mem_univ _)
  simp only [signed,tax,abs_eq_max_neg,distanceCost] at *
  omega

theorem mem_pass : p ∈ pass c R a b ↔ Free c R a b p := by
  simp only [pass, offsets, List.mem_map, mem_toList, mem_filter]
  constructor
  · rintro ⟨d,⟨_,hd⟩,rfl⟩
    refine ⟨by simpa [Inside] using hd.1, ?_, ?_⟩
    · exact fun h => hd.2.1 (by rw [← h]; abel)
    · exact fun h => hd.2.2 (by rw [← h]; abel)
  intro hp
  have hh : Free 0 R (a-c) (b-c) (p-c) := by simpa [Free,Inside] using hp
  exact ⟨p-c,⟨hh.1.mem,hh⟩, by abel⟩

theorem repeatPass_mem {w : List Lattice} {i : ℕ} (hp : p ∈ repeatPass w i) : p ∈ w := by
  induction i with
  | zero => simp [repeatPass] at hp
  | succ i ih => exact (List.mem_append.mp hp).elim ih id

theorem mem_word (hp : p ∈ word c R a b) : Free c R a b p :=
  mem_pass.mp (repeatPass_mem hp)

/-- Read the word from left to right. -/
def run {α : Type} (u : Lattice → α → α) (w : List Lattice) (x : α) :=
  w.foldl (fun y p => u p y) x

section Propagation

variable {α : Type} (u : Lattice → α → α) (F : α → Lattice → ℤ)

theorem run_append (w v : List Lattice) (x : α) :
    run u (w ++ v) x = run u v (run u w x) := List.foldl_append

theorem run_mono (hm : ∀ p x, F x q ≤ F (u p x) q) (w : List Lattice) (x : α) :
    F x q ≤ F (run u w x) q := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons p w ih => exact (hm p x).trans (ih (u p x))

theorem run_fixed (hf : ∀ p x, q ≠ p → F (u p x) q = F x q)
    {w : List Lattice} (hq : q ∉ w) (x : α) : F (run u w x) q = F x q := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    simp only [List.mem_cons, not_or] at hq
    exact (ih hq.2 (u p x)).trans (hf p x hq.1)

def Clear (bad : α → Lattice → Prop) (w : List Lattice) (x : α) : Prop :=
  ∀ v p t, w = v ++ p :: t → ¬bad (run u v x) p

theorem propagate (bad : α → Lattice → Prop)
    (hm : ∀ p x q, q ∈ square c R → F x q ≤ F (u p x) q)
    (hf : ∀ p x q, q ∈ square c R → q ≠ p → F (u p x) q = F x q)
    (hg : ∀ x p, Free c R a b p → ¬bad x p → ∃ d, UnitDir d ∧ F x (p+d) + 1 ≤ F (u p x) p)
    (i : ℕ) (x : α) (h : Clear u bad (repeatPass (pass c R a b) i) x)
    (hp : p ∈ square c R) :
    (∃ q ∈ square c R, ¬Free c R a b q ∧
      F x q + tax p q ≤ F (run u (repeatPass (pass c R a b) i) x) p) ∨
    (∃ q ∈ square c R, F x q + i ≤ F (run u (repeatPass (pass c R a b) i) x) p) := by
  induction i generalizing p with
  | zero => exact .inr ⟨p,hp,by simp [repeatPass,run]⟩
  | succ i ih =>
    by_cases hs : Free c R a b p
    · let w := repeatPass (pass c R a b) i
      obtain ⟨v,t,he⟩ := List.append_of_mem (mem_pass.mpr hs)
      have hc : Clear u bad w x := by
        intro v p t ht
        apply h v p (t ++ pass c R a b)
        unfold w at ht
        rw [repeatPass, ht, List.append_assoc, List.cons_append]
      have h₁ : ¬bad (run u v (run u w x)) p := by
        rw [← run_append]
        apply h _ _ t
        rw [repeatPass, List.append_assoc]
        exact congrArg (w ++ ·) he
      obtain ⟨d,hd,hu⟩ := hg _ _ hs h₁
      have hq := hs.1.step hd
      have h₂ : F (run u w x) (p+d) + 1 ≤
          F (run u (repeatPass (pass c R a b) (i+1)) x) p := by
        change _ ≤ F (run u (w ++ pass c R a b) x) p
        rw [run_append, he, run_append]
        apply le_trans _ (run_mono u F (fun s y => hm s y p hp) t _)
        exact (add_le_add_left (run_mono u F (fun s y => hm s y _ hq) v _) 1).trans hu
      rcases ih hc hq with ⟨q,hq,hn,hq'⟩|⟨q,hq,hq'⟩
      · left
        refine ⟨q,hq,hn,?_⟩
        have := tax_step p q hd
        unfold w at h₂
        omega
      · right
        refine ⟨q,hq,?_⟩
        unfold w at h₂
        omega
    · left
      refine ⟨p,hp,hs,?_⟩
      have he := run_fixed u F (fun s y => hf s y p hp)
        (w := repeatPass (pass c R a b) (i+1)) (fun ht => hs (mem_pass.mp (repeatPass_mem ht))) x
      simp [tax,he]

theorem cone (bad : α → Lattice → Prop)
    (hm : ∀ p x q, q ∈ square c R → F x q ≤ F (u p x) q)
    (hf : ∀ p x q, q ∈ square c R → q ≠ p → F (u p x) q = F x q)
    (hg : ∀ x p, Free c R a b p → ¬bad x p → ∃ d, UnitDir d ∧ F x (p+d) + 1 ≤ F (u p x) p)
    (hl : ∀ x p q, F x p ≤ F x q + tax p q) (ha : a ∈ square c R)
    (x : α) (h : Clear u bad (word c R a b) x) (hp : p ∈ square c R) :
    ∃ q ∈ square c R, ¬Free c R a b q ∧ F (run u (word c R a b) x) p = F x q + tax p q := by
  have hfix (q : Lattice) (hq : q ∈ square c R) (hn : ¬Free c R a b q) :
      F (run u (word c R a b) x) q = F x q :=
    run_fixed u F (fun r y => hf r y q hq) (fun hq => hn (mem_word hq)) x
  rcases propagate u F bad hm hf hg (8*R+1) x h hp with ⟨q,hq,hn,he⟩|⟨q,hq,he⟩
  · refine ⟨q,hq,hn,le_antisymm ?_ he⟩
    rw [← hfix q hq hn]
    exact hl _ _ _
  · have hu := hl (run u (word c R a b) x) p a
    rw [hfix a ha (fun h => h.2.1 rfl)] at hu
    have := diam hp ha
    have := diam ha hq
    have := hl x a q
    unfold word at hu
    omega

end Propagation

def act (S : Finset Lattice) (p : Lattice) (M : ASM n) := upClock S p 1 M

def sweep (S : Finset Lattice) (c : Lattice) (R : ℕ) (a b : Lattice) (M : ASM n) :=
  run (act S) (word c R a b) M

theorem act_mono (S : Finset Lattice) (p : Lattice) (M : ASM n) (hq : q ∈ Moves.box n) :
    signed M q ≤ signed (act S p M) q := by
  rw [signed,signed,act,upClock_one _ _ _ hq]
  split <;> omega

theorem act_fixed (S : Finset Lattice) (p : Lattice) (M : ASM n) (hq : q ∈ Moves.box n)
    (he : q ≠ p) : signed (act S p M) q = signed M q := by
  simp [signed, act, upClock_one _ _ _ hq, he]

theorem act_pit (M : ASM n) (hs : p ∈ S) (hp : p ∈ pits M) :
    signed (act S p M) p = signed M p + 2 := by
  rw [signed, signed, act, upClock_one _ _ _ (Moves.subset (mem_filter.mp hp).1),
    ite_eq_left ⟨hs,hp,rfl⟩]
  omega

theorem pit_of_low (M : ASM n) (hp : p ∈ sites n)
    (h : ∀ d, UnitDir d → signed M p ≤ signed M (p+d)) : p ∈ pits M := by
  have ha := h ex (.inl rfl)
  have hb := h ey (.inr (.inl rfl))
  have hc := h (-ex) (.inr (.inr (.inl rfl)))
  have hd := h (-ey) (.inr (.inr (.inr rfl)))
  have hx := steps M (p-ex)
  have hy := steps M (p-ey)
  rw [sub_add_cancel] at hx hy
  refine mem_filter.mpr ⟨hp, ?_⟩
  simp only [pit,backFlat,signed,←sub_eq_add_neg,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,ex,ey] at ha hb hc hd hx hy ⊢
  omega

theorem act_origin (M : ASM n) (hp : p ∈ sites n) (hs : p ∈ S) :
    ∃ d, UnitDir d ∧ signed M (p+d) + 1 ≤ signed (act S p M) p := by
  by_contra! he
  have hh := act_mono S p M (Moves.subset hp)
  have hpit := pit_of_low M hp (fun d hd => by have := he d hd; omega)
  have hl := signed_step M p (show UnitDir ex from .inl rfl)
  have hu := (abs_le.mp hl.le).2
  have := he ex (.inl rfl)
  rw [act_pit M hs hpit] at this
  omega

theorem sweep_fixed (S : Finset Lattice) (M : ASM n) (hp : p ∈ Moves.box n)
    (he : ¬Free c R a b p) : signed (sweep S c R a b M) p = signed M p :=
  run_fixed (act S) signed (fun q x => act_fixed S q x hp) (fun h => he (mem_word h)) M

theorem sweep_cone (M : ASM n) (hb : square c R ⊆ Moves.box n)
    (hs : ∀ p, Free c R a b p → p ∈ sites n ∧ p ∈ S)
    (ha : a ∈ square c R) (hp : p ∈ square c R) :
    ∃ q ∈ square c R, ¬Free c R a b q ∧
      signed (sweep S c R a b M) p = signed M q + tax p q :=
  cone (act S) signed (fun _ _ => False)
    (fun p x _ h => act_mono S p x (hb h)) (fun p x _ h => act_fixed S p x (hb h))
    (fun x p h _ => act_origin x (hs p h).1 (hs p h).2)
    lipschitz ha M (fun _ _ _ _ => id) hp

end AlternatingHeight.Heat.Sweep

end

noncomputable section
/-! Exponential bounds for a displacement on any uniformly filled pinned board.
The two pieces of a path have opposite monotonicity about the splitting site. -/

open ASM.Paper.Surface Finset Real
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Board

open Moves Contour Sweep
variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

def disp (p q : Lattice) (x : Board S W) : ℝ := anchored p x q

def centered (p q : Lattice) (x : Board S W) := disp p q x - 𝔼 y : Board S W, disp p q y

def mg (S : Finset Lattice) (W : ASM n) (p q : Lattice) (t : ℝ) :=
  𝔼 x : Board S W, exp (t * centered p q x)

theorem centered_add (p q z : Lattice) (x : Board S W) :
    centered p z x = centered p q x + centered q z x := by
  have e (y : Board S W) : disp p z y = disp p q y + disp q z y := by
    simp only [disp,anchored,Int.cast_sub]
    ring
  simp only [centered,e,expect_add_distrib]
  ring

@[simp] theorem centered_refl (p : Lattice) (x : Board S W) : centered p p x = 0 := by
  simp [centered,disp,anchored]

theorem centered_swap (p q : Lattice) (x : Board S W) : centered p q x = -centered q p x := by
  linarith only [centered_add p q p x,centered_refl p x]

theorem mg_split (S : Finset Lattice) (W : ASM n) (p q z : Lattice) {t : ℝ} (ht : 0 ≤ t) :
    mg S W p z t ≤ mg S W p q t * mg S W q z t := by
  have h (r : Lattice) (x y : Board S W) (e : anchored q x ≤ anchored q y) :
      centered q r x ≤ centered q r y :=
    sub_le_sub (Int.cast_le.mpr (e r)) le_rfl
  unfold mg
  simp only [centered_add p q z,mul_add,exp_add]
  apply anchored_fkg q
  · intro x y e
    rw [centered_swap p q,centered_swap p q]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg (h p x y e)) ht)
  · exact fun x y e => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h z x y e) ht)

theorem centered_step (p : Lattice) {d : Lattice} (hd : UnitDir d) (x : Board S W) :
    |centered p (p+d) x| ≤ 1 := by
  have h (y : Board S W) : |disp p (p+d) x - disp p (p+d) y| ≤ 1 := by
    have := steps x.val p
    have := steps y.val p
    have hx := steps x.val (p+d)
    have hy := steps y.val (p+d)
    suffices |anchored p x (p+d) - anchored p y (p+d)| ≤ 1 by unfold disp; exact_mod_cast this
    rcases hd with rfl|rfl|rfl|rfl <;>
      simp only [anchored,neg_add_cancel_right,abs_le] at * <;> omega
  unfold centered
  rw [← Fintype.expect_const (ι := Board S W) (disp p (p+d) x),← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le univ_nonempty (fun y _ => h y))

theorem mg_step (S : Finset Lattice) (W : ASM n) (p : Lattice)
    {d : Lattice} (hd : UnitDir d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mg S W p (p+d) t ≤ exp (t^2) := by
  let f (x : Board S W) := centered p (p+d) x
  have he : 𝔼 x, f x = 0 := by
    simp only [f,centered,expect_sub_distrib,Fintype.expect_const,sub_self]
  have h (x : Board S W) : exp (t*f x) ≤ 1 + t*f x + t^2 := by
    have hb : |t*f x| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (centered_step p hd x)
    have h₁ := (abs_le.mp (abs_exp_sub_one_sub_id_le (hb.trans ht'))).2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h₂
    linarith
  refine (expect_le_expect (s := univ) (fun x _ => h x)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const,
    ←mul_expect,he,mul_zero,add_zero,add_comm]
  exact add_one_le_exp _

private theorem shorten (p q : Lattice) (hp : p ≠ q) :
    ∃ d, UnitDir d ∧ tax p q = tax (p+d) q + 1 := by
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun e => hp (Prod.ext hx e)
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨ey,.inr (.inl rfl),by simp only [tax,ey,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]; omega⟩
    · exact ⟨-ey,.inr (.inr (.inr rfl)),by simp [tax,ey,abs_eq_max_neg]; omega⟩
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨ex,.inl rfl,by simp only [tax,ex,Prod.fst_add,Prod.snd_add,abs_eq_max_neg]; omega⟩
  · exact ⟨-ex,.inr (.inr (.inl rfl)),by simp [tax,ex,abs_eq_max_neg]; omega⟩

theorem mg_path (S : Finset Lattice) (W : ASM n) (p q : Lattice)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mg S W p q t ≤ exp ((tax p q:ℝ)*t^2) := by
  induction hk : (tax p q).toNat using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases he : p = q
    · subst p
      simp [mg,tax]
    obtain ⟨d,hd,ed⟩ := shorten p q he
    have hi : 0 ≤ tax (p+d) q := add_nonneg (abs_nonneg _) (abs_nonneg _)
    apply (mg_split S W p (p+d) q ht).trans
    have e : mg S W (p+d) q t ≤ _ := ih (tax (p+d) q).toNat (by omega) (p+d) rfl
    have h₀ : 0 ≤ mg S W (p+d) q t := expect_nonneg fun _ _ => (exp_pos _).le
    refine (mul_le_mul (mg_step S W p hd ht ht') e h₀ (exp_pos _).le).trans_eq ?_
    rw [← exp_add,ed,Int.cast_add,Int.cast_one,add_mul,one_mul,add_comm]

end AlternatingHeight.Heat.Board
