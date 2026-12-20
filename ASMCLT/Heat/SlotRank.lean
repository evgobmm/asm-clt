module

public import ASMCLT.Heat.ParallelArms

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.FlatSlot

section
/-! The three south steps and their reverse tests. -/

open Moves Contour

variable {n : ℕ} {u v w : FlatSlot n}

/-- Both tests are retained, so that collisions can be ruled out just by inspecting
the destination. The adjacent row is the preceding row in flat coordinates. -/
inductive South (u v : FlatSlot n) : Prop
  | contact (hf : frontFlat u.lo (u.pos-ex)) (hb : ¬backFlat u.lo (u.pos-ex))
      (he : v.hi = u.lo)
      (hy : v.finish = u.pos-ex) (hp : v.pos = u.start-ex)
      (hb' : backFlat v.hi (v.pos+ex)) (hf' : ¬frontFlat v.hi (v.pos+ex))
  | pair (hf : frontFlat u.lo (u.pos-ex)) (hb : backFlat u.lo (u.pos-ex))
      (hl : u.start.2 < u.finish.2) (he : v.lo = u.hi)
      (hx : v.start = u.pos-ex) (hp : v.pos = u.finish-ex)
      (hb' : backFlat v.hi (v.pos+ex)) (hf' : frontFlat v.hi (v.pos+ex))
      (hl' : v.start.2 < v.finish.2)
  | corner (hf : frontFlat u.lo (u.pos-ex)) (hb : backFlat u.lo (u.pos-ex))
      (hl : u.start.2 = u.finish.2) (hx : u.start = u.pos)
      (he : v.lo = u.lo) (hx' : v.start = v.pos) (hp : v.pos = u.pos-ex+ey)
      (hf' : frontFlat v.lo (v.pos-ey)) (hb' : backFlat v.lo (v.pos-ey))
      (hr : v.start.1 = v.finish.1)

theorem South.test (h : South u v) : frontFlat u.lo (u.pos-ex) := by
  cases h with
  | contact hf | pair hf | corner hf => exact hf

theorem South.unique (h : South u v) (g : South u w) : v = w :=
  match h, g with
  | .contact _ _ e x p _ _, .contact _ _ e' x' p' _ _ =>
    v.eq_of_finish (e.trans e'.symm) (x.trans x'.symm) (p.trans p'.symm)
  | .pair _ _ _ e x p _ _ _, .pair _ _ _ e' x' p' _ _ _ =>
    v.eq_of_start (e.trans e'.symm) (x.trans x'.symm) (p.trans p'.symm)
  | .corner _ _ _ _ e x p _ _ _, .corner _ _ _ _ e' x' p' _ _ _ =>
    have q := p.trans p'.symm
    v.eq_of_start (e.trans e'.symm) (x.trans (q.trans x'.symm)) q
  | .contact _ hn .., .pair _ hp .. | .contact _ hn .., .corner _ hp .. => (hn hp).elim
  | .pair _ hp .., .contact _ hn .. | .corner _ hp .., .contact _ hn .. => (hn hp).elim
  | .pair _ _ hl .., .corner _ _ he .. | .corner _ _ he .., .pair _ _ hl .. =>
    (ne_of_lt hl he).elim

theorem South.inj (h : South u v) (g : South w v) : u = w :=
  match h, g with
  | .contact _ _ e x p _ _, .contact _ _ e' x' p' _ _ =>
    u.eq_of_start (e.symm.trans e') (sub_left_inj.mp (p.symm.trans p')) (sub_left_inj.mp (x.symm.trans x'))
  | .pair _ _ _ e x p _ _ _, .pair _ _ _ e' x' p' _ _ _ =>
    u.eq_of_finish (e.symm.trans e') (sub_left_inj.mp (p.symm.trans p')) (sub_left_inj.mp (x.symm.trans x'))
  | .corner _ _ _ x e _ p _ _ _, .corner _ _ _ x' e' _ p' _ _ _ =>
    have q := sub_left_inj.mp (add_right_cancel (p.symm.trans p'))
    u.eq_of_start (e.symm.trans e') (x.trans (q.trans x'.symm)) q
  | .contact _ _ _ _ _ _ hn, .pair _ _ _ _ _ _ _ hp _
  | .pair _ _ _ _ _ _ _ hp _, .contact _ _ _ _ _ _ hn => (hn hp).elim
  | .contact _ _ _ _ _ hb _, .corner _ _ _ _ _ _ _ hf _ _
  | .pair _ _ _ _ _ _ hb _ _, .corner _ _ _ _ _ _ _ hf _ _
  | .corner _ _ _ _ _ _ _ hf _ _, .contact _ _ _ _ _ hb _
  | .corner _ _ _ _ _ _ _ hf _ _, .pair _ _ _ _ _ _ hb _ _ => (v.target_test.mp hf hb).elim

theorem south_row (u : FlatSlot n) (hf : frontFlat u.lo (u.pos-ex)) :
    u.start.1 = u.pos.1 := by
  have h₁ := u.start_le
  have h₂ := u.le_finish
  have h₃ := u.axis
  have hd : u.pos-ex+ey ∈ Moves.box n := by
    have := interior.mp u.site
    simp only [in_box,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ex,ey]
    omega
  by_contra h
  have hm : u.pos-ex+ey ∈ reach u.lo u.start := by
    refine mem_filter.mpr ⟨hd,?_,hf.2.trans (u.back.1.trans u.eq_start)⟩
    simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ex,ey] at h₁ ⊢
    omega
  have := u.between hm
  simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ex,ey] at this h₁ h₂
  omega

private theorem south_contact (u : FlatSlot n) (hs : u.pos-ex ∈ sites n)
    (hf : frontFlat u.lo (u.pos-ex)) (hb : ¬backFlat u.lo (u.pos-ex)) : ∃ v, South u v := by
  obtain ⟨M,p,h⟩ := backward (N := u.lo) (y := u.pos-ex) ⟨hs,hf,hb⟩
  have hm : u.start-ex ∈ reach M p := by
    rw [h.same]
    refine mem_filter.mpr ⟨(neighbors u.link.up.1).1,?_,?_⟩
    · have := u.start_le
      simp only [Prod.le_def,Prod.fst_sub,Prod.snd_sub] at this ⊢
      omega
    rw [u.link.up.2.1.1,u.back.1,u.eq_start]
  refine ⟨⟨M,u.lo,p,u.pos-ex,u.start-ex,h,hm⟩,.contact hf hb rfl rfl rfl ?_ ?_⟩
  · change backFlat u.lo (u.start-ex+ex)
    rw [sub_add_cancel]
    exact u.link.up.2.1
  · change ¬frontFlat u.lo (u.start-ex+ex)
    rw [sub_add_cancel]
    exact u.link.up.2.2

private theorem south_pair_reverse (u : FlatSlot n) (hl : u.start.2 < u.finish.2)
    {N : ASM n} {q : Lattice} (h : Linked u.hi (u.pos-ex) N q)
    (hm : u.finish-ex ∈ reach u.hi (u.pos-ex))
    (hs : table u.hi u.finish = table u.hi (u.pos-ex) + 1) :
    backFlat N u.finish ∧ frontFlat N u.finish := by
  have same {r : Lattice} (hr : r ∈ Moves.box n) (ht : table u.hi r = table u.hi u.finish) :
      table N r = table u.hi u.finish := by
    have hn : r ∉ reach u.hi (u.pos-ex) := by
      intro hc
      have := (mem_filter.mp hc).2.2
      omega
    rw [h.change _ hr,ite_eq_right hn,ht,add_zero]
  have ht : table u.hi (u.finish-ey) = table u.hi u.finish := by
    refine le_antisymm (ordered _ (by simp [Prod.le_def,ey])) ?_
    have he := (mem_filter.mp u.start_mem).2.2
    rw [← he]
    apply ordered
    have := u.axis
    simp only [ey,Prod.le_def,Prod.fst_sub,Prod.snd_sub]
    omega
  obtain ⟨ha,hb,hc,hd⟩ := neighbors u.link.down.1
  rw [backFlat,frontFlat,same (Moves.subset u.link.down.1) rfl,same hb ht,
    same hc u.link.down.2.1.1,same hd u.link.down.2.1.2,h.change _ ha,ite_eq_left hm,
    (mem_filter.mp hm).2.2,hs]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

private theorem south_pair (u : FlatSlot n) (hs : u.pos-ex ∈ sites n)
    (hf : frontFlat u.lo (u.pos-ex)) (hb : backFlat u.lo (u.pos-ex))
    (hl : u.start.2 < u.finish.2) : ∃ v, South u v := by
  have al := u.axis.resolve_right hl.ne
  have hp := u.le_finish
  have hu := u.start_le
  simp only [Prod.le_def] at hp hu
  have off (p : Lattice) (hp : p ∈ Moves.box n) (hl : p.1 < u.start.1) :
      table u.hi p = table u.lo p := by
    have hn : p ∉ reach u.lo u.start := fun h => hl.not_ge (u.between h).1.1
    rw [u.link.change p hp,ite_eq_right hn,add_zero]
  obtain ⟨ha,hb',_,hd⟩ := neighbors hs
  have eq := off _ (Moves.subset hs) (by simp [ex]; omega)
  have he : table u.hi u.finish = table u.hi (u.pos-ex) + 1 := by
    rw [eq,u.back.1,← u.eq_finish,u.raised]
  have ht : Rise u.hi (u.pos-ex) := by
    refine ⟨hs,⟨?_,?_⟩,?_⟩
    · rw [off _ ha (by simp [ex]; omega),eq,hb.1]
    · rw [off _ hb' (by simp [ex,ey]; omega),eq,hb.2]
    · intro h
      have := h.1
      rw [sub_add_cancel,u.eq_finish,he] at this
      omega
  obtain ⟨N,q,h⟩ := forward ht
  have hm : u.finish-ex ∈ reach u.hi (u.pos-ex) := by
    have hk := (neighbors u.link.down.1).1
    refine mem_filter.mpr ⟨hk,?_,?_⟩
    · simp only [Prod.le_def,Prod.fst_sub,Prod.snd_sub]
      omega
    rw [off _ hk (by simp [ex]; omega),eq,(u.back_of_mem u.finish_mem).1,
      (mem_filter.mp u.finish_mem).2.2,u.back.1,u.eq_start]
  have hq : u.pos-ex+ey ∈ past N q := by
    rw [← h.same]
    refine mem_filter.mpr ⟨hd,by simp [Prod.le_def,ey],?_⟩
    rw [off _ hd (by simp [ex,ey]; omega),eq,hf.2]
  have hlt : (u.pos-ex).2 < q.2 := by
    have := (mem_filter.mp hq).2.1
    simp only [Prod.le_def,Prod.snd_add,ey] at this
    omega
  obtain ⟨r,s⟩ := south_pair_reverse u hl h hm he
  refine ⟨⟨u.hi,N,u.pos-ex,q,u.finish-ex,h,hm⟩,.pair hf hb hl rfl rfl rfl ?_ ?_ hlt⟩
  · change backFlat N (u.finish-ex+ex)
    rwa [sub_add_cancel]
  · change frontFlat N (u.finish-ex+ex)
    rwa [sub_add_cancel]

private theorem south_corner (u : FlatSlot n) (hs : u.pos-ex ∈ sites n)
    (hf : frontFlat u.lo (u.pos-ex)) (hb : backFlat u.lo (u.pos-ex))
    (hl : u.start.2 = u.finish.2) : ∃ v, South u v := by
  have hp := u.le_finish
  have hu := u.start_le
  simp only [Prod.le_def] at hp hu
  have he : u.start = u.pos := Prod.ext (u.south_row hf) (by omega)
  let r := u.pos-ex+ey
  have hr : r ∈ Moves.box n := (neighbors hs).2.2.2
  have ht : table u.lo r = table u.lo u.pos := hf.2.trans u.back.1
  have hnext : table u.lo (r+ex) = table u.lo u.pos + 1 := by
    have hn : u.pos+ey ∉ reach u.lo u.start := by
      intro hm
      have := (u.between hm).2
      simp only [Prod.le_def,Prod.snd_add,ey] at this
      omega
    have := u.front.2
    rw [u.link.change _ (neighbors u.site).2.2.2,ite_eq_right hn,add_zero,u.raised] at this
    rw [show r+ex = u.pos+ey by unfold r; rw [sub_add_eq_add_sub,sub_add_cancel]]
    exact this
  have hrise : Rise u.lo r := by
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · have := limits u.lo hr
      have := limits u.lo (neighbors hs).1
      have := interior.mp hs
      have := hb.1
      have := hf.2
      simp only [interior,r,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ex,ey] at *
      omega
    · have hle : u.pos-ex-ex ≤ r-ex := by
        simp only [Prod.le_def,r,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,ey]
        omega
      refine le_antisymm (ordered _ (by simp [Prod.le_def,ex])) ?_
      rw [show table u.lo r = table u.lo (u.pos-ex) from hf.2,← hb.1]
      exact ordered _ hle
    · unfold r
      rw [add_sub_cancel_right,hf.2]
    · intro h
      have := h.1
      omega
  obtain ⟨N,q,h⟩ := forward hrise
  have hq : q ∈ reach u.lo r := by
    rw [h.same]
    exact mem_filter.mpr ⟨Moves.subset h.down.1,le_rfl,rfl⟩
  have hshort : r.1 = q.1 := by
    obtain ⟨_,hle,eq⟩ := mem_filter.mp hq
    by_contra hn
    have hk : r+ex ≤ q := by
      simp only [Prod.le_def,ex,Prod.fst_add,Prod.snd_add] at hle ⊢
      omega
    have := ordered u.lo hk
    omega
  have hm : r ∈ reach u.lo r := mem_filter.mpr ⟨hr,le_rfl,rfl⟩
  refine ⟨⟨u.lo,N,r,q,r,h,hm⟩,.corner hf hb hl he rfl rfl rfl ?_ ?_ hshort⟩
  · change frontFlat u.lo (u.pos-ex+ey-ey)
    rwa [add_sub_cancel_right]
  · change backFlat u.lo (u.pos-ex+ey-ey)
    rwa [add_sub_cancel_right]

theorem south_exists (u : FlatSlot n) (hs : u.pos-ex ∈ sites n)
    (hf : frontFlat u.lo (u.pos-ex)) : ∃ v, South u v := by
  by_cases hb : backFlat u.lo (u.pos-ex)
  · rcases (u.start_le.trans u.le_finish).2.eq_or_lt with hl | hl
    · exact south_corner u hs hf hb hl
    · exact south_pair u hs hf hb hl
  exact south_contact u hs hf hb
end

section
/-! The west step for slots in flat coordinates. Construct the reflected moves
directly, so the boundary values of both boards remain those of ASMs. -/

open Moves Contour

variable {n : ℕ} {u v w : FlatSlot n}

theorem west_site (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey)) :
    u.pos + ey ∈ sites n := by
  have hp := interior.mp u.site
  have hs := (neighbors u.site).2.2.2
  have ht : u.pos + ey - ex ∈ Moves.box n := by
    simp only [in_box,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,ex,ey]
    omega
  have := limits u.hi hs
  have := limits u.hi ht
  have := hb.1
  simp only [interior,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,ex,ey] at *
  omega

/-- The last conditions in each branch are the reverse branch tests. -/
inductive West (u v : FlatSlot n) : Prop
  | contact (src : backFlat u.hi (u.pos+ey)) (open₁ : ¬frontFlat u.hi (u.pos+ey))
      (board : v.lo = u.hi) (first : v.start = u.pos+ey) (slot : v.pos = u.finish+ey)
      (dst : frontFlat v.lo (v.pos-ey)) (open₂ : ¬backFlat v.lo (v.pos-ey))
  | pair (src : backFlat u.hi (u.pos+ey)) (close₁ : frontFlat u.hi (u.pos+ey))
      (long₁ : u.start.1 < u.finish.1) (board : v.hi = u.lo)
      (last : v.finish = u.pos+ey) (slot : v.pos = u.start+ey)
      (dst : frontFlat v.lo (v.pos-ey)) (close₂ : backFlat v.lo (v.pos-ey))
      (long₂ : v.start.1 < v.finish.1)
  | corner (src : backFlat u.hi (u.pos+ey)) (close₁ : frontFlat u.hi (u.pos+ey))
      (short₁ : u.start.1 = u.finish.1) (end₁ : u.finish = u.pos)
      (board : v.hi = u.hi) (end₂ : v.finish = v.pos) (slot : v.pos = u.pos+ey-ex)
      (dst : backFlat v.hi (v.pos+ex)) (close₂ : frontFlat v.hi (v.pos+ex))
      (short₂ : v.start.2 = v.finish.2)

theorem West.test (h : West u v) : backFlat u.hi (u.pos+ey) := by
  cases h with
  | contact hs | pair hs | corner hs => exact hs

theorem West.unique (h : West u v) (k : West u w) : v = w :=
  match h, k with
  | .contact _ _ e x p _ _, .contact _ _ e' x' p' _ _ =>
    v.eq_of_start (e.trans e'.symm) (x.trans x'.symm) (p.trans p'.symm)
  | .pair _ _ _ e x p _ _ _, .pair _ _ _ e' x' p' _ _ _ =>
    v.eq_of_finish (e.trans e'.symm) (x.trans x'.symm) (p.trans p'.symm)
  | .corner _ _ _ _ e x p _ _ _, .corner _ _ _ _ e' x' p' _ _ _ =>
    have q := p.trans p'.symm
    v.eq_of_finish (e.trans e'.symm) (x.trans (q.trans x'.symm)) q
  | .contact _ hn .., .pair _ hp .. | .contact _ hn .., .corner _ hp .. => (hn hp).elim
  | .pair _ hp .., .contact _ hn .. | .corner _ hp .., .contact _ hn .. => (hn hp).elim
  | .pair _ _ hl .., .corner _ _ he .. | .corner _ _ he .., .pair _ _ hl .. =>
    (ne_of_lt hl he).elim

theorem West.inj (h : West u v) (k : West w v) : u = w :=
  match h, k with
  | .contact _ _ e x p _ _, .contact _ _ e' x' p' _ _ =>
    u.eq_of_finish (e.symm.trans e') (add_right_cancel (p.symm.trans p')) (add_right_cancel (x.symm.trans x'))
  | .pair _ _ _ e x p _ _ _, .pair _ _ _ e' x' p' _ _ _ =>
    u.eq_of_start (e.symm.trans e') (add_right_cancel (p.symm.trans p')) (add_right_cancel (x.symm.trans x'))
  | .corner _ _ _ x e _ p _ _ _, .corner _ _ _ x' e' _ p' _ _ _ =>
    have q := add_right_cancel (sub_left_inj.mp (p.symm.trans p'))
    u.eq_of_finish (e.symm.trans e') (x.trans (q.trans x'.symm)) q
  | .contact _ _ _ _ _ _ hn, .pair _ _ _ _ _ _ _ hp _
  | .pair _ _ _ _ _ _ _ hp _, .contact _ _ _ _ _ _ hn => (hn hp).elim
  | .contact _ _ _ _ _ hb _, .corner _ _ _ _ _ _ _ hf _ _
  | .pair _ _ _ _ _ _ hb _ _, .corner _ _ _ _ _ _ _ hf _ _
  | .corner _ _ _ _ _ _ _ hf _ _, .contact _ _ _ _ _ hb _
  | .corner _ _ _ _ _ _ _ hf _ _, .pair _ _ _ _ _ _ hb _ _ => (v.target_test.mp hb hf).elim

private theorem west_contact (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey))
    (hf : ¬frontFlat u.hi (u.pos+ey)) : ∃ v, West u v := by
  obtain ⟨N,q,h⟩ := forward (M := u.hi) (x := u.pos+ey) ⟨u.west_site hb,hb,hf⟩
  have hm : u.finish+ey ∈ reach u.hi (u.pos+ey) := by
    refine mem_filter.mpr ⟨(neighbors u.link.down.1).2.2.2,?_,?_⟩
    · have := u.le_finish
      simp only [Prod.le_def,Prod.fst_add,Prod.snd_add] at this ⊢
      omega
    rw [u.link.down.2.1.2,u.front.2,u.eq_finish]
  refine ⟨⟨u.hi,N,u.pos+ey,q,u.finish+ey,h,hm⟩,.contact hb hf rfl rfl rfl ?_ ?_⟩
  · change frontFlat u.hi (u.finish+ey-ey)
    rw [add_sub_cancel_right]
    exact u.link.down.2.1
  · change ¬backFlat u.hi (u.finish+ey-ey)
    rw [add_sub_cancel_right]
    exact u.link.down.2.2

private theorem west_pair_reverse (u : FlatSlot n) (hl : u.start.1 < u.finish.1)
    {M : ASM n} {a : Lattice} (h : Linked M a u.lo (u.pos+ey))
    (hm : u.start+ey ∈ reach M a)
    (hs : table u.lo (u.pos+ey) = table u.lo u.start + 1) :
    frontFlat M u.start ∧ backFlat M u.start := by
  have fix (p : Lattice) (hp : p ∈ Moves.box n) (he : table u.lo p = table u.lo u.start) :
      table M p = table u.lo u.start := by
    have hn : p ∉ reach M a := by
      intro hq
      rw [h.same] at hq
      have := (mem_filter.mp hq).2.2
      omega
    rw [h.change _ hp,ite_eq_right hn,add_zero] at he
    exact he
  obtain ⟨ha,hb,hc,_⟩ := neighbors u.link.up.1
  have hx : table u.lo (u.start+ex) = table u.lo u.start := by
    have hh := u.start_le.trans u.le_finish
    have le : u.start+ex ≤ u.finish := by
      simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,ex] at hh ⊢
      omega
    exact le_antisymm ((ordered _ le).trans_eq (mem_filter.mp u.finish_mem).2.2)
      (steps _ _).1
  rw [frontFlat,backFlat,fix _ (Moves.subset u.link.up.1) rfl]
  refine ⟨⟨fix _ hc hx,?_⟩,fix _ ha u.link.up.2.1.1,fix _ hb u.link.up.2.1.2⟩
  rw [(mem_filter.mp hm).2.2]
  have := h.level
  omega

private theorem west_pair (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey))
    (hf : frontFlat u.hi (u.pos+ey)) (hl : u.start.1 < u.finish.1) :
    ∃ v, West u v := by
  have al := u.axis.resolve_left hl.ne
  have hp := u.le_finish
  have hu := u.start_le
  simp only [Prod.le_def] at hp hu
  have off (p : Lattice) (hp : p ∈ Moves.box n) (hl : u.finish.2 < p.2) :
      table u.lo p = table u.hi p := by
    have hn : p ∉ reach u.lo u.start :=
      fun h => hl.not_ge (u.between h).2.2
    rw [u.link.change p hp,ite_eq_right hn,add_zero]
  have hs := u.west_site hb
  obtain ⟨ha,_,hc,hd⟩ := neighbors hs
  have eq := off _ (Moves.subset hs) (by simp [ey]; omega)
  have he : table u.lo (u.pos+ey) = table u.lo u.start + 1 := by
    rw [eq,u.front.2,u.raised,u.eq_start]
  have ht : Fall u.lo (u.pos+ey) := by
    refine ⟨hs,⟨?_,?_⟩,?_⟩
    · rw [off _ hc (by simp [ex,ey]; omega),eq,hf.1]
    · rw [off _ hd (by simp [ey]; omega),eq,hf.2]
    · intro h
      have := h.2
      rw [add_sub_cancel_right,he,u.eq_start] at this
      omega
  obtain ⟨M,a,h⟩ := backward ht
  have hm : u.start+ey ∈ reach M a := by
    rw [h.same]
    have hk := (neighbors u.link.up.1).2.2.2
    refine mem_filter.mpr ⟨hk,?_,?_⟩
    · simp only [Prod.le_def,Prod.fst_add,Prod.snd_add]
      omega
    rw [off _ hk (by simp [ey]; omega),eq,(u.front_of_mem u.start_mem).2,
      (mem_filter.mp u.start_mem).2.2,u.front.2,u.eq_finish]
  have hq : u.pos+ey-ex ∈ reach M a := by
    rw [h.same]
    refine mem_filter.mpr ⟨ha,by simp [Prod.le_def,ex],?_⟩
    rw [off _ ha (by simp [ex,ey]; omega),eq,hb.1]
  have hlt : a.1 < (u.pos+ey).1 := by
    have := (mem_filter.mp hq).2.1
    simp only [Prod.le_def,Prod.fst_sub,ex] at this
    omega
  obtain ⟨r,s⟩ := west_pair_reverse u hl h hm he
  refine ⟨⟨M,u.lo,a,u.pos+ey,u.start+ey,h,hm⟩,.pair hb hf hl rfl rfl rfl ?_ ?_ hlt⟩
  · change frontFlat M (u.start+ey-ey)
    rwa [add_sub_cancel_right]
  · change backFlat M (u.start+ey-ey)
    rwa [add_sub_cancel_right]

theorem west_column (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey)) :
    u.finish.2 = u.pos.2 := by
  have hp := u.le_finish
  simp only [Prod.le_def] at hp
  by_contra hn
  have hm : u.pos+ey-ex ∈ past u.hi u.finish := by
    refine mem_filter.mpr ⟨(neighbors (u.west_site hb)).1,?_,?_⟩
    · simp only [Prod.le_def,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,ex,ey]
      omega
    rw [hb.1,u.front.2,u.eq_finish]
  rw [← u.link.same] at hm
  have := u.axis
  have := u.start_le
  have := (u.between hm).1
  simp only [Prod.le_def,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,ex,ey] at *
  omega

private theorem west_corner (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey))
    (hf : frontFlat u.hi (u.pos+ey)) (hl : u.start.1 = u.finish.1) :
    ∃ v, West u v := by
  have hp := u.le_finish
  have hu := u.start_le
  simp only [Prod.le_def] at hp hu
  have he : u.finish = u.pos := Prod.ext (by omega) (u.west_column hb)
  let r := u.pos+ey-ex
  have hs := u.west_site hb
  have hr : r ∈ Moves.box n := (neighbors hs).1
  have ht : table u.hi r = table u.lo u.pos + 1 := by
    unfold r
    rw [hb.1,u.front.2,u.raised]
  have hprev : table u.hi (r-ey) = table u.lo u.pos := by
    have hn : u.pos-ex ∉ reach u.lo u.start := by
      intro hm
      have := (u.between hm).1
      simp only [Prod.le_def,Prod.fst_sub,ex] at this
      omega
    rw [show r-ey = u.pos-ex by unfold r; rw [← sub_add_eq_add_sub,add_sub_cancel_right],
      u.link.change _ (neighbors u.site).1,ite_eq_right hn,add_zero,u.back.1]
  have hfall : Fall u.hi r := by
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · have := limits u.hi hr
      have := limits u.lo (Moves.subset u.site)
      have := interior.mp hs
      simp only [interior,r,Prod.fst_sub,Prod.snd_sub,ex] at *
      omega
    · unfold r
      rw [sub_add_cancel,hb.1]
    · have hle : r+ey ≤ u.pos+ey+ey := by
        simp only [Prod.le_def,r,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,ex]
        omega
      exact le_antisymm ((ordered _ hle).trans_eq (hf.2.trans hb.1.symm)) (steps _ _).2.2.1
    · intro h
      have := h.2
      omega
  obtain ⟨M,a,h⟩ := backward hfall
  have ha : a ∈ past u.hi r := by
    rw [← h.same]
    exact mem_filter.mpr ⟨Moves.subset h.up.1,le_rfl,rfl⟩
  have hshort : a.2 = r.2 := by
    obtain ⟨_,hle,eq⟩ := mem_filter.mp ha
    by_contra hn
    have hk : a ≤ r-ey := by
      simp only [Prod.le_def,ey,Prod.fst_sub,Prod.snd_sub] at hle ⊢
      omega
    have := ordered u.hi hk
    omega
  have hm : r ∈ reach M a := by
    rw [h.same]
    exact mem_filter.mpr ⟨hr,le_rfl,rfl⟩
  refine ⟨⟨M,u.hi,a,r,r,h,hm⟩,.corner hb hf hl he rfl rfl rfl ?_ ?_ hshort⟩
  · change backFlat u.hi (u.pos+ey-ex+ex)
    rwa [sub_add_cancel]
  · change frontFlat u.hi (u.pos+ey-ex+ex)
    rwa [sub_add_cancel]

theorem west_exists (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey)) :
    ∃ v, West u v := by
  by_cases hf : frontFlat u.hi (u.pos+ey)
  · rcases (u.start_le.trans u.le_finish).1.eq_or_lt with hl | hl
    · exact west_corner u hb hf hl
    · exact west_pair u hb hf hl
  exact west_contact u hb hf
end

section
/-! The southeast successor is a partial injection on ambient slots. -/

open Moves Contour

variable {n : ℕ} {u v w : FlatSlot n}

def Step (u v : FlatSlot n) : Prop := South u v ∨ West u v

theorem South.not_west (h : South u v) (g : West u w) : False :=
  (u.source_test.mp h.test) g.test

theorem South.not_from_west (h : South u v) (g : West w v) : False := by
  have := v.target_test
  cases h <;> cases g <;> grind

theorem Step.unique (h : Step u v) (g : Step u w) : v = w := by
  rcases h with h|h <;> rcases g with g|g
  · exact h.unique g
  · exact (h.not_west g).elim
  · exact (g.not_west h).elim
  · exact h.unique g

theorem Step.inj (h : Step u v) (g : Step w v) : u = w := by
  rcases h with h|h <;> rcases g with g|g
  · exact h.inj g
  · exact (h.not_from_west g).elim
  · exact (g.not_from_west h).elim
  · exact h.inj g

theorem step_exists (u : FlatSlot n) (ha : u.pos.1 ≠ 1) : ∃ v, Step u v := by
  by_cases hb : backFlat u.hi (u.pos+ey)
  · obtain ⟨v,hv⟩ := u.west_exists hb
    exact ⟨v,.inr hv⟩
  have hs : u.pos-ex ∈ sites n := by
    have := interior.mp u.site
    simp only [interior,ex,Prod.fst_sub,Prod.snd_sub]
    omega
  obtain ⟨v,hv⟩ := u.south_exists hs (u.source_test.mpr hb)
  exact ⟨v,.inl hv⟩

theorem west_not_last (u : FlatSlot n) (hb : backFlat u.hi (u.pos+ey)) : u.pos.1 ≠ 1 := by
  have := limits u.hi (neighbors (u.west_site hb)).1
  have := limits u.lo (Moves.subset u.site)
  have := hb.1.trans (u.front.2.trans u.raised)
  simp only [Prod.fst_add,Prod.fst_sub,ex,ey] at *
  omega

theorem Step.not_last (h : Step u v) : u.pos.1 ≠ 1 := by
  rcases h with h|h
  · cases h with
    | contact _ _ _ hy =>
      have := interior.mp v.link.down.1
      simp [hy,ex] at this
      omega
    | pair _ _ _ _ hx =>
      have := interior.mp v.link.up.1
      simp [hx,ex] at this
      omega
    | corner _ _ _ _ _ _ hp =>
      have := interior.mp v.site
      simp [hp,ex,ey] at this
      omega
  exact u.west_not_last h.test

theorem Step.not_first (h : Step u v) : v.pos.2 ≠ 1 := by
  have hu := interior.mp u.site
  have hx := interior.mp u.link.up.1
  have hy := interior.mp u.link.down.1
  rcases h with h|h
  · have hn (hb : backFlat v.hi (v.pos+ex)) : v.pos.2 ≠ 1 := by
      have hd : v.pos+ex-ey ∈ Moves.box n := by
        have := interior.mp v.site
        simp only [in_box,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,ex,ey]
        omega
      have := limits v.hi hd
      have := limits v.lo (Moves.subset v.site)
      have := hb.2.trans (v.front.1.trans v.raised)
      simp only [Prod.snd_add,Prod.snd_sub,ex,ey] at *
      omega
    cases h with
    | contact _ _ _ _ _ hb | pair _ _ _ _ _ _ hb => exact hn hb
    | corner _ _ _ _ _ _ hp =>
      rw [hp]
      simp only [Prod.snd_add,Prod.snd_sub,ex,ey]
      omega
  cases h with
  | contact _ _ _ _ hp | pair _ _ _ _ _ hp | corner _ _ _ _ _ _ hp =>
    rw [hp]
    simp only [Prod.snd_add,Prod.snd_sub,ex,ey]
    omega
end

section
/-! The rank increment is assigned before omitting moves that encounter pins. -/

open Moves Contour

variable {n : ℕ} {u v : FlatSlot n}

def rank (u : FlatSlot n) : ℤ := u.pos.2 - u.pos.1

def gain (u : FlatSlot n) : ℤ :=
  if u.pos.1 = 1 then 1
  else if frontFlat u.lo (u.pos-ex) then
    if backFlat u.lo (u.pos-ex) then
      if u.start.2 < u.finish.2 then 1 + (u.finish.2 - u.pos.2) else 2
    else 1 - (u.pos.2 - u.start.2)
  else
    if frontFlat u.hi (u.pos+ey) then
      if u.start.1 < u.finish.1 then 1 + (u.pos.1 - u.start.1) else 2
    else 1 - (u.finish.1 - u.pos.1)

def post (u : FlatSlot n) : ℤ := u.rank + u.gain

theorem Step.rank_sub (h : Step u v) : v.rank - u.rank = u.gain := by
  have hn := h.not_last
  rw [rank,rank,gain,ite_eq_right hn]
  rcases h with h|h
  · have hr := u.south_row h.test
    rw [ite_eq_left h.test]
    cases h with
    | contact _ hb _ _ hp =>
      rw [ite_eq_right hb,hp]
      simp [ex,hr]
      omega
    | pair _ hb hl _ _ hp =>
      rw [ite_eq_left hb,ite_eq_left hl,hp]
      have := u.axis.resolve_right hl.ne
      simp [ex]
      omega
    | corner _ hb hl _ _ _ hp =>
      rw [ite_eq_left hb,ite_eq_right (not_lt.mpr hl.ge),hp]
      simp [ex,ey]
      omega
  · have hc := u.west_column h.test
    rw [ite_eq_right (fun hf => u.source_test.mp hf h.test)]
    cases h with
    | contact _ hf _ _ hp =>
      rw [ite_eq_right hf,hp]
      simp [ey,hc]
      omega
    | pair _ hf hl _ _ hp =>
      rw [ite_eq_left hf,ite_eq_left hl,hp]
      have := u.axis.resolve_left hl.ne
      simp [ey]
      omega
    | corner _ hf hl _ _ _ hp =>
      rw [ite_eq_left hf,ite_eq_right (not_lt.mpr hl.ge),hp]
      simp [ex,ey]
      omega

theorem Step.post_eq (h : Step u v) : u.post = v.rank := by
  rw [post,← h.rank_sub]
  omega

theorem rank_bound (u : FlatSlot n) : |u.rank| ≤ (n : ℤ) := by
  have := interior.mp u.site
  rw [rank,abs_le]
  omega

theorem post_bound (u : FlatSlot n) : |u.post| ≤ (n : ℤ) := by
  by_cases h : u.pos.1 = 1
  · have := interior.mp u.site
    rw [post,gain,ite_eq_left h,rank,abs_le]
    omega
  obtain ⟨v,hv⟩ := u.step_exists h
  rw [hv.post_eq]
  exact v.rank_bound
end

end AlternatingHeight.Heat.FlatSlot
