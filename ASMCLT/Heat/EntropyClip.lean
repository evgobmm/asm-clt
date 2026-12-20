module

public import ASMCLT.Heat.Period
public import ASMLimitShape.FrameCounting

@[expose] public section

noncomputable section
/-! Embed a square with arbitrary trace in a domain-wall board. Project
each exterior point to the nearest point of the square, so the exterior
depends only on the trace. Trim to the domain-wall bounds afterwards. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Embed

open Moves Contour

abbrev Tile (r : ℕ) := ASM.Paper.Surface.Patch r r

def size (r : ℕ) := 8 * (r + 1)

def corner (r : ℕ) : Lattice := (4 * (r + 1 : ℤ), 4 * (r + 1 : ℤ))

def base (r : ℕ) : ℤ := 2 * (r + 1 : ℤ)

def region (r : ℕ) (a : Lattice) := (sites r).image (a + ·)

def free (r : ℕ) := region r (corner r)

variable {n r : ℕ} {a p : Lattice} {T U : Tile r}

theorem box_iff : p ∈ Moves.box r ↔ p ∈ latticeBox r r := Finset.mem_Icc

theorem boundary_iff : p ∈ latticeBoundary r r ↔ p ∈ Moves.box r ∧ p ∉ sites r := by
  simp only [latticeBoundary, Set.mem_ofPred_eq, ← box_iff, in_box, interior]
  omega

theorem mem_region : p ∈ region r a ↔ p - a ∈ sites r := by
  simp only [region, mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  exact fun h => ⟨p-a,h,add_sub_cancel _ _⟩

@[simp] theorem add_mem_region : a + p ∈ region r a ↔ p ∈ sites r := by
  rw [mem_region, add_sub_cancel_left]

@[simp] theorem add_mem_free : corner r + p ∈ free r ↔ p ∈ sites r :=
  add_mem_region

theorem inside (hp : p ∈ Moves.box r) : corner r + p ∈ sites (size r) := by
  have := in_box.mp hp
  simp only [interior, corner, size, Prod.fst_add, Prod.snd_add]
  omega

theorem free_subset (r : ℕ) : free r ⊆ sites (size r) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact inside (Moves.subset hq)

def project (r : ℕ) (p : Lattice) : Lattice :=
  (min (r:ℤ) (max 0 p.1), min (r:ℤ) (max 0 p.2))

theorem project_mem (r : ℕ) (p : Lattice) : project r p ∈ latticeBox r r := by
  simp only [box_membership, project]
  omega

theorem project_eq (hp : p ∈ Moves.box r) : project r p = p := by
  have := in_box.mp hp
  ext <;> simp only [project] <;> omega

theorem project_boundary (hp : p ∉ sites r) : project r p ∈ latticeBoundary r r := by
  refine ⟨project_mem r p, ?_⟩
  rw [interior] at hp
  simp only [project]
  omega

theorem project_cost (r : ℕ) (p q : Lattice) :
    distanceCost (project r p) (project r q) ≤ distanceCost p q := by
  have h (x y : ℤ) :
      max (min (r:ℤ) (max 0 x) - min (r:ℤ) (max 0 y)) 0 ≤ max (x-y) 0 := by omega
  exact add_le_add (h _ _) (h _ _)

def extend (T : Tile r) (p : Lattice) := base r + T.valAt (project r (p - corner r))

theorem extend_valid (T : Tile r) : compatible Set.univ (extend T) := by
  intro p _ q _
  have h := T.compat _ (project_mem r (p - corner r)) _ (project_mem r (q - corner r))
  have e := project_cost r (p - corner r) (q - corner r)
  rw [cost_sub_offset] at e
  unfold extend
  omega

theorem realize_table (n : ℕ) (g : Lattice → ℤ) (hg : compatible Set.univ g) :
    ∃ M : ASM n, ∀ p ∈ Moves.box n, table M p = Contour.trim n p (g p) := by
  obtain ⟨M,hM⟩ := Contour.realize n g hg
  refine ⟨M, fun p hp => ?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := in_box.mp hp
  simpa only [H, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, Prod.mk.eta] using
    hM p.1.toNat (by omega) p.2.toNat (by omega)

def board (T : Tile r) : ASM (size r) :=
  (realize_table _ _ (extend_valid T)).choose

theorem board_table (T : Tile r) (hp : p ∈ Moves.box (size r)) :
    table (board T) p = Contour.trim (size r) p (extend T p) :=
  (realize_table _ _ (extend_valid T)).choose_spec p hp

theorem board_read (T : Tile r) (hp : p ∈ Moves.box r) :
    table (board T) (corner r + p) = base r + T.valAt p := by
  rw [board_table _ (Moves.subset (inside hp)), extend, add_sub_cancel_left, project_eq hp]
  have h := normalized_range T.compat (box_iff.mp hp)
  rw [T.origin] at h
  have := in_box.mp hp
  simp only [Contour.trim, size, corner, base, Prod.fst_add, Prod.snd_add]
  omega

theorem fixed_iff : Fixed (free r) (board T) (board U) ↔
    Set.EqOn T.valAt U.valAt (latticeBoundary r r) := by
  constructor
  · intro h p hp
    obtain ⟨hb,ho⟩ := boundary_iff.mp hp
    have e := h _ (Moves.subset (inside hb)) (mt add_mem_free.mp ho)
    rw [board_read T hb, board_read U hb] at e
    exact add_left_cancel e
  intro h p hp ho
  rw [board_table T hp, board_table U hp, extend, extend,
    h (project_boundary (mt mem_region.mpr ho))]

abbrev Fill (T : Tile r) := Board (free r) (board T)

def fill (T : Tile r) (C : boundaryClass T) : Fill T :=
  ⟨board C.val, fixed_iff.mpr C.property.symm⟩

theorem fill_read (T : Tile r) (C : boundaryClass T) (hp : p ∈ Moves.box r) :
    table (fill T C).val (corner r + p) = base r + C.val.valAt p :=
  board_read _ hp

/-- Read a square of an arbitrary board relative to its lower corner. -/
def restrict (r : ℕ) (a : Lattice) (M : ASM n) : Tile r :=
  toPatch (fun p => table M (a + p)) fun p _ q _ => by
    simpa only [cost_translate] using valid_table M (a+p) (Set.mem_univ _) (a+q) (Set.mem_univ _)

theorem restrict_read (M : ASM n) (a : Lattice) (hp : p ∈ Moves.box r) :
    (restrict r a M).valAt p = table M (a+p) - table M a := by
  unfold restrict
  erw [toPatch_read _ (box_iff.mp hp)]
  simp [show ((0,0) : Lattice) = 0 from rfl]

theorem at_corner (x : Fill T) : table x.val (corner r) = base r := by
  have e := board_read T (box_iff.mpr (box_origin r r))
  rw [T.origin, add_zero, show ((0,0) : Lattice) = 0 from rfl, add_zero] at e
  have hb := inside (box_iff.mpr (box_origin r r))
  rw [show ((0,0) : Lattice) = 0 from rfl, add_zero] at hb
  rw [← x.fixed _ (Moves.subset hb) (by simp [free, mem_region, interior])]
  exact e

theorem restrict_fill (x : Fill T) (hp : p ∈ Moves.box r) :
    (restrict r (corner r) x.val).valAt p = table x.val (corner r + p) - base r := by
  rw [restrict_read _ _ hp, at_corner x]

def trace (x : Fill T) : boundaryClass T :=
  ⟨restrict r (corner r) x.val, by
    intro p hp
    obtain ⟨hb,ho⟩ := boundary_iff.mp hp
    rw [restrict_fill x hb, ← x.fixed _ (Moves.subset (inside hb)) (mt add_mem_free.mp ho),
      board_read T hb, add_sub_cancel_left]⟩

theorem trace_read (x : Fill T) (hp : p ∈ Moves.box r) :
    table x.val (corner r + p) = base r + (trace x).val.valAt p := by
  rw [trace, restrict_fill x hp, add_sub_cancel]

/-- Uniform fillings of an arbitrary trace are precisely the completions
of the corresponding pinned board. -/
def equiv (T : Tile r) : Fill T ≃ boundaryClass T where
  toFun := trace
  invFun := fill T
  left_inv x := by
    apply Board.eq_of_table
    intro p hp
    by_cases ho : p ∈ free r
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp ho
      rw [fill_read _ _ (Moves.subset hq), ← trace_read x (Moves.subset hq)]
    exact ((fill T (trace x)).fixed p hp ho).symm.trans (x.fixed p hp ho)
  right_inv C := by
    apply Subtype.ext
    apply ASM.Paper.Surface.Patch.ext_val
    intro p hp
    have h := box_iff.mpr hp
    have e := trace_read (fill T C) h
    rw [fill_read _ _ h] at e
    exact (add_left_cancel e).symm

theorem uniform (T : Tile r) (f : boundaryClass T → ℝ) :
    (𝔼 x : Fill T, f (trace x)) = 𝔼 C, f C :=
  Fintype.expect_equiv (equiv T) _ _ (fun _ => rfl)

/-- Relative normalization also permits a nonzero value at the origin. -/
def tile (r : ℕ) (f : Lattice → ℤ) (hf : compatible Set.univ f) : Tile r :=
  toPatch f (compatible_restrict hf (Set.subset_univ _))

theorem tile_read {f : Lattice → ℤ} (hf : compatible Set.univ f) (hp : p ∈ Moves.box r) :
    (tile r f hf).valAt p = f p - f 0 := by
  rw [tile, toPatch_read _ (box_iff.mp hp)]
  rfl

def embed (r : ℕ) (f : Lattice → ℤ) (hf : compatible Set.univ f) := board (tile r f hf)

theorem embed_read {f : Lattice → ℤ} (hf : compatible Set.univ f) (hz : f 0 = 0)
    (hp : p ∈ Moves.box r) :
    table (embed r f hf) (corner r + p) = base r + f p := by
  rw [embed, board_read _ hp, tile_read _ hp, hz, sub_zero]

theorem period_read {N : ℕ} {k : Lattice} (u : Period N k) (hp : p ∈ Moves.box r) :
    table (embed r u.H u.valid) (corner r + p) = base r + u.H p :=
  embed_read u.valid u.zero hp

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Glue a new filling into every translate of a periodic window at once,
preserving windings and the anchor. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves Contour

variable {N r : ℕ} {k p : Lattice}

def window (N r : ℕ) (i : Lattice) : Frame := ⟨N • i, r, r⟩

def exterior (N r : ℕ) := {p : Lattice | ∀ i, p ∉ (window N r i).core}

abbrev Fiber (r : ℕ) (u : Period N k) :=
  {v : Period N k // Set.EqOn v.H u.H (exterior N r)}

def sample (r : ℕ) (u : Period N k) : Tile r := tile r u.H u.valid

theorem sample_read (u : Period N k) (hp : p ∈ Moves.box r) :
    (sample r u).valAt p = u.H p := by
  rw [sample, tile_read _ hp, u.zero, sub_zero]

private theorem cell_unique (hr : r ≤ N) {i j p : ℤ}
    (hi : N * i < p) (hi' : p < N * i + r)
    (hj : N * j ≤ p) (hj' : p ≤ N * j + r) : i = j := by
  have hn : (0:ℤ) ≤ N := by omega
  apply le_antisymm
  · by_contra! h
    have := mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) hn
    rw [mul_add, mul_one] at this
    omega
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hn
  rw [mul_add, mul_one] at this
  omega

theorem separated (hr : r ≤ N) : separatedFrames (window N r) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  rw [Frame.mem_carrier] at hj
  rcases hi with ⟨h₁,h₂,h₃,h₄⟩
  simp [window] at h₁ h₂ h₃ h₄ hj
  exact hij (Prod.ext (cell_unique hr h₁ h₂ hj.1 hj.2.1)
    (cell_unique hr h₃ h₄ hj.2.2.1 hj.2.2.2))

theorem exterior_of_boundary (hr : r ≤ N) (hp : p ∈ latticeBoundary r r) :
    p ∈ exterior N r := by
  intro i hi
  by_cases e : i = 0
  · subst i
    have hb : p ∈ (window N r 0).edge := by
      change p - N • (0:Lattice) ∈ latticeBoundary r r
      simpa using hp
    exact (Frame.mem_edge.mp hb).2 hi
  apply Set.disjoint_left.mp (separated hr _ _ e) hi
  change p - N • (0:Lattice) ∈ latticeBox r r
  simpa using hp.1

theorem exterior_shift (hp : p ∈ exterior N r) (q : Lattice) : p + N • q ∈ exterior N r := by
  intro i hi
  apply hp (i-q)
  simp only [Frame.core, Set.mem_ofPred_eq, window, smul_sub, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add] at hi ⊢
  omega

def periodicTrace (hr : r ≤ N) (u : Period N k) (v : Fiber r u) :
    boundaryClass (sample r u) :=
  ⟨sample r v.val, by
    intro p hp
    have hb := (boundary_iff.mp hp).1
    rw [sample_read _ hb, sample_read _ hb, v.property (exterior_of_boundary hr hp)]⟩

theorem periodicTrace_inj (hr : r ≤ N) (u : Period N k) :
    Function.Injective (periodicTrace hr u) := by
  intro v w h
  apply Subtype.ext
  apply Period.ext
  funext p
  by_cases he : p ∈ exterior N r
  · exact (v.property he).trans (w.property he).symm
  change ¬ ∀ i, p ∉ (window N r i).core at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hp : p - N • i ∈ latticeBox r r := (window N r i).core_subset hi
  have e : (sample r v.val).valAt (p-N • i) = (sample r w.val).valAt (p-N • i) :=
    congrArg (fun C : boundaryClass (sample r u) => C.val.valAt (p-N • i)) h
  rw [sample_read _ (box_iff.mpr hp), sample_read _ (box_iff.mpr hp)] at e
  have ev := v.val.wind (p-N • i) i
  have ew := w.val.wind (p-N • i) i
  rw [sub_add_cancel, e] at ev
  rw [sub_add_cancel] at ew
  exact ev.trans ew.symm

theorem periodicTrace_surj (hr : r ≤ N) (u : Period N k) :
    Function.Surjective (periodicTrace hr u) := by
  intro C
  let g (i p : Lattice) := dotZ k i + C.val.valAt (p - N • i)
  have hg (i : Lattice) : compatible (window N r i).carrier (g i) := by
    intro p hp q hq
    have e := C.val.compat (p-N • i) hp (q-N • i) hq
    rw [cost_sub_offset] at e
    unfold g
    omega
  have he (i : Lattice) : Set.EqOn (g i) u.H (window N r i).edge := by
    intro p hp
    have hb : p - N • i ∈ latticeBoundary r r := hp
    unfold g
    rw [C.property hb, sample_read _ (box_iff.mpr hb.1), add_comm, ← u.wind, sub_add_cancel]
  obtain ⟨F,hF,hi,ho⟩ := frame_glue (separated hr) u.valid hg he
  have hz : F 0 = 0 :=
    (ho 0 (exterior_of_boundary hr (show (0,0) ∈ latticeBoundary r r from
      ⟨box_origin .., Or.inl rfl⟩))).trans u.zero
  have hw (p q : Lattice) : F (p + N • q) = F p + dotZ k q := by
    by_cases hx : p ∈ exterior N r
    · rw [ho p hx, ho _ (exterior_shift hx q), u.wind]
    change ¬ ∀ i, p ∉ (window N r i).core at hx
    push Not at hx
    obtain ⟨i,hp⟩ := hx
    have hb := (window N r i).core_subset hp
    have e : p + N • q - N • (i+q) = p - N • i := by rw [smul_add]; abel
    have hb' : p + N • q ∈ (window N r (i+q)).carrier := by
      change p + N • q - N • (i+q) ∈ latticeBox r r
      rw [e]
      exact hb
    rw [hi i hb, hi (i+q) hb']
    simp only [g, e, dotZ, Prod.fst_add, Prod.snd_add]
    ring
  let v : Fiber r u := ⟨⟨F,hz,hF,hw⟩, fun p hp => ho p hp⟩
  refine ⟨v, Subtype.ext (ASM.Paper.Surface.Patch.ext_val ?_)⟩
  intro p hp
  change (sample r v.val).valAt p = _
  rw [sample_read _ (box_iff.mpr hp)]
  change F p = _
  have hb : p ∈ (window N r 0).carrier := by
    change p - N • (0:Lattice) ∈ latticeBox r r
    simpa using hp
  rw [hi 0 hb]
  simp [g, dotZ]

def periodicEquiv (hr : r ≤ N) (u : Period N k) :
    Fiber r u ≃ boundaryClass (sample r u) :=
  Equiv.ofBijective (periodicTrace hr u) ⟨periodicTrace_inj hr u, periodicTrace_surj hr u⟩

theorem periodic_uniform [NeZero N] (hr : r ≤ N) (u : Period N k)
    (f : boundaryClass (sample r u) → ℝ) :
    (𝔼 v : Fiber r u, f (periodicTrace hr u v)) = 𝔼 C, f C :=
  Fintype.expect_equiv (periodicEquiv hr u) _ _ (fun _ => rfl)

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Restrict the uniform completions of a square in any domain-wall board.
The resulting law depends only on the trace and can be transported to
the canonical embedded board. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Embed

open Moves Contour

variable {n r : ℕ} {a p : Lattice} {W : ASM n}

def Fits (n r : ℕ) (a : Lattice) : Prop :=
  ∀ p ∈ Moves.box r, a + p ∈ Moves.box n

theorem fits_iff : Fits n r a ↔
    0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1 + r ≤ n ∧ a.2 + r ≤ n := by
  constructor
  · intro h
    have h₀ := in_box.mp (h _ (box_iff.mpr (box_origin ..)))
    have h₁ := in_box.mp (h ((r:ℤ),r) (in_box.mpr (by simp)))
    simp only [Prod.fst_add, Prod.snd_add] at h₀ h₁
    omega
  intro h p hp
  have := in_box.mp hp
  simp only [in_box, Prod.fst_add, Prod.snd_add]
  omega

theorem Fits.region_subset (h : Fits n r a) : region r a ⊆ sites n := by
  intro q hq
  have := fits_iff.mp h
  have := interior.mp (mem_region.mp hq)
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  rw [interior]
  omega

theorem Fits.corner_mem (h : Fits n r a) : a ∈ Moves.box n := by
  rw [in_box]
  have := fits_iff.mp h
  omega

/-- Exact recovery since agreement on the four corners forces every
domain-wall inequality. -/
theorem realize_exact (W : ASM n) {g : Lattice → ℤ} (hg : compatible Set.univ g)
    (ho : ∀ p ∈ Moves.box n, p ∉ sites n → g p = table W p) :
    ∃ M : ASM n, ∀ p ∈ Moves.box n, table M p = g p := by
  obtain ⟨M,hM⟩ := realize_table n g hg
  refine ⟨M, fun p hp => ?_⟩
  have h (x : Lattice) (hx : x ∈ Moves.box n) (hi : x ∉ sites n) :
      table W x ≤ g p + distanceCost x p ∧ g p ≤ table W x + distanceCost p x := by
    rw [← ho x hx hi]
    exact ⟨hg x trivial p trivial, hg p trivial x trivial⟩
  have h₀ := h (0,0) (in_box.mpr (by simp)) (by simp [interior])
  have h₁ := h ((n:ℤ),0) (in_box.mpr (by simp)) (by simp [interior])
  have h₂ := h (0,n) (in_box.mpr (by simp)) (by simp [interior])
  have h₃ := h ((n:ℤ),n) (in_box.mpr (by simp)) (by simp [interior])
  have e₀ := wall W (Nat.zero_le n)
  have e₁ := wall W (Nat.le_refl n)
  simp only [H, Nat.cast_zero] at e₀ e₁
  simp only [distanceCost] at h₀ h₁ h₂ h₃
  rw [hM p hp, Contour.trim]
  have := in_box.mp hp
  omega

theorem Fits.fixed_corner (h : Fits n r a) (x : Board (region r a) W) :
    table x.val a = table W a :=
  (x.fixed a h.corner_mem (by simp [mem_region, interior])).symm

def Fits.read (h : Fits n r a) (x : Board (region r a) W) :
    boundaryClass (restrict r a W) :=
  ⟨restrict r a x.val, by
    intro q hq
    obtain ⟨hb,ho⟩ := boundary_iff.mp hq
    rw [restrict_read _ _ hb, restrict_read _ _ hb, h.fixed_corner x,
      ← x.fixed _ (h q hb) (mt add_mem_region.mp ho)]⟩

theorem Fits.read_at (h : Fits n r a) (x : Board (region r a) W) (hp : p ∈ Moves.box r) :
    table x.val (a+p) = table W a + (h.read x).val.valAt p := by
  rw [Fits.read, restrict_read _ _ hp, h.fixed_corner x, add_sub_cancel]

theorem Fits.read_inj (h : Fits n r a) (W : ASM n) :
    Function.Injective (h.read (W := W)) := by
  intro x y he
  apply Board.eq_of_table
  intro q hq
  by_cases ho : q ∈ region r a
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp ho
    rw [h.read_at x (Moves.subset hp), h.read_at y (Moves.subset hp), he]
  exact (x.fixed q hq ho).symm.trans (y.fixed q hq ho)

theorem Fits.read_surj (h : Fits n r a) (W : ASM n) :
    Function.Surjective (h.read (W := W)) := by
  intro C
  let R : Frame := ⟨a,r,r⟩
  let g (p : Lattice) := table W a + C.val.valAt (p-a)
  have hg : compatible R.carrier g := by
    intro p hp q hq
    have t := C.val.compat (p-a) hp (q-a) hq
    rw [cost_sub_offset] at t
    unfold g
    omega
  have he : Set.EqOn g (table W) R.edge := by
    intro p hp
    have hb : p-a ∈ latticeBoundary r r := hp
    unfold g
    rw [C.property hb, restrict_read _ _ (box_iff.mpr hb.1),
      add_sub_cancel, add_sub_cancel]
  obtain ⟨F,hF,hi,ho⟩ := frame_glue (R := fun _ : Unit => R)
    (fun i j h => False.elim (h (Subsingleton.elim i j))) (valid_table W)
    (g := fun _ => g) (fun _ => hg) (fun _ => he)
  have hout (p : Lattice) (hp : p ∉ region r a) : F p = table W p := by
    apply ho
    intro i hi
    apply hp
    rw [mem_region, Moves.interior]
    rcases hi with ⟨h₁,h₂,h₃,h₄⟩
    simp only [R, Prod.fst_sub, Prod.snd_sub] at *
    omega
  obtain ⟨M,hM⟩ := realize_exact W hF fun p _ hp => hout p (mt (h.region_subset ·) hp)
  let x : Board (region r a) W :=
    ⟨M, fun p hp hn => ((hM p hp).trans (hout p hn)).symm⟩
  refine ⟨x, Subtype.ext (ASM.Paper.Surface.Patch.ext_val ?_)⟩
  intro p hp
  have h₁ : a + p ∈ R.carrier := R.shift_mem hp
  have h₂ := h.read_at x (box_iff.mpr hp)
  have h₃ : table x.val (a+p) = F (a+p) := hM _ (h p (box_iff.mpr hp))
  rw [h₃, hi () h₁] at h₂
  simp only [g, add_sub_cancel_left] at h₂
  exact (add_left_cancel h₂).symm

def Fits.equiv (h : Fits n r a) (W : ASM n) :
    Board (region r a) W ≃ boundaryClass (restrict r a W) :=
  Equiv.ofBijective h.read ⟨h.read_inj W, h.read_surj W⟩

def Fits.canonical (h : Fits n r a) (W : ASM n) :
    Board (region r a) W ≃ Fill (restrict r a W) :=
  (h.equiv W).trans (Embed.equiv _).symm

theorem Fits.canonical_read (h : Fits n r a) (x : Board (region r a) W) (hp : p ∈ Moves.box r) :
    table (h.canonical W x).val (corner r + p) - base r = table x.val (a+p) - table W a := by
  change table (fill _ (h.read x)).val _ - _ = _
  rw [fill_read _ _ hp, h.read_at x hp, add_sub_cancel_left, add_sub_cancel_left]

theorem Fits.uniform (h : Fits n r a) (W : ASM n) (f : boundaryClass (restrict r a W) → ℝ) :
    (𝔼 x : Board (region r a) W, f (h.read x)) = 𝔼 C, f C :=
  Fintype.expect_equiv (h.equiv W) _ _ (fun _ => rfl)

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Sampling conditional fillings preserves both ambient uniform laws. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves Contour

theorem resample {Ω : Type} [Fintype Ω] {R : Ω → Ω → Prop} (h : Equivalence R) (f : Ω → ℝ) :
    (𝔼 x, 𝔼 y : {y // R y x}, f y.val) = 𝔼 x, f x := by
  let C (x : Ω) := {y // R y x}
  let swap : Equiv.Perm (Σ x, C x) :=
    ⟨fun p => ⟨p.2.val,p.1,h.symm p.2.property⟩,
     fun p => ⟨p.2.val,p.1,h.symm p.2.property⟩,fun _ => rfl, fun _ => rfl⟩
  have card_eq (x y : Ω) (hy : R y x) : Fintype.card (C x) = Fintype.card (C y) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun z =>
      ⟨fun hz => h.trans hz (h.symm hy), fun hz => h.trans hz hy⟩)
  let F (p : Σ x, C x) := f p.1 / Fintype.card (C p.1)
  have he := Equiv.sum_comp swap F
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at he
  simp only [Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    _ = (∑ x, ∑ y : C x, F (swap ⟨x,y⟩)) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      change f y.val * _ = f y.val / Fintype.card (C y.val)
      rw [← card_eq x _ y.property, div_eq_mul_inv]
    _ = _ := by
      rw [he]
      refine sum_congr rfl fun x _ => ?_
      have : Nonempty (C x) := ⟨⟨x,h.refl x⟩⟩
      change (∑ _y : C x, f x / Fintype.card (C x)) = f x
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (show (Fintype.card (C x) : ℝ) ≠ 0 by positivity)

/-- Sample a torus exterior then resample the whole square, on its
canonical board. Observables may use any sites of the square. -/
theorem sample_uniform {N r : ℕ} {k : Lattice} [NeZero N] (hr : r ≤ N)
    (f : Tile r → ℝ) :
    (𝔼 u : Period N k, 𝔼 x : Fill (sample r u), f (trace x).val) =
    𝔼 u : Period N k, f (sample r u) := by
  have h : Equivalence (fun v u : Period N k => Set.EqOn v.H u.H (exterior N r)) :=
    ⟨fun _ _ _ => rfl, fun h => h.symm, fun h g => h.trans g⟩
  rw [← resample h (fun u => f (sample r u))]
  refine expect_congr rfl fun u _ => ?_
  rw [Embed.uniform (sample r u) (fun C => f C.val), ← periodic_uniform hr u (fun C => f C.val)]
  rfl

theorem board_uniform {n : ℕ} (S : Finset Lattice) (f : ASM n → ℝ) :
    (𝔼 W : ASM n, 𝔼 x : Board S W, f x.val) = 𝔼 M, f M := by
  have h : Equivalence (fun M W : ASM n => Fixed S W M) :=
    ⟨Fixed.refl S, fun h => h.symm, fun h g => g.trans h⟩
  rw [← resample h f]
  refine expect_congr rfl fun W _ => ?_
  let e : Board S W ≃ {M // Fixed S W M} :=
    ⟨fun x => ⟨x.val,x.fixed⟩, fun M => ⟨M.val,M.property⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Clip a filling to the four upper and lower cones of a new trace.
The excess over a single side bound decreases along each inward normal. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Entropy
open Embed

variable {n d : ℕ} {p q : Lattice}

def logCount (T : Tile n) := Real.log (classCount T)

abbrev Side := Bool × Bool

def face (n : ℕ) (s : Side) (p : Lattice) : Lattice :=
  let h : ℤ := if s.2 then n else 0
  if s.1 then (h,p.2) else (p.1,h)

def line (n : ℕ) (s : Side) (j i : Fin (n+1)) : Lattice :=
  let h : ℤ := if s.2 then (n:ℤ) - i else i
  if s.1 then (h,j) else (j,h)

theorem face_mem (s : Side) (hp : p ∈ latticeBox n n) :
    face n s p ∈ latticeBoundary n n := by
  have := Moves.in_box.mp (box_iff.mpr hp)
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> simp [latticeBoundary,face,box_membership] <;> omega

theorem on_face (hp : p ∈ latticeBoundary n n) : ∃ s, face n s p = p := by
  obtain ⟨x,y⟩ := p
  rcases hp.2 with h|h|h|h
  · exact ⟨(true,false),by simpa [face] using h.symm⟩
  · exact ⟨(true,true),by simpa [face] using h.symm⟩
  · exact ⟨(false,false),by simpa [face] using h.symm⟩
  · exact ⟨(false,true),by simpa [face] using h.symm⟩

theorem line_mem (s : Side) (j i : Fin (n+1)) : line n s j i ∈ latticeBox n n := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> simp [box_membership,line] <;> omega

theorem line_cover (s : Side) (hp : p ∈ latticeBox n n) : ∃ j i, line n s j i = p := by
  have := Moves.in_box.mp (box_iff.mpr hp)
  let a : Fin (n+1) := ⟨p.1.toNat,by omega⟩
  let b : Fin (n+1) := ⟨p.2.toNat,by omega⟩
  let i : Fin (n+1) := ⟨((n:ℤ)-p.1).toNat,by omega⟩
  let j : Fin (n+1) := ⟨((n:ℤ)-p.2).toNat,by omega⟩
  obtain ⟨u,v⟩ := s
  cases u <;> cases v
  · exact ⟨a,b,Prod.ext (by simp [a,line]; omega) (by simp [b,line]; omega)⟩
  · exact ⟨a,j,Prod.ext (by simp [a,line]; omega) (by simp [j,line]; omega)⟩
  · exact ⟨b,a,Prod.ext (by simp [a,line]; omega) (by simp [b,line]; omega)⟩
  · exact ⟨b,i,Prod.ext (by simp [i,line]; omega) (by simp [b,line]; omega)⟩

def high (T : Tile n) (s : Side) (p : Lattice) :=
  T.valAt (face n s p) + distanceCost p (face n s p)

def low (T : Tile n) (s : Side) (p : Lattice) :=
  T.valAt (face n s p) - distanceCost (face n s p) p

theorem side_valid (T : Tile n) (s : Side) :
    compatible (latticeBox n n) (high T s) ∧ compatible (latticeBox n n) (low T s) := by
  constructor <;> intro p hp q hq
  all_goals
    have h := T.compat _ (face_mem s hp).1 _ (face_mem s hq).1
    obtain ⟨a,b⟩ := s
    cases a <;> cases b <;> simp [high,low,distanceCost,face] at h ⊢ <;> omega

def above (T : Tile n) (p : Lattice) := univ.inf' univ_nonempty (fun s => high T s p)
def below (T : Tile n) (p : Lattice) := univ.sup' univ_nonempty (fun s => low T s p)

theorem brackets (T : Tile n) (hp : p ∈ latticeBox n n) :
    below T p ≤ T.valAt p ∧ T.valAt p ≤ above T p := by
  constructor
  · exact sup'_le _ _ (fun s _ => sub_le_iff_le_add.mpr
      (T.compat _ (face_mem s hp).1 _ hp))
  exact le_inf' _ _ (fun s _ => T.compat _ hp _ (face_mem s hp).1)

theorem box_valid (T : Tile n) :
    compatible (latticeBox n n) (above T) ∧ compatible (latticeBox n n) (below T) := by
  constructor <;> intro p hp q hq
  · obtain ⟨s,hs,h⟩ := exists_mem_eq_inf' univ_nonempty (fun s => high T s q)
    change above T q = _ at h
    rw [h]
    exact (inf'_le (fun t => high T t p) hs).trans ((side_valid T s).1 p hp q hq)
  obtain ⟨s,hs,h⟩ := exists_mem_eq_sup' univ_nonempty (fun s => low T s p)
  change below T p = _ at h
  rw [h]
  exact ((side_valid T s).2 p hp q hq).trans (add_le_add_left (le_sup' (fun t => low T t q) hs) _)

def clamp (T X : Tile n) (p : Lattice) :=
  max (below T p) (min (above T p) (X.valAt p))

theorem clamp_valid (T X : Tile n) : compatible (latticeBox n n) (clamp T X) := by
  intro p hp q hq
  have := (box_valid T).1 p hp q hq
  have := (box_valid T).2 p hp q hq
  have := X.compat p hp q hq
  unfold clamp
  omega

theorem clamp_eq (T X : Tile n) (hp : p ∈ latticeBoundary n n) :
    clamp T X p = T.valAt p := by
  obtain ⟨s,hs⟩ := on_face hp
  have h : low T s p ≤ below T p := le_sup' (fun t => low T t p) (mem_univ s)
  rw [low,hs,cost_self,sub_zero] at h
  have g : above T p ≤ high T s p := inf'_le (fun t => high T t p) (mem_univ s)
  rw [high,hs,cost_self,add_zero] at g
  have := brackets T hp.1
  unfold clamp
  omega

def clipped (T X : Tile n) : boundaryClass T :=
  let A := toPatch (clamp T X) (clamp_valid T X)
  ⟨A,fun p hp => by
    simp only [A,toPatch_read _ hp.1,clamp_eq T X hp,
      clamp_eq T X (show (0,0) ∈ latticeBoundary n n from ⟨box_origin ..,Or.inl rfl⟩),
      T.origin,sub_zero]⟩

theorem clipped_read (T X : Tile n) (hp : p ∈ latticeBox n n) :
    (clipped T X).val.valAt p = clamp T X p := by
  change (toPatch _ (clamp_valid T X)).valAt p = _
  rw [toPatch_read _ hp,clamp_eq T X (show (0,0) ∈ latticeBoundary n n from
    ⟨box_origin ..,Or.inl rfl⟩),T.origin,sub_zero]

def loss (T X : Tile n) (s : Side) (b : Bool) (p : Lattice) :=
  if b then X.valAt p - high T s p else low T s p - X.valAt p

theorem loss_mono (T X : Tile n) (s : Side) (b : Bool) (j : Fin (n+1)) :
    Antitone (fun i => loss T X s b (line n s j i)) := by
  intro i k hik
  have h := X.compat _ (line_mem s j i) _ (line_mem s j k)
  have h' := X.compat _ (line_mem s j k) _ (line_mem s j i)
  obtain ⟨a,c⟩ := s
  cases a <;> cases c <;> cases b <;>
    simp [loss,high,low,line,face,distanceCost] at h h' ⊢ <;> omega

end AlternatingHeight.Heat.Entropy
