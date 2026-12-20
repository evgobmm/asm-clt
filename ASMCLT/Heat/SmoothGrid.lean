module

public import ASMCLT.Heat.EntropyClip
public import ASMCLT.Heat.ConcentrateMax

@[expose] public section

noncomputable section
/-! Each side, sign, normal line and integer threshold costs just one
position on that line. This records the entire clipping correction. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Entropy
open Embed

variable {n d : ℕ} {p : Lattice} {T X Y : Tile n}

abbrev Code (n d : ℕ) := Side → Bool → Fin (n+1) → Fin d → Fin (n+2)

def code (d : ℕ) (T X : Tile n) : Code n d := fun s b j h =>
  ⟨univ.sup (fun i : Fin (n+1) =>
    if (h.val:ℤ) < loss T X s b (line n s j i) then i.val + 1 else 0),by
    apply Nat.lt_succ_of_le
    apply Finset.sup_le
    intro i _
    split <;> omega⟩

theorem decode (T X : Tile n) (s : Side) (b : Bool) (j i : Fin (n+1)) (h : Fin d) :
    (h.val:ℤ) < loss T X s b (line n s j i) ↔ i.val < (code d T X s b j h).val := by
  simp only [code,Finset.lt_sup_iff]
  constructor
  · intro he
    exact ⟨i,mem_univ _,by rw [ite_eq_left he]; omega⟩
  rintro ⟨k,_,hk⟩
  split at hk
  · rename_i hu
    exact hu.trans_le (loss_mono T X s b j (show i ≤ k by omega))
  omega

theorem same_loss (hc : code d T X = code d T Y) (s : Side) (b : Bool)
    (hp : p ∈ latticeBox n n) (hd : loss T X s b p ≤ d) (hx : 0 < loss T X s b p) :
    loss T X s b p ≤ loss T Y s b p := by
  let h : Fin d := ⟨(loss T X s b p - 1).toNat,by omega⟩
  have he : (h.val:ℤ) = loss T X s b p - 1 := by unfold h; simp; omega
  obtain ⟨j,i,rfl⟩ := line_cover s hp
  have hn : (h.val:ℤ) < loss T X s b (line n s j i) := by omega
  rw [decode,hc,← decode] at hn
  omega

theorem loss_le (hx : ∀ z ∈ latticeBoundary n n, |X.valAt z - T.valAt z| ≤ d)
    (s : Side) (b : Bool) (hp : p ∈ latticeBox n n) : loss T X s b p ≤ d := by
  have h := abs_le.mp (hx _ (face_mem s hp))
  have h₁ := X.compat _ hp _ (face_mem s hp).1
  have h₂ := X.compat _ (face_mem s hp).1 _ hp
  cases b <;> simp only [loss,low,high,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem recover (hx : ∀ z ∈ latticeBoundary n n, |X.valAt z - T.valAt z| ≤ d)
    (hy : ∀ z ∈ latticeBoundary n n, |Y.valAt z - T.valAt z| ≤ d)
    (hc : code d T X = code d T Y) (he : clipped T X = clipped T Y) : X = Y := by
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have h := congrArg (fun u : boundaryClass T => u.val.valAt p) he
  change (clipped T X).val.valAt p = (clipped T Y).val.valAt p at h
  rw [clipped_read _ _ hp,clipped_read _ _ hp] at h
  have bound (A B : Tile n) (ha : ∀ z ∈ latticeBoundary n n, |A.valAt z - T.valAt z| ≤ d)
      (hk : code d T A = code d T B) :
      (A.valAt p > above T p → A.valAt p ≤ B.valAt p) ∧
      (A.valAt p < below T p → B.valAt p ≤ A.valAt p) := by
    constructor
    · obtain ⟨s,_,hs⟩ := exists_mem_eq_inf' univ_nonempty (fun s => high T s p)
      change above T p = high T s p at hs
      intro h
      have hn : 0 < loss T A s true p := sub_pos.mpr (hs ▸ h)
      exact sub_le_sub_iff_right _ |>.mp (same_loss hk s true hp (loss_le ha s true hp) hn)
    obtain ⟨s,_,hs⟩ := exists_mem_eq_sup' univ_nonempty (fun s => low T s p)
    change below T p = low T s p at hs
    intro h
    have hn : 0 < loss T A s false p := sub_pos.mpr (hs ▸ h)
    exact sub_le_sub_iff_left _ |>.mp (same_loss hk s false hp (loss_le ha s false hp) hn)
  have := bound X Y hx hc
  have := bound Y X hy hc.symm
  have := brackets T hp
  unfold clamp at h
  omega

theorem code_card (n d : ℕ) : Fintype.card (Code n d) = (n+2)^(8*(n+1)*d) := by
  simp only [Code,Side,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,
    ← pow_mul]
  congr 1
  ring

theorem count_le (hx : ∀ z ∈ latticeBoundary n n, |X.valAt z - T.valAt z| ≤ d) :
    classCount X ≤ classCount T * (n+2)^(8*(n+1)*d) := by
  let f (u : boundaryClass X) := (clipped T u.val,code d T u.val)
  have h (u : boundaryClass X) (z) (hz : z ∈ latticeBoundary n n) :
      |u.val.valAt z - T.valAt z| ≤ d := by rw [u.property hz]; exact hx z hz
  have hi : Function.Injective f := fun u v e =>
    Subtype.ext (recover (h u) (h v) (congrArg Prod.snd e) (congrArg Prod.fst e))
  simpa only [Fintype.card_prod,code_card,classCount] using Fintype.card_le_of_injective f hi

def price (n : ℕ) : ℝ := 8*(n+1:ℝ)*Real.log (n+2)

theorem price_nonneg (n : ℕ) : 0 ≤ price n :=
  mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0 ≤ (n:ℝ) by positivity]))

theorem compare_nat (h : ∀ z ∈ latticeBoundary n n, |X.valAt z - T.valAt z| ≤ d) :
    logCount X ≤ logCount T + price n * d := by
  have he := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (classCount_pos X))
    (Nat.cast_le.mpr (count_le h))
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast (classCount_pos T).ne')
    (by positivity),Nat.cast_pow,Real.log_pow] at he
  push_cast at he
  unfold logCount price
  linarith

theorem compare {a : ℝ} (h : ∀ z ∈ latticeBoundary n n, |(X.valAt z:ℝ) - T.valAt z| ≤ a) :
    logCount X ≤ logCount T + price n * a := by
  have ha := (abs_nonneg _).trans (h (0,0) ⟨box_origin ..,Or.inl rfl⟩)
  refine (compare_nat (d := ⌊a⌋₊) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.floor_le ha) (price_nonneg _)))
  intro z hz
  have hn : (|(X.valAt z-T.valAt z)|.toNat:ℝ) ≤ a := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (abs_nonneg _)]
    simpa using h z hz
  have := Nat.le_floor hn
  omega

theorem compare_abs {a : ℝ} (h : ∀ z ∈ latticeBoundary n n, |(X.valAt z:ℝ) - T.valAt z| ≤ a) :
    |logCount X - logCount T| ≤ price n * a := by
  have h' (z) (hz : z ∈ latticeBoundary n n) : |(T.valAt z:ℝ) - X.valAt z| ≤ a :=
    (abs_sub_comm ..).trans_le (h z hz)
  rw [abs_le]
  constructor <;> linarith only [compare h,compare h']

end AlternatingHeight.Heat.Entropy

end

noncomputable section
/-! Daykin's inequality for two boundary classes separated by one level. -/

open ASM.Paper.Surface Finset
open scoped Classical FinsetFamily
namespace AlternatingHeight.Heat.Entropy
open Embed
variable {n : ℕ} {p : Lattice}

def mix (b : Bool) (T U : Tile n) (p : Lattice) :=
  if b then max (T.valAt p + 1) (U.valAt p) - 1 else min (T.valAt p + 1) (U.valAt p)

theorem mix_valid (b : Bool) (T U : Tile n) :
    compatible (latticeBox n n) (mix b T U) := by
  intro p hp q hq
  have := T.compat p hp q hq
  have := U.compat p hp q hq
  unfold mix
  split <;> omega

def redistribute (b : Bool) (T U : Tile n) : Tile n := toPatch _ (mix_valid b T U)

theorem redistribute_read (b : Bool) (T U : Tile n) (hp : p ∈ latticeBox n n) :
    (redistribute b T U).valAt p = if b then max (T.valAt p + 1) (U.valAt p) - 1
      else min (T.valAt p + 1) (U.valAt p) := by
  rw [redistribute,toPatch_read _ hp]
  simp only [mix,T.origin,U.origin]
  split <;> omega

private def liftTile (t : ℤ) (X : Tile n) (p : ↥(latticeBox n n)) := X.valAt p + t

private def fillings (T : Tile n) (t : ℤ) :=
  univ.image (fun X : boundaryClass T => liftTile t X.val)

private theorem fillings_card (T : Tile n) (t : ℤ) : #(fillings T t) = classCount T := by
  rw [fillings,card_image_of_injective,card_univ]
  · rfl
  intro X Y h
  apply Subtype.ext
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  exact add_right_cancel (show X.val.valAt p + t = Y.val.valAt p + t from
    congrFun h ⟨p,hp⟩)

private theorem member (b : Bool) {T U : Tile n} (X : boundaryClass T) (Y : boundaryClass U) :
    liftTile (if b then 1 else 0) (redistribute b X.val Y.val) ∈
      fillings (redistribute b T U) (if b then 1 else 0) := by
  have he : Set.EqOn (redistribute b X.val Y.val).valAt
      (redistribute b T U).valAt (latticeBoundary n n) := by
    intro p hp
    rw [redistribute_read _ _ _ hp.1,redistribute_read _ _ _ hp.1,X.property hp,Y.property hp]
  exact mem_image.mpr ⟨⟨_,he⟩,mem_univ _,rfl⟩

theorem daykin (T U : Tile n) :
    classCount T * classCount U ≤ classCount (redistribute false T U) *
      classCount (redistribute true T U) := by
  have ht : fillings T 1 ⊼ fillings U 0 ⊆ fillings (redistribute false T U) 0 := by
    intro f hf
    obtain ⟨_,hx,_,hy,rfl⟩ := mem_infs.mp hf
    obtain ⟨X,_,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
    have he : liftTile 1 X.val ⊓ liftTile 0 Y.val =
        liftTile 0 (redistribute false X.val Y.val) := by
      funext p
      change min (X.val.valAt p + 1) (Y.val.valAt p + 0) =
        (redistribute false X.val Y.val).valAt p + 0
      simp [redistribute_read _ _ _ p.property]
    rw [he]
    exact member false X Y
  have hu : fillings T 1 ⊻ fillings U 0 ⊆ fillings (redistribute true T U) 1 := by
    intro f hf
    obtain ⟨_,hx,_,hy,rfl⟩ := mem_sups.mp hf
    obtain ⟨X,_,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
    have he : liftTile 1 X.val ⊔ liftTile 0 Y.val =
        liftTile 1 (redistribute true X.val Y.val) := by
      funext p
      change max (X.val.valAt p + 1) (Y.val.valAt p + 0) =
        (redistribute true X.val Y.val).valAt p + 1
      simp [redistribute_read _ _ _ p.property]
    rw [he]
    exact member true X Y
  have he := (le_card_infs_mul_card_sups (fillings T 1) (fillings U 0)).trans
    (Nat.mul_le_mul (card_le_card ht) (card_le_card hu))
  simpa only [fillings_card] using he

theorem improve (T U : Tile n) :
    logCount T + logCount U ≤ logCount (redistribute false T U) + logCount (redistribute true T U) := by
  have h (X : Tile n) : (0:ℝ) < classCount X := Nat.cast_pos.mpr (classCount_pos _)
  have g := Real.log_le_log (mul_pos (h T) (h U))
    (show (classCount T : ℝ) * classCount U ≤
      classCount (redistribute false T U) * (classCount (redistribute true T U):ℝ)
        by exact_mod_cast daykin T U)
  rwa [Real.log_mul (h T).ne' (h U).ne',Real.log_mul (h _).ne' (h _).ne'] at g

end AlternatingHeight.Heat.Entropy

end

noncomputable section
/-! Balance a finite list of traces without decreasing the product of
their filling counts. All values then differ by at most one at each site. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Entropy

open Embed
variable {n : ℕ} {ι : Type} [Fintype ι] {i j : ι} {p : Lattice}

private def step (X : ι → Tile n) (i j a : ι) :=
  if a = i then redistribute false (X i) (X j)
  else if a = j then redistribute true (X i) (X j) else X a

private theorem delta {G : Type} [AddCommGroup G] (X : ι → Tile n)
    (d : i ≠ j) (F : Tile n → G) :
    (∑ a, F (step X i j a)) - ∑ a, F (X a) =
      (F (redistribute false (X i) (X j)) + F (redistribute true (X i) (X j))) -
        (F (X i) + F (X j)) := by
  let f := fun b => F (redistribute b (X i) (X j))
  have e (a : ι) : F (step X i j a) - F (X a) =
      (if a = i then f false - F (X i) else 0) +
      (if a = j then f true - F (X j) else 0) := by
    by_cases h : a = i
    · simp [step,h,d,f]
    by_cases g : a = j
    · simp [step,g,d.symm,f]
    simp [step,g,h]
  rw [← sum_sub_distrib]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,f]
  abel

private def moment (T : Tile n) := ∑ z ∈ Moves.box n, T.valAt z ^ 2

private theorem drop (T U : Tile n) (hp : p ∈ latticeBox n n)
    (he : T.valAt p + 1 < U.valAt p) :
    moment (redistribute false T U) + moment (redistribute true T U) <
      moment T + moment U := by
  have e (z : Lattice) (hz : z ∈ Moves.box n) :
      (redistribute false T U).valAt z ^ 2 + (redistribute true T U).valAt z ^ 2 =
      T.valAt z ^ 2 + U.valAt z ^ 2 - 2 * max 0 (U.valAt z - T.valAt z - 1) := by
    simp only [redistribute_read _ _ _ (box_iff.mp hz),Bool.false_eq_true,ite_false,ite_true]
    rcases le_total (T.valAt z + 1) (U.valAt z) with h|h
    · rw [min_eq_left h,max_eq_right h,max_eq_right (by omega)]
      ring
    · rw [min_eq_right h,max_eq_left h,max_eq_left (by omega)]
      ring
  simp only [moment,←sum_add_distrib]
  apply sum_lt_sum
  · intro z hz
    rw [e z hz]
    omega
  · exact ⟨p,box_iff.mpr hp,by rw [e p (box_iff.mpr hp)]; omega⟩

structure Balanced (X Y : ι → Tile n) : Prop where
  total : ∀ z ∈ latticeBox n n, ∑ a, (X a).valAt z = ∑ a, (Y a).valAt z
  gain : (∑ a, logCount (X a)) ≤ ∑ a, logCount (Y a)
  width : ∀ z ∈ latticeBox n n, ∀ a b, (Y b).valAt z ≤ (Y a).valAt z + 1

theorem balance (X : ι → Tile n) : ∃ Y, Balanced X Y := by
  let C (Y : ι → Tile n) :=
    (∀ z ∈ latticeBox n n, ∑ a, (X a).valAt z = ∑ a, (Y a).valAt z) ∧
    (∑ a, logCount (X a)) ≤ ∑ a, logCount (Y a)
  have hn : (univ.filter C).Nonempty :=
    ⟨X,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl,le_rfl⟩⟩
  obtain ⟨Y,hY,h⟩ := exists_min_image _ (fun Y => ∑ a, moment (Y a)) hn
  obtain ⟨ht,hg⟩ := (mem_filter.mp hY).2
  refine ⟨Y,ht,hg,?_⟩
  intro p hp i j
  by_contra! he
  have hd : i ≠ j := by rintro rfl; omega
  have hs : C (step Y i j) := by
    constructor
    · intro z hz
      have e := delta Y hd (fun T => T.valAt z)
      simp only [redistribute_read _ _ _ hz,Bool.false_eq_true,ite_false,ite_true] at e
      rw [ht z hz]
      omega
    · have e := delta Y hd logCount
      linarith only [hg,e,improve (Y i) (Y j)]
  have h' := h _ (mem_filter.mpr ⟨mem_univ _,hs⟩)
  have e := delta Y hd moment
  have := drop (Y i) (Y j) hp he
  omega

variable [Nonempty ι]

theorem Balanced.near {X Y : ι → Tile n} (h : Balanced X Y) (i : ι)
    (hp : p ∈ latticeBox n n) :
    |((Y i).valAt p:ℝ) - 𝔼 j, ((X j).valAt p:ℝ)| ≤ 1 := by
  have e : (𝔼 j, ((X j).valAt p:ℝ)) = 𝔼 j, ((Y j).valAt p:ℝ) := by
    simp only [Fintype.expect_eq_sum_div_card,←Int.cast_sum,h.total p hp]
  rw [e,← Fintype.expect_const (ι := ι) ((Y i).valAt p:ℝ),←expect_sub_distrib]
  apply (abs_expect_le ..).trans
  apply expect_le univ_nonempty
  intro j _
  rw [abs_le]
  have ha := h.width p hp i j
  have hb := h.width p hp j i
  exact_mod_cast (show (-1:ℤ) ≤ (Y i).valAt p - (Y j).valAt p ∧
    (Y i).valAt p - (Y j).valAt p ≤ 1 by omega)

theorem average (X : ι → Tile n) (T : Tile n) {a : ℝ}
    (h : ∀ p ∈ latticeBoundary n n, |(𝔼 j, ((X j).valAt p:ℝ)) - T.valAt p| ≤ a) :
    (𝔼 i, logCount (X i)) ≤ logCount T + price n * (1+a) := by
  obtain ⟨Y,g⟩ := balance X
  have he : (𝔼 i, logCount (X i)) ≤ 𝔼 i, logCount (Y i) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right g.gain (by positivity)
  refine he.trans (expect_le univ_nonempty fun i _ => compare ?_)
  intro p hp
  exact (abs_sub_le _ _ _).trans (add_le_add (g.near i hp.1) (h p hp))

end AlternatingHeight.Heat.Entropy

end

noncomputable section
/-! Pack copies into large periodic approximations to a plane. Each copy has
the same entropy up to the trace comparison cost, uniformly in the slope. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Entropy
open Embed

variable {n m N : ℕ} {s t a : ℝ}

private def grid (n : ℕ) (i : Fin m × Fin m) : Frame :=
  window n n ((i.1.val:ℤ), (i.2.val:ℤ))

private theorem grid_sep (n m : ℕ) : separatedFrames (grid (m := m) n) := by
  intro i j hij
  apply separated (le_refl n) _ _
  simpa [Prod.ext_iff, Fin.ext_iff] using hij

private theorem grid_sub (n : ℕ) (i : Fin m × Fin m) :
    (grid n i).carrier ⊆ latticeBox (m*n) (m*n) := by
  have bound (j : Fin m) : (n:ℤ) * j.val + n ≤ ↑(m*n) := by
    have h := Nat.mul_le_mul_left n (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ, Nat.mul_comm n m] at h
    exact_mod_cast h
  rintro ⟨x,y⟩ h
  rw [Frame.mem_carrier] at h
  simp [grid,window] at h
  exact box_membership.mpr ⟨le_trans (by positivity) h.1, h.2.1.trans (bound i.1),
    le_trans (by positivity) h.2.2.1, h.2.2.2.trans (bound i.2)⟩

private theorem density_error (hs : s ∈ Set.Icc 0 1) (hN : 0 < N)
    {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ N) :
    0 ≤ (s-planeDensity s N)*x ∧ (s-planeDensity s N)*x ≤ 1 := by
  have h := (planeDensity_bounds hs hN).2
  have hh : (0:ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨mul_nonneg h.1 hh, (mul_le_mul h.2 (by exact_mod_cast hx' : (x:ℝ) ≤ N) hh
    (by positivity)).trans (by rw [div_mul_cancel₀ _ (by positivity)])⟩

private theorem planeBlock_error (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hN : 0 < N) {z : Lattice} (hz : z ∈ latticeBox N N) :
    (↑((planeBlock hs ht hN).T.valAt z) - planeAt s t z : ℝ) ∈ Set.Icc (-3) 0 := by
  obtain ⟨hx,hx',hy,hy'⟩ := box_membership.mp hz
  have h₁ := density_error hs hN hx hx'
  have h₂ := density_error ht hN hy hy'
  change ((↑((planePatch N N (planeDensity_bounds hs hN).1
    (planeDensity_bounds ht hN).1 0).valAt z):ℝ) - _) ∈ _
  rw [planePatch_read _ _ hz, Int.floor_zero, sub_zero, floorPlane, add_zero]
  have h₃ := Int.floor_le (planeAt (planeDensity s N) (planeDensity t N) z)
  have h₄ := Int.lt_floor_add_one (planeAt (planeDensity s N) (planeDensity t N) z)
  unfold planeAt at *
  constructor <;> linarith

private theorem planeBlock_piece (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hN : 0 < N) {B : Frame} (hB : B.carrier ⊆ latticeBox N N)
    {z : Lattice} (hz : z ∈ latticeBox B.n B.k) :
    |((piece (planeBlock hs ht hN).T B).valAt z:ℝ) - planeAt s t z| ≤ 3 := by
  have h := B.shift_mem hz
  have hr := piece_read (planeBlock hs ht hN).T B h
  rw [add_sub_cancel_left, (globalPatch_valid (planeBlock hs ht hN).T).2 (hB h),
    (globalPatch_valid (planeBlock hs ht hN).T).2 (hB B.origin_mem)] at hr
  rw [hr, Int.cast_sub]
  have h₁ := planeBlock_error hs ht hN (hB h)
  have h₂ := planeBlock_error hs ht hN (hB B.origin_mem)
  have ha : planeAt s t (B.o + z) = planeAt s t B.o + planeAt s t z := by
    simp [planeAt]; ring
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩

private theorem tiled_count (X : Tile n) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : ∀ z ∈ latticeBoundary n n, |(X.valAt z:ℝ) - planeAt s t z| ≤ a)
    (hmn : 0 < m*n) :
    (m:ℝ)^2 * (logCount X - price n * (a+3)) ≤ logCount (planeBlock hs ht hmn).T := by
  let P := (planeBlock hs ht hmn).T
  refine le_trans ?_ (frames_log_count P (grid_sep n m) (grid_sub n))
  have hi (i : Fin m × Fin m) :
      logCount X - price n * (a+3) ≤ logCount (piece P (grid n i)) := by
    rw [sub_le_iff_le_add]
    apply compare
    intro z hz
    refine (abs_sub_le (X.valAt z:ℝ) (planeAt s t z) _).trans (add_le_add (h z hz) ?_)
    rw [abs_sub_comm]
    exact planeBlock_piece hs ht hmn (grid_sub n i) hz.1
  have hsum := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hsum
  rw [sq]
  exact hsum

theorem affine_upper (X : Tile n) (hn : 0 < n)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : ∀ z ∈ latticeBoundary n n, |(X.valAt z:ℝ) - planeAt s t z| ≤ a) :
    logCount X ≤ (n:ℝ)^2 * entropy (s,t) + price n * (a+3) := by
  rw [← sub_le_iff_le_add, mul_comm ((n:ℝ)^2), ← div_le_iff₀ (by positivity)]
  apply entropy_ge
  let r := (logCount X - price n * (a+3)) / (n:ℝ)^2
  let f (m : ℕ) : EntropyPoint := ((planeDensity s (m*n), planeDensity t (m*n)), r)
  have hn' : Tendsto (fun m : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hn) tendsto_id
  apply mem_closure_of_tendsto (f := f) ((((planeDensity_limit hs.1).prodMk_nhds
    (planeDensity_limit ht.1)).comp hn').prodMk_nhds tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmn := Nat.mul_pos hm hn
  refine ⟨planeBlock hs ht hmn, Prod.ext rfl ?_, ?_⟩
  · change (⌊t*↑(m*n)⌋₊:ℝ)/↑(m*n) = ((⌊t*↑(m*n)⌋₊:ℤ):ℝ)/↑(m*n)
    simp only [Int.cast_natCast]
  change r ≤ logCount (planeBlock hs ht hmn).T / ((↑(m*n):ℝ)*↑(m*n))
  rw [le_div_iff₀ (by positivity), show (↑(m*n):ℝ)*↑(m*n) = (m:ℝ)^2 * (n:ℝ)^2 by
    push_cast; ring, mul_comm ((m:ℝ)^2), ← mul_assoc]
  unfold r
  rw [div_mul_cancel₀ _ (by positivity),mul_comm]
  exact tiled_count X hs ht h hmn

theorem affine_average_upper {ι : Type} [Fintype ι] [Nonempty ι]
    (X : ι → Tile n) (hn : 0 < n) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : ∀ z ∈ latticeBoundary n n, |(𝔼 j, ((X j).valAt z:ℝ)) - planeAt s t z| ≤ a) :
    (𝔼 i, logCount (X i)) ≤ (n:ℝ)^2 * entropy (s,t) + price n * (a+4) := by
  obtain ⟨Y,g⟩ := balance X
  have he : (𝔼 i, logCount (X i)) ≤ 𝔼 i, logCount (Y i) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right g.gain (by positivity)
  rw [show a+4 = (1+a)+3 by ring]
  refine he.trans (expect_le univ_nonempty fun i _ => affine_upper (Y i) hn hs ht ?_)
  intro z hz
  exact (abs_sub_le _ _ _).trans (add_le_add (g.near i hz.1) (h z hz))

end AlternatingHeight.Heat.Entropy

end

noncomputable section
/-! Repeat independent fillings of a periodic rectangle on a square torus.
The square side can be chosen divisible by the observation scale. -/

open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Entropy

private def rem {r : ℕ} (hr : 0 < r) (i : ℤ) : Fin r :=
  ⟨(i%r).toNat,by have := Int.emod_lt_of_pos i (Int.natCast_pos.mpr hr); omega⟩

private theorem rem_eq {r : ℕ} (hr : 0 < r) (i : Fin r) : rem hr i = i := by
  apply Fin.ext
  simp [rem,Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)]

private theorem rem_shift {r : ℕ} (hr : 0 < r) (i j : ℤ) :
    rem hr (i+r*j) = rem hr i := by
  apply Fin.ext
  simp [rem,Int.add_mul_emod_self_left]

variable {a b N : ℕ} {B : Block}

private def copies (ha : 0 < a) (hb : 0 < b)
    (X : Fin a × Fin b → boundaryClass B.T) (p : Lattice) :=
  X (rem ha p.1,rem hb p.2)

private def wind (B : Block) (a b : ℕ) : Lattice := (B.m*(a:ℤ),B.d*b)

private def packing (ha : 0 < a) (hb : 0 < b)
    (h₁ : B.n*a = N) (h₂ : B.k*b = N)
    (X : Fin a × Fin b → boundaryClass B.T) : Period N (wind B a b) where
  H := tiled B.m B.d (copies ha hb X)
  zero := by
    simp only [tiled,Prod.fst_zero,Prod.snd_zero,Int.zero_ediv,Int.zero_emod,
      mul_zero,add_zero,Patch.origin]
  valid := tiled_valid B.hn B.hk B.per _
  wind p q := by
    have e : (N:ℤ)*q.1 = (B.n:ℤ)*((a:ℤ)*q.1) := by rw [←h₁,Nat.cast_mul,mul_assoc]
    have f : (N:ℤ)*q.2 = (B.k:ℤ)*((b:ℤ)*q.2) := by rw [←h₂,Nat.cast_mul,mul_assoc]
    have hn : (B.n:ℤ) ≠ 0 := (Int.natCast_pos.mpr B.hn).ne'
    have hk : (B.k:ℤ) ≠ 0 := (Int.natCast_pos.mpr B.hk).ne'
    have hs : p+N • q = (p.1+N*q.1,p.2+N*q.2) := Prod.ext (by simp) (by simp)
    rw [hs]
    simp only [tiled,e,f,
      Int.add_mul_ediv_left _ _ hn,Int.add_mul_ediv_left _ _ hk,
      Int.add_mul_emod_self_left,copies,rem_shift,dotZ,wind]
    ring

private theorem packing_inj (ha : 0 < a) (hb : 0 < b)
    (h₁ : B.n*a = N) (h₂ : B.k*b = N) : Function.Injective (packing ha hb h₁ h₂) := by
  intro X Y h
  funext ⟨i,j⟩
  apply Subtype.ext
  apply ASM.Paper.Surface.Patch.ext_val
  rintro ⟨x,y⟩ hp
  obtain ⟨h₃,h₄,h₅,h₆⟩ := box_membership.mp hp
  have e := congrArg (fun u : Period N (wind B a b) =>
    u.H (i.val*B.n+x,j.val*B.k+y)) h
  simp only [packing,tiled_cell B.hn B.hk B.per _ (i.val:ℤ) (j.val:ℤ)
    (show x ∈ Set.Icc (0:ℤ) B.n from ⟨h₃,h₄⟩)
    (show y ∈ Set.Icc (0:ℤ) B.k from ⟨h₅,h₆⟩),copies,rem_eq,add_right_inj] at e
  exact e

theorem repeat_rate (B : Block) {s : ℕ} (hs : 0 < s) :
    ∃ (N : ℕ) (_ : 0 < N) (_i : NeZero N), ∃ v : Lattice, Nonempty (Period N v) ∧
      s ∣ N ∧ (v.1:ℝ)/N = B.s ∧ (v.2:ℝ)/N = B.t ∧
      (N:ℝ)^2 * B.rate ≤ Real.log (Fintype.card (Period N v)) := by
  let a := B.k*s
  let b := B.n*s
  let N := B.n*a
  have ha : 0 < a := Nat.mul_pos B.hk hs
  have hb : 0 < b := Nat.mul_pos B.hn hs
  have hn : 0 < N := Nat.mul_pos B.hn ha
  have h₁ : B.n*a = N := rfl
  have h₂ : B.k*b = N := by unfold N a b; ring
  let v := wind B a b
  let i : NeZero N := ⟨hn.ne'⟩
  have hne : Nonempty (Period N v) :=
    ⟨packing ha hb h₁ h₂ (fun _ => ⟨B.T,fun _ _ => rfl⟩)⟩
  refine ⟨N,hn,i,v,hne,⟨B.n*B.k,by unfold N a; ring⟩,?_,?_,?_⟩
  · have := B.hn
    simp only [v,wind,←h₁,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Block.s]
    field_simp
  · have := B.hk
    simp only [v,wind,←h₂,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Block.t]
    field_simp
  · have hcard : (classCount B.T)^(a*b) ≤ Fintype.card (Period N v) := by
      simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,classCount] using
        Fintype.card_le_of_injective _ (packing_inj ha hb h₁ h₂)
    have hh := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr
      (pow_pos (classCount_pos B.T) (a*b))) (Nat.cast_le.mpr hcard)
    refine le_trans (le_of_eq ?_) hh
    rw [Nat.cast_pow,Real.log_pow,Block.rate,classRate,sq]
    conv_lhs =>
      arg 1
      lhs; rw [← h₁]
    conv_lhs =>
      arg 1
      rhs; rw [← h₂]
    simp only [Nat.cast_mul]
    have := B.hn
    have := B.hk
    field_simp

end AlternatingHeight.Heat.Entropy

end

noncomputable section
/-! Boundary matching in arbitrary translated windows of a pinned board. -/

open ASM.Paper.Surface Finset Real
open scoped Classical BigOperators

namespace AlternatingHeight.Heat
open Moves Contour Sweep Embed

variable {n s k : ℕ} {W : ASM n} {S : Finset Lattice} {a p : Lattice} {t d : ℝ}

namespace Board

def mean (S : Finset Lattice) (W : ASM n) (a p : Lattice) :=
  𝔼 x : Board S W, disp a (a+p) x

@[simp] theorem mean_zero (S : Finset Lattice) (W : ASM n) (a : Lattice) : mean S W a 0 = 0 := by
  simp [mean,disp,anchored]

theorem mean_restrict (S : Finset Lattice) (W : ASM n) (a : Lattice) (hp : p ∈ latticeBox s s) :
    (𝔼 x : Board S W, ((Embed.restrict s a x.val).valAt p : ℝ)) = mean S W a p := by
  simp only [restrict_read _ _ (box_iff.mpr hp),mean,disp,anchored]

def window (a : Lattice) (s : ℕ) := (Moves.box s).image (a + ·)

theorem window_nonempty (a : Lattice) (s : ℕ) : (window a s).Nonempty :=
  ⟨_,mem_image_of_mem _ (box_iff.mpr (box_origin s s))⟩

theorem window_card (a : Lattice) (s : ℕ) : #(window a s) = (s+1)^2 := by
  rw [window,card_image_of_injective _ (add_right_injective a),Moves.box,
    card_Icc_prod,Int.card_Icc,sq]
  congr 1

def maxError (a : Lattice) (s : ℕ) (x : Board S W) :=
  (window a s).sup' (window_nonempty a s) (fun q => |centered a q x|)

theorem restrict_error (x : Board S W) (a : Lattice) (hp : p ∈ latticeBox s s) :
    |((Embed.restrict s a x.val).valAt p : ℝ) - mean S W a p| ≤ maxError a s x := by
  rw [restrict_read _ _ (box_iff.mpr hp)]
  exact le_sup' (fun q => |centered a q x|) (mem_image_of_mem (a + ·) (box_iff.mpr hp))

theorem maxError_le (S : Finset Lattice) (W : ASM n) (a : Lattice) (s : ℕ)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (𝔼 x : Board S W, maxError a s x) ≤ 2*s*t + log (2*((s:ℝ)+1)^2)/t := by
  have hd : ∀ q ∈ window a s, (tax a q:ℝ) ≤ 2*s := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have := in_box.mp hp
    exact_mod_cast (show tax a (a+p) ≤ 2*s by
      simp only [tax,Prod.fst_add,Prod.snd_add]
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
      omega)
  have h := max_deviation S W a (window_nonempty a s) hd ht ht'
  rw [window_card] at h
  push_cast at h
  exact h

private theorem log_window (hk : 0 < k) (hs : s ≤ k^3) :
    log (2*((s:ℝ)+1)^2) ≤ 7*k := by
  have hu : (s:ℝ) + 1 ≤ ((k:ℝ)+1)^3 := by
    have h : (s:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast hs
    linarith only [h,show 0 ≤ (k:ℝ)^2 by positivity,show 0 ≤ (k:ℝ) by positivity]
  have h := log_le_log (by positivity) hu
  rw [log_pow] at h
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast at h ⊢
  linarith only [h,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < k+1 by positivity),show (1:ℝ) ≤ k by exact_mod_cast hk]

/-- With a mesh side k and smoothing radius k², the fluctuation cost
fits inside a constant multiple of that radius. -/
theorem maxError_cube (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hk : 0 < k) (hs : s ≤ k^3) :
    (𝔼 x : Board S W, maxError a s x) ≤ 9*(k:ℝ)^2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply (maxError_le S W a s (t := 1/k) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hk' |>.trans (by norm_num))).trans
  rw [div_div_eq_mul_div,div_one]
  have h : (s:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast hs
  have ht : 2*(s:ℝ)*(1/k) ≤ 2*(k:ℝ)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  linarith only [ht, mul_le_mul_of_nonneg_right (log_window hk hs) (Nat.cast_nonneg k)]

end Board

namespace Entropy

theorem compare_mean (T : Tile s) (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (h : ∀ p ∈ latticeBoundary s s, |(T.valAt p:ℝ) - Board.mean S W a p| ≤ d) :
    |logCount T - 𝔼 x : Board S W, logCount (Embed.restrict s a x.val)| ≤
      price s * (d + 𝔼 x : Board S W, Board.maxError a s x) := by
  rw [← Fintype.expect_const (ι := Board S W) (logCount T),← expect_sub_distrib,
    ← Fintype.expect_const (ι := Board S W) d,← expect_add_distrib,mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => compare_abs fun p hp => ?_)
  refine (abs_sub_le _ (Board.mean S W a p) _).trans (add_le_add (h p hp) ?_)
  rw [abs_sub_comm]
  exact Board.restrict_error x a hp.1

theorem compare_cube (T : Tile s) (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hk : 0 < k) (hs : s ≤ k^3)
    (h : ∀ p ∈ latticeBoundary s s, |(T.valAt p:ℝ) - Board.mean S W a p| ≤ d) :
    |logCount T - 𝔼 x : Board S W, logCount (Embed.restrict s a x.val)| ≤
      price s * (d + 9*(k:ℝ)^2) :=
  (compare_mean T S W a h).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Board.maxError_cube S W a hk hs)) (price_nonneg s))

end Entropy
end AlternatingHeight.Heat

end

noncomputable section
/-! Feasible real heights and their clamped forward averages. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour Embed

variable {s R k n : ℕ} {a p q d : Lattice} {w : Lattice → ℝ}

/-- Lower corners of cells in the square of side s. -/
def cells (s : ℕ) := Ico (0:ℤ) s ×ˢ Ico (0:ℤ) s

theorem mem_cells : p ∈ cells s ↔ 0 ≤ p.1 ∧ p.1 < s ∧ 0 ≤ p.2 ∧ p.2 < s := by
  simp only [cells,mem_product,mem_Ico,and_assoc]

theorem cells_nonempty (hs : 0 < s) : (cells s).Nonempty :=
  ⟨0,mem_cells.mpr (by simpa using hs)⟩

theorem cells_card (s : ℕ) : #(cells s) = s^2 := by
  simp [cells,Int.card_Ico,sq]

/-- Directed Lipschitz bound on any specified domain. -/
def Valid (D : Set Lattice) (w : Lattice → ℝ) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, w p ≤ w q + distanceCost p q

theorem mean_valid (S : Finset Lattice) (W : ASM n) (a : Lattice) :
    Valid Set.univ (Board.mean S W a) := by
  intro p _ q _
  unfold Board.mean
  rw [← Fintype.expect_const (ι := Board S W) (distanceCost p q : ℝ),← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have h := valid_table x.val (a+p) (Set.mem_univ _) (a+q) (Set.mem_univ _)
  rw [cost_translate] at h
  unfold Board.disp Board.anchored
  exact_mod_cast (show table x.val (a+p) - table x.val a ≤
    table x.val (a+q) - table x.val a + distanceCost p q by omega)

theorem Valid.box (h : Valid Set.univ w) (s : ℕ) : Valid (latticeBox s s) w :=
  fun p _ q _ => h p (Set.mem_univ _) q (Set.mem_univ _)

def clamp (s : ℕ) (p : Lattice) : Lattice :=
  (min (max p.1 0) s, min (max p.2 0) s)

theorem clamp_mem (s : ℕ) (p : Lattice) : clamp s p ∈ latticeBox s s :=
  box_membership.mpr (by omega)

theorem clamp_eq (hp : p ∈ latticeBox s s) : clamp s p = p := by
  have := in_box.mp (box_iff.mpr hp)
  ext <;> simp only [clamp] <;> omega

theorem Valid.clamped (h : Valid (latticeBox s s) w) : Valid Set.univ (w ∘ clamp s) := by
  intro p _ q _
  refine (h _ (clamp_mem s p) _ (clamp_mem s q)).trans (add_le_add le_rfl ?_)
  apply Int.cast_le.mpr
  simp only [distanceCost,clamp]
  apply add_le_add <;> omega

def average (R : ℕ) (w : Lattice → ℝ) (p : Lattice) := 𝔼 z ∈ cells R, w (p+z)

def smooth (s R : ℕ) (w : Lattice → ℝ) := average R (w ∘ clamp s)

theorem Valid.average (h : Valid Set.univ w) (hR : 0 < R) :
    Valid Set.univ (SmoothGrid.average R w) := by
  intro p _ q _
  unfold SmoothGrid.average
  rw [← expect_const (cells_nonempty hR) (distanceCost p q : ℝ),← expect_add_distrib]
  refine expect_le_expect fun z _ => ?_
  simpa only [add_comm p z,add_comm q z,cost_translate] using
    h (p+z) (Set.mem_univ _) (q+z) (Set.mem_univ _)

theorem Valid.smooth (h : Valid (latticeBox s s) w) (hR : 0 < R) :
    Valid Set.univ (SmoothGrid.smooth s R w) :=
  h.clamped.average hR

theorem Valid.average_close (h : Valid Set.univ w) (hR : 0 < R) (p : Lattice) :
    |SmoothGrid.average R w p - w p| ≤ 2*R := by
  unfold SmoothGrid.average
  rw [← expect_const (cells_nonempty hR) (w p),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le (cells_nonempty hR) fun z hz => ?_)
  have := mem_cells.mp hz
  have hu := h (p+z) (Set.mem_univ _) p (Set.mem_univ _)
  have hl := h p (Set.mem_univ _) (p+z) (Set.mem_univ _)
  have h₁ : (distanceCost (p+z) p:ℝ) ≤ 2*R := by
    exact_mod_cast (show distanceCost (p+z) p ≤ 2*R by simp [distanceCost]; omega)
  have h₂ : distanceCost p (p+z) = 0 := by simp [distanceCost]; omega
  rw [h₂,Int.cast_zero] at hl
  rw [abs_le]
  constructor <;> linarith

theorem Valid.smooth_close (h : Valid (latticeBox s s) w) (hR : 0 < R)
    (hp : p ∈ latticeBox s s) : |SmoothGrid.smooth s R w p - w p| ≤ 2*R := by
  have he : (w ∘ clamp s) p = w p := congrArg w (clamp_eq hp)
  exact he ▸ h.clamped.average_close hR p

def diff (w : Lattice → ℝ) (d p : Lattice) := w (p+d) - w p

def grad (w : Lattice → ℝ) (p : Lattice) : Plane := (diff w ex p,diff w ey p)

theorem Valid.diff (h : Valid Set.univ w) (hd : d = ex ∨ d = ey) (p : Lattice) :
    SmoothGrid.diff w d p ∈ Set.Icc (0:ℝ) 1 := by
  have ha := h (p+d) (Set.mem_univ _) p (Set.mem_univ _)
  have hb := h p (Set.mem_univ _) (p+d) (Set.mem_univ _)
  rcases hd with rfl|rfl <;> simp [distanceCost,ex,ey,SmoothGrid.diff] at ha hb ⊢ <;>
    constructor <;> linarith

theorem Valid.grad (h : Valid Set.univ w) (p : Lattice) :
    SmoothGrid.grad w p ∈ ASM.Paper.square :=
  ⟨⟨(h.diff (Or.inl rfl) p).1,(h.diff (Or.inr rfl) p).1⟩,
   ⟨(h.diff (Or.inl rfl) p).2,(h.diff (Or.inr rfl) p).2⟩⟩

theorem diff_average (R : ℕ) (w : Lattice → ℝ) (d p : Lattice) :
    diff (average R w) d p = average R (diff w d) p := by
  unfold average diff
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun z _ => by rw [add_right_comm]

end AlternatingHeight.Heat.SmoothGrid
