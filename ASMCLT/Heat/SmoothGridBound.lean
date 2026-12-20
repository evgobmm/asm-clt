module

public import ASMCLT.Heat.TileLowerGrid
public import ASMLimitShape.RowCodes

@[expose] public section

noncomputable section
/-! Uniform completion on a smaller free region preserves the ambient law. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Board

open Moves

variable {n : ℕ} {S T : Finset Lattice} {W : ASM n}

theorem resample (h : T ⊆ S) (W : ASM n) (f : ASM n → ℝ) :
    (𝔼 x : Board S W, 𝔼 y : Board T x.val, f y.val) = 𝔼 x : Board S W, f x.val := by
  have he : Equivalence (fun y x : Board S W => Fixed T x.val y.val) :=
    ⟨fun x => Fixed.refl T x.val, fun h => h.symm, fun h g => g.trans h⟩
  rw [← Embed.resample he (fun x => f x.val)]
  refine expect_congr rfl fun x _ => ?_
  have lift (y : Board T x.val) : Fixed S W y.val :=
    x.fixed.trans (fun p hp hs => y.fixed p hp (fun ht => hs (h ht)))
  let e : Board T x.val ≃ {y : Board S W // Fixed T x.val y.val} :=
    ⟨fun y => ⟨⟨y.val,lift y⟩,y.fixed⟩, fun y => ⟨y.val.val,y.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end AlternatingHeight.Heat.Board

end

noncomputable section
/-! Record one grid in each residue class, then average. Resampling
the full square makes the comparison valid with arbitrary exterior pins. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Mosaic
open Moves Embed Entropy SmoothGrid

variable {n s k : ℕ} {S : Finset Lattice} {a b : Lattice} {ι : Type} {q : ι → Lattice}

theorem Layout.piece_restrict (h : Layout s (squares k q)) (a : Lattice)
    (i : ι) (M : ASM n) :
    piece (restrict s a M) (squares k q i) = restrict k (a+q i) M := by
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have hb := (squares k q i).shift_mem hp
  have he := h.read_piece i (restrict s a M) hb
  rw [add_sub_cancel_left,restrict_read _ _ (box_iff.mpr (h.fits i hb)),
    restrict_read _ _ (box_iff.mpr (h.fits i (squares k q i).origin_mem)),
    sub_sub_sub_cancel_right,← add_assoc] at he
  exact he.trans (restrict_read (r := k) M (a+q i) (box_iff.mpr hp)).symm

theorem Layout.test_upper [Fintype ι] (h : Layout s (squares k q))
    {X : Type} [Fintype X] [Nonempty X] (a : Lattice) (M : X → ASM n)
    (hf : Function.Injective (fun x => restrict s a (M x))) :
    Real.log (Fintype.card X) ≤
      (∑ i, 𝔼 x, logCount (restrict k (a+q i) (M x))) + #(grid s (squares k q)) := by
  refine (h.upper hf).trans_eq (congrArg (· + _) ?_)
  refine sum_congr rfl fun i _ => expect_congr rfl fun x _ => ?_
  exact congrArg logCount (h.piece_restrict a i (M x))

private theorem one_grid (fit : Fits n s a) (h : k ≤ s) (W : ASM n) (b : Lattice) :
    logCount (restrict s a W) ≤
      (∑ p ∈ group s k b, 𝔼 x : Board (region s a) W, logCount (restrict k (a+p) x.val)) +
      #(grid s (frames s k b)) := by
  let f (x : Board (region s a) W) := restrict s a x.val
  have hf : Function.Injective f := fun _ _ he => fit.read_inj W (Subtype.ext he)
  have hc : Fintype.card (Board (region s a) W) = classCount (restrict s a W) :=
    Fintype.card_congr (fit.equiv W)
  have hh := (offset_layout h b).test_upper a (fun x : Board (region s a) W => x.val) hf
  rw [hc] at hh
  rw [← sum_attach (group s k b),attach_eq_univ]
  exact hh

theorem mesh_upper (fit : Fits n s a) (hk : 0 < k) (h : k ≤ s) (W : ASM n) :
    logCount (restrict s a W) ≤
      (∑ p ∈ Moves.box (s-k), 𝔼 x : Board (region s a) W,
        logCount (restrict k (a+p) x.val)) / (k:ℝ)^2 +
      4*s*(s+(k:ℝ)^2)/k := by
  have hh := sum_le_sum (s := cells k) (fun b _ => one_grid fit h W b)
  rw [sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow,sum_add_distrib,sum_offsets s hk] at hh
  have he := hh.trans (add_le_add le_rfl (grid_bound hk h))
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hk : (0:ℝ) < k) 2)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  refine he.trans_eq (congrArg (_ + ·) ?_)
  field_simp

theorem pinned_upper (fit : Fits n s a) (hS : region s a ⊆ S)
    (hk : 0 < k) (h : k ≤ s) (W : ASM n) :
    (𝔼 x : Board S W, logCount (restrict s a x.val)) ≤
      (∑ p ∈ Moves.box (s-k), 𝔼 x : Board S W,
        logCount (restrict k (a+p) x.val)) / (k:ℝ)^2 +
      4*s*(s+(k:ℝ)^2)/k := by
  refine (expect_le_expect fun x _ => mesh_upper fit hk h x.val).trans_eq ?_
  rw [expect_add_distrib,Fintype.expect_const,← expect_div,expect_sum_comm]
  congr 2
  exact sum_congr rfl fun p _ => Board.resample hS W (fun M => logCount (restrict k (a+p) M))

end AlternatingHeight.Heat.Mosaic

end

noncomputable section
/-! The finite upper bound after averaging the offset of the mesh
and the forward shift of every retained origin. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {n s k R : ℕ} {S : Finset Lattice} {a : Lattice}

private theorem cost_unit (T : Tile k) : Entropy.logCount T ≤ (k:ℝ)^2 := by
  have h := Real.log_le_log (Nat.cast_pos.mpr (classCount_pos T) : (0:ℝ) < classCount T)
    (Nat.cast_le.mpr (class_diagram T))
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  unfold Entropy.logCount
  apply h.trans
  rw [sq]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

private theorem cells_origin (s : ℕ) : cells (s+1) = Moves.box s := by
  ext p
  rw [mem_cells,in_box]
  omega

private theorem shift_origins (hs : k ≤ s) (hk : 0 < k) (hR : 0 < R)
    {f : Lattice → ℝ} (hf : ∀ p, f p ≤ 1) :
    (∑ p ∈ Moves.box (s-k), f p) ≤
      (∑ p ∈ cells (s-k+1-R), 𝔼 z ∈ cells R, f (p+z)) + 2*s*R := by
  let m := s-k+1
  have h (z) (hz : z ∈ cells R) :
      (∑ p ∈ cells m, f p) ≤ (∑ p ∈ cells (m-R), f (p+z)) + 2*s*R := by
    have ht (p) (hp : p ∈ cells (m-R)) : p+z ∈ cells m := by
      have := mem_cells.mp hp
      have := mem_cells.mp hz
      simp only [mem_cells,Prod.fst_add,Prod.snd_add]
      omega
    apply (partial_sum _ _ (add_left_injective z).injOn ht (fun p _ => hf p)).trans
    rw [cells_card,Nat.cast_pow]
    apply add_le_add le_rfl
    apply (strip_area (Nat.sub_le m R) (R := R) (by omega)).trans
    have hm : m ≤ s := by unfold m; omega
    gcongr
  have hh := expect_le_expect h
  rw [expect_const (cells_nonempty hR),expect_add_distrib,expect_const (cells_nonempty hR),
    expect_sum_comm] at hh
  rw [← cells_origin]
  exact hh

theorem mesh_upper_bound (a : Lattice) (hk : 0 < k) (hs : k ≤ s)
    (W : ASM n) (S : Finset Lattice) :
    (∑ p ∈ Moves.box (s-k), 𝔼 x : Board S W,
      Entropy.logCount (Embed.restrict k (a+p) x.val)) / (k:ℝ)^2 +
      4*s*(s+(k:ℝ)^2)/k ≤
      (∑ p ∈ cells s, entropy (grad (smooth s (k^2) (Board.mean S W a)) p)) +
      (s:ℝ)^2 * (Entropy.price k * 12 / (k:ℝ)^2) + 2*s*(k:ℝ)^2 +
      4*s*(s+(k:ℝ)^2)/k := by
  let f (p : Lattice) := (𝔼 x : Board S W,
    Entropy.logCount (Embed.restrict k (a+p) x.val)) / (k:ℝ)^2
  let u := smooth s (k^2) (Board.mean S W a)
  let e := Entropy.price k * 12 / (k:ℝ)^2
  have hu : Valid Set.univ u := ((mean_valid S W a).box s).smooth (pow_pos hk _)
  have he : 0 ≤ e := div_nonneg (mul_nonneg (Entropy.price_nonneg k) (by norm_num)) (by positivity)
  have hf (p) : f p ≤ 1 := by
    unfold f
    rw [div_le_iff₀ (by positivity),one_mul]
    exact expect_le univ_nonempty fun _ _ => cost_unit _
  have h (p) (hp : p ∈ cells (s-k+1-k^2)) :
      (𝔼 z ∈ cells (k^2), f (p+z)) ≤ entropy (grad u p) + e := by
    have ht (z) (hz : z ∈ cells (k^2)) : p+z ∈ Moves.box (s-k) := by
      have := mem_cells.mp hp
      have := mem_cells.mp hz
      simp only [in_box,Prod.fst_add,Prod.snd_add]
      omega
    unfold f
    rw [← expect_div]
    apply (div_le_div_of_nonneg_right (translated_upper S W a hk hs ht) (by positivity)).trans_eq
    rw [add_div,mul_div_cancel_left₀ _ (by positivity)]
  have hr := shift_origins hs hk (pow_pos hk 2) hf
  rw [Nat.cast_pow] at hr
  apply add_le_add _ le_rfl
  rw [sum_div]
  apply hr.trans
  apply add_le_add _ le_rfl
  apply (sum_le_sum h).trans
  have hsub : cells (s-k+1-k^2) ⊆ cells s := by
    intro p hp
    have := mem_cells.mp hp
    exact mem_cells.mpr (by omega)
  apply (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => add_nonneg (entropy_range hu p).1 he)).trans_eq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow]

theorem mean_upper (fit : Fits n s a) (hS : region s a ⊆ S)
    (hk : 0 < k) (hs : k ≤ s) (W : ASM n) :
    (𝔼 x : Board S W, Entropy.logCount (Embed.restrict s a x.val)) ≤
      (∑ p ∈ cells s, entropy (grad (smooth s (k^2) (Board.mean S W a)) p)) +
      (s:ℝ)^2 * (Entropy.price k * 12 / (k:ℝ)^2) + 2*s*(k:ℝ)^2 +
      4*s*(s+(k:ℝ)^2)/k :=
  (Mosaic.pinned_upper fit hS hk hs W).trans (mesh_upper_bound a hk hs W S)

end AlternatingHeight.Heat.SmoothGrid
