module

public import ASMCLT.Heat.TorusAffine
public import Mathlib.Analysis.SpecialFunctions.Exp
public import ASMCLT.Heat.GridMeanImprove

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Torus

section
/-! Finite comparison for arbitrary imposed profiles. Subtracting the spatial
mean makes the anchor correction exactly the moved area divided by N². -/

variable {N : ℕ} {k x y : Lattice} {u : Period N k} {C : Lattice → ℝ}

def Trace (N : ℕ) (k : Lattice) (C : Lattice → ℝ) :=
  ∀ z i, C (z + N • i) = C z + dotZ k i

def err (C : Lattice → ℝ) (u : Period N k) (z : Lattice) := (u.H z:ℝ) - C z

def centered (C : Lattice → ℝ) (u : Period N k) (z : Lattice) :=
  err C u z - (∑ p ∈ fund N, err C u p) / (N:ℝ)^2

theorem err_cycle (h : Trace N k C) (u : Period N k) : Cycle N (err C u) := by
  intro p i
  rw [err,err,u.wind,h p i,Int.cast_add,add_sub_add_right_eq_sub]

theorem centered_cycle (h : Trace N k C) (u : Period N k) : Cycle N (centered C u) := by
  intro p i
  rw [centered,centered,err_cycle h u p i]

theorem sum_inc (hn : 0 < N) (x y : Lattice) :
    ∑ p ∈ fund N, (inc N x y p : ℝ) = #(band N x y) := by
  rw [← hit_sum hn]
  apply sum_congr rfl
  intro p _
  by_cases h : Hit N x y p <;> simp [inc,h]

theorem Span.sum_err (h : Span u x y) (hn : 0 < N) (C : Lattice → ℝ) :
    (∑ z ∈ fund N, err C h.raise z) =
      (∑ z ∈ fund N, err C u z) + #(band N x y) - (N:ℝ)^2 * inc N x y 0 := by
  have he (z : Lattice) : err C h.raise z =
      err C u z + inc N x y z - inc N x y 0 := by
    rw [err,err,h.raise_H,Int.cast_sub,Int.cast_add]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_fund,
    Nat.cast_pow,sum_inc hn]

theorem Span.jump (h : Span u x y) (hn : 0 < N) (C : Lattice → ℝ) :
    centered C h.raise y - centered C u x =
      1 - (C y - C x) - #(band N x y) / (N:ℝ)^2 := by
  rw [centered,centered,h.sum_err hn,err,err,h.raise_on h.right,Int.cast_sub,Int.cast_add,
    Int.cast_one]
  field_simp
  ring

variable [NeZero N] (hk : Positive k)

def length (hk : Positive k) (a : Root N k) := #(band N a.2 (tip hk a))

theorem move_jump (C : Lattice → ℝ) (a : Root N k) (ha : a ∈ sources N k) :
    centered C (upper hk a) (tip hk a) - centered C a.1 a.2 =
      1 - (C (tip hk a) - C a.2) - length hk a / (N:ℝ)^2 := by
  have hr := (mem_sources.mp ha).2
  rw [upper,dite_eq_left hr]
  exact (tip_span hk hr).jump (Nat.pos_of_ne_zero (NeZero.ne N)) C

theorem weighted_pair (W : Period N k → ℝ) (G : Period N k → Lattice → ℝ)
    (hG : ∀ u, Cycle N (G u)) :
    (∑ u, W u * ∑ z ∈ fund N, cellWork (G u) u z) =
      ∑ a ∈ sources N k, (W (upper hk a) * G (upper hk a) (tip hk a) -
        W a.1 * G a.1 a.2) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have hc (u : Period N k) : W u * (∑ z ∈ fund N, cellWork (G u) u z) =
      ∑ z ∈ fund N, W u * G u z * (B u z - A u z) := by
    rw [← current hn u (hG u),mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  simp only [hc]
  exact pair hk (fun u z => W u * G u z)
    (fun u p i => congrArg (W u * ·) (hG u p i))

omit [NeZero N] in
theorem centered_work (C : Lattice → ℝ) (u : Period N k) (z : Lattice) :
    cellWork (centered C u) u z = cellWork (err C u) u z := by
  simp only [cellWork,centered,sub_sub_sub_cancel_right]

/-- The direct comparison identity including the change of density on each rise. -/
theorem comparison (W : Period N k → ℝ) (hC : Trace N k C) :
    (∑ u, W u * ∑ z ∈ fund N, cellWork (err C u) u z) =
      ∑ a ∈ sources N k, (W a.1 *
        (1 - (C (tip hk a) - C a.2) - length hk a / (N:ℝ)^2) +
        (W (upper hk a) - W a.1) * centered C (upper hk a) (tip hk a)) := by
  have ht := weighted_pair hk W (centered C) (centered_cycle hC)
  simp only [centered_work] at ht
  rw [ht]
  refine sum_congr rfl fun a ha => ?_
  rw [← move_jump hk C a ha]
  ring

theorem test_current (W : Period N k → ℝ) {f : Lattice → ℝ} (hf : Cycle N f) :
    (∑ u, W u * ∑ z ∈ fund N, cellWork f u z) -
      (∑ a ∈ sources N k, W a.1 * (f (tip hk a) - f a.2)) =
      ∑ a ∈ sources N k, (W (upper hk a) - W a.1) * f (tip hk a) := by
  have ht := weighted_pair hk W (fun _ => f) (fun _ => hf)
  rw [ht,← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem affine_compare :
    (∑ a ∈ sources N k,
      (1 - plane N k (tip hk a - a.2) - length hk a / (N:ℝ)^2)) =
    ∑ u : Period N k,
      (((k.1:ℝ)/N + (k.2:ℝ)/N - 1) * (∑ z ∈ fund N, B u z) +
        (N:ℝ)^2 * (1-(k.1:ℝ)/N) * (1-(k.2:ℝ)/N)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have ht : Trace N k (plane N k) := plane_wind hn k
  have h := comparison hk (fun _ => 1) ht
  simp only [one_mul,sub_self,zero_mul,add_zero] at h
  have he (p q : Lattice) : plane N k (p-q) = plane N k p - plane N k q := by
    simp [plane]
    ring
  simp only [he]
  rw [← h]
  refine sum_congr rfl fun u _ => ?_
  change (∑ z ∈ fund N, cellWork (offset u) u z) = _
  rw [← current hn u (offset_cycle hn u),affine_current hn]

def size (N : ℕ) [NeZero N] (k : Lattice) := (Fintype.card (Period N k):ℝ) * (N:ℝ)^2

def riseRate (N : ℕ) [NeZero N] (k : Lattice) : ℝ := #(sources N k) / size N k

def frontRate (N : ℕ) [NeZero N] (k : Lattice) : ℝ :=
  (∑ u : Period N k, ∑ z ∈ fund N, B u z) / size N k

def totalMove (N : ℕ) [NeZero N] (hk : Positive k) (d : Lattice → ℤ) :=
  (∑ a ∈ sources N k, (d (tip hk a - a.2):ℝ)) / size N k

def activity (N : ℕ) [NeZero N] (hk : Positive k) :=
  (∑ a ∈ sources N k, (length hk a:ℝ)) / size N k

theorem move_length (a : Root N k) (ha : a ∈ sources N k) :
    (length hk a : ℝ) = 1 + ((tip hk a - a.2).1:ℝ) + ((tip hk a - a.2).2:ℝ) := by
  have h := tip_span hk (mem_sources.mp ha).2
  have hl := h.le
  rw [length,h.length]
  simp only [Prod.le_def] at hl
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_add,Int.cast_one]
  ring

theorem activity_eq :
    activity N hk = riseRate N k + totalMove N hk Prod.fst + totalMove N hk Prod.snd := by
  rw [activity,sum_congr rfl (move_length hk)]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_div,riseRate,totalMove]

/-- The normalized finite rank identity, in the flat convention. -/
theorem rank_identity [Nonempty (Period N k)] :
    riseRate N k - ((k.1:ℝ)/N * totalMove N hk Prod.fst +
      (k.2:ℝ)/N * totalMove N hk Prod.snd) - activity N hk / (N:ℝ)^2 =
    ((k.1:ℝ)/N + (k.2:ℝ)/N - 1) * frontRate N k + (1-(k.1:ℝ)/N) * (1-(k.2:ℝ)/N) := by
  have h := affine_compare (N := N) hk
  simp only [plane,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    mul_one,← mul_sum,← Finset.sum_div] at h
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold riseRate totalMove activity frontRate
  have h' := congrArg (· / size N k) h
  simp only [sub_div,add_div,mul_div_assoc] at h'
  rw [div_right_comm (∑ a ∈ sources N k, _) ((N:ℝ)^2)] at h'
  rw [h']
  congr 1
  unfold size
  field_simp
end

section
/-! A uniform activity estimate at interior windings from the rank identity. -/

variable {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]

theorem size_pos (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] :
    0 < size N k := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold size
  positivity

theorem move_nonneg (hk : Positive k) :
    0 ≤ totalMove N hk Prod.fst ∧ 0 ≤ totalMove N hk Prod.snd := by
  constructor
  · apply div_nonneg _ (size_pos N k).le
    refine sum_nonneg fun a ha => ?_
    exact_mod_cast (show 0 ≤ (tip hk a - a.2).1 from sub_nonneg.mpr (tip_span hk (mem_sources.mp ha).2).le.1)
  apply div_nonneg _ (size_pos N k).le
  refine sum_nonneg fun a ha => ?_
  exact_mod_cast (show 0 ≤ (tip hk a - a.2).2 from sub_nonneg.mpr (tip_span hk (mem_sources.mp ha).2).le.2)
end

section
/-! A zero-sum height bias is unchanged by resetting the anchor. Its
increment under a move depends only on the sites of the cyclic band. -/

variable {N : ℕ} {k x y : Lattice} {u : Period N k} {g C : Lattice → ℝ}

def bias (g : Lattice → ℝ) (u : Period N k) :=
  (∑ z ∈ fund N, g z * u.H z) / N

def tilt (g : Lattice → ℝ) (u : Period N k) := Real.exp (bias g u)

def gain (hk : Positive k) (g : Lattice → ℝ) (a : Root N k) :=
  (∑ z ∈ band N a.2 (tip hk a), g z) / N

theorem dot_inc (hn : 0 < N) (x y : Lattice) (g : Lattice → ℝ) :
    (∑ p ∈ fund N, g p * inc N x y p) = ∑ p ∈ band N x y, g p := by
  have hs : band N x y ⊆ fund N := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact rep_mem hn q
  rw [← inter_eq_right.mpr hs,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro p hp
  have he : Hit N x y p ↔ p ∈ band N x y := by rw [Hit,rep_eq hp]
  simp only [inc,he]
  split <;> simp

theorem Span.bias_sub (h : Span u x y) (hn : 0 < N) (hg : ∑ p ∈ fund N, g p = 0) :
    bias g h.raise - bias g u = (∑ z ∈ band N x y, g z) / N := by
  simp only [bias,h.raise_H,Int.cast_sub,Int.cast_add,mul_sub,mul_add,sum_sub_distrib,
    sum_add_distrib,← sum_mul,hg,zero_mul,dot_inc hn]
  ring

variable [NeZero N] (hk : Positive k)

theorem upper_tilt (hg : ∑ p ∈ fund N, g p = 0) (a : Root N k) (ha : a ∈ sources N k) :
    tilt g (upper hk a) = tilt g a.1 * Real.exp (gain hk g a) := by
  have hr := (mem_sources.mp ha).2
  rw [upper,dite_eq_left hr,tilt,tilt,← Real.exp_add]
  exact congrArg Real.exp (sub_eq_iff_eq_add'.mp
    ((tip_span hk hr).bias_sub (Nat.pos_of_ne_zero (NeZero.ne N)) hg))

theorem tilted_test (hg : ∑ p ∈ fund N, g p = 0) {f : Lattice → ℝ} (hf : Cycle N f) :
    (∑ u : Period N k, tilt g u * ∑ z ∈ fund N, cellWork f u z) -
      (∑ a ∈ sources N k, tilt g a.1 * (f (tip hk a) - f a.2)) =
      ∑ a ∈ sources N k, tilt g a.1 * (Real.exp (gain hk g a) - 1) * f (tip hk a) := by
  rw [test_current hk _ hf]
  refine sum_congr rfl fun a ha => ?_
  rw [upper_tilt hk hg a ha]
  ring

theorem gain_bound {D : ℝ} (hg : ∀ p ∈ fund N, |g p| ≤ D) (a : Root N k) :
    |gain hk g a| ≤ D * length hk a / (N:ℝ) := by
  rw [gain,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  have h (z) (hz : z ∈ band N a.2 (tip hk a)) : |g z| ≤ D := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact hg _ (rep_mem (Nat.pos_of_ne_zero (NeZero.ne N)) p)
  apply (sum_le_sum h).trans_eq
  rw [sum_const,nsmul_eq_mul,length,mul_comm]
end

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! An exponential counting bound from a tiling, averaged over all
its translations. A height-dependent energy can be added afterwards. -/

open ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed Entropy Mosaic

variable {N r d : ℕ} {k : Lattice}

private theorem code_cost {X A : Type} [Fintype X] [Fintype A] (f : X → A)
    {cost : X → ℝ} (h : ∀ x, multiplicity f (f x) ≤ exp (cost x)) :
    (∑ x, exp (-cost x)) ≤ Fintype.card A := by
  have h₀ (x : X) : exp (-cost x) ≤ (multiplicity f (f x))⁻¹ := by
    rw [exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (multiplicity_pos f x) (h x)
  apply (sum_le_sum fun x _ => h₀ x).trans
  rw [← Fintype.sum_fiberwise' f (fun a => (multiplicity f a)⁻¹)]
  apply le_trans _ (show ∑ _ : A, (1:ℝ) ≤ Fintype.card A by simp)
  refine sum_le_sum fun a _ => ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change multiplicity f a * (multiplicity f a)⁻¹ ≤ 1
  exact mul_inv_le_one ..

def blockCost (r d : ℕ) (u : Period (r*d) k) :=
  ∑ i, logCount (sample r (Period.shift (aligned r d i) u))

theorem block_bound (hr : 0 < r) (hd : 0 < d) [NeZero (r*d)] (k : Lattice) :
    (∑ u : Period (r*d) k, exp (-blockCost r d u)) ≤ exp (4*r*(d:ℝ)^2) := by
  let f := bits (r*d) (squares r (aligned r d)) ∘ (Period.square (N := r*d) (k := k))
  refine (code_cost f ?_).trans ?_
  · intro u
    have h := aligned_layout r d
    refine (h.product_bound (Period.square_injective (by positivity)) u).trans_eq ?_
    rw [blockCost,Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [h.periodic_piece u i,logCount,Real.exp_log (Nat.cast_pos.mpr (classCount_pos _))]
    rfl
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
      (aligned_area hr hd)

theorem fund_pos (hn : 0 < N) : (fund N).Nonempty :=
  card_pos.mp (by rw [card_fund]; positivity)

theorem shift_cycle (u : Period N k) : Cycle N (fun p => Period.shift p u) := by
  intro p i
  ext z
  rw [Period.shift_H,Period.shift_H,add_right_comm,u.wind,u.wind]
  ring

theorem shift_add (u : Period N k) (p q : Lattice) :
    Period.shift q (Period.shift p u) = Period.shift (p+q) u := by
  ext z
  simp [add_assoc]

theorem Cycle.expect_shift {g : Lattice → ℝ} (h : Cycle N g) (hn : 0 < N) (x : Lattice) :
    (𝔼 p ∈ fund N, g (p+x)) = 𝔼 p ∈ fund N, g p := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,h.sum_shift hn x]

def logTiles (r : ℕ) (u : Period N k) :=
  𝔼 p ∈ fund N, logCount (sample r (Period.shift p u))

theorem mean_block (hr : 0 < r) (hd : 0 < d) (u : Period (r*d) k) :
    (𝔼 p ∈ fund (r*d), blockCost r d (Period.shift p u)) = (d:ℝ)^2 * logTiles r u := by
  have h : Cycle (r*d) (fun p => logCount (sample r (Period.shift p u))) := by
    intro p i
    exact congrArg (fun v => logCount (sample r v)) (shift_cycle u p i)
  simp only [blockCost,expect_sum_comm,shift_add,h.expect_shift (mul_pos hr hd),sum_const,
    card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,sq,logTiles]

theorem exp_expect_bound {ι : Type} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    exp (𝔼 i ∈ s, f i) ≤ 𝔼 i ∈ s, exp (f i) := by
  let a := 𝔼 i ∈ s, f i
  have h (i) (_ : i ∈ s) : exp a * (f i - a + 1) ≤ exp (f i) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos a).le).trans_eq
    rw [← Real.exp_add,show a + (f i - a) = f i by ring]
  have hh := expect_le_expect h
  rwa [← mul_expect,expect_add_distrib,expect_sub_distrib,expect_const hs,expect_const hs,
    show (𝔼 i ∈ s, f i) = a from rfl,sub_self,zero_add,mul_one] at hh

theorem exp_logTiles [NeZero N] (hr : 0 < r) (hd : r ∣ N) (k : Lattice) :
    (∑ u : Period N k, exp (-(((N:ℝ)/r)^2 * logTiles r u))) ≤ exp (4*(N:ℝ)^2/r) := by
  obtain ⟨d,rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => NeZero.ne (r*d) (by rw [h,mul_zero]))
  have hn := mul_pos hr hd
  rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  have h (u : Period (r*d) k) (_ : u ∈ univ) :
      exp (-((d:ℝ)^2 * logTiles r u)) ≤
      𝔼 p ∈ fund (r*d), exp (-blockCost r d (Period.shift p u)) := by
    rw [← mean_block hr hd,← expect_neg_distrib]
    exact exp_expect_bound (fund_pos hn) _
  refine (sum_le_sum h).trans ?_
  rw [← expect_sum_comm]
  refine expect_le (fund_pos hn) fun p _ => ?_
  rw [show 4*((r:ℝ)*d)^2/r = 4*r*(d:ℝ)^2 by field_simp]
  exact le_trans (le_of_eq (Equiv.sum_comp (Period.translate p) (fun u : Period (r*d) k =>
    exp (-blockCost r d u)))) (block_bound hr hd k)

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! A slowly varying imposed gradient and its finite-volume weight. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves

variable {N : ℕ} {k : Lattice}

def height (u : Period N k) (p : Lattice) := (u.H p:ℝ)

def work (t : Lattice → Plane →L[ℝ] ℝ) (w : Lattice → ℝ) (x : Lattice) :=
  t x (SmoothGrid.grad w x)

def action (N : ℕ) (t : Lattice → Plane →L[ℝ] ℝ) (w : Lattice → ℝ) :=
  ∑ x ∈ fund N, work t w x

def value (N : ℕ) (t : Lattice → Plane →L[ℝ] ℝ) (C : Lattice → ℝ) :=
  𝔼 x ∈ fund N, (entropy (SmoothGrid.grad C x) + work t C x)

structure Profile (N : ℕ) (k : Lattice) (C : Lattice → ℝ)
    (t : Lattice → Plane →L[ℝ] ℝ) (a c L : ℝ) : Prop where
  trace : Trace N k C
  valid : SmoothGrid.Valid Set.univ C
  cycle : Cycle N t
  depth : ∀ x, a ≤ AlternatingHeight.depth (SmoothGrid.grad C x)
  gap : ∀ x, Tension.Support (SmoothGrid.grad C x) (t x) c L
  bound : ∀ x, ‖t x‖ ≤ L
  change : ∀ x d, d = ex ∨ d = ey → ‖SmoothGrid.grad C (x+d) - SmoothGrid.grad C x‖ ≤ L/N
  diff : ∀ x d, d = ex ∨ d = ey → ‖t (x+d) - t x‖ ≤ L/N

theorem height_valid (u : Period N k) : SmoothGrid.Valid Set.univ (height u) := by
  intro p hp q hq
  unfold height
  exact_mod_cast u.valid p hp q hq

theorem height_trace (u : Period N k) : Trace N k (height u) := by
  intro x i
  rw [height,height,u.wind,Int.cast_add]

theorem Trace.grad_cycle {w : Lattice → ℝ} (h : Trace N k w) :
    Cycle N (SmoothGrid.grad w) := by
  intro x i
  unfold Trace at h
  simp only [SmoothGrid.grad,SmoothGrid.diff,add_right_comm x (N • i),h,
    add_sub_add_right_eq_sub]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Normalized torus averages for sites and for the initial sites of rises. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus

variable {N : ℕ} [NeZero N] {k : Lattice}

def tiltProb (g : Lattice → ℝ) (u : Period N k) :=
  tilt g u / ∑ v : Period N k, tilt g v

def tiltSize (N : ℕ) [NeZero N] (k : Lattice) (g : Lattice → ℝ) :=
  (∑ u : Period N k, tilt g u) * (N:ℝ)^2

def siteAvg (N : ℕ) [NeZero N] {k : Lattice} (g : Lattice → ℝ)
    (F : Period N k → Lattice → ℝ) :=
  (∑ u, tilt g u * ∑ x ∈ fund N, F u x) / tiltSize N k g

def moveAvg (N : ℕ) [NeZero N] {k : Lattice} (_hk : Positive k) (g : Lattice → ℝ)
    (F : Root N k → ℝ) :=
  (∑ a ∈ sources N k, tilt g a.1 * F a) / tiltSize N k g

def moveTail (N : ℕ) [NeZero N] {k : Lattice} (hk : Positive k) (g : Lattice → ℝ)
    (K : ℕ) :=
  moveAvg N hk g fun a => if K < length hk a then (length hk a:ℝ) else 0

def badShape (C : Lattice → ℝ) (ε : ℝ) (u : Period N k) : Prop :=
  ∃ x ∈ fund N, ε*N < |err C u x - err C u 0|

def rare (N : ℕ) [NeZero N] {k : Lattice} (g : Lattice → ℝ)
    (C : Lattice → ℝ) (ε : ℝ) :=
  (N:ℝ) * ∑ u : Period N k, if badShape C ε u then tiltProb g u else 0

theorem siteAvg_prob (g : Lattice → ℝ) (F : Period N k → Lattice → ℝ) :
    siteAvg N g F = ∑ u, tiltProb g u * (𝔼 x ∈ fund N, F u x) := by
  simp only [siteAvg,tiltProb,tiltSize,expect_eq_sum_div_card,card_fund,Nat.cast_pow,
    div_mul_div_comm,← sum_div]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The rank test for the averaged height. On a short interval its
variation is controlled by finitely many gradient errors. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus

open Moves (ex ey)
open SmoothGrid

variable {N R K : ℕ} {k x y : Lattice} {C : Lattice → ℝ}
  {t : Lattice → Plane →L[ℝ] ℝ} {a c L : ℝ}

theorem Profile.slope (h : Profile N k C t a c L) (hxy : x ≤ y) :
    a * ((y.1:ℝ)-x.1 + (y.2-x.2)) ≤ C y - C x := by
  induction hn : (y.1-x.1 + (y.2-x.2)).toNat using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases he : x = y
    · simp [he]
    have hs : ∃ d, (d = ex ∨ d = ey) ∧ x ≤ y-d ∧
        (y-d).1-x.1 + ((y-d).2-x.2) + 1 = y.1-x.1 + (y.2-x.2) := by
      simp only [Prod.le_def,Prod.ext_iff] at hxy he
      by_cases h₁ : x.1 < y.1
      · exact ⟨ex,Or.inl rfl,by simp [ex,Prod.le_def]; omega,by simp [ex]; omega⟩
      exact ⟨ey,Or.inr rfl,by simp [ey,Prod.le_def]; omega,by simp [ey]; omega⟩
    obtain ⟨d,hd,hl,hc⟩ := hs
    have hl' := hl
    simp only [Prod.le_def] at hl'
    have hu := ih _ (show ((y-d).1-x.1 + ((y-d).2-x.2)).toNat < n by omega) hl rfl
    have hu' : ((y-d).1:ℝ)-x.1 + ((y-d).2-x.2) + 1 =
        (y.1:ℝ)-x.1 + (y.2-x.2) := by exact_mod_cast hc
    have hd' : a ≤ C y - C (y-d) := by
      have := h.depth (y-d)
      rcases hd with rfl|rfl <;>
        simp only [AlternatingHeight.depth,fold,SmoothGrid.grad,SmoothGrid.diff,sub_add_cancel,le_min_iff] at this
      · exact this.1.1
      · exact this.2.1
    rw [← hu',mul_add,mul_one]
    linarith only [hu,hd']

def blur (R : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :=
  average R (height u) x - C x - err C u 0

def gradientError (R : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :=
  ‖SmoothGrid.grad (average R (height u)) x - SmoothGrid.grad C x‖

theorem blur_cycle (ht : Trace N k C) (hR : 0 < R) (u : Period N k) :
    Cycle N (blur R C u) := by
  intro p i
  simp only [blur,average,add_right_comm p (N • i),height_trace u _ _,expect_add_distrib,
    expect_const (cells_nonempty hR),ht p i,add_sub_add_right_eq_sub]

theorem gradientError_cycle (ht : Trace N k C) (hR : 0 < R) (u : Period N k) :
    Cycle N (gradientError R C u) := by
  have hv : Trace N k (average R (height u)) := by
    intro p i
    simp only [average,add_right_comm p (N • i),height_trace u _ _,expect_add_distrib,
      expect_const (cells_nonempty hR)]
  intro p i
  rw [gradientError,gradientError,hv.grad_cycle p i,ht.grad_cycle p i]

theorem gradientError_le (hv : Valid Set.univ C) (hR : 0 < R) (u : Period N k) (x : Lattice) :
    gradientError R C u x ≤ 1 := by
  have h₁ := ((height_valid u).average hR).grad x
  have h₂ := hv.grad x
  rw [gradientError,Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_le,abs_le]
  change (0 ≤ _ ∧ 0 ≤ _) ∧ (_ ≤ 1 ∧ _ ≤ 1) at h₁ h₂
  constructor <;> constructor <;> linarith

theorem blur_step (R : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice)
    {d : Lattice} (hd : d = ex ∨ d = ey) :
    |blur R C u (x+d) - blur R C u x| ≤ gradientError R C u x := by
  rw [blur,blur,sub_sub_sub_cancel_right,sub_sub_sub_comm,gradientError,Prod.norm_def]
  rcases hd with rfl|rfl
  · exact le_max_left _ _
  exact le_max_right _ _

def nearError (K R : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :=
  (2*K:ℝ) * ∑ p ∈ fund (K+1), gradientError R C u (x+p)

theorem nearError_nonneg (K R : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :
    0 ≤ nearError K R C u x := by unfold nearError gradientError; positivity

theorem nearError_sum (ht : Trace N k C) (hR : 0 < R) (hn : 0 < N)
    (K : ℕ) (u : Period N k) :
    ∑ x ∈ fund N, nearError K R C u x =
      2*(K:ℝ)*(K+1)^2 * ∑ x ∈ fund N, gradientError R C u x := by
  simp only [nearError,← mul_sum]
  rw [sum_comm]
  simp only [(gradientError_cycle ht hR u).sum_shift hn,sum_const,nsmul_eq_mul,
    card_fund,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem blur_short {u : Period N k} (h : Span u x y) (hs : #(band N x y) ≤ K)
    (C : Lattice → ℝ) (R : ℕ) :
    blur R C u y - blur R C u x ≤ nearError K R C u x := by
  let E := ∑ p ∈ fund (K+1), gradientError R C u (x+p)
  have hp : y-x ∈ latticeBox K K := by
    have := h.le
    rw [h.length] at hs
    rw [box_membership]
    simp only [Prod.le_def,Prod.fst_sub,Prod.snd_sub] at this ⊢
    omega
  have ht : 0 ≤ E := by unfold E gradientError; positivity
  have hd (p) (hp : p ∈ latticeBox K K) (d) (hd : d = Moves.ex ∨ d = Moves.ey) :
      |blur R C u (x+(p+d)) - blur R C u (x+p)| ≤ E := by
    have hq : p ∈ fund (K+1) := by
      rw [mem_fund]
      have := box_membership.mp hp
      omega
    rw [← add_assoc]
    exact (blur_step R C u (x+p) hd).trans
      (single_le_sum (f := fun z => gradientError R C u (x+z)) (fun _ _ => norm_nonneg _) hq)
  have := path_bound (fun p => blur R C u (x+p)) ht hd hp
  rw [add_sub_cancel,add_zero] at this
  exact (le_abs_self _).trans this

theorem blur_cell (R : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :
    -cellWork (blur R C u) u x ≤
      gradientError R C u x + 2 * gradientError R C u (x+ey) := by
  have h₁ := abs_le.mp (blur_step R C u x (Or.inr rfl))
  have h₂ := abs_le.mp (blur_step R C u (x+ey) (Or.inl rfl))
  have h₃ : 0 ≤ gradientError R C u x := norm_nonneg _
  have h₄ : 0 ≤ gradientError R C u (x+ey) := norm_nonneg _
  have h₅ : dy u x = 0 ∨ dy u x = 1 := by
    have h := (steps u x).2.2
    unfold dy
    exact_mod_cast (show u.H (x+ey) - u.H x = 0 ∨ u.H (x+ey) - u.H x = 1 by omega)
  rw [cellWork,add_right_comm x ex ey,B]
  rcases h₅ with h|h <;> rw [h] <;> split <;> linarith only [h₁,h₂,h₃,h₄]

variable {u : Period N k} {ε : ℝ}
theorem err_bound (hv : Valid Set.univ C) (u : Period N k) {p : Lattice} (hp : p ∈ fund N) :
    |err C u p - err C u 0| ≤ 2*N := by
  have hh (z : Lattice) (_ : z ∈ latticeBox N N) (d : Lattice)
      (hd : d = Moves.ex ∨ d = Moves.ey) : |err C u (z+d) - err C u z| ≤ 1 := by
    have hu := (height_valid u).diff hd z
    have hc := hv.diff hd z
    simp only [Set.mem_Icc,diff,height] at hu hc
    rw [err,err,abs_le]
    constructor <;> linarith
  have hp' : p ∈ latticeBox N N := by
    rw [mem_fund] at hp
    rw [box_membership]
    omega
  simpa using path_bound (err C u) zero_le_one hh hp'

theorem Span.blur_shift (h : Span u x y) (hR : 0 < R) (hN : R ≤ N) (C : Lattice → ℝ) :
    |blur R C h.raise y - blur R C u y| ≤ 1 ∧
    blur R C h.raise y - blur R C u y ≤ #(band N x y) / (R:ℝ)^2 := by
  let H (z : Lattice) := (inc N x y z : ℝ)
  have hi (z) : 0 ≤ H z ∧ H z ≤ 1 := by unfold H inc; split <;> norm_num
  have hj : blur R C h.raise y - blur R C u y =
      (𝔼 p ∈ cells R, H (p+y)) - H 0 := by
    simp only [blur,err,h.raise_H,average,height,Int.cast_sub,
      Int.cast_add,expect_sub_distrib,expect_add_distrib,expect_const (cells_nonempty hR)]
    rw [show (𝔼 p ∈ cells R, H (p+y)) = 𝔼 p ∈ cells R, (inc N x y (y+p):ℝ) from
      expect_congr rfl fun p _ => by rw [add_comm]]
    unfold H
    ring
  rw [hj]
  constructor
  · have hl := expect_nonneg (s := cells R) (f := fun p => H (p+y)) (fun p _ => (hi _).1)
    have hu := expect_le (f := fun p => H (p+y)) (cells_nonempty hR) (fun p _ => (hi _).2)
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hi 0]
  have hc : cells R ⊆ fund N := by
    intro p hp
    simp only [mem_cells,mem_fund] at hp ⊢
    omega
  have ht : Cycle N H := fun z i => congrArg (Int.cast (R := ℝ)) (inc_cycle N x y z i)
  have hn := hR.trans_le hN
  apply (sub_le_self _ (hi 0).1).trans
  rw [expect_eq_sum_div_card,cells_card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg hc fun _ _ _ => (hi _).1).trans_eq
    ((ht.sum_shift hn y).trans (sum_inc hn x y))

theorem blur_err (ht : Trace N k C) (hR : 0 < R) (u : Period N k) (y : Lattice)
    (he : ∀ p ∈ fund N, |err C u p - err C u 0| ≤ ε*N) (hn : 0 < N) :
    |blur R C u y| ≤ 2*R + ε*N := by
  have hp := he _ (rep_mem hn y)
  rw [(err_cycle ht u).eval_rep] at hp
  rw [show blur R C u y = (average R (height u) y - height u y) +
    (err C u y - err C u 0) from by unfold blur err height; ring]
  exact (abs_add_le ..).trans (add_le_add ((height_valid u).average_close hR y) hp)
end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Estimates over the initial sites. Only one outgoing rise occurs
at each site, and a spatial shift preserves the gradient-error sum. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus
open Moves (ey)
open SmoothGrid

variable {N R K : ℕ} [NeZero N] {k : Lattice} {C g : Lattice → ℝ}
  {a b c L ε : ℝ}

theorem tiltSize_pos [Nonempty (Period N k)] (g : Lattice → ℝ) :
    0 < tiltSize N k g := by
  have hn : 0 < N := NeZero.pos _
  exact mul_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty) (by positivity)

theorem rise_sum_le (g : Lattice → ℝ) (F : Period N k → Lattice → ℝ)
    (hf : ∀ u x, 0 ≤ F u x) :
    ∑ p ∈ sources N k, tilt g p.1 * F p.1 p.2 ≤ ∑ u, tilt g u * ∑ x ∈ fund N, F u x := by
  simp only [mul_sum]
  rw [← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (hf _ _))

theorem gradient_avg_le [Nonempty (Period N k)] (g : Lattice → ℝ)
    (hv : Valid Set.univ C) (hR : 0 < R) :
    siteAvg N (k := k) g (gradientError R C) ≤ 1 := by
  rw [siteAvg,div_le_iff₀ (tiltSize_pos g),one_mul,tiltSize,sum_mul]
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa [card_fund] using
    (sum_le_sum (s := fund N) fun x _ => gradientError_le hv hR u x)

theorem blur_sum_le (ht : Trace N k C) (hR : 0 < R) (K : ℕ)
    (u : Period N k) (b ε : ℝ) :
    (∑ p ∈ fund N, (nearError K R C u p + b +
        (if badShape C ε u then 10*(N:ℝ) else 0))) -
      (∑ p ∈ fund N, cellWork (blur R C u) u p) ≤
      (3 + 2*(K:ℝ)*(K+1)^2) * (∑ p ∈ fund N, gradientError R C u p) +
        b*(N:ℝ)^2 + (if badShape C ε u then 10*(N:ℝ) else 0) * (N:ℝ)^2 := by
  have hn : 0 < N := NeZero.pos _
  have he := sum_le_sum (s := fund N) (fun p _ => blur_cell R C u p)
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,(gradientError_cycle ht hR u).sum_shift hn ey] at he
  simp only [sum_add_distrib,nearError_sum ht hR hn,sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow]
  linarith only [he]

theorem rare_eq [Nonempty (Period N k)] (g C : Lattice → ℝ) (ε : ℝ) :
    (∑ u : Period N k, tilt g u * ((if badShape C ε u then 10*(N:ℝ) else 0) * (N:ℝ)^2)) /
        tiltSize N k g = 10 * rare (k := k) N g C ε := by
  have hn : 0 < N := NeZero.pos _
  rw [rare,sum_div,mul_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [tiltSize]
  split
  · have hp : 0 < ∑ v : Period N k, tilt g v := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    rw [tiltProb]
    field_simp
  simp

end AlternatingHeight.Heat.Torus
