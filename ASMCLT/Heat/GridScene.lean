module

public import ASMCLT.Heat.SmoothGrid
public import ASMLimitShape.AffineCollar
public import Mathlib.Algebra.Order.Chebyshev
public import ASMCLT.Heat.TensionGluing

@[expose] public section

noncomputable section
/-! The increment of a moving box average uses only the two end slices. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves

variable {s R : ℕ} {p q d e : Lattice} {w : Lattice → ℝ}

theorem telescope_line (f : ℤ → ℝ) (R : ℕ) :
    (∑ i ∈ Ico (0:ℤ) R, (f (i+1) - f i)) = f R - f 0 := by
  rw [Int.Ico_eq_finset_map,sum_map]
  simpa using sum_range_sub (fun i => f i) R

private theorem line_le (f : ℤ → ℝ) (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (R : ℕ) :
    |𝔼 i ∈ Ico (0:ℤ) R, (f (i+1) - f i)| ≤ 1/(R:ℝ) := by
  rw [expect_eq_sum_div_card,telescope_line,Int.card_Ico,abs_div]
  simp only [sub_zero,Int.toNat_natCast,abs_of_nonneg (show (0:ℝ) ≤ R by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
  rw [abs_le]
  constructor <;> linarith only [(h R).1,(h R).2,(h 0).1,(h 0).2]

theorem average_step (h : ∀ p, w p ∈ Set.Icc (0:ℝ) 1) (hR : 0 < R)
    (hd : d = ex ∨ d = ey) (p : Lattice) :
    |average R w (p+d) - average R w p| ≤ 1/(R:ℝ) := by
  have hu : (Ico (0:ℤ) R).Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast hR⟩⟩
  unfold average cells
  rw [← expect_sub_distrib, expect_product]
  rcases hd with rfl | rfl
  · rw [expect_comm]
    refine (abs_expect_le _ _).trans (expect_le hu fun j _ => ?_)
    have e (i : ℤ) : p+ex+(i,j) = p+(i+1,j) := by
      rw [add_assoc]
      simp [ex,add_comm]
    simp_rw [e]
    exact line_le (fun i => w (p+(i,j))) (fun _ => h _) _
  refine (abs_expect_le _ _).trans (expect_le hu fun i _ => ?_)
  have e (j : ℤ) : p+ey+(i,j) = p+(i,j+1) := by
    rw [add_assoc]
    simp [ey,add_comm]
  simp_rw [e]
  exact line_le (fun j => w (p+(i,j))) (fun _ => h _) _

theorem Valid.diff_step (h : Valid (latticeBox s s) w) (hR : 0 < R)
    (hd : d = ex ∨ d = ey) (he : e = ex ∨ e = ey) (p : Lattice) :
    |SmoothGrid.diff (SmoothGrid.smooth s R w) d (p+e) -
      SmoothGrid.diff (SmoothGrid.smooth s R w) d p| ≤ 1/(R:ℝ) := by
  rw [SmoothGrid.smooth,diff_average,diff_average]
  exact average_step (h.clamped.diff hd) hR he p

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! A common plane estimate over every translated square of mesh side k. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {k s : ℕ} {w : Lattice → ℝ} {p q x z d : Lattice} {C : ℝ}

private theorem preceding (hp : p ∈ latticeBox k k) (hn : p ≠ 0) :
    ∃ q ∈ latticeBox k k, ∃ d, (d = ex ∨ d = ey) ∧ p = q + d ∧
      q.1 + q.2 + 1 = p.1 + p.2 := by
  have := in_box.mp (box_iff.mpr hp)
  by_cases h : 0 < p.1
  · refine ⟨p-ex,box_iff.mp (in_box.mpr ?_),ex,Or.inl rfl,(sub_add_cancel ..).symm,?_⟩ <;>
      simp only [ex,Prod.fst_sub,Prod.snd_sub] <;> omega
  have hy : 0 < p.2 := by
    by_contra hf
    exact hn (Prod.ext (by change p.1 = 0; omega) (by change p.2 = 0; omega))
  refine ⟨p-ey,box_iff.mp (in_box.mpr ?_),ey,Or.inr rfl,(sub_add_cancel ..).symm,?_⟩ <;>
    simp only [ey,Prod.fst_sub,Prod.snd_sub] <;> omega

private theorem path_le (F : Lattice → ℝ)
    (hd : ∀ p ∈ latticeBox k k, ∀ d, d = ex ∨ d = ey → |F (p+d) - F p| ≤ C)
    (hp : p ∈ latticeBox k k) : |F p - F 0| ≤ ((p.1:ℝ)+p.2)*C := by
  induction hn : (p.1+p.2).toNat using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : p = 0
    · simp [hz]
    obtain ⟨q,hq,d,he,ha,hb⟩ := preceding hp hz
    have := in_box.mp (box_iff.mpr hq)
    have hi := ih _ (show (q.1+q.2).toNat < n by omega) hq rfl
    have heq : (q.1:ℝ) + q.2 + 1 = (p.1:ℝ) + p.2 := by exact_mod_cast hb
    apply (abs_sub_le _ (F q) _).trans
    rw [← heq,ha]
    exact (add_le_add (hd q hq d he) hi).trans_eq (by ring)

theorem path_bound (F : Lattice → ℝ) (hc : 0 ≤ C)
    (hd : ∀ p ∈ latticeBox k k, ∀ d, d = ex ∨ d = ey → |F (p+d) - F p| ≤ C)
    (hp : p ∈ latticeBox k k) : |F p - F 0| ≤ 2*k*C := by
  have := in_box.mp (box_iff.mpr hp)
  exact (path_le F hd hp).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show p.1+p.2 ≤ 2*k by omega)) hc)

private theorem slope_change (hw : Valid (latticeBox s s) w) (hk : 0 < k)
    (a : Lattice) (hd : d = ex ∨ d = ey) (hp : p ∈ latticeBox k k) :
    |diff (smooth s (k^2) w) d (a+p) - diff (smooth s (k^2) w) d a| ≤ 2/(k:ℝ) := by
  let F (x : Lattice) := diff (smooth s (k^2) w) d (a+x)
  have h (x) (_ : x ∈ latticeBox k k) (e) (he : e = ex ∨ e = ey) :
      |F (x+e) - F x| ≤ 1/((k^2:ℕ):ℝ) := by
    unfold F
    rw [← add_assoc]
    exact hw.diff_step (pow_pos hk 2) hd he _
  have ht := path_bound F (by positivity) h hp
  unfold F at ht
  rw [add_zero,Nat.cast_pow] at ht
  exact ht.trans_eq (by field_simp)

theorem Valid.affine (hw : Valid (latticeBox s s) w) (hk : 0 < k) (a : Lattice)
    (hp : p ∈ latticeBox k k) (hz : z ∈ latticeBox k k) :
    let u := SmoothGrid.smooth s (k^2) w
    |u (a+z) - u a - planeAt (SmoothGrid.grad u (a+p)).1 (SmoothGrid.grad u (a+p)).2 z| ≤ 8 := by
  intro u
  let P := SmoothGrid.grad u (a+p)
  let F (x : Lattice) := u (a+x) - u a - planeAt P.1 P.2 x
  have h (x) (hx : x ∈ latticeBox k k) (d) (hd : d = ex ∨ d = ey) :
      |F (x+d) - F x| ≤ 4/(k:ℝ) := by
    have he : F (x+d) - F x = SmoothGrid.diff u d (a+x) - SmoothGrid.diff u d (a+p) := by
      rcases hd with rfl|rfl <;>
        simp [F,P,planeAt,SmoothGrid.grad,SmoothGrid.diff,ex,ey,add_assoc] <;> ring
    rw [he]
    apply (abs_sub_le _ (SmoothGrid.diff u d a) _).trans
    rw [abs_sub_comm (SmoothGrid.diff u d a)]
    exact (add_le_add (slope_change hw hk a hd hx)
      (slope_change hw hk a hd hp)).trans_eq (by ring)
  have ht := path_bound F (by positivity) h hz
  have h₀ : F 0 = 0 := by simp [F,planeAt]
  rw [h₀,sub_zero] at ht
  exact ht.trans_eq (by field_simp; ring)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Entropy of an interior tile, averaged over the board and the forward
shifts. The slope used here is that of the smoothed mean. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {n s k R : ℕ} {S : Finset Lattice} {W : ASM n} {a p z : Lattice}

theorem mean_shift (S : Finset Lattice) (W : ASM n) (a p z : Lattice) :
    Board.mean S W (a+p) z = Board.mean S W a (p+z) - Board.mean S W a p := by
  unfold Board.mean
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun x _ => ?_
  simp only [Board.disp,Board.anchored,Int.cast_sub,add_assoc]
  ring

theorem translated_mean (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hs : k ≤ s) (h : ∀ y ∈ cells R, p+y ∈ Moves.box (s-k))
    (hz : z ∈ latticeBox k k) :
    (𝔼 y ∈ cells R, 𝔼 x : Board S W, ((Embed.restrict k (a+(p+y)) x.val).valAt z:ℝ)) =
      smooth s R (Board.mean S W a) (p+z) - smooth s R (Board.mean S W a) p := by
  unfold smooth average
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun y hy => ?_
  have hp := in_box.mp (h y hy)
  have hp' : p+y ∈ latticeBox s s := box_iff.mp (in_box.mpr (by omega))
  have hz' : p+y+z ∈ latticeBox s s := by
    have := in_box.mp (box_iff.mpr hz)
    exact box_iff.mp (in_box.mpr (by simp only [Prod.fst_add,Prod.snd_add] at *; omega))
  rw [Board.mean_restrict _ _ _ hz,mean_shift,add_right_comm p z,
    Function.comp_apply,Function.comp_apply,clamp_eq hp',clamp_eq hz']

theorem expect_pairs {I J : Type} [Fintype J] (Y : Finset I) (f : I → J → ℝ) :
    (𝔼 t : ↥Y × J, f t.1 t.2) = 𝔼 y ∈ Y, 𝔼 x, f y x := by
  rw [← univ_product_univ,expect_product,expect_eq_sum_div_card,expect_eq_sum_div_card,
    card_univ,Fintype.card_coe,← sum_attach Y,attach_eq_univ]

theorem translated_upper (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hk : 0 < k) (hs : k ≤ s) (h : ∀ y ∈ cells (k^2), p+y ∈ Moves.box (s-k)) :
    (𝔼 y ∈ cells (k^2), 𝔼 x : Board S W,
      Entropy.logCount (Embed.restrict k (a+(p+y)) x.val)) ≤
      (k:ℝ)^2 * entropy (grad (smooth s (k^2) (Board.mean S W a)) p) +
        Entropy.price k * 12 := by
  let X (t : ↥(cells (k^2)) × Board S W) := Embed.restrict k (a+(p+t.1.val)) t.2.val
  have h₀ : Nonempty ↥(cells (k^2)) := (cells_nonempty (pow_pos hk 2)).to_subtype
  have hw := (mean_valid S W a).box s
  let u := smooth s (k^2) (Board.mean S W a)
  have hg : grad u p ∈ ASM.Paper.square := (hw.smooth (pow_pos hk 2)).grad p
  have hx : (grad u p).1 ∈ Set.Icc (0:ℝ) 1 := ⟨hg.1.1,hg.2.1⟩
  have hy : (grad u p).2 ∈ Set.Icc (0:ℝ) 1 := ⟨hg.1.2,hg.2.2⟩
  rw [← expect_pairs (cells (k^2))
    (fun y (x : Board S W) => Entropy.logCount (Embed.restrict k (a+(p+y)) x.val)),
    show (12:ℝ) = 8+4 by norm_num]
  refine Entropy.affine_average_upper X hk hx hy ?_
  intro z hz
  unfold X
  rw [expect_pairs (cells (k^2))
    (fun y (x : Board S W) => ((Embed.restrict k (a+(p+y)) x.val).valAt z:ℝ)),
    translated_mean S W a hs h hz.1]
  have he := hw.affine hk p (box_origin k k) hz.1
  simpa only [grad,Prod.mk_zero_zero,add_zero] using he

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! The cost of oscillation on the perimeter of an integer square.
From the lower corner to each point one needs at most two sides. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Sweep

variable {c p q : Lattice} {r : ℕ} {F : Lattice → ℝ} {x y : ℤ}

def lowerCorner (c : Lattice) (r : ℕ) : Lattice := (c.1-r,c.2-r)

def disk (c : Lattice) (r : ℕ) := (Sweep.square c r).filter (Inside c r)

def rim (c : Lattice) (r : ℕ) := disk c (r+1) \ disk c r

theorem mem_disk : p ∈ disk c r ↔ Inside c r p :=
  mem_filter.trans ⟨And.right,fun h => ⟨h.mem,h⟩⟩

theorem mem_rim : p ∈ rim c r ↔ p ∈ Sweep.square c r ∧ ¬ Inside c r p := by
  simp only [rim,mem_sdiff,mem_disk,mem_square,Inside]
  omega

theorem corner_box : lowerCorner c r+p ∈ Sweep.square c r ↔ p ∈ latticeBox (2*r) (2*r) := by
  rw [mem_square,box_membership]
  simp only [abs_le,lowerCorner,Prod.fst_add,Prod.snd_add]
  omega

theorem corner_rim :
    lowerCorner c r+p ∈ rim c r ↔ p ∈ latticeBoundary (2*r) (2*r) := by
  rw [mem_rim,corner_box]
  apply and_congr_right
  intro hp
  have := box_membership.mp hp
  simp only [Inside,lowerCorner,Prod.fst_add,Prod.snd_add,abs_lt]
  omega

def gridEnergy (F : Lattice → ℝ) (U : Finset Lattice) :=
  ∑ z ∈ U, ‖grad F z‖^2

theorem gridEnergy_nonneg (F : Lattice → ℝ) (U : Finset Lattice) : 0 ≤ gridEnergy F U :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem gridEnergy_mono {U V : Finset Lattice} (h : U ⊆ V) :
    gridEnergy F U ≤ gridEnergy F V :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

private theorem along_side (F : Lattice → ℝ) {U : Finset Lattice} (f : ℤ → Lattice)
    (hf : Function.Injective f) (hx : 0 ≤ x) (hx' : x ≤ 2*r)
    (hm : ∀ i ∈ Ico 0 x, f i ∈ U)
    (hd : ∀ i : ℤ, |F (f (i+1)) - F (f i)| ≤ ‖grad F (f i)‖) :
    |F (f x) - F (f 0)|^2 ≤ 2*r * gridEnergy F U := by
  have ht := telescope_line (fun i => F (f i)) x.toNat
  rw [Int.toNat_of_nonneg hx] at ht
  rw [← ht]
  have hs : (Ico 0 x).image f ⊆ U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact hm _ hi
  have h := gridEnergy_mono (F := F) hs
  unfold gridEnergy at h
  rw [sum_image hf.injOn] at h
  refine (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hd i)) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul ?_ h
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [Int.card_Ico,sub_zero]
  exact_mod_cast (show x.toNat ≤ 2*r by omega)

private theorem horizontal (F : Lattice → ℝ) (c : Lattice)
    (hx : 0 ≤ x) (hx' : x ≤ 2*r) (hy : y = 0 ∨ y = 2*r) :
    |F (lowerCorner c r+(x,y)) - F (lowerCorner c r+(0,y))|^2 ≤
      2*r * gridEnergy F (rim c r) := by
  refine along_side F (fun i => lowerCorner c r+(i,y))
    (fun i j h => congrArg Prod.fst (add_left_cancel h)) hx hx' ?_ ?_
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    rw [corner_rim]
    exact ⟨box_membership.mpr (by omega),by omega⟩
  intro i
  rw [Prod.norm_def]
  apply le_max_of_le_left
  simp [grad,diff,ex,add_assoc]

private theorem vertical (F : Lattice → ℝ) (c : Lattice)
    (hx : x = 0 ∨ x = 2*r) (hy : 0 ≤ y) (hy' : y ≤ 2*r) :
    |F (lowerCorner c r+(x,y)) - F (lowerCorner c r+(x,0))|^2 ≤
      2*r * gridEnergy F (rim c r) := by
  refine along_side F (fun j => lowerCorner c r+(x,j))
    (fun i j h => congrArg Prod.snd (add_left_cancel h)) hy hy' ?_ ?_
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    rw [corner_rim]
    exact ⟨box_membership.mpr (by omega),by omega⟩
  intro j
  rw [Prod.norm_def]
  apply le_max_of_le_right
  simp [grad,diff,ey,add_assoc]

private theorem two_legs {a b c L : ℝ} (h : |a-b|^2 ≤ L) (g : |b-c|^2 ≤ L) :
    |a-c|^2 ≤ 4*L := by
  rw [sq_abs] at h g ⊢
  linarith only [h,g,sq_nonneg (a-2*b+c)]

private theorem from_corner (F : Lattice → ℝ) (c : Lattice)
    (hp : p ∈ latticeBoundary (2*r) (2*r)) :
    |F (lowerCorner c r+p) - F (lowerCorner c r)|^2 ≤
      4 * (2*r * gridEnergy F (rim c r)) := by
  obtain ⟨x,y⟩ := p
  have hb := box_membership.mp hp.1
  have he : x = 0 ∨ x = 2*r ∨ y = 0 ∨ y = 2*r := by
    have := hp.2
    omega
  have hx' : x ≤ 2*r := by omega
  have hy' : y ≤ 2*r := by omega
  by_cases hx : x = 0 ∨ x = 2*r
  · have h := horizontal (y := 0) F c hb.1 hx' (Or.inl rfl)
    rw [Prod.mk_zero_zero,add_zero] at h
    exact two_legs (vertical F c hx hb.2.2.1 hy') h
  have h := vertical (x := 0) F c (Or.inl rfl) hb.2.2.1 hy'
  rw [Prod.mk_zero_zero,add_zero] at h
  exact two_legs (horizontal F c hb.1 hx' (by omega)) h

theorem perimeter_cost (F : Lattice → ℝ) (c : Lattice)
    (hp : p ∈ latticeBoundary (2*r) (2*r)) (hq : q ∈ latticeBoundary (2*r) (2*r)) :
    |F (lowerCorner c r+p) - F (lowerCorner c r+q)|^2 ≤
      32*r * gridEnergy F (rim c r) := by
  have h := from_corner F c hq
  rw [abs_sub_comm] at h
  exact (two_legs (from_corner F c hp) h).trans_eq (by ring)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Find a perimeter of low oscillation by averaging first over radii
and then over disjoint dyadic annuli. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Sweep

variable {c : Lattice} {m n r : ℕ} {F : Lattice → ℝ} {U : Finset Lattice}

private theorem increment (f : ℕ → ℝ) (hn : 0 < n) :
    ∃ i < n, f (i+1) - f i ≤ (f n - f 0)/n := by
  have h : (∑ i ∈ range n, (f (i+1) - f i)) ≤ ∑ _i ∈ range n, (f n - f 0)/n := by
    rw [sum_range_sub,sum_const,nsmul_eq_mul,card_range,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨i,hi,hf⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') h
  exact ⟨i,mem_range.mp hi,hf⟩

theorem disk_mono (h : m ≤ n) : disk c m ⊆ disk c n := by
  intro p hp
  have := mem_disk.mp hp
  apply mem_disk.mpr
  unfold Inside at *
  omega

theorem rim_increment (F : Lattice → ℝ) (c : Lattice) (r : ℕ) :
    gridEnergy F (rim c r) = gridEnergy F (disk c (r+1)) - gridEnergy F (disk c r) := by
  apply eq_sub_of_add_eq
  exact sum_sdiff (disk_mono (Nat.le_succ _))

theorem perimeter_annulus (F : Lattice → ℝ) (c : Lattice) (hr : 0 < r) :
    ∃ t, r ≤ t ∧ t < 2*r ∧
      ∀ p ∈ latticeBoundary (2*t) (2*t), ∀ q ∈ latticeBoundary (2*t) (2*t),
      |F (lowerCorner c t+p) - F (lowerCorner c t+q)|^2 ≤
        64 * (gridEnergy F (disk c (2*r)) - gridEnergy F (disk c r)) := by
  obtain ⟨i,hi,h⟩ := increment (fun i => gridEnergy F (disk c (r+i))) hr
  rw [← add_assoc,← rim_increment,← two_mul,add_zero] at h
  refine ⟨r+i,by omega,by omega,fun p hp q hq => (perimeter_cost F c hp hq).trans ?_⟩
  have hi' : (↑(r+i) : ℝ) ≤ 2*r := by exact_mod_cast (show r+i ≤ 2*r by omega)
  have hn := gridEnergy_nonneg F (rim c (r+i))
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < r)).mp h
  nlinarith only [hh,mul_le_mul_of_nonneg_right hi' hn]

theorem perimeter_pigeonhole (F : Lattice → ℝ) (hr : 0 < r) (hm : 0 < m)
    (hc : Sweep.square c (2^m*r) ⊆ U) :
    ∃ t, r ≤ t ∧ t < 2^m*r ∧
      ∀ p ∈ latticeBoundary (2*t) (2*t), ∀ q ∈ latticeBoundary (2*t) (2*t),
      |F (lowerCorner c t+p) - F (lowerCorner c t+q)|^2 ≤
        64 * (∑ z ∈ U, ‖grad F z‖^2)/m := by
  obtain ⟨i,hi,h⟩ := increment (fun i => gridEnergy F (disk c (2^i*r))) hm
  have hpow (j : ℕ) : 2^(j+1)*r = 2*(2^j*r) := by rw [pow_succ']; ring
  rw [hpow] at h
  obtain ⟨t,hl,hu,ht⟩ := perimeter_annulus F c (show 0 < 2^i*r by positivity)
  have hs : disk c (2^m*r) ⊆ U := fun p hp => hc (mem_disk.mp hp).mem
  have he := (sub_le_self _ (gridEnergy_nonneg F (disk c (2^0*r)))).trans
    (gridEnergy_mono (F := F) hs)
  refine ⟨t,le_trans ?_ hl,lt_of_lt_of_le hu ?_,fun p hp q hq => (ht p hp q hq).trans ?_⟩
  · exact le_mul_of_one_le_left hr.le (one_le_pow₀ (by decide))
  · rw [← hpow]
    exact Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide) hi)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right he (by positivity)))
    (by norm_num)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! The local variational inequality and its discrete integration by parts. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour Embed

def NearMax (s : ℕ) (u : Lattice → ℝ) (E : ℝ) : Prop :=
  ∀ w, Valid (latticeBox s s) w → Set.EqOn w u (latticeBoundary s s) →
    ∑ z ∈ cells s, entropy (grad w z) ≤ ∑ z ∈ cells s, entropy (grad u z) + E

variable {s : ℕ} {F : Lattice → ℝ} {d : Lattice}

theorem shifted_sum (hb : ∀ p ∈ latticeBoundary s s, F p = 0)
    (hd : d = 0 ∨ d = ex ∨ d = ey) (a : Lattice → ℝ) :
    ∑ p ∈ cells s, a p * F (p+d) = ∑ p ∈ sites s, a (p-d) * F p := by
  have sub : sites s ⊆ (cells s).image (·+d) := by
    intro p hp
    refine mem_image.mpr ⟨p-d,mem_cells.mpr ?_,sub_add_cancel _ _⟩
    have := interior.mp hp
    rcases hd with rfl|rfl|rfl <;> simp [ex,ey] <;> omega
  rw [sum_subset sub, sum_image (add_left_injective d).injOn]
  · simp only [add_sub_cancel_right]
  · intro p hp hx
    rw [hb p (boundary_iff.mpr ⟨?_,hx⟩),mul_zero]
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have := mem_cells.mp hq
    rw [in_box]
    rcases hd with rfl|rfl|rfl <;> simp [ex,ey] <;> omega

theorem parts_dir (hb : ∀ p ∈ latticeBoundary s s, F p = 0)
    (hd : d = ex ∨ d = ey) (a : Lattice → ℝ) :
    ∑ p ∈ cells s, a p * diff F d p =
      -∑ p ∈ sites s, (a p - a (p-d)) * F p := by
  have h := shifted_sum hb (d := 0) (Or.inl rfl) a
  simp only [add_zero,sub_zero] at h
  simp only [diff,mul_sub,sub_mul,sum_sub_distrib,shifted_sum hb (Or.inr hd) a,h,neg_sub]

abbrev Flux := Plane →L[ℝ] ℝ

def divFlux (A : Lattice → Flux) (p : Lattice) :=
  (A p - A (p-ex)) (1,0) + (A p - A (p-ey)) (0,1)

theorem parts (hb : ∀ p ∈ latticeBoundary s s, F p = 0) (A : Lattice → Flux) :
    ∑ p ∈ cells s, A p (grad F p) = -∑ p ∈ sites s, divFlux A p * F p := by
  have dec (p : Lattice) : grad F p =
      diff F ex p • ((1,0) : Plane) + diff F ey p • ((0,1) : Plane) := by
    ext <;> simp [grad]
  simp only [dec,map_add,map_smul,smul_eq_mul,mul_comm (diff F _ _),sum_add_distrib,
    parts_dir hb (d := ex) (Or.inl rfl),parts_dir hb (d := ey) (Or.inr rfl),
    divFlux,sub_apply,add_mul,neg_add]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Axis coordinates and contraction of Hessians in the continuum limit. -/

open ASM.Paper ASM.Paper.Surface

namespace AlternatingHeight.Heat.SmoothGrid

def vec (z : Lattice) : Plane := (z.1,z.2)

def coords (L : Flux) : Plane := (L (1,0),L (0,1))

def tracePair (B H : Plane →L[ℝ] Flux) :=
  B (coords (H (1,0))) (1,0) + B (coords (H (0,1))) (0,1)

def divided (φ : Plane → ℝ) (x : Plane) (h : ℝ) (z : Lattice) :=
  φ (x + h • vec z) / h

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Centered coordinates on the rescaled lattice. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {s r : ℕ} {p q : Lattice} {ι : Type*}

def loc (s : ℕ) (p : Lattice) : Plane := (s:ℝ)⁻¹ • vec p - (1/2,1/2)

theorem loc_add (s : ℕ) (p q : Lattice) :
    loc s (p+q) = loc s p + (s:ℝ)⁻¹ • vec q := by
  have h : vec (p+q) = vec p + vec q := by ext <;> simp [vec]
  rw [loc,h,smul_add,loc]
  abel

theorem loc_fst (s : ℕ) (p : Lattice) : (loc s p).1 = (p.1:ℝ)/s - 1/2 := by
  simp [loc,vec,div_eq_inv_mul]

theorem loc_snd (s : ℕ) (p : Lattice) : (loc s p).2 = (p.2:ℝ)/s - 1/2 := by
  simp [loc,vec,div_eq_inv_mul]

theorem loc_dist (s : ℕ) (p q : Lattice) :
    dist (loc s p) (loc s q) = ‖vec p - vec q‖ / (s:ℝ) := by
  rw [dist_eq_norm,loc,loc,sub_sub_sub_cancel_right,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (s:ℝ)⁻¹),div_eq_inv_mul]

theorem loc_near (hs : 0 < s) (hd : dist (loc s p) (loc s q) ≤ (r:ℝ)/s) :
    q ∈ Sweep.square p r := by
  rw [loc_dist, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hs),Prod.norm_def,max_le_iff,
    Real.norm_eq_abs,Real.norm_eq_abs] at hd
  rw [Sweep.mem_square,abs_sub_comm,abs_sub_comm q.2]
  simp only [vec,Prod.fst_sub,Prod.snd_sub] at hd
  exact_mod_cast hd

theorem loc_bounds (hs : 0 < s) (hp : loc s p ∈ closedBall 0 (1/8)) :
    3*(s:ℤ) ≤ 8*p.1 ∧ 8*p.1 ≤ 5*(s:ℤ) ∧ 3*(s:ℤ) ≤ 8*p.2 ∧ 8*p.2 ≤ 5*(s:ℤ) := by
  have h (x : ℤ) (hx : |(x:ℝ)/s-1/2| ≤ 1/8) :
      3*(s:ℤ) ≤ 8*x ∧ 8*x ≤ 5*(s:ℤ) := by
    rw [abs_le] at hx
    have h₁ := (le_div_iff₀ (Nat.cast_pos.mpr hs : (0:ℝ) < s)).mp
      (show (3:ℝ)/8 ≤ x/s by linarith)
    have h₂ := (div_le_iff₀ (Nat.cast_pos.mpr hs : (0:ℝ) < s)).mp
      (show (x:ℝ)/s ≤ 5/8 by linarith)
    exact_mod_cast (show 3*(s:ℝ) ≤ 8*x ∧ 8*(x:ℝ) ≤ 5*s by constructor <;> linarith)
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,loc_fst,loc_snd,
    Real.norm_eq_abs,Real.norm_eq_abs] at hp
  exact ⟨(h p.1 hp.1).1,(h p.1 hp.1).2,h p.2 hp.2⟩

theorem loc_box (hs : 0 < s) (hp : loc s p ∈ closedBall 0 (1/8)) :
    p ∈ latticeBox s s := by
  have := loc_bounds hs hp
  exact box_membership.mpr (by omega)

def EquiGrid (l : Filter ι) (s : ι → ℕ) (F : ι → Lattice → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l,
    ∀ p, loc (s i) p ∈ closedBall 0 (1/8) → ∀ q, loc (s i) q ∈ closedBall 0 (1/8) →
      dist (loc (s i) p) (loc (s i) q) ≤ δ → |F i p - F i q| ≤ ε

def OnGrid (l : Filter ι) (s : ι → ℕ) (F : ι → Lattice → ℝ) (G : Plane → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    ∀ p, loc (s i) p ∈ closedBall 0 (1/8) → |F i p - G (loc (s i) p)| ≤ ε

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Flatness of the unscaled mean on an integer square. Reanchoring at
a corner changes only the intercept of the affine approximation. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid

variable {n R r : ℕ} {S : Finset Lattice} {W : ASM n}
  {c z : Lattice} {p : Plane} {δ θ b : ℝ}

def Flat (S : Finset Lattice) (W : ASM n) (c : Lattice) (R : ℕ) (p : Plane) (δ : ℝ) :=
  ∃ b : ℝ, ∀ z ∈ Sweep.square c R,
    |Board.mean S W 0 z - (planeAt p.1 p.2 z + b)| ≤ δ * (2*R)

theorem Flat.mono {δ' : ℝ} (h : Flat S W c R p δ) (hd : δ ≤ δ') :
    Flat S W c R p δ' := by
  obtain ⟨b,h⟩ := h
  exact ⟨b,fun z hz => (h z hz).trans (mul_le_mul_of_nonneg_right hd (by positivity))⟩

theorem mean_reanchor (S : Finset Lattice) (W : ASM n) (a z : Lattice) :
    Board.mean S W a z = Board.mean S W 0 (a+z) - Board.mean S W 0 a := by
  simpa only [zero_add] using mean_shift S W 0 a z

theorem Flat.anchored (h : Flat S W c R p δ) :
    ∃ b : ℝ, ∀ z ∈ latticeBox (2*R) (2*R),
      |Board.mean S W (lowerCorner c R) z - (planeAt p.1 p.2 z + b)| ≤ δ * (2*R) := by
  obtain ⟨b,h⟩ := h
  let a := lowerCorner c R
  refine ⟨planeAt p.1 p.2 a + b - Board.mean S W 0 a,fun z hz => ?_⟩
  have he : planeAt p.1 p.2 (a+z) = planeAt p.1 p.2 a + planeAt p.1 p.2 z := by
    simp [planeAt]; ring
  rw [mean_reanchor]
  apply le_trans _ (h (a+z) (corner_box.mpr hz))
  rw [he]
  exact le_of_eq (congrArg abs (by unfold a; ring))

theorem loc_shifted (hR : 0 < R) (c z : Lattice) :
    loc (2*R) (z-lowerCorner c R) = ((2*(R:ℝ))⁻¹) • (vec z - vec c) := by
  ext <;> simp [loc,vec,lowerCorner] <;> field_simp <;> ring

theorem loc_reduced (hR : 0 < R) (hθ : 0 < θ)
    (hz : z ∈ Sweep.square c ⌊θ*R⌋₊) :
    ‖loc (2*R) (z-lowerCorner c R)‖ ≤ θ := by
  have h : ‖vec z - vec c‖ ≤ ⌊θ*R⌋₊ := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [vec,Prod.fst_sub,Prod.snd_sub]
    exact_mod_cast Sweep.mem_square.mp hz
  rw [loc_shifted hR,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2*(R:ℝ))⁻¹),
    ← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  exact h.trans ((Nat.floor_le (by positivity)).trans (by gcongr; linarith))

theorem Flat.of_shrunk (hR : 0 < R) (hθ : 0 < θ) (hu : θ < 1/16)
    (h : ∀ z ∈ latticeBox (2*R) (2*R), ‖loc (2*R) z‖ ≤ θ →
      |Board.mean S W (lowerCorner c R) z - (planeAt p.1 p.2 z + b)| ≤
        δ * (2*⌊θ*R⌋₊)) :
    Flat S W c ⌊θ*R⌋₊ p δ := by
  let a := lowerCorner c R
  refine ⟨b + Board.mean S W 0 a - planeAt p.1 p.2 a, fun z hz => ?_⟩
  have hl := loc_reduced hR hθ hz
  have hq : z-a ∈ latticeBox (2*R) (2*R) :=
    loc_box (by positivity) (by rw [Metric.mem_closedBall,dist_zero_right]; exact hl.trans (by linarith))
  have he : planeAt p.1 p.2 (z-a) = planeAt p.1 p.2 z - planeAt p.1 p.2 a := by
    simp [planeAt]; ring
  apply le_trans _ (h (z-a) hq hl)
  rw [mean_reanchor S W (lowerCorner c R) (z-a),he]
  change _ ≤ |Board.mean S W 0 (a+(z-a)) - Board.mean S W 0 a - _|
  rw [add_sub_cancel]
  exact le_of_eq (congrArg abs (by ring))

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! An affine approximation on a comparable square controls the mean
of every displacement from its center. -/

open ASM.Paper ASM.Paper.Surface Finset

namespace AlternatingHeight.Heat.SmoothGrid

variable {n t r : ℕ} {S : Finset Lattice} {W : ASM n}
  {c z : Lattice} {p q : Plane} {ε α θ : ℝ}

theorem plane_drift (he : 0 ≤ ε) (hp : ‖q-p‖ ≤ ε) (hz : z ∈ Sweep.square c r) :
    |planeAt q.1 q.2 (z-c) - planeAt p.1 p.2 (z-c)| ≤ 2*ε*r := by
  obtain ⟨ha,hb⟩ := Sweep.mem_square.mp hz
  rw [Prod.norm_def,max_le_iff] at hp
  have e : planeAt q.1 q.2 (z-c) - planeAt p.1 p.2 (z-c) =
      (q-p).1 * ((z.1-c.1:ℤ):ℝ) + (q-p).2 * ((z.2-c.2:ℤ):ℝ) := by
    simp [planeAt]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,show 2*ε*r = ε*r+ε*r by ring]
  exact add_le_add (mul_le_mul hp.1 (by exact_mod_cast ha) (abs_nonneg _) he)
    (mul_le_mul hp.2 (by exact_mod_cast hb) (abs_nonneg _) he)

def MeanNear (S : Finset Lattice) (W : ASM n) (c : Lattice) (p : Plane) (α : ℝ) (r : ℕ) :=
  ∀ z ∈ Sweep.square c r, |Board.mean S W 0 z - Board.mean S W 0 c -
    planeAt p.1 p.2 (z-c)| ≤ α*r

theorem Flat.displacement (hf : Flat S W c t q ε) (he : 0 ≤ ε) (hp : ‖q-p‖ ≤ ε)
    (hr : r ≤ t) (ht : θ*t ≤ 2*r) (hu : θ < 1/16) (hα : 0 < α) (hε : ε = θ*α/12) :
    MeanNear S W c p α r := by
  rintro z hz
  obtain ⟨b,hb⟩ := hf
  have hc : c ∈ Sweep.square c t := by simp [Sweep.mem_square]
  have hz' : z ∈ Sweep.square c t := by
    have := Sweep.mem_square.mp hz
    rw [Sweep.mem_square]
    omega
  have hl : planeAt q.1 q.2 (z-c) = planeAt q.1 q.2 z - planeAt q.1 q.2 c := by
    simp [planeAt]
    ring
  have h₁ := abs_le.mp (hb c hc)
  have h₂ := abs_le.mp (hb z hz')
  have h₃ := abs_le.mp (plane_drift he hp hz)
  have h₄ : 4*ε*t + 2*ε*r ≤ α*r := by
    rw [hε]
    linarith only [mul_le_mul_of_nonneg_left ht hα.le,
      mul_le_mul_of_nonneg_right hu.le (show 0 ≤ α*r by positivity),show 0 ≤ α*r by positivity]
  rw [hl] at h₃
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Data for the one-step compactness argument. Heights are in lattice
units and the excess is divided by D = δ s. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

structure Scene where
  s : ℕ
  m : ℕ
  p : Plane
  b : ℝ
  δ : ℝ
  E : ℝ
  u : Lattice → ℝ

def Scene.D (X : Scene) := X.δ * X.s

def Scene.line (X : Scene) (z : Lattice) := planeAt X.p.1 X.p.2 z + X.b

def Scene.F (X : Scene) (z : Lattice) := (X.u z - X.line z) / X.D

structure Scene.Good (X : Scene) : Prop where
  side : 0 < X.s
  levels : 0 < X.m
  pos : 0 < X.δ
  nonneg : 0 ≤ X.E
  valid : Valid Set.univ X.u
  near : NearMax X.s X.u X.E
  flat : ∀ z ∈ latticeBox X.s X.s, |X.u z - X.line z| ≤ X.D

theorem Scene.Good.D_pos {X : Scene} (h : X.Good) : 0 < X.D :=
  mul_pos h.pos (by exact_mod_cast h.side)

theorem Scene.Good.bound {X : Scene} (h : X.Good) (p) (hp : p ∈ latticeBox X.s X.s) :
    |X.F p| ≤ 1 := by
  rw [Scene.F,abs_div,abs_of_pos h.D_pos,div_le_one h.D_pos]
  exact h.flat p hp

variable {ι : Type*}

structure Scale (l : Filter ι) (X : ι → Scene) (p₀ : Plane) : Prop where
  good : ∀ᶠ i in l, (X i).Good
  side : Tendsto (fun i => (X i).s) l atTop
  slope : Tendsto (fun i => (X i).p) l (𝓝 p₀)
  flat : Tendsto (fun i => (X i).δ) l (𝓝 0)
  levels : Tendsto (fun i => ((X i).m:ℝ) / (X i).D) l (𝓝 0)
  err : Tendsto (fun i => (X i).E / ((X i).δ^4 * ((X i).s:ℝ)^2)) l (𝓝 0)
  cut : Tendsto (fun i => 1 / ((X i).δ^4 * (X i).m)) l (𝓝 0)

end AlternatingHeight.Heat.SmoothGrid
