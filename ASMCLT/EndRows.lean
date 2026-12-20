module

public import ASMCLT.Supremum
public import ASMCLT.Tent
public import ASMCLT.Lengths

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Moves

section
/-! The sum of the Laplacian changes by at least the height difference
on the inner boundary. Each direction counts its own exposed sites. -/

open Contour

variable {n : ℕ} {M N : ASM n} {S : Finset Lattice}

def rowSites (n k : ℕ) := (sites n).filter fun p => p.1 = (k:ℤ)+1

def row (k : ℕ) (M : ASM n) : ℝ := ∑ p ∈ rowSites n k, (table M p : ℝ)
end

section
/-! Comparison for a single reveal. The second test can use the entire board. -/

open Contour

variable {n k : ℕ} {S : Finset Lattice} {F G : ASM n → ℝ}

theorem inc_nonneg (hn : 0 < n) (hf : IncFree S F) (hg : IncFree S G)
    (hz : ∀ W, ∑ M ∈ completions S W, F M = 0) :
    0 ≤ ∑ M, F M * G M := by
  rw [← sum_fiberwise univ (completions S)]
  apply sum_nonneg
  intro C _
  by_cases he : ∃ W, completions S W = C
  · obtain ⟨W,rfl⟩ := he
    have h := pins_assoc hn W hf hg
    rw [hz,zero_mul] at h
    have hp : (0:ℝ) < #(completions S W) := by
      exact_mod_cast card_pos.mpr ⟨W,completes.mpr (Fixed.refl S W)⟩
    have he : (univ.filter fun M => completions S M = completions S W) = completions S W := by
      ext M
      simp only [mem_filter,mem_univ,true_and,completes]
      rw [eq_comm,same_pins]
    rw [he]
    exact nonneg_of_mul_nonneg_right h hp
  have h : (univ.filter fun M => completions S M = C) = ∅ :=
    filter_eq_empty_iff.mpr fun M _ h => he ⟨M,h⟩
  rw [h,sum_empty]
end

section
/-! Summed over all reveals, each interval pays only its length. -/

open Contour

variable {n : ℕ} {M N : ASM n} {p : Mark n}

theorem inc_row (S : Finset Lattice) (k : ℕ) : IncFree S (n := n) (row k) :=
  fun _ _ h => sum_le_sum fun _ hp =>
    Int.cast_le.mpr (h.le _ (subset (mem_filter.mp hp).1))
end

section
/-! Subtract the imbalances of the two horizontal interval rules. -/

open Contour

variable {n k : ℕ} {p : Lattice} {M : ASM n}

def line (n : ℕ) (i : ℤ) := (sites n).filter fun p => p.1 = i

theorem line_rev (i : ℤ) : across (line n i) n = line n (n-i) := by
  ext x
  obtain ⟨p,rfl⟩ : ∃ p, x = rev n p := ⟨rev n x,by simp⟩
  rw [mem_across,line,line,mem_filter,mem_filter,rev_sites]
  simp [rev]

theorem flat_row (M : ASM n) (hp : p ∈ sites n) :
    freeFlux (line n p.1) M p = ↑((
      if table M (p-ex) < table M p ∧ table M (p+ex) = table M p ∧
        table M (p+ey) = table M p then 1 else 0) -
      (if table M (p+ex) > table M p ∧ table M (p-ex) = table M p ∧
        table M (p-ey) = table M p then 1 else 0) : ℤ) := by
  obtain ⟨ha,_,hb,_⟩ := neighbors hp
  have hi := (steps M (p-ex)).1
  rw [sub_add_cancel] at hi
  have ho := (steps M p).1
  have up : Rise M p ∧ reach M p ⊆ line n p.1 ↔ table M (p+ex) > table M p ∧
      table M (p-ex) = table M p ∧ table M (p-ey) = table M p := by
    constructor
    · rintro ⟨hu,hb'⟩
      refine ⟨ho.lt_of_ne (fun e => ?_),hu.2.1⟩
      have := (mem_filter.mp (hb' (mem_filter.mpr
        ⟨hb,show p ≤ p+ex by simp [Prod.le_def,ex],e.symm⟩))).2
      simp [ex] at this
    rintro ⟨hh,hc⟩
    have hu : Rise M p := ⟨hp,hc,fun h => hh.ne' h.1⟩
    refine ⟨hu,fun q hq => mem_filter.mpr ⟨reach_inside hu hq,?_⟩⟩
    obtain ⟨_,h,h₀⟩ := mem_filter.mp hq
    by_contra hn
    have := ordered M (show p+ex ≤ q by simp [ex,Prod.le_def] at h ⊢; omega)
    omega
  have down : Fall M p ∧ past M p ⊆ line n p.1 ↔ table M (p-ex) < table M p ∧
      table M (p+ex) = table M p ∧ table M (p+ey) = table M p := by
    constructor
    · rintro ⟨hu,hb'⟩
      refine ⟨hi.lt_of_ne (fun e => ?_),hu.2.1⟩
      have := (mem_filter.mp (hb' (mem_filter.mpr
        ⟨ha,show p-ex ≤ p by simp [Prod.le_def,ex],e⟩))).2
      simp [ex] at this
    rintro ⟨hh,hc⟩
    have hu : Fall M p := ⟨hp,hc,fun h => hh.ne h.1⟩
    refine ⟨hu,fun q hq => mem_filter.mpr ⟨past_inside hu hq,?_⟩⟩
    obtain ⟨_,h,h₀⟩ := mem_filter.mp hq
    by_contra hn
    have := ordered M (show q ≤ p-ex by simp [ex,Prod.le_def] at h ⊢; omega)
    omega
  simp [freeFlux,up,down]

def signedRow (S : Finset Lattice) (M : ASM n) :=
  freeSum S M - freeSum (across S n) (rotate M)

theorem local_sign (M : ASM n) (hp : p ∈ sites n) :
    freeFlux (line n p.1) M p - freeFlux (across (line n p.1) n) (rotate M) (rev n p) =
      ↑((2 * table M p - table M (p-ex) - table M (p+ex)) *
        (1 - table M (p+ey) + table M (p-ey))) := by
  obtain ⟨ha,hb,hc,hd⟩ := neighbors hp
  have h₁ := steps M (p-ex)
  have h₂ := steps M (p-ey)
  have h₃ := steps M p
  rw [sub_add_cancel] at h₁ h₂
  have e₁ (v : Lattice) : rev n p + v = rev n (p-v) := by ext <;> simp [rev] <;> ring
  have e₂ (v : Lattice) : rev n p - v = rev n (p+v) := by ext <;> simp [rev] <;> ring
  rw [line_rev,flat_row M hp,show (n:ℤ)-p.1 = (rev n p).1 from rfl,
    flat_row _ (rev_sites.mpr hp),← Int.cast_sub,Int.cast_inj]
  simp only [e₁,e₂,rotated M ha,rotated M hb,rotated M hc,rotated M hd,
    rotated M (subset hp),Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  generalize h : 2 * table M p - table M (p-ex) - table M (p+ex) = a
  have he : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  unfold ex ey at *
  dsimp
  rcases he with rfl|rfl|rfl <;> simp only [zero_mul,one_mul,neg_mul] <;> split_ifs <;> omega
end

section
/-! A corrected row displacement. It can be read using the horizontal
steps either above or below the row. -/

open Contour

variable {n k : ℕ}

def ht (M : ASM n) (k j : ℕ) : ℝ := H M k j

def vertical (M : ASM n) (k j : ℕ) := ht M (k+1) j - ht M k j

def currentAt (k : ℕ) (M : ASM n) (i : ℕ) :=
  ht M i (n-1) + ∑ j ∈ range (n-1),
    vertical M k (j+1) * (1 - ht M i (j+2) + ht M i j)

def displacement (k : ℕ) (M : ASM n) := currentAt k M k

theorem current_switch (hk : k < n) (M : ASM n) :
    displacement k M = currentAt k M (k+1) := by
  let g (j : ℕ) := vertical M k j * vertical M k (j+1)
  have e (j : ℕ) :
      vertical M k (j+1) * (1 - ht M k (j+2) + ht M k j) -
      vertical M k (j+1) * (1 - ht M (k+1) (j+2) + ht M (k+1) j) =
        g (j+1) - g j := by unfold g vertical; ring!
  have hz : vertical M k 0 = 0 := by
    simp [vertical,ht,(wall M hk).1,(wall M hk.le).1]
  have hn : vertical M k n = 1 := by
    simp [vertical,ht,(wall M hk).2.2.1,(wall M hk.le).2.2.1]
  rw [displacement,currentAt,currentAt,← sub_eq_zero,add_sub_add_comm,← sum_sub_distrib]
  simp only [e]
  rw [sum_range_sub]
  simp only [g,Nat.sub_add_cancel (Nat.succ_le_iff.mpr (by omega : 0 < n)),
    hn,hz,zero_mul,mul_one,sub_zero]
  unfold vertical
  ring!

def cellAt (k j : ℕ) : Lattice := (↑(k+1:ℕ),↑(j+1:ℕ))

theorem row_image (hk : k+1 < n) :
    rowSites n k = (range (n-1)).image (cellAt k) := by
  ext p
  simp only [rowSites,mem_filter,interior,mem_image,mem_range,cellAt,Prod.ext_iff,
    Nat.cast_add,Nat.cast_one]
  constructor
  · intro h
    exact ⟨p.2.toNat-1,by omega,by omega,by omega⟩
  rintro ⟨j,hj,he⟩
  omega

theorem current_difference (hk : k+1 < n) (M : ASM n) :
    displacement k M - displacement (k+1) M = signedRow (rowSites n k) M := by
  let S := rowSites n k
  have hi : Function.Injective (cellAt k) := fun i j e => by
    simp [cellAt] at e
    exact e
  have he : freeSum (across S n) (rotate M) =
      ∑ p ∈ S, freeFlux (across S n) (rotate M) (rev n p) :=
    sum_image (Function.LeftInverse.injective (rev_rev n)).injOn
  rw [current_switch (by omega : k < n),displacement,currentAt,currentAt,add_sub_add_left_eq_sub,
    signedRow,he,freeSum,← sum_sub_distrib,← sum_sub_distrib]
  change _ = ∑ p ∈ rowSites n k, (freeFlux S M p -
    freeFlux (across S n) (rotate M) (rev n p))
  rw [row_image hk,sum_image hi.injOn]
  apply sum_congr rfl
  intro j hj
  have hp : cellAt k j ∈ sites n := (mem_filter.mp (show cellAt k j ∈ rowSites n k by
    rw [row_image hk]; exact mem_image_of_mem _ hj)).1
  have hs : S = line n (cellAt k j).1 := by simp [S,rowSites,line,cellAt]
  rw [hs,local_sign M hp]
  simp only [vertical,ht,H,cellAt,ex,ey,Prod.mk_add_mk,Prod.mk_sub_mk,Nat.cast_add,
    Nat.cast_one,sub_zero,add_zero,add_sub_cancel_right,Int.cast_mul,Int.cast_sub,Int.cast_add]
  push_cast
  ring!
end

section
/-! Conservation against tests outside the intervening rows. -/

open Contour Switch

variable {n k : ℕ} {F : ASM n → ℝ} {S : Finset Lattice}

theorem signed_balance (hs : S ⊆ sites n) (F : ASM n → ℝ) :
    ∑ M, signedRow S M * F M =
      (∑ p ∈ openStarts n S, diff F p) -
        ∑ p ∈ openStarts n (across S n), diff (F ∘ rotate) p := by
  simp only [signedRow,sub_mul,sum_sub_distrib]
  rw [free_balance hs,← free_balance (across_sub hs)]
  rw [← Equiv.sum_comp (spin n) (fun M => freeSum (across S n) M * (F ∘ rotate) M)]
  simp [spin]

theorem row_image_sub (n k : ℕ) : rowSites n k ⊆ sites n := filter_subset _ _

theorem conservation (hk : k+1 < n) (hf : ∀ M N, Fixed (rowSites n k) M N → F M = F N) :
    ∑ M, displacement k M * F M = ∑ M, displacement (k+1) M * F M := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp_rw [← sub_mul,current_difference hk]
  rw [signed_balance (row_image_sub ..)]
  have hz : ∑ p ∈ openStarts n (rowSites n k), diff F p = 0 :=
    sum_eq_zero fun p hp => sub_eq_zero.mpr (hf _ _ (open_fixed hp)).symm
  rw [hz,zero_sub,neg_eq_zero]
  exact sum_eq_zero fun p hp => sub_eq_zero.mpr (hf _ _ (open_fixed hp).rot).symm

theorem first_row (hn : 1 < n) (M : ASM n) : displacement 0 M = row 0 M := by
  have hi : Function.Injective (cellAt 0) := fun i j h => by simp [cellAt] at h; exact h
  rw [row,row_image hn,sum_image hi.injOn,displacement,currentAt]
  have hz (i : ℕ) (hi : i ≤ n) : ht M 0 i = 0 := by simp [ht,(wall M hi).2.1]
  rw [hz _ (by omega),zero_add]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [vertical,hz _ (by omega),hz _ (by omega),hz _ (by omega)]
  simp [cellAt,ht,H]
end

section
/-! The unit imbalance dominates the first row in the height order. -/

open Contour

variable {n : ℕ} {M N : ASM n} {p : Lattice}

theorem border_drop (h : Below M N) (hp : p ∈ border n) : B N p ≤ B M p := by
  obtain ⟨ha,hb,hc,hd⟩ := grid_mem.mp (mem_sdiff.mp hp).1
  have hx : p+ex ∈ box n := by simp [in_box,ex]; omega
  have hy : p+ey ∈ box n := by simp [in_box,ey]; omega
  have := limits M hx
  have := limits M hy
  have := h _ hx
  have := h _ hy
  simp only [B,frontFlat,border_zero hp]
  split_ifs <;> omega

theorem first_border (hp : p ∈ rowSites n 0) :
    p-ex ∈ border n ∧ ∀ M : ASM n, B M (p-ex) = 1 - table M p := by
  obtain ⟨hs,he⟩ := mem_filter.mp hp
  have := interior.mp hs
  have hx : p-ex ∈ border n := by
    simp [border,grid_mem,interior,ex]
    omega
  have hy : p-ex+ey ∈ box n := by simp [in_box,ex,ey]; omega
  refine ⟨hx,fun M => ?_⟩
  have := limits M hy
  have := limits M (subset hs)
  have : (p-ex+ey).1 = 0 := by simp [ex,ey]; omega
  simp only [B,frontFlat,sub_add_cancel,border_zero hx]
  split <;> omega

theorem unit_inc : IncFree (sites n) (n := n) (fun M => unitCount M - row 0 M) := by
  intro M N h
  have he : row 0 N - row 0 M =
      ∑ p ∈ (rowSites n 0).image (· - ex), ((B M p : ℝ) - B N p) := by
    rw [row,row,← sum_sub_distrib,sum_image sub_left_injective.injOn]
    apply sum_congr rfl
    intro p hp
    simp [(first_border hp).2]
  have hi : (rowSites n 0).image (· - ex) ⊆ border n := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (first_border hq).1
  have hu := sum_le_sum_of_subset_of_nonneg hi (f := fun p => (B M p : ℝ) - B N p)
    (fun p hp _ => sub_nonneg.mpr (Int.cast_le.mpr (border_drop h.le hp)))
  rw [← he,sum_sub_distrib] at hu
  linarith only [unit_border M,unit_border N,hu]
end

section
/-! At most one lowering can touch the final interior row. -/

open Contour

variable {n k : ℕ} {M N : ASM n} {p q : Lattice}

theorem last_height (h : Fall M p) (he : p.1+1 = n) :
    table M p = p.2 := by
  have := limits M (neighbors h.1).2.2.1
  have := limits M (subset h.1)
  have := h.2.1.1
  simp only [ex,Prod.fst_add,Prod.snd_add] at *
  omega

theorem last_unique (hp : Fall M p) (hq : Fall M q)
    (ha : p.1+1 = n) (hb : q.1+1 = n) : p = q := by
  have aux {x y : Lattice} (h : Fall M x) (hy : Fall M y)
      (hx : x.1+1 = n) (he : y.1+1 = n) : y.2 ≤ x.2 := by
    have := valid_table M y (Set.mem_univ _) (x+ey) (Set.mem_univ _)
    rw [last_height hy he,h.2.1.2,last_height h hx] at this
    simp only [distanceCost,ey,Prod.fst_add,Prod.snd_add] at this
    omega
  exact Prod.ext (by omega) (le_antisymm (aux hq hp hb ha) (aux hp hq ha hb))

theorem last_touch (h : Fall M p) (hq : q ∈ past M p) (he : q.1+1 = n) : q = p := by
  obtain ⟨hq,ha,hb⟩ := mem_filter.mp hq
  have := interior.mp h.1
  rw [Prod.le_def] at ha
  have := last_height h (by omega)
  have := limits M hq
  exact Prod.ext (by omega) (by omega)

theorem last_diff (hk : k+2 = n) {m : Mark n} (hm : m ∈ starts n) :
    diff (row k) m = if (pair m).2 ∈ rowSites n k then 1 else 0 := by
  have h := paired hm
  rw [diff,row,row,← sum_sub_distrib]
  have hu (q : Lattice) (hq : q ∈ rowSites n k) :
      q ∈ reach m.1 m.2 ↔ q = (pair m).2 := by
    rw [h.same]
    have := (mem_filter.mp hq).2
    refine ⟨fun hh => last_touch h.down hh (by omega),?_⟩
    rintro rfl
    exact mem_filter.mpr ⟨subset h.down.1,le_rfl,rfl⟩
  rw [← sum_ite_eq' (rowSites n k) (pair m).2 (fun _ => (1:ℝ))]
  apply sum_congr rfl
  intro q hq
  simp only [h.change q (subset (row_image_sub _ _ hq)),hu q hq]
  split <;> simp

theorem last_pairing (hk : k+2 = n) :
    (∑ M : ASM n, unitCount M * row k M) ≤ (Fintype.card (ASM n) : ℝ) := by
  rw [show unitCount (n := n) = Z (fun _ => 1) from rfl,balance]
  simp only [one_mul]
  rw [sum_congr rfl (fun m hm => last_diff hk hm),
    sum_pair (fun m : Mark n => if m.2 ∈ rowSites n k then (1:ℝ) else 0)]
  rw [ends,sum_filter,sum_product]
  have hu (W : ASM n) : (∑ p ∈ sites n, if Fall W p then
      (if p ∈ rowSites n k then (1:ℝ) else 0) else 0) ≤ 1 := by
    let A := (sites n).filter (fun p => Fall W p ∧ p ∈ rowSites n k)
    have h : #A ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨_,a,b⟩ := mem_filter.mp hp
      obtain ⟨_,c,d⟩ := mem_filter.mp hq
      have := (mem_filter.mp b).2
      have := (mem_filter.mp d).2
      exact last_unique a c (by omega) (by omega)
    simp only [← ite_and,sum_boole]
    exact_mod_cast h
  simpa using sum_le_sum (s := univ) (fun W _ => hu W)
end

section
/-! The covariance of the first and last interior row totals is between
zero and one. The same bound holds for distinct corrected displacements. -/

open Contour

variable {n k : ℕ}

def demean (F : ASM n → ℝ) (M : ASM n) := F M - (∑ W, F W) / Fintype.card (ASM n)

theorem demean_sum (F : ASM n → ℝ) : ∑ M, demean F M = 0 := by
  have hp : (Fintype.card (ASM n) : ℝ) ≠ 0 := by positivity
  simp [demean,sum_sub_distrib,mul_div_cancel₀ _ hp]

theorem unpinned (W : ASM n) : completions (sites n) W = univ := by
  ext M
  simp only [completes,mem_univ,iff_true]
  intro p hp hi
  rw [interior] at hi
  have := limits W hp
  have := limits M hp
  omega

theorem end_rows (hk : k+2 = n) :
    (∑ M : ASM n, demean (row 0) M * row k M) ∈ Set.Icc 0 (Fintype.card (ASM n) : ℝ) := by
  have hn : 0 < n := by omega
  have hz (W : ASM n) : ∑ M ∈ completions (sites n) W, demean (row 0) M = 0 := by
    rw [unpinned,demean_sum]
  have hi : IncFree (sites n) (n := n) (demean (row 0)) :=
    fun M N h => sub_le_sub (inc_row _ _ M N h) le_rfl
  refine ⟨inc_nonneg hn hi (inc_row _ k) hz,?_⟩
  let U (M : ASM n) := unitCount M - demean (row 0) M
  have hu : IncFree (sites n) U := by
    intro M N h
    simp only [U,demean]
    linarith only [unit_inc M N h]
  have h₀ (W : ASM n) : ∑ M ∈ completions (sites n) W, U M = 0 := by
    simp only [U,unpinned,sum_sub_distrib,demean_sum,unitCount,centered,sub_self]
  have ht := inc_nonneg hn hu (inc_row _ k) h₀
  simp only [U,sub_mul,sum_sub_distrib] at ht
  exact (sub_nonneg.mp ht).trans (last_pairing hk)

theorem last_displacement (hk : k+2 = n) (M N : ASM n) :
    displacement (k+1) N - displacement (k+1) M = row k N - row k M := by
  have he := show k+1 < n by omega
  have hi : Function.Injective (cellAt k) := fun i j h => by simp [cellAt] at h; exact h
  rw [current_switch he,current_switch he,hk,currentAt,currentAt,
    row,row,row_image he,sum_image hi.injOn,sum_image hi.injOn]
  have hw (A : ASM n) (i : ℕ) (h : i ≤ n) : ht A n i = i := by
    simp [ht,(wall A h).2.2.2]
  rw [hw N _ (by omega),hw M _ (by omega),add_sub_add_left_eq_sub,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [vertical,hk,hw N _ (show j+2 ≤ n by omega),hw M _ (show j+2 ≤ n by omega),
    hw N _ (show j+1 ≤ n by omega),hw M _ (show j+1 ≤ n by omega),
    hw N _ (show j ≤ n by omega),hw M _ (show j ≤ n by omega)]
  simp only [ht,H,cellAt]
  push_cast
  ring
end

end AlternatingHeight.Moves
