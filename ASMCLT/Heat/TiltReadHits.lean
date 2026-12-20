module

public import ASMCLT.EndRows
public import ASMCLT.Heat.TiltRead

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Side
open Moves Contour

section
/-! The four centered side scores and their pairings with a single height. -/

variable {n k i j : ℕ} {M N : ASM n} {p : Lattice}

def response (S : ASM n → ℝ) (p : Lattice) :=
  𝔼 X : ASM n, S X * (table X p : ℝ)

def rule (R : Reflection) : MassLaw.Rule :=
  ⟨0,1,R.allowed,le_rfl,zero_le_one,by norm_num⟩

def centeredHeight (M : ASM n) (p : Lattice) := 𝔼 X : ASM n, deltaAt X M p

def top (M : ASM n) := ∑ p ∈ sites n, if p.1 = 1 then centeredHeight M p else 0
def left (M : ASM n) := ∑ p ∈ sites n, if p.2 = 1 then centeredHeight M p else 0
def bottom (M : ASM n) := ∑ p ∈ sites n, if p.1 = (n:ℤ)-1 then centeredHeight M p else 0
def right (M : ASM n) := ∑ p ∈ sites n, if p.2 = (n:ℤ)-1 then centeredHeight M p else 0

theorem demean_eq (F : ASM n → ℝ) (M : ASM n) :
    demean F M = 𝔼 X : ASM n, (F M - F X) := by
  rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,demean]

theorem row_eq (k : ℕ) (M : ASM n) :
    demean (row k) M = ∑ p ∈ sites n, if p.1 = (k:ℤ)+1 then centeredHeight M p else 0 := by
  rw [demean_eq,← sum_filter]
  simp only [row,rowSites,← sum_sub_distrib,expect_sum_comm,centeredHeight,deltaAt]

theorem top_eq (M : ASM n) : top M = demean (row 0) M := by simp [top,row_eq]

theorem bottom_eq (hk : k+2 = n) (M : ASM n) : bottom M = demean (row k) M := by
  rw [bottom,row_eq,show (n:ℤ)-1 = (k:ℤ)+1 by omega]

theorem height_asm (R : Reflection) (hp : p ∈ sites n) (M : ASM n) :
    centeredHeight (R.asm M) (R.site n p) =
      if R.neg then -centeredHeight M p else centeredHeight M p := by
  have he : centeredHeight (R.asm M) (R.site n p) =
      𝔼 X : ASM n, deltaAt (R.asm X) (R.asm M) (R.site n p) :=
    (Fintype.expect_equiv (R.matrices n) _ _ (fun _ => rfl)).symm
  rw [he]
  cases h : R.neg <;> simp only [centeredHeight,Bool.false_eq_true,ite_false,
    ite_true,← expect_neg_distrib] <;> apply expect_congr rfl <;> intro X _
  all_goals
    rw [deltaAt,deltaAt,R.table_asm _ (Moves.subset hp),R.table_asm _ (Moves.subset hp)]
    cases R <;> simp [Reflection.neg,Reflection.height] at h ⊢

theorem unit_eq (M : ASM n) : unitCount M = top M + left M := by
  have hu : (𝔼 X : ASM n, unitCount X) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,show (∑ X : ASM n, unitCount X) = 0 from
      Moves.centered (fun _ => 1),zero_div]
  calc
    unitCount M = 𝔼 X : ASM n, (unitCount M - unitCount X) := by
      rw [expect_sub_distrib,Fintype.expect_const,hu,sub_zero]
    _ = _ := by
      simp only [unitCount_sub,expect_sum_comm,expect_add_distrib,sum_add_distrib]
      rw [top,left]
      congr 1 <;> apply sum_congr rfl <;> intro p _ <;>
        split <;> simp_all only [centeredHeight,Fintype.expect_const]
end

section
/-! The corrected displacements have a common total in both coordinate
directions. We distribute each row total among the signed vertex weights. -/

variable {n k i j : ℕ} {M N : ASM n} {p : Lattice}

private def charge (M : ASM n) (i j : ℕ) :=
  (2 * (ht M i (j+1) - ht M i j) - 1) * (1 - vertical M i (j+1) - vertical M i j)

private theorem ht_transpose (M : ASM n) (hi : i ≤ n) (hj : j ≤ n) :
    ht (Reflection.transpose.asm M) j i = ht M i j := by
  have hp : ((i:ℤ),(j:ℤ)) ∈ Moves.box n := in_box.mpr (by dsimp; omega)
  exact congrArg Int.cast (Reflection.transpose.table_asm M hp)

private theorem charge_transpose (M : ASM n) (hi : i < n) (hj : j < n) :
    charge (Reflection.transpose.asm M) j i = charge M i j := by
  have hc : H M i (j+1) = H M (i+1) j ∨
      H M i (j+1) + H M (i+1) j = H M i j + H M (i+1) (j+1) := by
    have ha : H M i j ≤ H M (i+1) j ∧ H M (i+1) j ≤ H M i j + 1 ∧
        H M i j ≤ H M i (j+1) ∧ H M i (j+1) ≤ H M i j + 1 := by
      simpa [H,ex,ey,Prod.mk_add_mk] using steps M (i,j)
    have hb : H M i (j+1) ≤ H M (i+1) (j+1) ∧
        H M (i+1) (j+1) ≤ H M i (j+1) + 1 := by
      have he := steps M (i,↑(j+1:ℕ))
      simpa [H,ex,Prod.mk_add_mk] using And.intro he.1 he.2.1
    have hd : H M (i+1) j ≤ H M (i+1) (j+1) ∧
        H M (i+1) (j+1) ≤ H M (i+1) j + 1 := by
      simpa [H,ey,Prod.mk_add_mk] using (steps M (↑(i+1:ℕ),j)).2.2
    omega
  simp only [charge,vertical,ht_transpose M hi.le hj.le,ht_transpose M hi hj.le,
    ht_transpose M hi.le hj,ht_transpose M hi hj]
  rcases hc with h|h
  · rw [show ht M i (j+1) = ht M (i+1) j from congrArg Int.cast h]
  · have he : ht M i (j+1) + ht M (i+1) j = ht M i j + ht M (i+1) (j+1) := by
      unfold ht
      exact_mod_cast h
    linear_combination -2 * (ht M i (j+1) - ht M (i+1) j) * he

private theorem charge_row (M : ASM n) (hi : i < n) :
    ∑ j ∈ range n, charge M i j = 2 * displacement i M - ((n:ℝ)-1) := by
  obtain _|m := n
  · omega
  let g (j : ℕ) := 1 - 2 * (ht M i (j+1) - ht M i j)
  have he (j : ℕ) : charge M i j = 2 * (ht M i (j+1) - ht M i j) - 1 +
      vertical M i (j+1) * g j + vertical M i j * g j := by unfold charge g; ring
  have hz : vertical M i 0 = 0 := by
    simp [vertical,ht,(wall M hi).1,(wall M hi.le).1]
  have hn : vertical M i (m+1) = 1 := by
    simp [vertical,ht,(wall M hi).2.2.1,(wall M hi.le).2.2.1]
  have hc (j : ℕ) : vertical M i (j+1) * g j + vertical M i (j+1) * g (j+1) =
      2 * (vertical M i (j+1) * (1 - ht M i (j+2) + ht M i j)) := by unfold g; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    card_range,nsmul_eq_mul,mul_one]
  rw [← sum_sub_distrib,sum_range_sub (ht M i),sum_range_succ (fun j => vertical M i (j+1) * g j),
    sum_range_succ' (fun j => vertical M i j * g j),hn,hz,one_mul,zero_mul,add_zero,
    add_assoc,add_right_comm (∑ j ∈ range m, vertical M i (j+1) * g j),
    ← sum_add_distrib]
  simp only [hc,← mul_sum,displacement,currentAt,Nat.add_sub_cancel,g,
    show ht M i 0 = 0 by simp [ht,(wall M hi.le).1]]
  ring

theorem displacement_transpose (M : ASM n) :
    ∑ i ∈ range n, displacement i (Reflection.transpose.asm M) =
      ∑ i ∈ range n, displacement i M := by
  have hd : ∀ X : ASM n, ∑ i ∈ range n, ∑ j ∈ range n, charge X i j =
      2 * (∑ i ∈ range n, displacement i X) - ∑ _ ∈ range n, ((n:ℝ)-1) := by
    intro X
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ hi => charge_row X (mem_range.mp hi))
  have he : ∑ i ∈ range n, ∑ j ∈ range n, charge (Reflection.transpose.asm M) i j =
      ∑ i ∈ range n, ∑ j ∈ range n, charge M i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ hi => sum_congr rfl (fun _ hj =>
      charge_transpose M (mem_range.mp hi) (mem_range.mp hj)))
  rw [hd,hd] at he
  linarith
end

section
/-! The signed imbalance in each reflected rule is the sum of the
responses at its two incident sides. -/

variable {n k i j : ℕ} {M N : ASM n} {p : Lattice}

private def strip (P : Lattice → Prop) [DecidablePred P] (M : ASM n) :=
  ∑ p ∈ sites n, if P p then centeredHeight M p else 0

private theorem strip_reflect (R : Reflection) (P Q : Lattice → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p, P (R.site n p) ↔ Q p) (M : ASM n) :
    strip P (R.asm M) = if R.neg then -strip Q M else strip Q M := by
  have hh : strip P (R.asm M) = ∑ p ∈ sites n,
      if P (R.site n p) then centeredHeight (R.asm M) (R.site n p) else 0 := by
    symm
    refine sum_bij (fun p _ => R.site n p) (fun p hp => R.site_sites.mpr hp)
      (fun _ _ _ _ he => R.site_inj n he) ?_ (fun _ _ => rfl)
    exact fun p hp => ⟨R.site n p,R.site_sites.mpr hp,R.site_site n _⟩
  rw [hh]
  cases e : R.neg <;> simp only [Bool.false_eq_true,ite_false,ite_true,strip,← sum_neg_distrib] <;>
    apply sum_congr rfl <;> intro p hp <;> simp [height_asm R hp,h p,e,neg_ite]

theorem top_transpose (M : ASM n) : top (Reflection.transpose.asm M) = left M :=
  strip_reflect .transpose (fun p => p.1 = 1) (fun p => p.2 = 1)
    (fun _ => Iff.rfl) M

theorem bottom_transpose (M : ASM n) : bottom (Reflection.transpose.asm M) = right M :=
  strip_reflect .transpose (fun p => p.1 = (n:ℤ)-1) (fun p => p.2 = (n:ℤ)-1)
    (fun _ => Iff.rfl) M

theorem bottom_anti (M : ASM n) : bottom (Reflection.anti.asm M) = left M :=
  strip_reflect .anti (fun p => p.1 = (n:ℤ)-1) (fun p => p.2 = 1)
    (fun _ => by simp only [Reflection.site,rev,Prod.fst_swap]; omega) M

theorem top_half (M : ASM n) : top (Reflection.half.asm M) = bottom M :=
  strip_reflect .half (fun p => p.1 = 1) (fun p => p.1 = (n:ℤ)-1)
    (fun _ => by simp only [Reflection.site,rev]; omega) M

theorem left_half (M : ASM n) : left (Reflection.half.asm M) = right M :=
  strip_reflect .half (fun p => p.2 = 1) (fun p => p.2 = (n:ℤ)-1)
    (fun _ => by simp only [Reflection.site,rev]; omega) M

theorem top_row (M : ASM n) : top (Reflection.row.asm M) = -bottom M :=
  strip_reflect .row (fun p => p.1 = 1) (fun p => p.1 = (n:ℤ)-1)
    (fun _ => by simp only [Reflection.site]; omega) M

theorem left_row (M : ASM n) : left (Reflection.row.asm M) = -left M :=
  strip_reflect .row (fun p => p.2 = 1) (fun p => p.2 = 1)
    (fun _ => Iff.rfl) M

theorem top_col (M : ASM n) : top (Reflection.col.asm M) = -top M :=
  strip_reflect .col (fun p => p.1 = 1) (fun p => p.1 = 1)
    (fun _ => Iff.rfl) M

theorem left_col (M : ASM n) : left (Reflection.col.asm M) = -right M :=
  strip_reflect .col (fun p => p.2 = 1) (fun p => p.2 = (n:ℤ)-1)
    (fun _ => by simp only [Reflection.site]; omega) M

def oriented (R : Reflection) (M : ASM n) :=
  if R.neg then -unitCount (R.asm M) else unitCount (R.asm M)

theorem oriented_nw (M : ASM n) : oriented .id M = top M + left M := unit_eq M

theorem oriented_se (M : ASM n) : oriented .half M = bottom M + right M :=
  (unit_eq _).trans (congrArg₂ (· + ·) (top_half M) (left_half M))

theorem oriented_sw (M : ASM n) : oriented .row M = left M + bottom M := by
  change -unitCount (Reflection.row.asm M) = _
  rw [unit_eq,top_row,left_row]
  ring

theorem oriented_ne (M : ASM n) : oriented .col M = right M + top M := by
  change -unitCount (Reflection.col.asm M) = _
  rw [unit_eq,top_col,left_col]
  ring
end

section
/-! Pairing the corrected scores with one height yields the exact
linear interpolation between the two endpoint responses. -/

variable {n k i j : ℕ} {M N : ASM n} {p : Lattice}

theorem response_demean (F : ASM n → ℝ) (p : Lattice) :
    response (demean F) p = 𝔼 M : ASM n, F M * centeredHeight M p := by
  simp only [response,demean,centeredHeight,deltaAt,expect_sub_distrib,Fintype.expect_const]
  simp only [Fintype.expect_eq_sum_div_card,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum]
  ring

private def disp (n k : ℕ) (p : Lattice) :=
  response (n := n) (demean (displacement k)) p

private theorem eq_disp (hp : p ∈ sites n) (hi : i ≤ j) (hj : j < n)
    (he : ∀ k : ℕ, i ≤ k → k < j → p.1 ≠ (k:ℤ)+1) :
    disp n i p = disp n j p := by
  induction j, hi using Nat.le_induction with
  | base => rfl
  | succ j hi ih =>
    rw [ih (by omega) (fun k h h' => he k h (by omega))]
    simp only [disp,response_demean,Fintype.expect_eq_sum_div_card]
    refine congrArg (fun a : ℝ => a / Fintype.card (ASM n))
      (conservation hj (F := fun M => centeredHeight M p) ?_)
    intro M N h
    have ht := h p (Moves.subset hp) (by simp [rowSites,he j hi (by omega)])
    simp only [centeredHeight,deltaAt,ht]

private theorem disp_top (hp : p ∈ sites n) (hk : (k:ℤ) < p.1) :
    disp n k p = response (n := n) top p := by
  have := Moves.interior.mp hp
  have hn : 1 < n := by omega
  rw [← eq_disp (i := 0) hp (Nat.zero_le k) (by omega) (fun _ _ _ => by omega)]
  simp only [disp,response,demean_eq,first_row hn,top_eq]

private theorem disp_bottom (hp : p ∈ sites n) (hk : k < n) (hl : p.1 ≤ (k:ℤ)) :
    disp n k p = response (n := n) bottom p := by
  have := Moves.interior.mp hp
  have hn : n-2+2 = n := by omega
  rw [eq_disp (j := n-2+1) hp (by omega) (by omega) (fun _ _ _ => by omega)]
  simp only [disp,response,bottom_eq hn,demean_eq,last_displacement hn]

private theorem sum_disp (hp : p ∈ sites n) :
    ∑ k ∈ range n, disp n k p = (p.1:ℝ) * response (n := n) top p +
      ((n:ℝ) - p.1) * response (n := n) bottom p := by
  have := Moves.interior.mp hp
  let r := p.1.toNat
  have hr : (r:ℤ) = p.1 := by unfold r; omega
  have hl : r ≤ n := by omega
  have ha : ∑ k ∈ range r, disp n k p = ∑ _ ∈ range r, response (n := n) top p :=
    sum_congr rfl fun k hk => disp_top hp (by rw [mem_range] at hk; omega)
  have hb : ∑ k ∈ range (n-r), disp n (r+k) p =
      ∑ _ ∈ range (n-r), response (n := n) bottom p := by
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    exact disp_bottom hp (by omega) (by omega)
  have hs := sum_range_add (fun k => disp n k p) r (n-r)
  rw [Nat.add_sub_of_le hl,ha,hb] at hs
  rw [hs]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hl,
    show (r:ℝ) = p.1 by exact_mod_cast hr]

private theorem total_eq (n : ℕ) (p : Lattice) :
    ∑ k ∈ range n, disp n k p = 𝔼 M : ASM n, (∑ k ∈ range n, displacement k M) *
      centeredHeight M p := by
  simp only [disp,response_demean,sum_mul,expect_sum_comm]

theorem response_transpose (hp : p ∈ sites n) (F : ASM n → ℝ) :
    response F p.swap = response (fun M => F (Reflection.transpose.asm M)) p := by
  symm
  apply Fintype.expect_equiv (Reflection.transpose.matrices n)
  intro M
  have he : table (Reflection.transpose.asm M) p.swap = table M p :=
    Reflection.transpose.table_asm M (Moves.subset hp)
  change _ = F (Reflection.transpose.asm M) * (table (Reflection.transpose.asm M) p.swap : ℝ)
  rw [he]

theorem interpolate (hp : p ∈ sites n) :
    (meshPoint n p).1 * response (n := n) top p +
      (1-(meshPoint n p).1) * response (n := n) bottom p =
    (meshPoint n p).2 * response (n := n) left p +
      (1-(meshPoint n p).2) * response (n := n) right p := by
  have hp' : p.swap ∈ sites n := Reflection.transpose.site_sites.mpr hp
  have he : ∑ k ∈ range n, disp n k p = ∑ k ∈ range n, disp n k p.swap := by
    rw [total_eq,total_eq]
    apply Fintype.expect_equiv (Reflection.transpose.matrices n)
    intro M
    have hh : centeredHeight (Reflection.transpose.asm M) p.swap = centeredHeight M p :=
      height_asm .transpose hp M
    change _ = (∑ k ∈ range n, displacement k (Reflection.transpose.asm M)) *
      centeredHeight (Reflection.transpose.asm M) p.swap
    rw [hh,displacement_transpose]
  rw [sum_disp hp,sum_disp hp',response_transpose hp top,response_transpose hp bottom,
    show (fun M : ASM n => top (Reflection.transpose.asm M)) = left from funext top_transpose,
    show (fun M : ASM n => bottom (Reflection.transpose.asm M)) = right from
      funext bottom_transpose] at he
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Moves.interior.mp hp; omega)
  simp only [meshPoint,Prod.fst_swap] at he ⊢
  field_simp
  linarith only [he]
end

section
/-! Each oriented score pairs with a height by counting the marks through it. -/

variable {n k i j : ℕ} {M N : ASM n} {p : Lattice}

variable {S : Finset Lattice} {W : ASM n}

private theorem imbalance (hS : sites n ⊆ S) (x : Board S W) :
    unitCount x.val = ∑ e : Edge (Board S W), if FlatRule e then
      (if e.hi = x then (1:ℝ) else 0) - (if e.lo = x then 1 else 0) else 0 := by
  rw [flat_flux]
  apply sum_congr rfl
  intro p _
  have hr : Rise x.val p ∧ reach x.val p ⊆ S ↔ Rise x.val p :=
    ⟨And.left, fun h => ⟨h,(reach_inside h).trans hS⟩⟩
  have hf : Fall x.val p ∧ past x.val p ⊆ S ↔ Fall x.val p :=
    ⟨And.left, fun h => ⟨h,(past_inside h).trans hS⟩⟩
  simp only [freeFlux,Moves.flux,hr,hf]

theorem oriented_eq (R : Reflection) (x : Board (sites n) W) :
    oriented R x.val = ∑ e : Edge (Board (sites n) W), (rule R).val e *
      ((if e.hi = x then (1:ℝ) else 0) - (if e.lo = x then 1 else 0)) := by
  have hs : sites n ⊆ R.free n (sites n) := by
    intro q hq
    exact mem_image.mpr ⟨R.site n q,R.site_sites.mpr hq,R.site_site n q⟩
  have hv (e : Edge (Board (sites n) W)) :
      (rule R).val e = if FlatRule (R.edge (sites n) W e) then 1 else 0 := by
    simp only [MassLaw.Rule.val,rule,zero_mul,zero_add,
      Board.admits_iff_flat (R := R) (ρ := R.allowed) (fun _ _ => Iff.rfl)]
  let y := R.board (sites n) W x
  change (if R.neg then -unitCount y.val else unitCount y.val) = _
  rw [imbalance hs]
  cases hn : R.neg <;> simp only [Bool.false_eq_true,ite_false,ite_true,← sum_neg_distrib] <;>
    symm <;> apply Fintype.sum_equiv (R.edge (sites n) W) <;> intro e <;>
    simp only [hv,ite_mul,zero_mul,one_mul,y,R.edge_hi,R.edge_lo,Reflection.upper,
      Reflection.lower,hn,Bool.false_eq_true,ite_false,ite_true,
      (R.board (sites n) W).injective.eq_iff]
  split <;> ring

theorem read_eq (L : MassLaw.Rule) (x : Board S W) (p : Lattice) :
    L.read n x p = ∑ e : Edge (Board S W), if p ∈ e.support then
      (if e.lo = x then L.val e else 0) else 0 := by
  rw [MassLaw.Rule.read,Edge.through,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : e.lo = x <;> simp [h,e.support_bound]

theorem response_oriented (R : Reflection) (W : ASM n) (hp : p ∈ sites n) :
    response (n := n) (oriented R) p =
      𝔼 x : Board (sites n) W, (rule R).read n x p := by
  have he : response (n := n) (oriented R) p = 𝔼 x : Board (sites n) W,
      oriented R x.val * (table x.val p : ℝ) :=
    (Fintype.expect_equiv (Board.full W) _ _ (fun _ => rfl)).symm
  rw [he,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  apply congrArg (fun x : ℝ => x / (Fintype.card (Board (sites n) W):ℝ))
  simp only [oriented_eq,read_eq,sum_mul]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [mul_sub,sub_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  by_cases h : p ∈ e.support <;> simp [e.change (Moves.subset hp),h]
  ring

theorem response_nw (W : ASM n) (hp : p ∈ sites n) :
    response (n := n) top p + response (n := n) left p =
      𝔼 x : Board (sites n) W, (rule .id).read n x p := by
  rw [← response_oriented _ _ hp]
  simp only [response,oriented_nw,add_mul,expect_add_distrib]

theorem response_sw (W : ASM n) (hp : p ∈ sites n) :
    response (n := n) left p + response (n := n) bottom p =
      𝔼 x : Board (sites n) W, (rule .row).read n x p := by
  rw [← response_oriented _ _ hp]
  simp only [response,oriented_sw,add_mul,expect_add_distrib]

theorem response_se (W : ASM n) (hp : p ∈ sites n) :
    response (n := n) bottom p + response (n := n) right p =
      𝔼 x : Board (sites n) W, (rule .half).read n x p := by
  rw [← response_oriented _ _ hp]
  simp only [response,oriented_se,add_mul,expect_add_distrib]

theorem response_ne (W : ASM n) (hp : p ∈ sites n) :
    response (n := n) right p + response (n := n) top p =
      𝔼 x : Board (sites n) W, (rule .col).read n x p := by
  rw [← response_oriented _ _ hp]
  simp only [response,oriented_ne,add_mul,expect_add_distrib]
end

end AlternatingHeight.Heat.Side

end

noncomputable section
/-! Counting marks that cover the center by the site of the rise. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus
open Embed Contour
open Moves (ex ey reach sites UpReady)

variable {N K : ℕ} {k x y z : Lattice} {u : Period N k}

namespace Window

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

theorem flat_val (e : Edge (Board S W)) :
    (Side.rule .id).val e = if FlatRule e then 1 else 0 := by
  obtain ⟨_,_,_,h⟩ := e.chain.straight
  simp only [Side.rule,MassLaw.Rule.val,zero_mul,zero_add,h.admits,h.flat_iff]
  exact if_congr Iff.rfl rfl rfl

theorem read_hits (v : Board S W) (K : ℕ) (hz : z ∈ Moves.box n) :
    (Side.rule .id).read K v z = ∑ p ∈ S,
      if UpReady S p K v.val ∧ z ∈ reach v.val p then (1:ℝ) else 0 := by
  let F (w : Board S W) := (table w.val z : ℝ)
  have hh (p : Lattice) : F (Board.upClock p K v) - F v =
      if UpReady S p K v.val ∧ z ∈ reach v.val p then (1:ℝ) else 0 := by
    unfold F
    rw [Board.upClock_val,Moves.upClock_table _ _ _ _ hz]
    split <;> simp
  have he := FlatEdge.up_sum v K F
  simp only [hh] at he
  rw [he,FlatEdge.sum_flat (fun e : Edge (Board S W) =>
    if e.lo = v ∧ #e.support ≤ K then F e.hi - F e.lo else 0)]
  rw [MassLaw.Rule.read,Edge.through,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [flat_val,F,e.change hz]
  by_cases hx : e.lo = v <;> by_cases hp : z ∈ e.support <;>
    by_cases hl : #e.support ≤ K <;> by_cases hf : FlatRule e <;>
    simp [hx,hp,hl,hf]

theorem origins (K : ℕ) (F : Lattice → ℝ)
    (zero : ∀ p, ¬p ≤ Embed.corner (2*K) + tileCenter K → F p = 0) :
    ∑ p ∈ free (2*K), F p = ∑ a ∈ fund K, F (Embed.corner (2*K) + (tileCenter K-a)) := by
  let c := Embed.corner (2*K)
  let T := (free (2*K)).filter fun p => p ≤ c + tileCenter K
  have hf : ∑ p ∈ T, F p = ∑ p ∈ free (2*K), F p :=
    sum_subset (filter_subset ..) (fun p hp h => zero p fun he => h (mem_filter.mpr ⟨hp,he⟩))
  rw [← hf]
  symm
  refine sum_bij (fun a _ => c + (tileCenter K-a)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter,add_mem_free]
    simp only [mem_fund,Moves.interior,tileCenter,Prod.le_def,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub] at ha ⊢
    omega
  · intro a _ b _ he
    simpa using he
  · intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    rw [free,mem_region] at hp
    refine ⟨tileCenter K-(p-c),?_,by abel⟩
    simp only [mem_fund,Moves.interior,tileCenter,c,Prod.le_def,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub] at hp hle ⊢
    omega

def covers (hk : Positive k) (u : Period N k) (K : ℕ) (x a : Lattice) :=
  if Rise u x ∧ length hk (u,x) ≤ K ∧ x+a ≤ tip hk (u,x) then (1:ℝ) else 0

theorem tile_hits (hk : Positive k) (u : Period N k) (K : ℕ) :
    (Side.rule .id).tile K (sample (2*K) u) =
      ∑ a ∈ fund K, covers hk u K (tileCenter K-a) a := by
  have hc : tileCenter K ∈ Moves.box (2*K) := by
    simp only [tileCenter,Moves.in_box]
    omega
  erw [MassLaw.Rule.tile,read_hits _ _ (Moves.subset (inside hc))]
  rw [origins]
  · refine sum_congr rfl fun a ha => ?_
    have hx : tileCenter K-a ∈ sites (2*K) ∧ tileCenter K-a ≤ tileCenter K := by
      simp only [mem_fund,Moves.interior,tileCenter,Prod.le_def,Prod.fst_sub,Prod.snd_sub]
        at ha ⊢
      omega
    rw [covers]
    apply if_congr _ rfl rfl
    rw [ready hk hx.1 hx.2,sub_add_cancel,← and_assoc]
    refine and_congr_right fun h => ?_
    have hs := tip_span hk (a := (u,tileCenter K-a)) h.1
    have hy := end_inside hs hx.1 hx.2 h.2
    rw [(reach_stop hs hx.1 hy).1,mem_Icc]
    simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,mem_fund] at ha ⊢
    omega
  · intro p hp
    exact ite_eq_right (fun h => hp (mem_filter.mp h.2).2.1)

end Window
end AlternatingHeight.Heat.Torus
