module

public import ASMPoint.SubCounts

/-! At a fixed radius every internal link has a bounded conductance, and its two lower configurations can be joined by at most one move from each side. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L : ℕ} {V : ASM n} {X : Frame V} {e f : Rises V}

theorem max_length (he : Inside X L e) : (net V).len e ≤ area L := by
  rw [(Edge.bulk_four V).len,← area_eq X.1 L]
  exact Nat.cast_le.mpr (card_le_card he.support)

theorem update_bound (he : Inside X L e) (hf : Inside X L f)
    (i : Diagram (States V)) :
    |(rates V).update e f i| ≤ 16 * area L ^ 2 := by
  have lower {x y : States V} (hx : ChainBetween x y) : 1/4 ≤ (rates V).r x y := by
    let a := Edge.mk hx
    change 1/4 ≤ (net V).len a / (net V).mult a
    rw [le_div_iff₀ ((net V).mult_pos a)]
    have h : (net V).mult a ≤ 4 := (Edge.bulk_four V).mult a
    linarith only [len_one a,h]
  have hd : 1/16 ≤ (rates V).denom i :=
    le_trans (by norm_num : (1:ℝ)/16 ≤ 1/4 * (1/4)) ((mul_le_mul (lower i.path.1)
      (lower i.path.2) (by norm_num) (le_trans (by norm_num) (lower i.path.1))).trans
      (le_max_left _ _))
  have hc : (rates V).coeff i ≤ 16 := by
    rw [Rank.coeff,inv_eq_one_div,div_le_iff₀ ((rates V).denom_pos i)]
    linarith only [hd]
  have hz (g : Rises V) : |(rates V).z i g| ≤ (net V).len g := by
    have hl := (rates V).graph.len_pos g
    change _ ≤ (rates V).graph.len g
    rcases (rates V).z_trichotomy i g with ⟨_,h⟩|⟨_,h⟩|h <;>
      simp [h,abs_of_pos hl,hl.le]
  rw [Rank.update,abs_mul,abs_mul,abs_of_pos ((rates V).coeff_pos i)]
  have h₁ := (hz e).trans (max_length he)
  have h₂ := (hz f).trans (max_length hf)
  exact (mul_le_mul (mul_le_mul hc h₁ (abs_nonneg _) (by norm_num)) h₂
    (abs_nonneg _) (mul_nonneg (by norm_num) (area_pos L).le)).trans_eq (by ring)

theorem incidence_bound (e f : Rises V) :
    -(∑ x, (net V).inc x e * (net V).inc x f) ≤ 32 := by
  have h₁ : (net V).mult e ≤ 4 := (Edge.bulk_four V).mult e
  have h₂ : (net V).mult f ≤ 4 := (Edge.bulk_four V).mult f
  have hu := mul_le_mul h₁ h₂ ((net V).mult_pos f).le (by norm_num)
  have hn := mul_nonneg ((net V).mult_pos e).le ((net V).mult_pos f).le
  let a (P : Prop) := if P then (net V).mult e * (net V).mult f else 0
  have low (P : Prop) : 0 ≤ a P := ite_nonneg hn le_rfl
  have high (P : Prop) : a P ≤ 4 * 4 := by unfold a; split <;> first | exact hu | norm_num
  rw [net,Rank.incidence]
  change -(a (e.hi = f.hi) - a (e.hi = f.lo) - (a (e.lo = f.hi) - a (e.lo = f.lo))) ≤ 32
  linarith only [low (e.hi = f.hi),high (e.hi = f.lo),high (e.lo = f.hi),low (e.lo = f.lo)]

def linkSize (L : ℕ) := 32 + (diagramSize L : ℝ) * (16 * area L ^ 2)

theorem linkSize_pos (L : ℕ) : 0 < linkSize L := by unfold linkSize; positivity

theorem inner_bound (he : Inside X L e) (hf : Inside X L f) :
    innerLink X L e f ≤ linkSize L := by
  unfold innerLink
  split
  · exact (linkSize_pos L).le
  apply max_le (linkSize_pos L).le
  rw [neg_add]
  apply add_le_add (incidence_bound e f)
  apply (neg_le_abs _).trans
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun i _ => update_bound he hf i).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (diagram_size X L)) (by positivity)

end AlternatingHeight.Point.Cell.Sublinear
