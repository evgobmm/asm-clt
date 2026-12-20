module

public import ASMPoint.SubLink

/-! Uniform row bounds for a fixed local test. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {n L : ℕ} {V : ASM n} {W : Background} {e f : Rises V} {b : Field W}

theorem offset_bound (h : Lattice) (L : ℕ) :
    ∃ M > (0:ℝ), ∀ p q, q ∈ Sweep.square p L → |co h p - co h q| ≤ M := by
  let M := ∑ t ∈ Sweep.square 0 L, |co h t|
  have ht : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M+1,by positivity,fun p q hq => ?_⟩
  have hs : q-p ∈ Sweep.square 0 L := by simpa [radius] using hq
  rw [abs_sub_comm,show co h q - co h p = co h (q-p) by
    simp only [co,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]; ring]
  exact (single_le_sum (f:=fun t => |co h t|) (fun _ _ => abs_nonneg _) hs).trans
    (le_add_of_nonneg_right zero_le_one)

theorem coefficient (L : ℕ) (h : Lattice) (hb : Cell.Local b) :
    ∃ C > (0:ℝ), ∀ n (e f : Rises (W n)), FitsPair L e f → |testDiff h (b n) e f| ≤ C := by
  obtain ⟨M,hM,hm⟩ := offset_bound h L
  obtain ⟨_,B,hB,hr⟩ := hb
  refine ⟨M + (B+B),by positivity,fun n e f hp => ?_⟩
  exact (abs_add_le ..).trans (add_le_add (hm _ _ hp.root_mem)
    ((abs_sub ..).trans (add_le_add ((hr n).1 e) ((hr n).1 f))))

def rowSize (L : ℕ) := 1 + (roomSize L : ℝ) * linkSize L

theorem rowSize_pos (L : ℕ) : 0 < rowSize L := by
  have h := linkSize_pos L
  unfold rowSize
  positivity

theorem capacity_zero (he : ¬ FitsPair L e f) : capacity L e f = 0 := by
  rw [capacity,ite_eq_right he]

theorem capacity_row (L : ℕ) (e : Rises V) : ∑ f, capacity L e f ≤ rowSize L := by
  have hh (f : Rises V) (_ : f ∈ univ) (hf : f ∉ room (origin e) L) :
      capacity L e f = 0 :=
    capacity_zero fun h => hf (mem_room.mpr h.2)
  rw [← sum_subset (subset_univ _) hh]
  apply (sum_le_sum fun f _ => capacity_bound L e f).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (room_size ..))
    (linkSize_pos _).le).trans (le_add_of_nonneg_left zero_le_one)

theorem link_row (L : ℕ) (h : Lattice) (hb : Cell.Local b) :
    ∃ C > (0:ℝ), ∀ n (e : Rises (W n)), (∑ f, |finiteLink L h (b n) e f|) ≤ C := by
  obtain ⟨B,hB,hu⟩ := coefficient L h hb
  refine ⟨rowSize L * B,mul_pos (rowSize_pos _) hB,fun n e => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (capacity_row L e) hB.le)
  rw [sum_mul]
  apply sum_le_sum
  intro f _
  rw [link_formula,abs_mul,abs_of_nonneg (capacity_nn ..)]
  by_cases hf : FitsPair L e f
  · exact mul_le_mul_of_nonneg_left (hu n e f hf) (capacity_nn ..)
  rw [capacity_zero hf,zero_mul,zero_mul]

end AlternatingHeight.Point.Cell.Sublinear
