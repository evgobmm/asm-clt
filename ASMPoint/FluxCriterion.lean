module

public import ASMPoint.FluxTest
public import ASMPoint.FluxStationary

/-! A criterion for the vanishing of a signed sum of link fluxes. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}
    {n k : ℕ} {W : ASM n} {b d : Field B} {α : Fin k → Weights} {Q : Fin k → Field B}

theorem Local.zero (B : Background) : Local (0 : Field B) :=
  ⟨0,1,one_pos,fun _ => ⟨fun _ => by simp,fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩

theorem Match.smaller {r s : ℕ} {X Y : Frame W} (h : Match r X Y) (hs : s ≤ r) :
    Match s X Y := by
  simpa only [Cell.focus,add_zero] using h.focus (square_center 0 0) (l:=s) (by omega)

theorem Local.variation (hb : Local b) (hd : Local d) (t : ℝ) :
    Local (fun n e => b n e + t*d n e) := by
  obtain ⟨r,L,hl,hr⟩ := hb
  obtain ⟨s,M,hm,hs⟩ := hd
  refine ⟨max r s,L+|t| * M,by positivity,fun n => ⟨?_,?_,?_⟩⟩
  · intro e
    refine (abs_add_le ..).trans (add_le_add ((hr n).1 e) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hs n).1 e) (abs_nonneg _)
  · intro e he
    dsimp only
    rw [(hr n).2.1 e (by omega),(hs n).2.1 e (by omega),mul_zero,add_zero]
  intro e f h h'
  dsimp only
  rw [(hr n).2.2 e f (h.smaller (le_max_left ..)) h',
    (hs n).2.2 e f (h.smaller (le_max_right ..)) h']

theorem testEnergy_nonneg (α : Fin k → Weights) (h : Lattice) (b : Field B) (n : ℕ) :
    0 ≤ testEnergy α h b n :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (sigma_nn ..) (bond_nn ..)) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem testEnergy_add (α : Fin k → Weights) (h : Lattice) (b d : Field B) (n : ℕ) (t : ℝ) :
    testEnergy α h (fun n e => b n e+t*d n e) n =
      testEnergy α h b n + 2*t*cross α h b d n + t^2 * testEnergy α 0 d n := by
  simp only [testEnergy,cross,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  refine congrArg (· / _) (sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_)
  simp only [testDiff,co,Prod.fst_zero,Prod.snd_zero,Int.cast_zero]
  ring

theorem pairing_identity (α : Fin k → Weights) (Q : Fin k → Field B) (h : Lattice)
    (b : Field B) (n : ℕ) :
    pairing α Q h b n - 2 * ∑ i, flux (α i) (Q i) h n =
      ∑ i, (∑ e, ∑ f, α i n (root e) * bond e f * (Q i n e-Q i n f) *
        (b n e-b n f)) / (Fintype.card (States (B n)) : ℝ) := by
  rw [sub_eq_iff_eq_add,mul_sum,← sum_add_distrib]
  simp only [pairing,sum_mul]
  conv_lhs =>
    arg 1
    arg 2
    ext e
    rw [sum_comm]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [flux,← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),← add_div]
  refine congrArg (· / _) ?_
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  unfold testDiff
  ring

theorem pairing_limit (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q)
    (h : Lattice) (hb : Local b) :
    Tendsto (fun n => pairing α Q h b n - 2 * ∑ i, flux (α i) (Q i) h n)
      (ω : Filter ℕ) (𝓝 0) := by
  obtain ⟨_,L,_,hb⟩ := hb
  simp only [pairing_identity]
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ =>
    (hp i).vanish_links (b:=b) (L:=L) hω (Eventually.of_forall fun n => (hb n).1))

theorem flux_criterion (hω : (ω : Filter ℕ) ≤ atTop) (hp : Cluster ω z α Q)
    (h : Lattice) (hbase : ∃ D, ∀ᶠ n in (ω : Filter ℕ), testEnergy α h (0 : Field B) n ≤ D)
    (ha : ∃ C > (0:ℝ), ∀ b : Field B, Local b → ∀ ε > (0:ℝ), ∃ d : Field B, Local d ∧
      ∀ᶠ n in (ω : Filter ℕ), testEnergy α 0 d n ≤ C ∧
        |cross α h b d n - pairing α Q h b n| ≤ ε) :
    Tendsto (fun n => ∑ i, flux (α i) (Q i) h n) (ω : Filter ℕ) (𝓝 0) := by
  suffices hlim : Tendsto (fun n => 2 * ∑ i, flux (α i) (Q i) h n)
      (ω : Filter ℕ) (𝓝 0) by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),zero_div] using hlim.div_const 2
  apply quadratic_test Local (testEnergy α h) _
    (fun _ _ => Eventually.of_forall fun _ => testEnergy_nonneg ..)
    ⟨0,Local.zero B,hbase⟩
  obtain ⟨C,hC,hc⟩ := ha
  refine ⟨C,hC,fun b hb ε hε => ?_⟩
  obtain ⟨d,hd,he⟩ := hc b hb (ε/2) (half_pos hε)
  refine ⟨cross α h b d,?_,fun t => ⟨_,hb.variation hd t,?_⟩⟩
  · filter_upwards [he,(pairing_limit hω hp h hb).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))] with n hn hm
    rw [Real.dist_eq,sub_zero] at hm
    exact (abs_sub_le _ _ _).trans ((add_le_add hn.2 hm.le).trans_eq (add_halves _))
  filter_upwards [he] with n hn
  rw [testEnergy_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn.1 (sq_nonneg _))

end AlternatingHeight.Point.Cell
