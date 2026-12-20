module

public import ASMCLT.Heat.LoadMean
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

noncomputable section
/-! Choose the error tolerance after fixing the pinning square.
The sixth-moment constant is independent of all radii. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
namespace Run

variable {K R : ℕ} {σ η ρ x y m z p q : ℝ}

def factor (σ : ℝ) := 25 * (2*|sixthCost σ| + 1)

theorem factor_pos (σ : ℝ) : 0 < factor σ := by unfold factor; positivity

def tolerance (K : ℕ) (η : ℝ) :=
  min (1 / (2*(K:ℝ)+1)^14) (η/2 / (2*(K:ℝ)+1)^4)

theorem tolerance_pos (K : ℕ) (hη : 0 < η) : 0 < tolerance K η := by
  unfold tolerance
  positivity

theorem scale_short (hs : 0 < σ) (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, σ ≤ 1 →
      (2*(K:ℝ)+1)^4 * runCost σ K (K/20) ≤ η/4 := by
  by_cases hu : σ ≤ 1
  · filter_upwards [(short_decay hs hu).eventually_lt_const (show 0 < η/4 by positivity)]
      with K h _
    exact h.le
  exact Eventually.of_forall fun _ h => (hu h).elim

theorem long_le (hu : σ ≤ 1) (hx : x ≤ y) (hy : 0 ≤ y)
    (ht : (2*(K:ℝ)+1)^4 * runCost σ K (K/20) ≤ η/4)
    (hm : m ≤ tolerance K η * y)
    (hp : p ≤ x * runCost σ K (K/20) + m)
    (hq : q ≤ x * runCost σ K (K/20)) :
    (2*(K:ℝ)+1)^4 * (p+q) ≤ η*y := by
  let d := (2*(K:ℝ)+1)^4
  have hd : 0 < d := by unfold d; positivity
  have h₁ := mul_le_mul_of_nonneg_right hx (runCost_nonneg hu K (K/20))
  have h₂ := (le_div_iff₀ hd).mp (show tolerance K η ≤ η/2 / d from min_le_right ..)
  have h₃ : d*m ≤ η/2*y := by
    apply (mul_le_mul_of_nonneg_left hm hd.le).trans
    rw [← mul_assoc,mul_comm d]
    exact mul_le_mul_of_nonneg_right h₂ hy
  have h₄ : d*(y*runCost σ K (K/20)) ≤ η/4*y := by
    rw [mul_comm y,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hy
  apply (mul_le_mul_of_nonneg_left (add_le_add hp hq) hd.le).trans
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₁ hd.le]

theorem runs_le (hr : 0 < R) (hu : σ ≤ 1) (hx : x ≤ y) (hy : 0 ≤ y)
    (hm : m ≤ tolerance K η * y)
    (hp : p ≤ (4*(R:ℝ)+1)^2 * (x * sixthCost σ + (2*(K:ℝ)+1)^14 * m))
    (hq : q ≤ (4*(R:ℝ)+1)^2 * (x * sixthCost σ)) :
    p+q ≤ factor σ * (R:ℝ)^2 * y := by
  have h₁ := mul_le_mul_of_nonneg_right hx (sixthCost_nonneg hu)
  have h₂ := (le_div_iff₀ (by positivity : 0 < (2*(K:ℝ)+1)^14)).mp
    (show tolerance K η ≤ 1 / (2*(K:ℝ)+1)^14 from min_le_left ..)
  have h₃ : (2*(K:ℝ)+1)^14 * m ≤ y := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*(K:ℝ)+1)^14)).trans
    rw [← mul_assoc,mul_comm _ (tolerance K η)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₂ hy
  have h₄ : 4*(R:ℝ)+1 ≤ 5*R := by exact_mod_cast (show 4*R+1 ≤ 5*R by omega)
  refine (add_le_add hp hq).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₃) h₁)
    (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ 2)
    (by have := sixthCost_nonneg hu; positivity)).trans_eq ?_
  rw [factor,abs_of_nonneg (sixthCost_nonneg hu)]
  ring

end Run
end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! The cost of a failed transfer is charged once to the rough mass
at the center. The sampling and the original window have the same
uniform law given their respective traces. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves Contour Sweep FlatEdge Triangle

variable {N r j R m K l L B : ℕ} {k p c : Lattice} {σ : ℝ} {T : Tile r}
  {U : Finset Lattice} [NeZero N] [Nonempty (Period N k)]
  (π : ∀ u : Period N k, Coupling T L u)

def roughRate (m : ℕ) (c : Lattice) :=
  𝔼 u, (π u).avg (fun x => if rough m x c then (1:ℝ) else 0)

omit [Nonempty (Period N k)] in
theorem roughRate_nonneg (m : ℕ) (c : Lattice) : 0 ≤ roughRate π m c := by
  refine expect_nonneg fun u _ => ?_
  refine ((π u).const 0).symm.trans_le ?_
  apply (π u).mono
  intro x
  dsimp only
  split <;> norm_num

omit [Nonempty (Period N k)] in
theorem roughRate_sum (m : ℕ) (U : Finset Lattice) :
    (∑ c ∈ U, roughRate π m c) = 𝔼 u, Mass (π u) U (rough m) := by
  simp_rw [Mass.sum]
  rw [expect_sum_comm]
  rfl

private theorem transfer_event (E : ASM (size r) → Prop)
    (hr : r ≤ N) (hk : Period.Margin N k σ) (hs : Sweep.square p R ⊆ free r)
    (h : ∀ u : Period N k, ∀ x : Fill T × Fill (sample r u),
      E x.1.val → ¬rough m x c → AxisRun x.2.val p R j) :
    (𝔼 x : Fill T, if E x.val then (1:ℝ) else 0) ≤ runCost σ R j + roughRate π m c := by
  refine le_trans ?_ (add_le_add (axis_tail hk hs j) le_rfl)
  rw [← first π (fun x => if E x.val then (1:ℝ) else 0),
    ← second π hr (fun M => if AxisRun M p R j then (1:ℝ) else 0), roughRate,
    ← expect_add_distrib]
  refine expect_le_expect fun u _ => ?_
  rw [← map_add]
  apply (π u).mono
  intro x
  simp only [Pi.add_apply]
  by_cases hn : rough m x c
  · rw [ite_eq_left hn]
    split_ifs <;> norm_num
  rw [ite_eq_right hn, add_zero]
  split
  · next he => rw [ite_eq_left (h u x he hn)]
  split <;> norm_num

theorem short_transfer (hr : r ≤ N) (hk : Period.Margin N k σ)
    (hs : Sweep.square c m ⊆ free r) (hK : K ≤ m) :
    (𝔼 x : Fill T, if Short c K x.val then (0:ℝ) else 1) ≤
      runCost σ K (K/20) + roughRate π m c := by
  refine le_trans ?_ (transfer_event π (m := m) (c := c) (j := K/20) (fun M => ¬ Short c K M) hr hk
      ((sub_square hK).trans hs) (fun _ _ h => transfer_not_short h hK))
  refine expect_le_expect fun x _ => ?_
  by_cases h : Short c K x.val <;> simp [h]

theorem run_transfer (hr : r ≤ N) (hk : Period.Margin N k σ)
    (hs : Sweep.square c m ⊆ free r) (hp : p ∈ Sweep.square c R)
    (hl : 1 ≤ l) (hm : R+3*l ≤ m) :
    runProb (Law.uniform (Fill T)) p l ≤ runCost σ (3*l) ((l-1)/2) + roughRate π m c :=
  transfer_event π (fun M => FlatRun M p l) hr hk ((run_square hp hm).trans hs)
    (fun _ _ h => h.transfer hl hp hm)

theorem longMean_le (hr : r ≤ N) (hk : Period.Margin N k σ)
    (hu : Middle U r m) (hK : K ≤ m) :
    longMean (free r) U K (board T) ≤
      (#U:ℝ) * runCost σ K (K/20) + 𝔼 u, Mass (π u) U (rough m) := by
  apply (sum_le_sum fun c hc => short_transfer π hr hk (hu c hc) hK).trans_eq
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, roughRate_sum]

theorem longMean_reference (hr : r ≤ N) (hk : Period.Margin N k σ) (hσ : 0 < σ)
    (hu : Middle U r m) (hK : K ≤ m) :
    (𝔼 u : Period N k, longMean (free r) U K (board (sample r u))) ≤
      (#U:ℝ) * runCost σ K (K/20) := by
  unfold longMean
  rw [expect_sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun c hc => ?_
  have h := sample_uniform (k := k) hr (fun t => if Short c K (board t) then (0:ℝ) else 1)
  simp only [board_trace] at h
  rw [h]
  exact (short_tail hk ((sub_square hK).trans (hu c hc))).trans
    (runCost_anti hσ (by linarith only [hk.1.1,hk.1.2]) _ (by omega))

private theorem sum_with_loss (hσ : 0 < σ) (hσ' : σ ≤ 1) {e : ℝ} (he : 0 ≤ e)
    {P : ℕ → ℝ} (h : ∀ l ∈ Icc 1 B, P l ≤ runCost σ (3*l) ((l-1)/2) + e) :
    ∑ l ∈ Icc 1 B, (l:ℝ)^6 * P l ≤ sixthCost σ + (B:ℝ)^7 * e := by
  calc
    _ ≤ ∑ l ∈ Icc 1 B, ((l:ℝ)^6 * runCost σ (3*l) ((l-1)/2) + (B:ℝ)^6 * e) := by
      refine sum_le_sum fun l hl => ?_
      apply (mul_le_mul_of_nonneg_left (h l hl) (pow_nonneg (Nat.cast_nonneg l) 6)).trans
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg l) (by exact_mod_cast (mem_Icc.mp hl).2) 6) he)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      apply add_le_add (sum_run_cost hσ hσ' B)
      exact le_of_eq (by ring)

theorem run_sixth (hr : r ≤ N) (hk : Period.Margin N k σ) (hσ : 0 < σ)
    (hs : Sweep.square c m ⊆ free r) (hp : p ∈ Sweep.square c R) (hm : R+3*B ≤ m) :
    ∑ l ∈ Icc 1 B, (l:ℝ)^6 * runProb (Law.uniform (Fill T)) p l ≤
      sixthCost σ + (B:ℝ)^7 * roughRate π m c := by
  apply sum_with_loss hσ (by linarith only [hk.1.1,hk.1.2]) (roughRate_nonneg π m c)
  intro l hl
  obtain ⟨ha,hb⟩ := mem_Icc.mp hl
  exact run_transfer π hr hk hs hp ha (by omega)

theorem run_sixth_reference (hr : r ≤ N) (hk : Period.Margin N k σ) (hσ : 0 < σ)
    (hs : Sweep.square p (3*B) ⊆ free r) :
    (𝔼 u : Period N k, ∑ l ∈ Icc 1 B,
      (l:ℝ)^6 * runProb (Law.uniform (Fill (sample r u))) p l) ≤ sixthCost σ := by
  have hσ' : σ ≤ 1 := by linarith only [hk.1.1,hk.1.2]
  rw [expect_sum_comm]
  refine le_trans ?_ (sum_run_cost hσ hσ' B)
  refine sum_le_sum fun l hl => ?_
  rw [← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sample_uniform (k := k) hr (fun t => if FlatRun (board t) p l then (1:ℝ) else 0)
  simp only [board_trace] at h
  obtain ⟨ha,hb⟩ := mem_Icc.mp hl
  exact h.trans_le ((flat_tail hk ha ((sub_square (by omega)).trans hs)).trans
    (runCost_anti hσ hσ' _ (by omega)))

theorem runsMean_le (hr : r ≤ N) (hk : Period.Margin N k σ) (hσ : 0 < σ)
    (hu : Middle U r m) (hR : 2*R+3*((2*K+1)^2) ≤ m) :
    runsMean (free r) U R K (board T) ≤
      (4*(R:ℝ)+1)^2 * ((#U:ℝ)*sixthCost σ +
        (2*(K:ℝ)+1)^14 * 𝔼 u, Mass (π u) U (rough m)) := by
  apply (sum_le_sum fun c hc => sum_le_sum fun p hp =>
    run_sixth π hr hk hσ (hu c hc) hp hR).trans_eq
  simp only [sum_const, nsmul_eq_mul, square_size, ← mul_sum, sum_add_distrib,
    roughRate_sum]
  push_cast
  ring

theorem runsMean_reference (hr : r ≤ N) (hk : Period.Margin N k σ) (hσ : 0 < σ)
    (hu : Middle U r m) (hR : 2*R+3*((2*K+1)^2) ≤ m) :
    (𝔼 u : Period N k, runsMean (free r) U R K (board (sample r u))) ≤
      (4*(R:ℝ)+1)^2 * ((#U:ℝ)*sixthCost σ) := by
  unfold runsMean
  rw [expect_sum_comm]
  conv_lhs => arg 2; ext c; rw [expect_sum_comm]
  apply (sum_le_sum fun c hc => sum_le_sum fun p hp =>
    run_sixth_reference hr hk hσ ((run_square hp hR).trans (hu c hc))).trans_eq
  simp only [sum_const, nsmul_eq_mul, square_size]
  push_cast
  ring

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Combined run estimates for the two marginals, at any prescribed
macroscopic error density and every sufficiently large pinning radius. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves Triangle

private theorem middle_card {U : Finset Lattice} {l m : ℕ} (hu : Middle U l m) :
    (#U : ℝ) ≤ (l:ℝ)^2 := by
  have h : #(free l) ≤ l^2 := by
    refine card_image_le.trans ?_
    rw [sites,card_Icc_prod,Int.card_Icc,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact_mod_cast (card_le_card hu.subset).trans h

theorem run_aggregate {σ : ℝ} (hs : 0 < σ) :
    ∃ A > (0:ℝ), ∀ {R : ℕ}, 0 < R → ∀ {η : ℝ}, 0 < η →
    ∀ᶠ K : ℕ in atTop, ∃ ρ > (0:ℝ), ∃ m : ℕ, K ≤ m ∧
      ∀ {l N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {L : ℕ} {T : Tile l} {U : Finset Lattice} (π : ∀ u : Period N k, Coupling T L u),
      l ≤ N → Period.Margin N k σ → Core l U → 8*(m+1) ≤ l →
      (𝔼 u, Mass (π u) U (rough m)) ≤ ρ*(l:ℝ)^2 →
      (𝔼 u : Period N k, (runsMean (free l) U R K (board T) +
        runsMean (free l) U R K (board (sample l u)))) ≤ A*(R:ℝ)^2*(l:ℝ)^2 ∧
      (2*(K:ℝ)+1)^4 * (𝔼 u : Period N k, (longMean (free l) U K (board T) +
        longMean (free l) U K (board (sample l u)))) ≤ η*(l:ℝ)^2 := by
  refine ⟨Run.factor σ,Run.factor_pos σ,?_⟩
  intro R hr η hη
  filter_upwards [Run.scale_short hs hη] with K ht
  let m := max K (2*R+3*((2*K+1)^2))
  have hK : K ≤ m := le_max_left ..
  have hR : 2*R+3*((2*K+1)^2) ≤ m := le_max_right ..
  refine ⟨Run.tolerance K η,Run.tolerance_pos K hη,m,hK,?_⟩
  intro l N i k j L T U π hn hk hc hl hm
  have hu := hc.middle hl
  have hσ : σ ≤ 1 := by linarith only [hk.1.1,hk.1.2]
  rw [expect_add_distrib,Fintype.expect_const,expect_add_distrib,Fintype.expect_const]
  exact ⟨Run.runs_le hr hσ (middle_card hu) (sq_nonneg _) hm
    (runsMean_le π hn hk hs hu hR) (runsMean_reference hn hk hs hu hR),
    Run.long_le hσ (middle_card hu) (sq_nonneg _) (ht hσ) hm
      (longMean_le π hn hk hu hK) (longMean_reference hn hk hs hu hK)⟩

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Agreement of all local increments follows from near-planar traces. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Embed

open Triangle
variable {σ ε : ℝ}

private def Estimate (σ C : ℝ) (R : ℕ) (τ : ℝ) (l : ℕ) :=
  ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d : ℝ} {A : Tile l} {L : ℕ} (π : ∀ u : Period N k, Coupling A L u),
      l ≤ N → a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) A d → d ≤ τ*l → slopeError N k a b ≤ τ →
      (size l)^2 ≤ L → ∀ {T : Finset Lattice}, Core l T →
      (R:ℝ)^4 * (𝔼 u, (π u).avg (Triangle.work T R L)) ≤ C*(l:ℝ)^2

theorem work_bound (hs : 0 < σ) : WorkBound σ := by
  obtain ⟨A,hA,hh⟩ := run_aggregate hs
  let C := 640000*A+2
  have est (R : ℕ) (hr : 0 < R) :
      ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop, Estimate σ C R τ l := by
    obtain ⟨ε,he,η,hη,h₁,h₂⟩ := budget hr
    obtain ⟨K,⟨ρ,hρ,m,hm,ha⟩,hK⟩ :=
      ((hh hr hη).and (eventually_ge_atTop (4*R+10))).exists
    obtain ⟨τ,hτ,hb⟩ := two_levels m hs hρ
    refine ⟨τ,hτ,?_⟩
    filter_upwards [hb,eventually_ge_atTop (8*(m+1))] with l h hl
    intro N i k j a b d B L π hn h₃ h₄ hk ht hd hsl hL T hu
    have hrough := h π hn h₃ h₄ hk ht hd hsl hL hu
    obtain ⟨hf,hg⟩ := ha π hn hk hu hl hrough
    have hfit (c : Lattice) (hc : c ∈ T) : Sweep.square c K ⊆ free l :=
      (Sweep.sub_square hm).trans (hu.middle hl c hc)
    exact scaled_work π hr hK hfit hL he h₁ (h₂ K) hf hg
  have all (M : ℕ) :
      ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ R, 0 < R → R ≤ M → Estimate σ C R τ l := by
    induction M with
    | zero => exact ⟨1,one_pos,Eventually.of_forall fun _ _ h h' => (h.not_ge h').elim⟩
    | succ M ih =>
      obtain ⟨α,hα,h⟩ := ih
      obtain ⟨β,hβ,g⟩ := est (M+1) (by omega)
      refine ⟨min α β,lt_min hα hβ,?_⟩
      filter_upwards [h,g] with l hl gl R hr hR
      intro N i k j a b d B L π hn ha hb hk ht hd hsl hL T hu
      by_cases e : R = M+1
      · subst R
        exact gl π hn ha hb hk ht (hd.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
          (Nat.cast_nonneg _))) (hsl.trans (min_le_right ..)) hL hu
      exact hl R hr (by omega) π hn ha hb hk ht (hd.trans (mul_le_mul_of_nonneg_right
        (min_le_left ..) (Nat.cast_nonneg _))) (hsl.trans (min_le_left ..)) hL hu
  refine ⟨C,by unfold C; positivity,?_⟩
  intro M
  obtain ⟨τ,hτ,h⟩ := all M
  refine ⟨τ,hτ,?_⟩
  filter_upwards [h] with l h N i k j a b d B L π hn ha hb hk ht hd hsl hL T hu R hr hR
  exact h R hr hR π hn ha hb hk ht hd hsl hL hu

end AlternatingHeight.Heat.Embed

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Embed

section
/-! Sample the trace from a second torus. Its rare nonplanar realizations
are paid for using the bound on the observable. -/

variable {q N M : ℕ} {k j : Lattice} {a b σ ε B : ℝ}

theorem torus_bound {F : Tile q → ℝ} (hF : ∀ t, |F t| ≤ B)
    (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] :
    |torus F N k| ≤ B :=
  (abs_expect_le ..).trans (expect_le univ_nonempty (fun u _ => hF (sample q u)))

theorem torus_close (F : Tile q → ℝ) (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∃ l : ℕ,
    ∀ {N M : ℕ} [NeZero N] [NeZero M] {k j : Lattice}
      [Nonempty (Period N k)] [Nonempty (Period M j)],
      l ≤ N → l ≤ M → Period.Margin N k σ → Period.Margin M j σ →
      slopeError N k ((j.1:ℝ)/M) ((j.2:ℝ)/M) ≤ τ →
      |torus F N k - torus F M j| ≤ ε := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  obtain ⟨τ,hτ,ht⟩ := localMean_compare F hs (half_pos he) (work_bound hs)
  have hc := Period.near_eventually hτ (show 0 < ε / (4*B) by positivity)
  obtain ⟨l,hl,hc,hq⟩ := (ht.and (hc.and (eventually_ge_atTop (3*q)))).exists
  refine ⟨τ,hτ,l,?_⟩
  intro N M i m k j i' m' hn hm hk hj hkj
  let Z (u : Period M j) := if Period.Near l τ u then (0:ℝ) else 1
  have cost (u : Period M j) :
      |localMean F (sample l u) - torus F N k| ≤ ε/2 + 2*B * Z u := by
    unfold Z
    split
    · next hu =>
      rw [mul_zero,add_zero]
      refine hl hn hj.1 hj.2 hk (T := sample l u) ?_ le_rfl hkj
      intro p hp
      rw [plane,← Period.mean_plane M j p]
      exact (le_error _ _ (box_iff.mpr hp.1)).trans ((sample_error_iff u).mpr hu)
    rw [mul_one,two_mul]
    exact ((abs_sub _ _).trans (add_le_add (localMean_bound F hF _) (torus_bound hF N k))).trans
      (le_add_of_nonneg_left (half_pos he).le)
  rw [abs_sub_comm,← periodic_localMean F j hm (by omega),
    ← Fintype.expect_const (ι := Period M j) (torus F N k),← expect_sub_distrib]
  refine (abs_expect_le ..).trans ((expect_le_expect (fun u _ => cost u)).trans ?_)
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  have hz : (𝔼 u, Z u) ≤ ε / (4*B) := hc M j
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*B)))
  exact le_of_eq (by field_simp; ring)

theorem slopeError_triangle (N : ℕ) (k : Lattice) (M : ℕ) (j : Lattice) (a b : ℝ) :
    slopeError N k ((j.1:ℝ)/M) ((j.2:ℝ)/M) ≤
      slopeError N k a b + slopeError M j a b := by
  unfold slopeError
  rw [abs_sub_comm ((j.1:ℝ)/M) a,abs_sub_comm ((j.2:ℝ)/M) b,add_add_add_comm]
  exact add_le_add (abs_sub_le _ _ _) (abs_sub_le _ _ _)

theorem margin_of_close (ha : a ∈ Set.Icc (2*σ) (1-2*σ)) (hb : b ∈ Set.Icc (2*σ) (1-2*σ))
    (h : slopeError N k a b ≤ σ) : Period.Margin N k σ := by
  unfold slopeError at h
  have hx := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans h)
  have hy := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans h)
  exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩,⟨by linarith [hb.1],by linarith [hb.2]⟩⟩
end

section
/-! Cauchy criterion for local statistics, uniform in the interior slope.
The definition uses one choice of winding only to name the limit. -/

variable {q N M : ℕ} {k j : Lattice} {a b σ ε : ℝ}

theorem interior_margin (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    ∃ σ > (0:ℝ), a ∈ Set.Icc (2*σ) (1-2*σ) ∧ b ∈ Set.Icc (2*σ) (1-2*σ) := by
  obtain ⟨d,hd,h⟩ := exists_between (lt_min (lt_min ha.1 (sub_pos.mpr ha.2))
    (lt_min hb.1 (sub_pos.mpr hb.2)))
  simp only [lt_min_iff] at h
  exact ⟨d/2,by positivity,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def winding (a b : ℝ) (m : ℕ) : Lattice :=
  if h : a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 then
    (winding_exists (Nat.succ_pos m) h.1 h.2).choose else 0

private theorem winding_ready (hs : 0 < σ) (ha : a ∈ Set.Icc (2*σ) (1-2*σ))
    (hb : b ∈ Set.Icc (2*σ) (1-2*σ)) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Period (m+1) (winding a b m)) ∧
      slopeError (m+1) (winding a b m) a b ≤ ε := by
  have h : a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨⟨by linarith [ha.1],by linarith [ha.2]⟩,⟨by linarith [hb.1],by linarith [hb.2]⟩⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/ε))] with m hm
  rw [winding,dite_eq_left h]
  obtain ⟨hk,hk'⟩ := (winding_exists (Nat.succ_pos m) h.1 h.2).choose_spec
  refine ⟨hk,le_of_mul_le_mul_right (hk'.trans ?_) (by positivity)⟩
  push_cast
  linarith only [he,(div_le_iff₀ he).mp hm]

variable (F : Tile q → ℝ)

def approximant (a b : ℝ) (m : ℕ) := torus F (m+1) (winding a b m)

def localLimit (a b : ℝ) := limUnder atTop (approximant F a b)

private theorem common_close (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∃ l : ℕ,
    ∀ {a b : ℝ} {N M : ℕ} [NeZero N] [NeZero M] {k j : Lattice}
      [Nonempty (Period N k)] [Nonempty (Period M j)], l ≤ N → l ≤ M →
      a ∈ Set.Icc (2*σ) (1-2*σ) → b ∈ Set.Icc (2*σ) (1-2*σ) →
      slopeError N k a b ≤ τ → slopeError M j a b ≤ τ →
      |torus F N k - torus F M j| ≤ ε := by
  obtain ⟨δ,hd,l,hl⟩ := torus_close F hs he
  refine ⟨min σ (δ/2),lt_min hs (half_pos hd),l,?_⟩
  intro a b N M i j k z p q hn hm ha hb hu hv
  apply hl hn hm (margin_of_close ha hb (hu.trans (min_le_left ..)))
    (margin_of_close ha hb (hv.trans (min_le_left ..)))
  exact (slopeError_triangle _ _ _ _ a b).trans
    ((add_le_add (hu.trans (min_le_right ..)) (hv.trans (min_le_right ..))).trans_eq (add_halves δ))

private theorem approximant_tendsto (hs : 0 < σ) (ha : a ∈ Set.Icc (2*σ) (1-2*σ))
    (hb : b ∈ Set.Icc (2*σ) (1-2*σ)) :
    Tendsto (approximant F a b) atTop (𝓝 (localLimit F a b)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨τ,hτ,l,hl⟩ := common_close F hs (half_pos he)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (winding_ready hs ha hb hτ)
  refine ⟨max l m,?_⟩
  intro i hi j hj
  obtain ⟨h₁,h₂⟩ := hm i (by omega)
  obtain ⟨h₃,h₄⟩ := hm j (by omega)
  rw [Real.dist_eq]
  exact (hl (by omega) (by omega) ha hb h₂ h₄).trans_lt (half_lt_self he)

theorem torus_localLimit (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∃ l : ℕ, ∀ {a b : ℝ} {N : ℕ} [NeZero N] {k : Lattice}
      [Nonempty (Period N k)], l ≤ N → a ∈ Set.Icc (2*σ) (1-2*σ) →
      b ∈ Set.Icc (2*σ) (1-2*σ) → slopeError N k a b ≤ τ →
      |torus F N k - localLimit F a b| ≤ ε := by
  obtain ⟨τ,hτ,l,hl⟩ := common_close F hs he
  refine ⟨τ,hτ,l,?_⟩
  intro a b N i k j hn ha hb hk
  apply le_of_tendsto ((approximant_tendsto F hs ha hb).const_sub (torus F N k)).abs
  filter_upwards [winding_ready hs ha hb hτ,eventually_ge_atTop l] with m hm h
  obtain ⟨h₁,h₂⟩ := hm
  exact hl hn (by omega) ha hb hk h₂
end

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Uniform convergence of a local measurement on the middle third,
with a continuous dependence on the two slopes. -/

open ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Embed

variable {q : ℕ} (F : Tile q → ℝ) {a b σ ε : ℝ}

private theorem choose_winding (hs : 0 < σ) (ha : a ∈ Set.Icc (2*σ) (1-2*σ))
    (hb : b ∈ Set.Icc (2*σ) (1-2*σ)) (he : 0 < ε) (l : ℕ) :
    ∃ N ≥ l, 0 < N ∧ ∃ k, Nonempty (Period N k) ∧ slopeError N k a b ≤ ε := by
  obtain ⟨N,hN,hm,hp⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (eventually_ge_atTop (2/ε))).and
    ((eventually_ge_atTop l).and (eventually_gt_atTop 0))).exists
  obtain ⟨k,hk,h⟩ := winding_exists hp (a := a) (b := b)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩ ⟨by linarith [hb.1],by linarith [hb.2]⟩
  refine ⟨N,hm,hp,k,hk,le_of_mul_le_mul_right (h.trans ?_) (by positivity)⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).mp hN

theorem localMean_limit (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ {a b d : ℝ} {T : Tile l},
      a ∈ Set.Icc (2*σ) (1-2*σ) → b ∈ Set.Icc (2*σ) (1-2*σ) →
      NearTrace (plane a b) T d → d ≤ τ*l →
      |localMean F T - localLimit F a b| ≤ ε := by
  obtain ⟨τ,hτ,h⟩ := localMean_compare F hs (half_pos he) (work_bound hs)
  obtain ⟨δ,hδ,m,g⟩ := torus_localLimit F hs (half_pos he)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [h] with l hl a b d T ha hb ht hd
  obtain ⟨N,hN,hp,k,hk,hj⟩ :=
    choose_winding hs ha hb (lt_min hs (lt_min hτ hδ)) (max l m)
  let : NeZero N := ⟨hp.ne'⟩
  simp only [le_min_iff] at hj
  obtain ⟨hj,hτ',hδ'⟩ := hj
  have ha' : a ∈ Set.Icc σ (1-σ) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hb' : b ∈ Set.Icc σ (1-σ) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h₁ := hl (N := N) (k := k) (by omega) ha' hb' (margin_of_close ha hb hj) ht hd hτ'
  exact (abs_sub_le _ _ _).trans
    ((add_le_add h₁ (g (N := N) (k := k) (by omega) ha hb hδ')).trans_eq (add_halves ε))

theorem localLimit_uniform (hs : 0 < σ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {a b u v : ℝ}, a ∈ Set.Icc (2*σ) (1-2*σ) →
      b ∈ Set.Icc (2*σ) (1-2*σ) → u ∈ Set.Icc (2*σ) (1-2*σ) →
      v ∈ Set.Icc (2*σ) (1-2*σ) → |a-u| + |b-v| ≤ δ →
      |localLimit F a b - localLimit F u v| ≤ ε := by
  obtain ⟨τ,hτ,l,h⟩ := torus_localLimit F hs (half_pos he)
  refine ⟨τ/2,half_pos hτ,?_⟩
  intro a b u v ha hb hu hv hd
  obtain ⟨N,hN,hp,k,hk,hj⟩ := choose_winding hs ha hb (half_pos hτ) l
  let : NeZero N := ⟨hp.ne'⟩
  have hx : slopeError N k u v ≤ τ := by
    unfold slopeError at *
    linarith only [hj,hd,abs_sub_le ((k.1:ℝ) / N) a u,abs_sub_le ((k.2:ℝ) / N) b v]
  have hy := h hN ha hb (hj.trans (half_le_self hτ.le))
  rw [abs_sub_comm] at hy
  exact (abs_sub_le _ _ _).trans ((add_le_add hy (h hN hu hv hx)).trans_eq (add_halves ε))

theorem localLimit_continuousAt {p : ℝ × ℝ} (ha : p.1 ∈ Set.Ioo (0:ℝ) 1)
    (hb : p.2 ∈ Set.Ioo (0:ℝ) 1) : ContinuousAt (fun z : ℝ × ℝ => localLimit F z.1 z.2) p := by
  obtain ⟨σ,hs,h₁,h₂⟩ := interior_margin ha hb
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := localLimit_uniform F (half_pos hs) (half_pos he)
  refine ⟨min σ (δ/2),lt_min hs (half_pos hd),?_⟩
  intro z hz
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,lt_min_iff,max_lt_iff,max_lt_iff] at hz
  have hx := abs_lt.mp hz.1.1
  have hy := abs_lt.mp hz.1.2
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply h
  · exact ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  · exact ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  · exact ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  · exact ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  · linarith [hz.2.1,hz.2.2]

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Spatial averages on actual sub-squares of a domain-wall board.
The observation is normalized at its own corner. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed

open Contour
variable {q l n : ℕ} {p c : Lattice} {M W : ASM n} {S : Finset Lattice}
    {σ B a b ε : ℝ}

def blockMean (F : Tile q → ℝ) (l : ℕ) (p : Lattice) (M : ASM n) :=
  𝔼 c ∈ centers l, F (restrict q (p+(c-corner l)) M)

def spatialMean (F : Tile q → ℝ) (n l : ℕ) (p : Lattice) :=
  𝔼 M : ASM n, blockMean F l p M

variable (F : Tile q → ℝ)

theorem blockMean_bound (hF : ∀ t, |F t| ≤ B) (l : ℕ) (p : Lattice) (M : ASM n) :
    |blockMean F l p M| ≤ B := by
  have hu : (centers l).Nonempty := card_pos.mp (by exact_mod_cast centers_pos l)
  exact (abs_expect_le ..).trans (expect_le hu (fun _ _ => hF _))

theorem spatialMean_bound (hF : ∀ t, |F t| ≤ B) (n l : ℕ) (p : Lattice) :
    |spatialMean F n l p| ≤ B :=
  (abs_expect_le ..).trans (expect_le univ_nonempty (fun _ _ => blockMean_bound F hF _ _ _))

theorem Fits.read_tile (h : Fits n l p) (x : Board (region l p) W)
    (hc : Trace.Deep l (corner l) q c) :
    restrict q (p+(c-corner l)) x.val = restrict q c (h.canonical W x).val := by
  have he (a : Lattice) (ha : a ∈ Moves.box q) :
      table (h.canonical W x).val (c+a) - base l =
        table x.val (p+(c-corner l)+a) - table W p := by
    have ha' : c-corner l+a ∈ Moves.box l := by
      simp only [Trace.Deep,Moves.in_box,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at ha hc ⊢
      omega
    have hm := h.canonical_read x ha'
    rwa [← add_assoc,add_sub_cancel,← add_assoc] at hm
  have hz := he 0 (box_iff.mpr (box_origin ..))
  rw [add_zero,add_zero] at hz
  apply ASM.Paper.Surface.Patch.ext_val
  intro a ha
  have hb := box_iff.mpr ha
  rw [restrict_read _ _ hb,restrict_read _ _ hb]
  have := he _ hb
  omega

theorem Fits.block_mean (h : Fits n l p) (hl : q ≤ l/3) (W : ASM n) :
    (𝔼 x : Board (region l p) W, blockMean F l p x.val) = localMean F (restrict l p W) := by
  rw [localMean,expect_div]
  apply Fintype.expect_equiv (h.canonical W)
  intro x
  rw [blockMean,expect_eq_sum_div_card,localSum]
  congr 1
  exact sum_congr rfl fun c hc => congrArg F (h.read_tile x (centers_deep hl c hc))

theorem Fits.spatial_mean (h : Fits n l p) (hl : q ≤ l/3) :
    spatialMean F n l p = 𝔼 M : ASM n, localMean F (restrict l p M) := by
  rw [spatialMean,← board_uniform (region l p) (blockMean F l p)]
  exact expect_congr rfl fun M _ => h.block_mean F hl M

theorem localLimit_bound (hF : ∀ t, |F t| ≤ B)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    |localLimit F a b| ≤ B := by
  obtain ⟨σ,hs,ha',hb'⟩ := interior_margin ha hb
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨τ,hτ,l,hl⟩ := torus_localLimit F hs hδ
  obtain ⟨N,hN,hp⟩ := ((eventually_ge_atTop (max l 1)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2/τ)))).exists
  obtain ⟨k,hk,he⟩ := winding_exists (by omega : 0 < N)
    (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
  have : NeZero N := ⟨by omega⟩
  have hh : slopeError N k a b ≤ τ := le_of_mul_le_mul_right
    (he.trans (by rw [mul_comm]; exact (div_le_iff₀ hτ).mp hp)) (Nat.cast_pos.mpr (by omega))
  have hu := hl (by omega) ha' hb' hh
  rw [abs_sub_comm] at hu
  have ht := abs_sub_le (localLimit F a b) (torus F N k) 0
  rw [sub_zero,sub_zero] at ht
  linarith only [ht,hu,torus_bound hF N k]

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! The macroscopic law gives a common exceptional set for every block.
The block offset and the approximating slope are deterministic. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed

open Moves Contour
variable {n l q : ℕ} {M : ASM n} {p : Lattice} {a b δ σ ε τ : ℝ}

def shapeBad (δ : ℝ) (M : ASM n) :=
  if Deviation candidate n δ (AlternatingHeight.code M) then (1:ℝ) else 0

theorem shapeBad_eq (n : ℕ) (δ : ℝ) :
    (𝔼 M : ASM n, shapeBad δ M) = deviationProbability candidate n δ := by
  have he : asmSpace n = univ.image AlternatingHeight.code := by
    ext X
    simp only [asmSpace,mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨decode X h,code_decode ..⟩,by rintro ⟨M,rfl⟩; exact valid M⟩
  simp only [Fintype.expect_eq_sum_div_card,shapeBad,sum_boole,deviationProbability,
    he,filter_image,card_image_of_injective _ code_inj,card_univ]

theorem shapeBad_eventually (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (𝔼 M : ASM n, shapeBad δ M) ≤ ε := by
  obtain ⟨d,h,n₀,_,hd'⟩ := candidate_law _ hd
  have ht : Tendsto (fun n : ℕ => d * (n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop h
  filter_upwards [eventually_ge_atTop n₀,(Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually
    (gt_mem_nhds he)] with n hn hh
  rw [shapeBad_eq]
  exact (hd' n hn).trans (by rw [neg_mul]; exact le_of_lt hh)

theorem table_close (hn : 0 < n) (hm : ¬ Deviation candidate n δ (AlternatingHeight.code M))
    (hp : p ∈ Moves.box n) :
    |(table M p : ℝ) - n * candidate (meshPoint n p)| ≤ δ * n := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := in_box.mp hp
  have h : 0 < (n:ℝ) := by positivity
  have hz : meshPoint n p ∈ ASM.Paper.square :=
    ⟨⟨div_nonneg (by positivity) h.le,div_nonneg (by positivity) h.le⟩,
      (div_le_one h).mpr (by exact_mod_cast h₃), (div_le_one h).mpr (by exact_mod_cast h₄)⟩
  have hb := le_of_not_gt fun ht => hm ⟨⟨meshPoint n p,hz⟩,ht⟩
  have he : bilinearHeight n (AlternatingHeight.code M) (meshPoint n p) =
      (table M p : ℝ) / n := by
    have e := height_at_grid hn (AlternatingHeight.code M)
      ⟨p.1.toNat,by omega⟩ ⟨p.2.toNat,by omega⟩
    rw [scaledCorner,← Contour.read _ (by dsimp; omega) (by dsimp; omega)] at e
    have cast (x : ℤ) (h : 0 ≤ x) : (x.toNat:ℝ) = (x:ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    simpa only [H,meshPoint,Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg h₂,Prod.mk.eta,
      cast _ h₁, cast _ h₂] using e
  change |bilinearHeight n (AlternatingHeight.code M) (meshPoint n p) - _| ≤ δ at hb
  rw [he,div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h] at hb
  exact hb

def PlanarBlock (n l : ℕ) (p : Lattice) (a b τ : ℝ) :=
  ∀ i ∈ Moves.box l,
    |n * (candidate (meshPoint n (p+i)) - candidate (meshPoint n p)) - plane a b i| ≤ τ*l

theorem Fits.near_of_planar (h : Fits n l p) (hn : 0 < n)
    (hm : ¬ Deviation candidate n δ (AlternatingHeight.code M))
    (hb : PlanarBlock n l p a b τ) :
    NearTrace (plane a b) (restrict l p M) (2*δ*n + τ*l) := by
  intro i hi
  have h' := box_iff.mpr hi.1
  rw [restrict_read _ _ h',Int.cast_sub,abs_le]
  have h₁ := abs_le.mp (table_close hn hm h.corner_mem)
  have h₂ := abs_le.mp (table_close hn hm (h _ h'))
  have h₃ := abs_le.mp (hb i h')
  constructor <;> linarith only [h₁,h₂,h₃]

theorem spatial_finite (F : Tile q → ℝ) (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∃ L : ℕ, ∀ {n l : ℕ} {p : Lattice} {a b δ : ℝ}, 0 < n →
      (𝔼 M : ASM n, shapeBad δ M) ≤ τ → L ≤ l → Fits n l p → 2*δ*n ≤ τ*l →
      a ∈ Set.Icc (2*σ) (1-2*σ) → b ∈ Set.Icc (2*σ) (1-2*σ) →
      PlanarBlock n l p a b τ → |spatialMean F n l p - localLimit F a b| ≤ ε := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  obtain ⟨r,hr,ht⟩ := localMean_limit F hs (half_pos he)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ht
  let τ := min (r/2) (ε/(4*B))
  refine ⟨τ,lt_min (half_pos hr) (by positivity),max L (3*q),?_⟩
  intro n l p a b δ hn' hm hl hp hscale ha hb hplan
  have hn := hm.trans (min_le_right ..)
  have hr' := mul_le_mul_of_nonneg_right (show τ ≤ r/2 from min_le_left ..) (Nat.cast_nonneg l)
  have hu := localLimit_bound F hF (a := a) (b := b)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩ ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h (M : ASM n) :
      |localMean F (restrict l p M) - localLimit F a b| ≤ ε/2 + 2*B*shapeBad δ M := by
    rw [shapeBad]
    split
    · rw [mul_one,two_mul]
      exact ((abs_sub _ _).trans (add_le_add (localMean_bound F hF _) hu)).trans
        (le_add_of_nonneg_left (half_pos he).le)
    next hm =>
      rw [mul_zero,add_zero]
      exact hL l (by omega) ha hb (hp.near_of_planar hn' hm hplan) (by linarith only [hscale,hr'])
  rw [hp.spatial_mean F (by omega),← Fintype.expect_const (ι := ASM n) (localLimit F a b),
    ← expect_sub_distrib]
  refine (abs_expect_le ..).trans ((expect_le_expect (fun M _ => h M)).trans ?_)
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*B)))
  exact le_of_eq (by field_simp; ring)

end AlternatingHeight.Heat.Embed
