module

public import ASMCLT.Heat.SpatialKernelBasic

@[expose] public section

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge SpatialKernel

section
/-! A spatial smoothing of the representatives. Discretized probability
kernels have bounded mass uniformly in the translation parameter. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W

def smooth (K : Set Plane) (M N : ℕ) (α : ℝ) (χ : Plane → ℝ)
    (u : Edge (Board (sites n) W) → ℝ) (x : V) (z : Plane) :=
  χ z * ∑ i ∈ meshRegion N K, (1/(N:ℝ)^2) * rho M (z-meshPoint N i) * rep N α u x i

open Embed in
theorem kernel_sum (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ z, ∑ p ∈ sites n, rho M (z-meshPoint n p) ≤ 2*(n:ℝ)^2 := by
  obtain ⟨L,hL⟩ := rho_regular M
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop L)] with n hn hLn
  intro z
  let g (p : Lattice) := if p ∈ sites n then kernel M z (meshPoint n p) - 1 else 0
  obtain ⟨hi,he⟩ := locator_sum hn g (fun p hp => ite_eq_right hp)
  have hf (x : Plane) : g (locator n x) ≤ kernel M z x := by
    unfold g
    split
    · have h := (kernel_regular hL z).lip (meshPoint n (locator n x)) x
      rw [← dist_eq_norm] at h
      have hp : (0:Lattice) ∈ Moves.box 1 := by simp [Moves.in_box]
      have hd : dist (meshPoint n (locator n x)) x ≤ (1:ℝ)/n := by
        simpa using dist_locator hn one_pos hp x
      have hl : L * dist (meshPoint n (locator n x)) x ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hd hL.pos).trans ?_
        rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
        exact hLn
      linarith only [(le_abs_self _).trans (h.trans hl)]
    exact kernel_nonneg ..
  have hu := integral_mono hi ((kernel_smooth M z).continuous.integrable_of_hasCompactSupport
    (kernel_compact hM z)) hf
  rw [he, kernel_mass, div_le_iff₀ (by positivity)] at hu
  have hv : ∑ p ∈ sites n, g p = (∑ p ∈ sites n, rho M (z-meshPoint n p)) - #(sites n) := by
    rw [show ∑ p ∈ sites n, g p =
      ∑ p ∈ sites n, (rho M (z-meshPoint n p) - 1) from
      sum_congr rfl (fun p hp => ite_eq_left hp)]
    simp [sum_sub_distrib]
  linarith only [hu,hv,Outer.card_sites_le n]

theorem kernel_region (hN : 0 < N)
    (h : ∀ z, ∑ i ∈ sites N, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2) (z : Plane) :
    ∑ i ∈ meshRegion N K, rho M (z-meshPoint N i) * (1/(N:ℝ)^2) ≤ 2 := by
  have hh : ∑ i ∈ meshRegion N K, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => rho_nonneg ..)).trans (h z)
  rwa [← sum_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]

theorem smooth_bound (hn : 0 < n) (hN : 0 < N) (ha : 0 < α) (hB : 0 ≤ B)
    (hχ : ∀ z, |χ z| ≤ D) (hu : ∀ e, |u e| ≤ B)
    (h : ∀ z, ∑ i ∈ sites N, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2) (x : V) (z : Plane) :
    |smooth K M N α χ u x z| ≤ 2*D*B := by
  rw [smooth,abs_mul,mul_comm 2,mul_assoc]
  refine mul_le_mul (hχ z) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hχ z))
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (kernel_region (K := K) hN h z) hB))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hi := rho_nonneg M (z - meshPoint N i)
  rw [abs_mul, abs_of_nonneg (by positivity), mul_comm (1/(N:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (rep_bound hn hN ha hB hu x i) (by positivity)

theorem smooth_eq (K : Set Plane) (M N : ℕ) (α : ℝ) (χ : Plane → ℝ)
    (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :
    (fun x => smooth K M N α χ u x z) =
      χ z • J (meshRegion N K) (sites n) (cell N n) (fun _ => 1/(N:ℝ)^2) α u
        (fun i => rho M (z-meshPoint N i)) := by
  ext x
  simp only [smooth,J,Pi.smul_apply,smul_eq_mul,rep,threshold,mul_comm (1/(N:ℝ)^2)]
end

section
/-! Finite normalization. Summing over sample points integrates the
weights of each singleton charge before using the marked energy. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W

def toll (K : Set Plane) (M N : ℕ) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :=
  ∑ b ∈ sites n, (∑ i ∈ meshRegion N K, rho M (z-meshPoint N i) * cell N n i b) *
    baseCharge (R₀) u b

theorem toll_nonneg (K : Set Plane) (M N : ℕ) (u : Edge (Board (sites n) W) → ℝ) (z : Plane) :
    0 ≤ toll K M N u z :=
  sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (rho_nonneg ..) (cell_bound ..).1) (base_nonneg ..)

theorem toll_total (hN : 0 < N)
    (h : ∀ z, ∑ p ∈ sites n, rho M (z-meshPoint n p) ≤ 2*(n:ℝ)^2)
    (he : markedEnergy u ≤ E) :
    ∑ p ∈ sites n, c₀ * toll K M N u (meshPoint n p) ≤ (n:ℝ)^2 * (4*E) := by
  have h₀ : ∑ p ∈ sites n, toll K M N u (meshPoint n p) ≤
      (2*(n:ℝ)^2) * ∑ b ∈ sites n, baseCharge (R₀) u b := by
    unfold toll
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun b hb => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (base_nonneg ..)
    rw [sum_comm]
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 2*(n:ℝ)^2)
      (cell_sum (n := n) hN (meshRegion N K) b))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (cell_bound ..).1
    simp_rw [show ∀ p, rho M (meshPoint n p - meshPoint N i) =
      rho M (meshPoint N i - meshPoint n p) from fun p => kernel_symm M _ _]
    apply h
  have ht := total_charge (R₀) u (Board.kappa_nonneg _ _ (R₀).curl) (sites n)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h₀.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (normalizer_pos _ _).le).trans ?_
  unfold markedEnergy at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4 by norm_num)) (sq_nonneg _))
  ring

theorem energy_scale (χ : ℝ) (F : V → ℝ) :
    (G₀).energy (χ • F) = χ^2 * (G₀).energy F := by
  rw [energy_eq,energy_eq,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow]
  ring

theorem energy_at (hn : 0 < n) (hN : 0 < N) (hA : 0 < A) (ha : 0 < α)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (hχ : ∀ z, |χ z| ≤ D)
    (hL : ∀ x, rho M x ≤ L)
    (hs : ∀ z, ∑ i ∈ sites N, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2)
    (hc : ∀ i ∈ meshRegion N K, ∑ p ∈ sites n, cell N n i p ≤ 2*(n:ℝ)^2/(N:ℝ)^2)
    (ht : 20*(n:ℝ) ≤ threshold N n α)
    (hl : L^2 * weightedLoss K N A α B u ≤ (n:ℝ)^2)
    (z : Plane) :
    (n:ℝ)^2 * (c₀ * (G₀).energy (fun x => smooth K M N α χ u x z)) ≤
      D^2 * (32/α^2 * (c₀ * toll K M N u z) + 41472/α^2) := by
  let w (i : Lattice) := rho M (z-meshPoint N i)
  have hw (i) (_ : i ∈ meshRegion N K) : 0 ≤ w i ∧ w i ≤ L :=
    ⟨rho_nonneg ..,hL _⟩
  have h := energy hn hA (Subset.refl (sites n)) ha hB hu hw
    (m := fun _ => 1/(N:ℝ)^2) (θ := cell N n)
    (fun _ _ => by positivity) (fun _ _ _ _ => (cell_bound ..).1)
    (fun p _ => cell_sum hN _ p)
    (fun i hi => (hc i hi).trans_eq (by ring)) (fun _ _ => ht)
  have h₀ := normalizer_pos (sites n) W
  have hh := mul_le_mul_of_nonneg_left h h₀.le
  have hx := toll_nonneg K M N u z
  rw [smooth_eq, energy_scale]
  rw [mul_add] at hh
  rw [mul_left_comm c₀, mul_left_comm ((n:ℝ)^2), mul_left_comm ((n:ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (χ z))).trans ?_
  apply mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hχ z) 2)
  · refine add_le_add ?_ ?_
    · have hi := kernel_region (K := K) hN hs z
      change c₀ * (16 / α^2 * _ * toll K M N u z) ≤ _
      refine le_trans (b := c₀ * (16 / α^2 * 2 * toll K M N u z)) ?_ (le_of_eq (by ring))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (by positivity)) hx) h₀.le
    · rw [weightedLoss_eq] at hl
      refine le_trans (le_of_eq ?_)
        (mul_le_of_le_one_right (by positivity : 0 ≤ 41472 / α^2) ((div_le_one
          (by positivity : 0 < (n:ℝ)^2)).mpr hl))
      simp only [loss, cellError, threshold]
      ring
  · exact (mul_nonneg h₀.le (mul_nonneg (sq_nonneg _) (sum_nonneg
      (fun e _ => mul_nonneg ((G₀).mass_pos e).le (sq_nonneg _))))).trans hh
  · exact sq_nonneg _

theorem energy_total (hn : 0 < n) (hN : 0 < N) (hA : 0 < A) (ha : 0 < α)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (he : markedEnergy u ≤ E)
    (hχ : ∀ z, |χ z| ≤ D) (hL : ∀ x, rho M x ≤ L)
    (hs : ∀ z, ∑ i ∈ sites N, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2)
    (hs' : ∀ z, ∑ p ∈ sites n, rho M (z-meshPoint n p) ≤ 2*(n:ℝ)^2)
    (hc : ∀ i ∈ meshRegion N K, ∑ p ∈ sites n, cell N n i p ≤ 2*(n:ℝ)^2/(N:ℝ)^2)
    (ht : 20*(n:ℝ) ≤ threshold N n α)
    (hl : L^2 * weightedLoss K N A α B u ≤ (n:ℝ)^2) :
    ∑ p ∈ sites n, c₀ * (G₀).energy (fun x => smooth K M N α χ u x (meshPoint n p)) ≤
      D^2 * (32/α^2 * (4*E) + 41472/α^2) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
  rw [mul_sum]
  refine (sum_le_sum fun p _ => energy_at hn hN hA ha hB hu hχ hL hs hc ht hl
    (meshPoint n p)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (toll_total (K := K) hN hs' he) (by positivity))
    (mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (by positivity))) (sq_nonneg _)).trans_eq ?_
  ring
end

section
/-! Uniform sup and board energy estimates for the two spatial scales. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W

theorem large_cell (hN : 0 < N) (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 20*(n:ℝ) ≤ threshold N n α := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (20*(N:ℝ)^2/α))] with n hn
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hn) (Nat.cast_nonneg n)
  unfold threshold
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hs]

theorem cell_sum_bound (N : ℕ) (K : Set Plane) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ meshRegion N K,
      ∑ p ∈ sites n, cell N n i p ≤ 2*(n:ℝ)^2/(N:ℝ)^2 :=
  (eventually_all_finset _).mpr fun _ hi => hat_sum_le (mem_filter.mp hi).1

theorem GoodThreshold.energy (h : GoodThreshold K α) (hk : IsCompact K) (hu : K ⊆ liquid)
    (hB : 0 ≤ B) (he : 0 ≤ E) (hD : 0 ≤ D) (hχ : ∀ z, |χ z| ≤ D) (W : ∀ n, ASM n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M →
      ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ u : Edge (Board (sites n) (W n)) → ℝ,
        (∀ e, |u e| ≤ B) → markedEnergy u ≤ E →
        (∀ x z, |smooth K M N α χ u x z| ≤ 2*D*B) ∧
        ∑ p ∈ sites n, normalizer (sites n) (W n) *
          (Board.rank (sites n) (W n)).graph.energy
            (fun x => smooth K M N α χ u x (meshPoint n p)) ≤ C := by
  obtain ⟨A,hA,hl⟩ := h.loss hk hu hB he W
  refine ⟨D^2 * (32/α^2 * (4*E) + 41472/α^2),mul_nonneg (pow_nonneg hD _) (by positivity),fun M hM => ?_⟩
  obtain ⟨L,hL⟩ := (rho_smooth M).continuous.bounded_above_of_compact_support (rho_compact M)
  have hb (x) : rho M x ≤ L := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL x)
  filter_upwards [hl (1/(L^2+1)) (by positivity),kernel_sum hM,eventually_gt_atTop 0]
    with N hl' hs hN
  filter_upwards [hl',kernel_sum hM,large_cell hN h.1,cell_sum_bound N K,eventually_gt_atTop 0]
    with n hn' hs' ht hc hn
  intro u hq hE
  refine ⟨smooth_bound hn hN h.1 hB hχ hq hs,
    energy_total hn hN hA h.1 hB hq hE hχ hb hs hs' hc ht ?_⟩
  refine (mul_le_mul_of_nonneg_left (hn' u hq hE) (sq_nonneg L)).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, mul_one]
  exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right zero_le_one))
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge

section
/-! A board energy bound for individual coefficients at fixed resolution. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W
local notation "A₀" => Network.A (Rank.graph (Board.rank (sites n) W)) ((n:ℝ)^2)
variable {t : ℝ}

theorem board_energy (F : V → ℝ) : pair (fun _ => c₀) F ((A₀) F) =
    c₀ * ((n:ℝ)^2 * (G₀).energy F) := by
  rw [← Network.energy_eq]
  simp only [pair,Network.A_apply,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem rep_toll (N : ℕ) (i : Lattice) (he : markedEnergy u ≤ E) :
    c₀ * (∑ p ∈ sites n, ((N:ℝ)^2 * cell N n i p) * baseCharge (R₀) u p) ≤
      (N:ℝ)^2 * (2*E) := by
  have ht := total_charge (R₀) u (Board.kappa_nonneg _ _ (R₀).curl) (sites n)
  have hh : ∑ p ∈ sites n, (N:ℝ)^2 * cell N n i p * baseCharge (R₀) u p ≤
      (N:ℝ)^2 * ∑ p ∈ sites n, baseCharge (R₀) u p := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ?_ (cell_bound ..).2) (base_nonneg ..)
    positivity
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (normalizer_pos _ _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)) (sq_nonneg _))
  unfold markedEnergy
  ring

private theorem rep_energy_aux (hn : 0 < n) (hN : 0 < N) (hA : 0 < A) (ha : 0 < α)
    (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B) (he : markedEnergy u ≤ E)
    (hc : ∀ i ∈ meshRegion N K, ∑ p ∈ sites n, cell N n i p ≤ 2*(n:ℝ)^2/(N:ℝ)^2)
    (ht : 20*(n:ℝ) ≤ threshold N n α)
    (hl : weightedLoss K N A α B u ≤ (n:ℝ)^2)
    (i : Lattice) (hi : i ∈ meshRegion N K) :
    pair (fun _ => c₀) (fun x => rep N α u x i) ((A₀) (fun x => rep N α u x i)) ≤
      16/α^2 * ((N:ℝ)^2 * (2*E)) + 41472/α^2 * ((N:ℝ)^2)^2 := by
  let w (j : Lattice) : ℝ := if i = j then (N:ℝ)^2 else 0
  have hw (j) (_ : j ∈ meshRegion N K) : 0 ≤ w j ∧ w j ≤ (N:ℝ)^2 := by
    unfold w
    split <;> simp
  have h := energy hn hA (Subset.refl (sites n)) ha hB hu hw
    (m := fun _ => 1/(N:ℝ)^2) (θ := cell N n)
    (fun _ _ => by positivity) (fun _ _ _ _ => (cell_bound ..).1)
    (fun p _ => cell_sum hN _ p)
    (fun i hi => (hc i hi).trans_eq (by ring)) (fun _ _ => ht)
  have h₀ := normalizer_pos (sites n) W
  have hh := mul_le_mul_of_nonneg_left h h₀.le
  rw [mul_add] at hh
  have hw' : (N:ℝ)^2 * (1/(N:ℝ)^2) = 1 := by field_simp
  have heq : J (meshRegion N K) (sites n) (cell N n) (fun _ => 1/(N:ℝ)^2) α u w =
      fun x => rep N α u x i := by
    funext x
    simp only [J,w,ite_mul,zero_mul,sum_ite_eq,ite_eq_left hi,hw',one_mul,rep,threshold]
  rw [heq] at hh
  simp only [w,ite_mul,zero_mul,sum_ite_eq,ite_eq_left hi,hw',mul_one] at hh
  rw [board_energy]
  refine hh.trans (add_le_add ?_ ?_)
  · rw [mul_left_comm c₀]
    exact mul_le_mul_of_nonneg_left (rep_toll N i he) (by positivity)
  rw [weightedLoss_eq] at hl
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity : 0 ≤ 41472/α^2 * ((N:ℝ)^2)^2)
    ((div_le_one (by positivity : 0 < (n:ℝ)^2)).mpr hl))
  simp only [loss,cellError,threshold]
  ring

theorem GoodThreshold.rep_energy (h : GoodThreshold K α) (hk : IsCompact K) (hu : K ⊆ liquid)
    (hB : 0 ≤ B) (he : 0 ≤ E) (W : ∀ n, ASM n) :
    ∀ᶠ N : ℕ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |u e| ≤ B) → markedEnergy u ≤ E →
        ∀ i ∈ meshRegion N K, pair (fun _ => normalizer (sites n) (W n)) (fun x => rep N α u x i)
          ((Board.rank (sites n) (W n)).graph.A ((n:ℝ)^2) (fun x => rep N α u x i)) ≤ C := by
  obtain ⟨A,hA,hl⟩ := h.loss hk hu hB he W
  filter_upwards [hl 1 one_pos,eventually_gt_atTop 0] with N hl' hN
  refine ⟨16/α^2 * ((N:ℝ)^2 * (2*E)) + 41472/α^2 * ((N:ℝ)^2)^2,by positivity,?_⟩
  filter_upwards [hl',large_cell hN h.1,cell_sum_bound N K,eventually_gt_atTop 0]
    with n hn' ht hc hn
  exact fun u hq hE => rep_energy_aux hn hN hA h.1 hB hq hE hc ht
    (by simpa only [one_mul] using hn' u hq hE)
end

section
/-! An additional resolvent makes the board generator bounded. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W
local notation "A₀" => Network.A (Rank.graph (Board.rank (sites n) W)) ((n:ℝ)^2)
variable {t : ℝ}

def soften (t : ℝ) : Module.End ℝ (V → ℝ) := res (A₀) t

def cool (t : ℝ) (H : V → Plane → ℝ) (x : V) (z : Plane) :=
  soften t (fun y => H y z) x

theorem board_reversible (hn : 0 < n) (W : ASM n) :
    Reversible (fun _ => normalizer (sites n) W)
      ((Board.rank (sites n) W).graph.A ((n:ℝ)^2)) :=
  (Board.rank (sites n) W).graph.A_prob (by positivity) (normalizer_pos ..)

theorem board_square (F : V → ℝ) : pair (fun _ => c₀) F F = 𝔼 x, F x ^ 2 := by
  simp only [pair,← sq,← mul_sum,Fintype.expect_eq_sum_div_card,normalizer,div_eq_inv_mul]

theorem soften_energy (hn : 0 < n) (ht : 0 ≤ t) (F : V → ℝ) :
    pair (fun _ => c₀) (soften t F) ((A₀) (soften t F)) ≤
    pair (fun _ => c₀) F ((A₀) F) :=
  (board_reversible hn W).energy_le ht F

theorem soften_bound (hn : 0 < n) (ht : 0 ≤ t) {F : V → ℝ}
    (h : ∀ x, |F x| ≤ B) (x : V) : |soften t F x| ≤ B :=
  (board_reversible hn W).res_bound ht h x

theorem soften_A (hn : 0 < n) (ht : 0 < t) {F : V → ℝ}
    (h : ∀ x, |F x| ≤ B) (x : V) : |(A₀) (soften t F) x| ≤ 2 * B / t :=
  (le_div_iff₀' ht).mpr ((board_reversible hn W).grad_bound ht.le h x)

theorem soften_l2 (hn : 0 < n) (ht : 0 ≤ t) (F : V → ℝ) :
    (𝔼 x, (soften t F x)^2) ≤ 𝔼 x, (F x)^2 := by
  rw [← board_square,← board_square]
  exact (board_reversible hn W).res_l2 ht F

theorem soften_close (hn : 0 < n) (ht : 0 ≤ t) (F : V → ℝ) :
    (𝔼 x, (F x - soften t F x)^2) ≤ t * pair (fun _ => c₀) F ((A₀) F) := by
  have h := (board_reversible hn W).res_close ht F
  rw [board_square] at h
  exact h

theorem cool_bound (hn : 0 < n) (ht : 0 ≤ t)
    {H : V → Plane → ℝ} (hh : ∀ x z, |H x z| ≤ B) (x : V) (z : Plane) :
    |cool t H x z| ≤ B :=
  soften_bound hn ht (F := fun y => H y z) (fun y => hh y z) x

theorem cool_energy (hn : 0 < n) (ht : 0 ≤ t) (H : V → Plane → ℝ) (z : Plane) :
    c₀ * (G₀).energy (fun x => cool t H x z) ≤ c₀ * (G₀).energy (fun x => H x z) := by
  have h := soften_energy hn ht (fun x => H x z)
  rw [board_energy,board_energy,mul_left_comm c₀,mul_left_comm c₀] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < (n:ℝ)^2)

theorem cool_energy_sum (hn : 0 < n) (ht : 0 ≤ t) (H : V → Plane → ℝ) :
    ∑ p ∈ sites n, c₀ * (G₀).energy (fun x => cool t H x (meshPoint n p)) ≤
    ∑ p ∈ sites n, c₀ * (G₀).energy (fun x => H x (meshPoint n p)) :=
  sum_le_sum fun _ _ => cool_energy hn ht H _
end

section
/-! Board averaging commutes with spatial differentiation.
The operator norm is controlled by the same positive resolvent. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W
local notation "A₀" => Network.A (Rank.graph (Board.rank (sites n) W)) ((n:ℝ)^2)
variable {t : ℝ}

theorem cool_hasFDerivAt {H : V → Plane → ℝ} {z : Plane}
    (hd : ∀ y, DifferentiableAt ℝ (H y) z) (t : ℝ) (x : V) :
    DifferentiableAt ℝ (cool t H x) z ∧
      ∀ v, fderiv ℝ (cool t H x) z v = soften t (fun y => fderiv ℝ (H y) z v) x := by
  let P : (V → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x).comp
      (LinearMap.toContinuousLinearMap (soften (W := W) t))
  have h : HasFDerivAt (fun z y => H y z)
      (ContinuousLinearMap.pi fun y => fderiv ℝ (H y) z) z :=
    hasFDerivAt_pi.mpr fun y => (hd y).hasFDerivAt
  have hp := P.hasFDerivAt.comp z h
  refine ⟨hp.differentiableAt,fun v => ?_⟩
  exact DFunLike.congr_fun hp.fderiv v

theorem cool_grad_le (hn : 0 < n) (ht : 0 ≤ t)
    {H : V → Plane → ℝ} {z : Plane} (hd : ∀ y, DifferentiableAt ℝ (H y) z) (x : V) :
    ‖fderiv ℝ (cool t H x) z‖ ≤ soften t (fun y => ‖fderiv ℝ (H y) z‖) x := by
  let F : V → ℝ := fun y => ‖fderiv ℝ (H y) z‖
  have h := board_reversible hn W
  have hp : 0 ≤ F := fun y => norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (h.res_nonneg ht hp x)
  intro v
  rw [(cool_hasFDerivAt hd t x).2,Real.norm_eq_abs]
  have hg : (fun y => |fderiv ℝ (H y) z v|) ≤ ‖v‖ • F := by
    intro y
    change |fderiv ℝ (H y) z v| ≤ _
    rw [Pi.smul_apply,smul_eq_mul,mul_comm,← Real.norm_eq_abs]
    exact (fderiv ℝ (H y) z).le_opNorm v
  refine (h.res_abs ht _ _).trans ((h.res_mono ht hg x).trans_eq ?_)
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem cool_gradient (hn : 0 < n) (ht : 0 ≤ t)
    {H : V → Plane → ℝ} {z : Plane} (hd : ∀ y, DifferentiableAt ℝ (H y) z) :
    (𝔼 x, ‖fderiv ℝ (cool t H x) z‖^2) ≤ 𝔼 x, ‖fderiv ℝ (H x) z‖^2 := by
  refine le_trans ?_ (soften_l2 hn ht (fun x => ‖fderiv ℝ (H x) z‖))
  exact expect_le_expect fun x _ => pow_le_pow_left₀ (norm_nonneg _) (cool_grad_le hn ht hd x) 2

theorem cool_gradient_sum (hn : 0 < n) (ht : 0 ≤ t)
    {H : V → Plane → ℝ} (hd : ∀ y, Differentiable ℝ (H y)) :
    (∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (cool t H x) (meshPoint n p)‖^2) / (n:ℝ)^2 ≤
    (∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (H x) (meshPoint n p)‖^2) / (n:ℝ)^2 :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => cool_gradient hn ht
    (fun x => hd x _)) (sq_nonneg _)
end

section
/-! The resolvent of a lifted average acts on the finite list of
coefficients. Pointwise approximation uses the same kernel mass bound. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W
local notation "A₀" => Network.A (Rank.graph (Board.rank (sites n) W)) ((n:ℝ)^2)
variable {t : ℝ}

open SpatialKernel

theorem cool_smooth (K : Set Plane) (M N : ℕ) (α : ℝ) (χ : Plane → ℝ)
    (u : Edge (Board (sites n) W) → ℝ) (t : ℝ) (x : V) (z : Plane) :
    cool t (smooth K M N α χ u) x z =
      χ z * ∑ i ∈ meshRegion N K, (1/(N:ℝ)^2) * rho M (z-meshPoint N i) *
        soften t (fun y => rep N α u y i) x := by
  have h : (fun y => smooth K M N α χ u y z) =
      χ z • ∑ i ∈ meshRegion N K, ((1/(N:ℝ)^2) * rho M (z-meshPoint N i)) •
        (fun y => rep N α u y i) := by
    funext y
    simp only [smooth,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [cool,h]
  simp only [map_smul,map_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

private theorem squares {ι : Type} {I : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ 2) (v : ι → ℝ) :
    (∑ i ∈ I, w i * v i)^2 ≤ 2 * ∑ i ∈ I, w i * (v i)^2 := by
  have ht (i) (hi : i ∈ I) : 0 ≤ w i * (v i)^2 := mul_nonneg (hw i hi) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sum_nonneg ht))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ hw ht (fun _ _ => le_of_eq (by ring))

theorem cool_smooth_close (hn : 0 < n) (hN : 0 < N) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hχ : ∀ z, |χ z| ≤ D)
    (hs : ∀ z, ∑ i ∈ sites N, rho M (z - meshPoint N i) ≤ 2*(N:ℝ)^2)
    (hr : ∀ i ∈ meshRegion N K, pair (fun _ => c₀) (fun x => rep N α u x i)
      ((A₀) (fun x => rep N α u x i)) ≤ C) (z : Plane) :
    (𝔼 x, (smooth K M N α χ u x z - cool t (smooth K M N α χ u) x z)^2) ≤
      t * (4 * D^2 * C) := by
  let I := meshRegion N K
  let F (i : Lattice) (x : V) := rep N α u x i
  let w (i : Lattice) := (1/(N:ℝ)^2) * rho M (z-meshPoint N i)
  have hw (i) (_ : i ∈ I) : 0 ≤ w i :=
    mul_nonneg (by positivity) (rho_nonneg ..)
  have hu : ∑ i ∈ I, w i ≤ 2 := by
    simpa only [w,mul_comm (1/(N:ℝ)^2)] using kernel_region (K := K) hN hs z
  have hd (x : V) :
      (smooth K M N α χ u x z - cool t (smooth K M N α χ u) x z)^2 ≤
      D^2 * (2 * ∑ i ∈ I, w i * (F i x - soften t (F i) x)^2) := by
    rw [cool_smooth,smooth,← mul_sub,← sum_sub_distrib,mul_pow]
    simp_rw [← mul_sub]
    exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hχ z) 2)
      (squares hw hu (fun i => F i x - soften t (F i) x)) (sq_nonneg _) (sq_nonneg _)
  refine (expect_le_expect fun x _ => hd x).trans ?_
  simp only [← mul_expect,expect_sum_comm]
  have hv : ∑ i ∈ I, w i * (𝔼 x, (F i x - soften t (F i) x)^2) ≤ 2 * (t * C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (mul_nonneg ht hC))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      ((soften_close hn ht (F i)).trans (mul_le_mul_of_nonneg_left (hr i hi) ht)) (hw i hi)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg D)).trans_eq (by ring)
end

section
/-! A finite separated representation of the smoothed field.
The spatial factors inherit the support of the original cutoff. -/

variable {n N M A : ℕ} {W : ASM n} {p : Lattice}
    {K : Set Plane} {B C D E α L ε δ : ℝ} {χ : Plane → ℝ}
    {u : Edge (Board (sites n) W) → ℝ}
local notation "V" => Board (sites n) W
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)
local notation "c₀" => Edge.normalizer (sites n) W
local notation "A₀" => Network.A (Rank.graph (Board.rank (sites n) W)) ((n:ℝ)^2)
variable {t : ℝ}

open SpatialKernel
variable {Ω : Set Plane}

def factor (M N : ℕ) (χ : Plane → ℝ) (i : Lattice) :=
  χ * (fun z => 1/(N:ℝ)^2 * rho M (z-meshPoint N i))

theorem factor_test (M N : ℕ) (hf : Effective.Test Ω χ) (i : Lattice) :
    Effective.Test Ω (factor M N χ i) :=
  hf.mul (contDiff_const.mul ((rho_smooth M).comp (contDiff_id.sub contDiff_const)))

private theorem differentiable_smooth (hf : Effective.Test Ω χ) (u : Edge V → ℝ)
    (K : Set Plane) (M N : ℕ) (α : ℝ) (x : V) :
    Differentiable ℝ (smooth K M N α χ u x) := by
  intro z
  exact (hf.1.differentiable (by simp) z).mul (DifferentiableAt.fun_sum
    (u := meshRegion N K) fun i _ => (((differentiableAt_comp_sub _).mpr
      ((rho_smooth M).differentiable (by simp) _)).const_mul ((1:ℝ)/N^2)).mul_const (rep N α u x i))

theorem factor_eq (K : Set Plane) (M N : ℕ) (χ : Plane → ℝ) (α : ℝ)
    (u : Edge V → ℝ) (t : ℝ) :
    (fun x => ∑ i : ↥(meshRegion N K), soften t (fun y => rep N α u y i.val) x •
        factor M N χ i.val) = cool t (smooth K M N α χ u) := by
  funext x z
  rw [cool_smooth]
  rw [Finset.sum_apply]
  refine (Finset.sum_attach (meshRegion N K) (fun i => (soften t
    (fun y => rep N α u y i) x • factor M N χ i) z)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [factor,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem cool_cost (hn : 0 < n) (ht : 0 ≤ t)
    {H : V → Plane → ℝ} (hd : ∀ y, Differentiable ℝ (H y))
    (hc : (∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (H x) (meshPoint n p)‖^2) / (n:ℝ)^2 ≤ C)
    (he : ∑ p ∈ sites n, c₀ * (G₀).energy (fun x => H x (meshPoint n p)) ≤ E) :
    (𝔼 x, ∑ p ∈ sites n, ‖fderiv ℝ (cool t H x) (meshPoint n p)‖^2) / (n:ℝ)^2 +
      c₀ * ∑ p ∈ sites n, (G₀).energy (fun x => cool t H x (meshPoint n p)) ≤ C+E := by
  rw [expect_sum_comm,mul_sum]
  exact add_le_add ((cool_gradient_sum hn ht hd).trans hc)
    ((cool_energy_sum hn ht H).trans he)

theorem cool_error (hn : 0 < n) (hδ : 0 < δ)
    {H : V → Plane → ℝ}
    (he : (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label u x p - H x (meshPoint n p))^2) /
      (n:ℝ)^2 ≤ δ/4)
    (hc : ∀ z, (𝔼 x, (H x z - cool t H x z)^2) ≤ δ/4) :
    (∑ p ∈ sites n, 𝔼 x,
      (χ (meshPoint n p) * label u x p - cool t H x (meshPoint n p))^2) / (n:ℝ)^2 ≤ δ := by
  have h (p : Lattice) :
      (𝔼 x, (χ (meshPoint n p) * label u x p - cool t H x (meshPoint n p))^2) ≤
        2 * (𝔼 x, (χ (meshPoint n p) * label u x p - H x (meshPoint n p))^2) + 2 * (δ/4) := by
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hc (meshPoint n p)) (by norm_num : (0:ℝ) ≤ 2)))
    rw [mul_expect,mul_expect,← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    nlinarith only [sq_nonneg
      (χ (meshPoint n p) * label u x p + cool t H x (meshPoint n p) - 2 * H x (meshPoint n p))]
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at he
  refine (sum_le_sum fun p _ => h p).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (by positivity))).trans_eq ?_
  ring

theorem factor_bounds (hn : 0 < n) (hN : 0 < N) (ha : 0 < α)
    (ht : 0 < t) (hδ : 0 < δ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : Effective.Test Ω χ) (hf' : ∀ z, |χ z| ≤ 1)
    (hu : ∀ e, |u e| ≤ B)
    (hs : ∀ z, ∑ i ∈ sites N, rho M (z-meshPoint N i) ≤ 2*(N:ℝ)^2)
    (hr : ∀ i ∈ meshRegion N K, pair (fun _ => c₀) (fun x => rep N α u x i)
      ((A₀) (fun x => rep N α u x i)) ≤ L)
    (hc : t * (4*L) ≤ δ/4)
    (hb : ∀ x z, |smooth K M N α χ u x z| ≤ 2*1*B)
    (he : ∑ p ∈ sites n, c₀ * (G₀).energy
      (fun x => smooth K M N α χ u x (meshPoint n p)) ≤ E)
    (hm : let J := smooth K M N α χ u
          ((∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 ≤ C) ∧
          (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label u x p - J x (meshPoint n p))^2)/
            (n:ℝ)^2 ≤ δ/4) :
    let H := fun i : ↥(meshRegion N K) => soften t (fun x => rep N α u x i.val)
    (∀ i x, |H i x| ≤ max B (2*B/t)) ∧
    (∀ i x, |(A₀) (H i) x| ≤ max B (2*B/t)) ∧
    let J := fun x => ∑ i, H i x • factor M N χ i.val
    (∀ x z, |J x z| ≤ 2*B) ∧
    (𝔼 x, ∑ p ∈ sites n, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 +
      c₀ * ∑ p ∈ sites n, (G₀).energy (fun x => J x (meshPoint n p)) ≤ C + E ∧
    (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label u x p - J x (meshPoint n p))^2)/
      (n:ℝ)^2 ≤ δ := by
  have hh (i : Lattice) (x : V) : |rep N α u x i| ≤ B := rep_bound hn hN ha hB hu x i
  intro H
  refine ⟨fun i x => (soften_bound hn ht.le (hh i.val) x).trans (le_max_left ..),
    fun i x => (soften_A hn ht (hh i.val) x).trans (le_max_right ..),?_⟩
  intro J
  rw [show J = cool t (smooth K M N α χ u) from factor_eq K M N χ α u t]
  refine ⟨by simpa only [mul_one] using cool_bound hn ht.le hb,
    cool_cost hn ht.le (differentiable_smooth hf u K M N α) hm.1 he, cool_error hn hδ hm.2 ?_⟩
  intro z
  have h := cool_smooth_close hn hN ht.le hL hf' hs hr z
  simp only [one_pow,mul_one] at h
  exact h.trans hc
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
/-! Select two spatial scales and one resolvent time. Only the bounds
for individual factors depend on the requested approximation error. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge

variable {Ω K : Set Plane} {α B : ℝ} {χ : Plane → ℝ}

theorem GoodThreshold.approximate_of (ha : GoodThreshold K α) (hk : IsCompact K) (hd : K ⊆ liquid)
    (hf : Effective.Test (_root_.interior K) χ) (hf' : ∀ z, |χ z| ≤ 1) (hΩ : tsupport χ ⊆ Ω)
    (hB : 0 ≤ B) (W : ∀ n, ASM n) (q : ∀ n, Edge (Board (sites n) (W n)) → ℝ)
    (hq : ∀ n e, |q n e| ≤ B) (he : ∀ n, markedEnergy (q n) ≤ B)
    (hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ u : Edge (Board (sites n) (W n)) → ℝ, (∀ e, |u e| ≤ B) → markedEnergy u ≤ B →
      let J := smooth K M N α χ u
      ((∑ p ∈ sites n, 𝔼 x, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 ≤ C) ∧
      (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label u x p - J x (meshPoint n p))^2)/
        (n:ℝ)^2 ≤ ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (I : Type) (_ : Fintype I) (g : I → Plane → ℝ)
        (H : I → ∀ n, Board (sites n) (W n) → ℝ) (L : ℝ),
      (∀ i, Effective.Test K (g i)) ∧ (∀ i, Effective.Test Ω (g i)) ∧
      ∀ᶠ n : ℕ in atTop, (∀ i x, |H i n x| ≤ L) ∧
        (∀ i x, |(Board.rank (sites n) (W n)).graph.A (diffusive n) (H i n) x| ≤ L) ∧
        let J := fun x => ∑ i, H i n x • g i
        (∀ x z, |J x z| ≤ 2*B) ∧
        (𝔼 x, ∑ p ∈ sites n, ‖fderiv ℝ (J x) (meshPoint n p)‖^2)/(n:ℝ)^2 +
          normalizer (sites n) (W n) * ∑ p ∈ sites n,
            (Board.rank (sites n) (W n)).graph.energy (fun x => J x (meshPoint n p)) ≤ D ∧
        (∑ p ∈ sites n, 𝔼 x, (χ (meshPoint n p) * label (q n) x p - J x (meshPoint n p))^2)/
          (n:ℝ)^2 ≤ δ := by

  obtain ⟨E,hE,he'⟩ := ha.energy hk hd hB hB zero_le_one hf' W
  have hr := ha.rep_energy hk hd hB hB W
  obtain ⟨C,hC,hc⟩ := hm
  refine ⟨C+E,add_nonneg hC hE,fun δ hδ => ?_⟩
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hc (δ/4) (by positivity))).exists
  obtain ⟨N,hN,hs,he'',hm',L,hL,hL'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((kernel_sum hM).and ((he' M hM).and (hm.and hr)))).exists
  let t := δ/4 / (4*L+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(4*L) ≤ δ/4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  let I := ↥(meshRegion N K)
  let g (i : I) := factor M N χ i.val
  let H (i : I) (n : ℕ) := soften t (fun x => rep N α (q n) x i.val)
  refine ⟨I,inferInstance,g,H,max B (2*B/t),?_,?_,?_⟩
  · exact fun i => factor_test M N ⟨hf.1,hf.2.1,hf.2.2.trans interior_subset⟩ i.val
  · exact fun i => factor_test M N ⟨hf.1,hf.2.1,hΩ⟩ i.val
  filter_upwards [eventually_gt_atTop 0,he'',hm',hL'] with n hn he₀ hm₀ h₀
  obtain ⟨hb,he₁⟩ := he₀ (q n) (hq n) (he n)
  exact factor_bounds hn hN ha.1 ht hδ hB hL hf hf' (hq n) hs (h₀ (q n) (hq n) (he n))
    ht' hb he₁ (hm₀ (q n) (hq n) (he n))

end AlternatingHeight.Heat.SpatialBoard
