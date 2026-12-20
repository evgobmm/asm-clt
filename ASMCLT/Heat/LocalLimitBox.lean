module

public import ASMCLT.Heat.NearWall
public import ASMCLT.Heat.TwoLevels

@[expose] public section

noncomputable section
/-! Stationarity turns the squared jumps of the dyadic test into its
product with the drift. A scalar Young inequality separates the factors. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Moves Contour Sweep Law

variable {n R L : ℕ} {S T U : Finset Lattice} {W V : ASM n} {c : Lattice} {ε : ℝ}

def work (T : Finset Lattice) (R L : ℕ) (x : Pair S W V) :=
  ∑ c ∈ T, drift weight (simultaneous (L := L)) (signal R c) x ^ 2

theorem bracket_eq (T : Finset Lattice) (R L : ℕ) (x : Pair S W V) :
    bracket T R L x = drift weight (simultaneous (L := L)) (power T R) x -
      ∑ c ∈ T, 2 * signal R c x * drift weight (simultaneous (L := L)) (signal R c) x := by
  simp only [bracket,drift,power,← sum_sub_distrib,mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by ring

private theorem young (R : ℕ) (he : 0 < ε) (a b : ℝ) :
    -(R:ℝ)^2 * (2*a*b) ≤ ε⁻¹*a^2 + ε*(R:ℝ)^4*b^2 := by
  field_simp
  linarith only [sq_nonneg (a+ε*(R:ℝ)^2*b)]

theorem bracket_le (he : 0 < ε) (T : Finset Lattice) (R L : ℕ) (x : Pair S W V) :
    (R:ℝ)^2 * bracket T R L x ≤
      (R:ℝ)^2 * drift weight (simultaneous (L := L)) (power T R) x +
        (ε⁻¹ * power T R x + ε * (R:ℝ)^4 * work T R L x) := by
  rw [bracket_eq,mul_sub,sub_eq_add_neg,← neg_mul]
  apply add_le_add le_rfl
  rw [power,work,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => young R he _ _

theorem mass_work (π : Paired S L W V) (hr : 0 < R) (hl : 2 ≤ L) (he : 0 < ε)
    (hi : S ⊆ sites n) (hu : U ⊆ S) (ht : ∀ p ∈ U, Sweep.square p (2*R) ⊆ T)
    (hs : ∀ c ∈ T, Sweep.square c (2*R) ⊆ S) :
    Mass π U mismatch ≤
      512 * (ε⁻¹ * π.avg (power T R) + ε * (R:ℝ)^4 * π.avg (work T R L)) := by
  let D := drift weight (simultaneous (L := L) (S := S) (W := W) (V := V)) (power T R)
  have h : countAt U mismatch ≤
      (512:ℝ) • ((R:ℝ)^2 • D + (ε⁻¹ • power T R + (ε * (R:ℝ)^4) • work T R L)) := by
    intro x
    apply (count_le hr hl hi hu ht hs x).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bracket_le he T R L x) (by norm_num)
  have hd : π.avg D = 0 := π.stationary _
  simpa only [map_smul,map_add,smul_eq_mul,hd,mul_zero,zero_add,Mass] using π.mono h

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! Finite reduction from a sparse oscillation event and a pair
drift estimate to a sparse disagreement of strict minima. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Moves Sweep Embed

variable {n N L R t m : ℕ} {k c : Lattice} {A : Tile n} {U T B : Finset Lattice}
    [NeZero N] [Nonempty (Period N k)] {ε a b : ℝ} (π : ∀ u : Period N k, Coupling A L u)

omit [Nonempty (Period N k)] in
theorem expected_mass_work (hr : 0 < R) (hl : 2 ≤ L) (he : 0 < ε)
    (ht : ∀ p ∈ U, Sweep.square p (2*R) ⊆ T)
    (hs : ∀ c ∈ T, Sweep.square c (2*R) ⊆ free n)
    (hb : (𝔼 u, (π u).avg (power T R)) ≤ b)
    (ha : (R:ℝ)^4 * (𝔼 u, (π u).avg (work T R L)) ≤ a) :
    (𝔼 u, Mass (π u) U mismatch) ≤ 512 * (ε⁻¹ * b + ε * a) := by
  have hu : U ⊆ free n := fun p hp =>
    hs p (ht p hp (by simp [mem_square])) (by simp [mem_square])
  apply (expect_le_expect fun u _ => mass_work (π u) hr hl he (free_subset n) hu ht hs).trans
  simp only [← mul_expect,expect_add_distrib]
  rw [mul_assoc ε]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left ha he.le)) (by norm_num)

theorem dyadic_bound_work (hm : 0 < m) (hl : 2 ≤ L) (he : 0 < ε)
    (ht : ∀ p ∈ U, Sweep.square p (2^m) ⊆ T)
    (hs : ∀ c ∈ T, Sweep.square c (2^m) ⊆ free n)
    (hc : T ⊆ Sweep.square c t) (hu : Sweep.square c (t+2^m) ⊆ B)
    (hb : 16 * (#B + (2*((2^m:ℕ):ℝ))^2 * 𝔼 u, Mass (π u) B (rough (2^m))) ≤ m*b)
    (ha : ∀ R : ℕ, 0 < R → 2*R ≤ 2^m →
      (R:ℝ)^4 * (𝔼 u, (π u).avg (work T R L)) ≤ a) :
    (𝔼 u, Mass (π u) U mismatch) ≤ 512 * (ε⁻¹ * b + ε * a) := by
  obtain ⟨i,hi,hi'⟩ := exists_power π hm hc hu hb
  have hr : 2*2^i ≤ 2^m := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hi
  exact expected_mass_work π (by positivity) hl he
    (fun p hp => (sub_square hr).trans (ht p hp))
    (fun p hp => (sub_square hr).trans (hs p hp))
    hi' (ha _ (by positivity) (by omega))

private theorem free_size (n : ℕ) : #(free n) ≤ n^2 := by
  apply card_image_le.trans
  simp only [sites,card_Icc_prod,Int.card_Icc,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- For fixed scaled drift bound K and target discrepancy density δ it
suffices to check finitely many radii and one oscillation threshold. -/
theorem small_mismatch_work {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {n N L t : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)] {A : Tile n}
      {U T B : Finset Lattice} {c : Lattice} (π : ∀ u : Period N k, Coupling A L u),
      2 ≤ L →
      (∀ p ∈ U, Sweep.square p (2^m) ⊆ T) →
      (∀ p ∈ T, Sweep.square p (2^m) ⊆ free n) →
      T ⊆ Sweep.square c t → Sweep.square c (t+2^m) ⊆ B → B ⊆ free n →
      (𝔼 u, Mass (π u) B (rough (2^m))) ≤ η*(n:ℝ)^2 →
      (∀ R : ℕ, 0 < R → 2*R ≤ 2^m →
        (R:ℝ)^4 * (𝔼 u, (π u).avg (work T R L)) ≤ K*(n:ℝ)^2) →
      (𝔼 u, Mass (π u) U mismatch) ≤ δ*(n:ℝ)^2 := by
  let ε := δ / (1024*(K+1))
  let b := ε*δ/1024
  have he : 0 < ε := by unfold ε; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (32/b)
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm)
  let C := (2*((2^m:ℕ):ℝ))^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨m,hm',C⁻¹,by positivity,?_⟩
  intro n N L t i k j A U T B c π hl ht hs hc hu hB hr ha
  have h₁ : (#B:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (card_le_card hB).trans (free_size n)
  have h₂ : C * (𝔼 u, Mass (π u) B (rough (2^m))) ≤ (n:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left hr hC.le).trans_eq
    rw [← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]
  have h₃ : 16 * (#B + C * 𝔼 u, Mass (π u) B (rough (2^m))) ≤ m*(b*(n:ℝ)^2) := by
    rw [← mul_assoc]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp hm).le (sq_nonneg (n:ℝ))]
  apply (dyadic_bound_work π hm' hl he ht hs hc hu h₃ ha).trans
  have e : ε⁻¹*b = δ/1024 := by unfold b; field_simp
  have f : ε*K ≤ δ/1024 := by
    apply (mul_le_mul_of_nonneg_left (show K ≤ K+1 by linarith) he.le).trans_eq
    unfold ε
    field_simp
  rw [← mul_assoc ε⁻¹,e,← mul_assoc ε]
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg (n:ℝ))]

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! Reduction to one terminal oscillation estimate and a bounded number
of scaled drift estimates, uniform over trace and torus. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Sync
open Moves Sweep Triangle Embed

variable {σ δ K : ℝ}

theorem ready (r : ℕ) (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ R ≥ r, ∃ η : ℝ, 0 < η ∧
    ∀ {n N L : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)] {A : Tile n}
      {U T : Finset Lattice} (π : ∀ u : Period N k, Coupling A L u),
      n ≤ N → 2 ≤ L → Period.Margin N k σ →
      (∀ p ∈ U, Sweep.square p R ⊆ T) → T ⊆ free n →
      (𝔼 u, Mass (π u) U (rough R)) ≤ η*(n:ℝ)^2 →
      (𝔼 u, Mass (π u) T mismatch) ≤ η*(n:ℝ)^2 →
      (𝔼 u, Mass (π u) U (disagree r)) ≤ δ*(n:ℝ)^2 := by
  have hd : 0 < δ/4 := by positivity
  obtain ⟨R,hR,hr⟩ := ((low_mass r hσ hd).and (eventually_ge_atTop r)).exists
  obtain ⟨C,hC,h⟩ := Sync.mass_le r R hr (δ/4) hd
  let η := δ/4/(C+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨R,hr,η,hη,?_⟩
  intro n N L i k j A U T π hn hl hk hu ht hrough hm
  have hi : Middle U n R := fun p hp => (hu p hp).trans ht
  have hs (p) (hp : p ∈ U) (d) (hd : Inside 0 R d) : p+d ∈ T :=
    hu p hp (by simpa [mem_square] using hd.mem)
  have hlow := hR hk π hn hi
  have hf : (#(free n):ℝ) ≤ (n:ℝ)^2 := by
    have h' : #(free n) ≤ n^2 := by
      apply card_image_le.trans
      simp only [sites,card_Icc_prod,Int.card_Icc,sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast h'
  have hu' : (#U:ℝ) ≤ (n:ℝ)^2 := (Nat.cast_le.mpr (card_le_card hi.subset)).trans hf
  apply (expect_le_expect fun u _ => h (π u) hl (free_subset n) hi.room hs).trans
  simp only [expect_add_distrib,← mul_expect,Fintype.expect_const]
  have he : (C+1)*η = δ/4 := mul_div_cancel₀ _ (by positivity)
  linarith only [hrough,hlow,mul_le_mul_of_nonneg_left hm hC,
    mul_le_mul_of_nonneg_left hu' hd.le,mul_le_mul_of_nonneg_left hf hd.le,
    congrArg (· * (n:ℝ)^2) he,mul_nonneg hd.le (sq_nonneg (n:ℝ))]

theorem rough_mono {n L r R : ℕ} {S U T : Finset Lattice} {W V : ASM n}
    (π : Paired S L W V) (ht : U ⊆ T) (hr : r ≤ R) :
    Mass π U (rough r) ≤ Mass π T (rough R) := by
  apply π.mono
  intro x
  apply Nat.cast_le.mpr
  apply card_le_card
  intro c hc
  obtain ⟨hc,a,ha,b,hb,h⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨ht hc,a,sub_square hr ha,b,sub_square hr hb,h⟩

theorem enlarge {r R : ℕ} {c p : Lattice} (hp : p ∈ Sweep.square c r) :
    Sweep.square p R ⊆ Sweep.square c (r+R) := by
  intro q hq
  simp only [mem_square,abs_le] at hp hq ⊢
  omega

/-- For any fixed test radius, drift bound and target density, only one
larger fixed radius M and one positive threshold η are needed. -/
theorem small (r : ℕ) (hσ : 0 < σ) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ M ≥ r, ∃ η : ℝ, 0 < η ∧
    ∀ {n N L t : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)] {A : Tile n}
      {U T B : Finset Lattice} {c : Lattice} (π : ∀ u : Period N k, Coupling A L u),
      n ≤ N → 2 ≤ L → Period.Margin N k σ →
      (∀ p ∈ U, Sweep.square p (2*M) ⊆ T) →
      T ⊆ Sweep.square c t → Sweep.square c (t+M) ⊆ B → B ⊆ free n →
      (𝔼 u, Mass (π u) B (rough M)) ≤ η*(n:ℝ)^2 →
      (∀ R : ℕ, 0 < R → R ≤ M →
        (R:ℝ)^4 * (𝔼 u, (π u).avg (work T R L)) ≤ K*(n:ℝ)^2) →
      (𝔼 u, Mass (π u) U (disagree r)) ≤ δ*(n:ℝ)^2 := by
  obtain ⟨R,hr,α,hα,ha⟩ := ready r hσ hδ
  obtain ⟨m,_,β,hβ,hb⟩ := small_mismatch_work hK hα
  let M := max R (2^m)
  have hR : R ≤ M := le_max_left ..
  have hm : 2^m ≤ M := le_max_right ..
  refine ⟨M,hr.trans hR,min α β,lt_min hα hβ,?_⟩
  intro n N L t i k j A U T B c π hn hl hk hu ht hc hB hrough hw
  let D := U.biUnion (fun p => Sweep.square p R)
  have hd (p) (hp : p ∈ U) : Sweep.square p R ⊆ D :=
    fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩
  have hd' (p) (hp : p ∈ D) : Sweep.square p (2^m) ⊆ T := by
    obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
    exact (enlarge hp).trans ((sub_square (by omega : R + 2^m ≤ 2*M)).trans (hu q hq))
  have hD : D ⊆ T := fun p hp => hd' p hp (by simp [mem_square])
  have hU : U ⊆ D := fun p hp => hd p hp (by simp [mem_square])
  have hT : T ⊆ B := ht.trans ((sub_square (by omega : t ≤ t+M)).trans hc)
  have hs (p) (hp : p ∈ T) : Sweep.square p (2^m) ⊆ free n :=
    (sub_square hm).trans ((enlarge (ht hp)).trans (hc.trans hB))
  apply ha π hn hl hk hd (hD.trans (hT.trans hB))
  · have h := hU.trans (hD.trans hT)
    exact (expect_le_expect fun u _ => rough_mono (π u) h hR).trans
      (hrough.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
  apply hb π hl hd' hs ht ((sub_square (by omega : t+2^m ≤ t+M)).trans hc) hB
  · exact (expect_le_expect fun u _ => rough_mono (π u) (Subset.refl B) hm).trans
      (hrough.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)))
  exact fun i hi hi' => hw i hi (by omega)

end AlternatingHeight.Heat.Sync

end

noncomputable section
/-! Uniform agreement of height increments throughout a fixed window
around a center in the middle third of a nearly planar filling. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Embed

def WorkBound (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop,
    ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d : ℝ} {A : Tile l} {L : ℕ} (π : ∀ u : Period N k, Coupling A L u),
      l ≤ N → a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) A d → d ≤ τ*l → slopeError N k a b ≤ τ →
      (size l)^2 ≤ L → ∀ {T : Finset Lattice}, Core l T →
      ∀ R : ℕ, 0 < R → R ≤ M →
      (R:ℝ)^4 * (𝔼 u, (π u).avg (Triangle.work T R L)) ≤ C*(l:ℝ)^2

private def center (l : ℕ) : Lattice :=
  corner l + ((↑(l/2:ℕ),↑(l/2:ℕ)) : Lattice)

private theorem inner {l M : ℕ} (hl : 120*(M+1) ≤ l) {p : Lattice}
    (hp : Trace.Deep l (corner l) (l/3) p) :
    Sweep.square p (2*M) ⊆ Sweep.square (center l) (l/5) := by
  intro q hq
  simp only [Sweep.mem_square,center,Prod.fst_add,Prod.snd_add,abs_le,Trace.Deep] at hp hq ⊢
  omega

private theorem outer {l M : ℕ} (hl : 120*(M+1) ≤ l) :
    Core l (Sweep.square (center l) (l/5+M)) := by
  intro p hp
  simp only [Sweep.mem_square,center,Prod.fst_add,Prod.snd_add,abs_le,Trace.Deep] at hp ⊢
  omega

variable {σ ε : ℝ}

theorem synchronization (r : ℕ) (hs : 0 < σ) (he : 0 < ε) (hw : WorkBound σ) :
    ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice}
      [Nonempty (Period N k)] {a b d : ℝ} {T : Tile l} {L : ℕ}
      (π : ∀ u : Period N k, Coupling T L u), l ≤ N →
      a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) T d → d ≤ τ*l → slopeError N k a b ≤ τ →
      (size l)^2 ≤ L → ∀ {U : Finset Lattice},
      (∀ p ∈ U, Trace.Deep l (corner l) (l/3) p) →
      (𝔼 u, Mass (π u) U (Sync.disagree r)) ≤ ε*(l:ℝ)^2 := by
  obtain ⟨C,hC,hwork⟩ := hw
  obtain ⟨M,_,η,hη,h⟩ := Sync.small r hs hC he
  obtain ⟨α,hα,ha⟩ := hwork M
  obtain ⟨β,hβ,hb⟩ := two_levels M hs hη
  refine ⟨min α β,lt_min hα hβ,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop (120*(M+1))]
    with l h₁ h₂ hl N i k j a b d T L π hn ha hb hk hT hd hsl hL U hu
  have hL' : 2 ≤ L := by
    apply le_trans _ hL
    unfold size
    nlinarith
  have hB := outer hl
  have hI : Core l (Sweep.square (center l) (l/5)) :=
    fun p hp => hB p (Sweep.sub_square (by omega) hp)
  have hF : Sweep.square (center l) (l/5+M) ⊆ free l :=
    fun p hp => (hB p hp).mem (by omega)
  apply h π hn hL' hk (fun p hp => inner hl (hu p hp)) (Subset.refl _) (Subset.refl _) hF
  · exact h₂ π hn ha hb hk hT (hd.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
      (Nat.cast_nonneg _))) (hsl.trans (min_le_right ..)) hL hB
  exact h₁ π hn ha hb hk hT (hd.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
    (Nat.cast_nonneg _))) (hsl.trans (min_le_left ..)) hL hI

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! A synchronized window compares every bounded observable of a normalized
tile. Periodic translation invariance removes the choice of the center. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves Contour Sweep

variable {n q l N L : ℕ} {k c : Lattice} {S U : Finset Lattice} {W V : ASM n}
    {B : ℝ} {T : Tile l}

def torus (F : Tile q → ℝ) (N : ℕ) [NeZero N] (k : Lattice) :=
  𝔼 u : Period N k, F (sample q u)

def localSum (F : Tile q → ℝ) (U : Finset Lattice) (M : ASM n) :=
  ∑ c ∈ U, F (restrict q c M)

theorem tile_bounded (F : Tile q → ℝ) : ∃ B > (0:ℝ), ∀ t, |F t| ≤ B := by
  have : Finite (Tile q) := Finite.of_injective board
    (Function.LeftInverse.injective (restrict_board (r := q)))
  obtain ⟨b,hb⟩ := (Set.finite_range (fun t => |F t|)).bddAbove
  exact ⟨max 1 b,lt_max_of_lt_left one_pos,
    fun t => (hb (Set.mem_range_self t)).trans (le_max_right ..)⟩

theorem restrict_agree {x : Pair S W V} (h : ¬Sync.disagree q x c) :
    restrict q c x.1.val = restrict q c x.2.val := by
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have hb := box_iff.mpr hp
  rw [restrict_read _ _ hb,restrict_read _ _ hb]
  apply of_not_not
  intro hn
  refine h ⟨c+p,?_,hn⟩
  have := in_box.mp hb
  simp only [mem_square,Prod.fst_add,Prod.snd_add,abs_le]
  omega

variable (F : Tile q → ℝ) (hF : ∀ t, |F t| ≤ B)

include hF in
theorem localSum_bound (U : Finset Lattice) (M : ASM n) : |localSum F U M| ≤ #U * B :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s := U) (fun c _ => hF (restrict q c M))).trans_eq
    (by rw [sum_const,nsmul_eq_mul]))

include hF in
private theorem localSum_sub (U : Finset Lattice) (x : Pair S W V) :
    |localSum F U x.1.val - localSum F U x.2.val| ≤ 2 * B * countAt U (Sync.disagree q) x := by
  simp only [localSum,← sum_sub_distrib,countAt,event,← sum_boole,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ => ?_)
  split
  · rw [mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hF _) (hF _))
  next h => rw [restrict_agree h,sub_self,abs_zero,mul_zero]

include hF in
private theorem localSum_mass (U : Finset Lattice) (π : Paired S L W V) :
    |π.avg (fun x => localSum F U x.1.val) - π.avg (fun x => localSum F U x.2.val)| ≤
      2 * B * Mass π U (Sync.disagree q) := by
  rw [← map_sub,Mass,← smul_eq_mul (2*B),← map_smul,abs_le,← map_neg]
  exact ⟨π.mono (fun x => (abs_le.mp (localSum_sub F hF U x)).1),
    π.mono (fun x => (abs_le.mp (localSum_sub F hF U x)).2)⟩

theorem restrict_sample (u : Period N k) (hc : Trace.Deep l (corner l) q c) :
    restrict q c (board (sample l u)) = sample q (Period.shift (c-corner l) u) := by
  have hb (p : Lattice) (hp : p ∈ Moves.box q) : c-corner l+p ∈ Moves.box l := by
    simp only [Trace.Deep,in_box,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hp hc ⊢
    omega
  have he (p : Lattice) (hp : p ∈ Moves.box q) :
      table (board (sample l u)) (c+p) = base l + u.H (c-corner l+p) := by
    have h := board_read (sample l u) (hb p hp)
    rwa [← add_assoc,add_sub_cancel,sample_read _ (hb p hp)] at h
  have hz := he 0 (box_iff.mpr (box_origin ..))
  rw [add_zero,add_zero] at hz
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have hp' := box_iff.mpr hp
  rw [restrict_read _ _ hp',he _ hp',hz,sample_read _ hp',Period.shift_H]
  omega

theorem periodic_localSum (N : ℕ) [NeZero N] (k : Lattice)
    (hu : ∀ c ∈ U, Trace.Deep l (corner l) q c) :
    (𝔼 u : Period N k, localSum F U (board (sample l u))) = #U * torus F N k := by
  unfold localSum
  rw [expect_sum_comm]
  have h (c : Lattice) (hc : c ∈ U) :
      (𝔼 u : Period N k, F (restrict q c (board (sample l u)))) = torus F N k := by
    simp_rw [restrict_sample _ (hu c hc)]
    exact Period.stationary _ (fun u => F (sample q u))
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

include hF in
theorem localSum_compare [NeZero N] [Nonempty (Period N k)] (π : ∀ u : Period N k, Coupling T L u)
    (hn : l ≤ N) (hu : ∀ c ∈ U, Trace.Deep l (corner l) q c) :
    |(𝔼 x : Fill T, localSum F U x.val) - #U * torus F N k| ≤
      2 * B * 𝔼 u, Mass (π u) U (Sync.disagree q) := by
  rw [← first π (fun x => localSum F U x.val),← periodic_localSum F N k hu,
    ← second π hn (localSum F U),← expect_sub_distrib,mul_expect]
  exact (abs_expect_le ..).trans (expect_le_expect fun u _ => localSum_mass F hF U (π u))

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! A middle-third average of normalized subtiles approximates a torus
expectation uniformly over nearly planar traces. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed

variable {q l N : ℕ} {k c : Lattice} {σ ε B : ℝ}

def centers (l : ℕ) : Finset Lattice :=
  Icc ((corner l).1 + ↑(l/3),(corner l).2 + ↑(l/3))
    ((corner l).1 + l - ↑(l/3),(corner l).2 + l - ↑(l/3))

theorem centers_deep (h : q ≤ l/3) (c : Lattice) (hc : c ∈ centers l) :
    Trace.Deep l (corner l) q c := by
  simp only [Trace.Deep,centers,mem_Icc,Prod.le_def] at hc ⊢
  omega

theorem centers_card (l : ℕ) : (l:ℝ)^2 ≤ 9 * (#(centers l):ℝ) := by
  have h : l^2 ≤ 9 * #(centers l) := by
    rw [centers,card_Icc_prod,Int.card_Icc,Int.card_Icc,sq,
      show (9:ℕ) = 3*3 by decide,mul_mul_mul_comm]
    exact Nat.mul_le_mul (by dsimp only; omega) (by dsimp only; omega)
  exact_mod_cast h

theorem centers_pos (l : ℕ) : 0 < (#(centers l):ℝ) := by
  have h : 0 < #(centers l) := by
    rw [centers,card_Icc_prod,Int.card_Icc,Int.card_Icc]
    exact Nat.mul_pos (by dsimp only; omega) (by dsimp only; omega)
  exact_mod_cast h

def localMean (F : Tile q → ℝ) (T : Tile l) :=
  (𝔼 x : Fill T, localSum F (centers l) x.val) / #(centers l)

variable (F : Tile q → ℝ)

theorem localMean_bound (hF : ∀ t, |F t| ≤ B) (T : Tile l) :
    |localMean F T| ≤ B := by
  rw [localMean,abs_div,abs_of_pos (centers_pos l),div_le_iff₀ (centers_pos l),mul_comm B]
  exact (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ =>
    localSum_bound F hF _ x.val)

theorem periodic_localMean [NeZero N] (k : Lattice) (hn : l ≤ N) (hq : q ≤ l/3) :
    (𝔼 u : Period N k, localMean F (sample l u)) = torus F N k := by
  simp only [localMean,← expect_div]
  have he := sample_uniform (k := k) hn (fun t => localSum F (centers l) (board t))
  simp only [board_trace] at he
  rw [he,periodic_localSum F N k (centers_deep hq),mul_div_cancel_left₀ _ (centers_pos l).ne']

theorem localMean_compare (hs : 0 < σ) (he : 0 < ε) (hw : WorkBound σ) :
    ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice}
      [Nonempty (Period N k)] {a b d : ℝ} {T : Tile l}, l ≤ N →
      a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) T d → d ≤ τ*l → slopeError N k a b ≤ τ →
      |localMean F T - torus F N k| ≤ ε := by
  obtain ⟨B,hB,hF⟩ := tile_bounded F
  obtain ⟨τ,hτ,ht⟩ := synchronization q hs (show 0 < ε / (18*B) by positivity) hw
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ht,eventually_ge_atTop (3*q+2)] with l hl hq N i k j a b d T hn ha hb hk hT hd hsl
  have hL : 2 ≤ (size l)^2 := by unfold size; nlinarith
  let π (u : Period N k) := couple T u (by omega) hL
  have hm := hl π hn ha hb hk hT hd hsl le_rfl (centers_deep le_rfl)
  have hu := localSum_compare F hF π hn (centers_deep (by omega : q ≤ l/3))
  rw [localMean,div_sub' (centers_pos l).ne',abs_div,abs_of_pos (centers_pos l),
    div_le_iff₀ (centers_pos l)]
  refine (hu.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans ?_
  apply le_trans (b := 2 * B * (ε / (18*B) * (9 * (#(centers l):ℝ))))
  · gcongr
    exact centers_card l
  exact le_of_eq (by field_simp; ring)

end AlternatingHeight.Heat.Embed
