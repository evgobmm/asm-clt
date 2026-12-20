module

public import ASMCLT.Heat.Rough

@[expose] public section

noncomputable section
/-! A flat interval of either input to a maximum is short if the input
is close to a plane whose two slopes are bounded below. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves Contour

variable {r L N : ℕ} {k p q : Lattice} {T : Tile r} {a b σ d ε : ℝ}

theorem plane_rank (ha : σ ≤ a) (hb : σ ≤ b) (hp : p ≤ q) :
    σ * ((rankAt q - rankAt p : ℤ) : ℝ) ≤ plane a b q - plane a b p := by
  have hx : (0:ℝ) ≤ q.1 - (p.1:ℝ) := sub_nonneg.mpr (by exact_mod_cast hp.1)
  have hy : (0:ℝ) ≤ q.2 - (p.2:ℝ) := sub_nonneg.mpr (by exact_mod_cast hp.2)
  unfold plane rankAt
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonneg_right hb hy]

theorem flat_rank (T : Tile r) (hs : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b)
    (hp : p ∈ Moves.box r) (hq : q ∈ Moves.box r) (hl : p ≤ q) (he : T.valAt p = T.valAt q) :
    ((rankAt q - rankAt p : ℤ) : ℝ) ≤ 2 / σ * error (plane a b) T := by
  have h₁ := (abs_le.mp (le_error (plane a b) T hp)).2
  have h₂ := (abs_le.mp (le_error (plane a b) T hq)).1
  rw [he] at h₁
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [h₁,h₂,plane_rank ha hb hl]

theorem span_board (T : Tile r) (hs : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b) :
    (flatSpan (free r) (board T) : ℝ) ≤ 2 + 2 / σ * error (plane a b) T := by
  let D := 2 + 2 / σ * error (plane a b) T
  have h₂ : (2:ℤ) ≤ ⌊D⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (error_nonneg _ _))
  have h : flatSpan (free r) (board T) ≤ ⌊D⌋.toNat := by
    apply flatSpan_le (by omega)
    intro x hx y hy hl _ he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [board_read _ (Moves.subset hp), board_read _ (Moves.subset hq)] at he
    have h₀ : p ≤ q := by
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at hl ⊢
      omega
    have h₁ := flat_rank T hs ha hb (Moves.subset hp) (Moves.subset hq) h₀ (add_left_cancel he)
    have hr : rankAt (corner r + q) - rankAt (corner r + p) = rankAt q - rankAt p := by
      simp only [rankAt, Prod.fst_add, Prod.snd_add]
      ring
    rw [hr, Int.toNat_of_nonneg (by omega), Int.le_floor, Int.cast_add, Int.cast_ofNat]
    exact (add_le_add_left h₁ 2).trans_eq (add_comm ..)
  have e : (flatSpan (free r) (board T) : ℤ) ≤ ⌊D⌋ := by omega
  exact_mod_cast Int.le_floor.mp e

theorem span_fill (x : Fill T) (hs : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b) :
    (flatSpan (free r) x.val : ℝ) ≤ 2 + 2 / σ * error (plane a b) (trace x).val := by
  rw [← board_trace x]
  exact span_board _ hs ha hb

theorem expect_span_fill (T : Tile r) (hs : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b) :
    (𝔼 x : Fill T, (flatSpan (free r) x.val : ℝ)) ≤
      2 + 2 / σ * 𝔼 x : Fill T, error (plane a b) (trace x).val := by
  have h := expect_le_expect (s := (univ : Finset (Fill T))) fun x _ => span_fill x hs ha hb
  rwa [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h

variable [NeZero N] [Nonempty (Period N k)] (π : ∀ u : Period N k, Coupling T L u)

theorem expect_span_period (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] (r : ℕ)
    (hs : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b) :
    (𝔼 u : Period N k, (flatSpan (free r) (board (sample r u)) : ℝ)) ≤
      2 + 2 / σ * 𝔼 u : Period N k, error (plane a b) (sample r u) := by
  have h := expect_le_expect (s := (univ : Finset (Period N k))) fun u _ =>
    span_board (sample r u) hs ha hb
  rwa [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h

theorem span_pair (hr : r ≤ N) :
    (𝔼 u, (π u).avg (fun x => (flatSpan (free r) x.1.val : ℝ) + flatSpan (free r) x.2.val)) =
    (𝔼 x : Fill T, (flatSpan (free r) x.val : ℝ)) +
      𝔼 u : Period N k, (flatSpan (free r) (board (sample r u)) : ℝ) := by
  rw [← first π (fun x => (flatSpan (free r) x.val : ℝ)),
    ← second π hr (fun M => (flatSpan (free r) M : ℝ)), ← expect_add_distrib]
  refine expect_congr rfl fun u _ => ?_
  rw [← map_add]
  rfl

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Uniform estimate on maximal flat lengths charged once per root
in the sum over shifts. The two planes can have different slopes. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves

variable {N r : ℕ} {k : Lattice} {σ ε δ : ℝ}

abbrev meanSpan (T : Tile r) := 𝔼 x : Fill T, (flatSpan (free r) x.val : ℝ)

theorem span_resample [NeZero N] (k : Lattice) (hr : r ≤ N) :
    (𝔼 u : Period N k, meanSpan (sample r u)) =
      𝔼 u : Period N k, (flatSpan (free r) (board (sample r u)) : ℝ) := by
  have h := sample_uniform (k := k) hr (fun T => (flatSpan (free r) (board T) : ℝ))
  simpa only [board_trace] using h

/-- The estimate with explicit dependence on the boundary error. -/
theorem span_eventually (hs : 0 < σ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d : ℝ} {T : Tile r}, r ≤ N → a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) →
      Period.Margin N k σ → NearTrace (plane a b) T d →
      meanSpan T + (𝔼 u : Period N k, meanSpan (sample r u)) ≤
        4 + 2 / σ * (d + ε * r) := by
  have he' : 0 < ε / 2 := by positivity
  filter_upwards [uniform_error_eventually he', mean_error_eventually he']
    with r hf hg N i k j a b d T hr ha hb hk ht
  have hx : a ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le.trans ha.1, ha.2.trans (sub_le_self _ hs.le)⟩
  have hy : b ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le.trans hb.1, hb.2.trans (sub_le_self _ hs.le)⟩
  have h₁ := (expect_span_fill T hs ha.1 hb.1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hf hx hy ht) (show 0 ≤ 2 / σ by positivity)))
  have h₂ := expect_span_period N k r hs hk.1.1 hk.2.1
  have hm : plane ((k.1:ℝ)/N) ((k.2:ℝ)/N) = Period.mean N k :=
    funext fun p => (Period.mean_plane N k p).symm
  rw [hm] at h₂
  have h₃ := h₂.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hg N k) (show 0 ≤ 2 / σ by positivity)))
  rw [span_resample k hr]
  exact (add_le_add h₁ h₃).trans_eq (by ring)

/-- This form uses the two separate conditional expectations in the
stationary defect estimate. -/
theorem small_span_eventually (hs : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d : ℝ} {T : Tile r}, r ≤ N → a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) →
      Period.Margin N k σ → NearTrace (plane a b) T d → d ≤ σ * δ / 8 * r →
      meanSpan T + (𝔼 u : Period N k, meanSpan (sample r u)) ≤ δ * r := by
  filter_upwards [span_eventually hs (show 0 < σ * δ / 8 by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (8 / δ))]
    with r h hr N i k j a b d T hn ha hb hk ht he
  apply (h hn ha hb hk ht).trans
  have h₀ : 8 ≤ (r:ℝ) * δ := (div_le_iff₀ hd).mp hr
  calc
    _ ≤ 4 + 2 / σ * (σ * δ / 8 * r + σ * δ / 8 * r) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity))
    _ = 4 + δ / 2 * r := by field_simp; ring
    _ ≤ _ := by linarith only [h₀]

theorem coupled_span_eventually (hs : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d : ℝ} {T : Tile r} {L : ℕ} (π : ∀ u : Period N k, Coupling T L u),
      r ≤ N → a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) T d → d ≤ σ * δ / 8 * r →
      (𝔼 u, (π u).avg (fun x => (flatSpan (free r) x.1.val : ℝ) + flatSpan (free r) x.2.val)) ≤
        δ * r := by
  filter_upwards [small_span_eventually hs hd] with r h N i k j a b d T L π hr ha hb hk ht he
  rw [span_pair π hr, ← span_resample k hr]
  exact h hr ha hb hk ht he

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! The number of error sites is negligible uniformly in the winding
and the trace. Only the slope margins enter the constants. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves Trace

variable {r N K D : ℕ} {σ ε η τ : ℝ}

private theorem scaled_bound {r D I S A B C K : ℝ}
    (hr : 0 ≤ r) (hD : 0 < D) (hk : r ≤ 8*K*D) (hc : 0 ≤ C)
    (hi : 0 ≤ I) (hi' : I ≤ 5*η*r) (hs : 0 ≤ S) (hs' : S ≤ r^2)
    (ha : A ≤ C*r^2) (hb : B ≤ η*r) (he : 0 < η) :
    2 * (1 / (2*D) * (I*(6*S + A) + S*B)) ≤ 8*K*(5*(6+C)+1)*η*r^2 := by
  have hu : I*(6*S + A) ≤ 5*η*r*(6*r^2 + C*r^2) :=
    (mul_le_mul_of_nonneg_left (add_le_add (by gcongr) ha) hi).trans
      (mul_le_mul_of_nonneg_right hi' (by positivity))
  have hv := (mul_le_mul_of_nonneg_left hb hs).trans
    (mul_le_mul_of_nonneg_right hs' (by positivity))
  calc
    _ ≤ 2 * (1 / (2*D) * (5*η*r*(6*r^2 + C*r^2) + r^2*(η*r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hu hv)
        (by positivity)) (by positivity)
    _ = r / D * (5*(6+C)+1)*η*r^2 := by field_simp
    _ ≤ _ := by gcongr; exact (div_le_iff₀ hD).mpr hk

private theorem shifts (r : ℕ) (h : 1 ≤ η*r) (hu : η ≤ 1) :
    let I := Icc (-⌈η*r⌉) ⌈η*r⌉
    (∀ j ∈ I, j ≤ r + (2:ℤ)) ∧ (#I:ℝ) ≤ 5*η*r := by
  have hb : (⌈η*r⌉:ℝ) < η*r+1 := Int.ceil_lt_add_one _
  have hn := Int.le_ceil (η*r)
  have hc : (0:ℤ) ≤ ⌈η*r⌉ := by exact_mod_cast (show (0:ℝ) ≤ ⌈η*r⌉ by linarith)
  dsimp only
  constructor
  · intro j hj
    apply (mem_Icc.mp hj).2.trans
    exact_mod_cast (show (⌈η*r⌉:ℝ) ≤ r + (2:ℝ) by
      linarith only [hb, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  rw [Int.card_Icc,← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [h,hb]

private theorem collar (hK : 0 < K) (hr : 4*K ≤ r) :
    ∃ D : ℕ, 0 < D ∧ 4*D ≤ r/K ∧ r ≤ 8*K*D := by
  let D := r / (4*K)
  have hd : 0 < D := Nat.div_pos hr (by omega)
  have ha : 4*K*D ≤ r := Nat.mul_div_le _ _
  have hb : r < (D+1)*(4*K) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*K)).mp
    (show r / (4*K) < D+1 from Nat.lt_succ_self D)
  refine ⟨D,hd,(Nat.le_div_iff_mul_le hK).mpr (by nlinarith),?_⟩
  nlinarith

private theorem trace_budget (hs : 0 < σ) (hK : 0 < K) (hw : r ≤ 8*K*D)
    {d : ℝ} (hd : d ≤ σ / (8*K) * r) : d ≤ σ * D := by
  have h : (r:ℝ) ≤ 8*K*(D:ℝ) := by exact_mod_cast hw
  apply hd.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 8*(K:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

/-- The chosen height range is a fixed positive fraction of the side.
The two slopes only need a common margin. -/
theorem defect_eventually (hs : 0 < σ) (he : 0 < ε) (hK : 0 < K) :
    ∃ η > 0, η ≤ (1:ℝ) ∧ ∃ τ > (0:ℝ),
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d : ℝ} {T : Tile r} {L : ℕ} (π : ∀ u : Period N k, Coupling T L u),
      r ≤ N → a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) T d → d ≤ τ*r → (size r)^2 ≤ L →
      ∀ {U : Finset Lattice}, (∀ p ∈ U, Deep r (corner r) (r/K) p) →
      (𝔼 u, Mass (π u) U (defectAt (Icc (-⌈η*r⌉) ⌈η*r⌉))) ≤ ε * (r:ℝ)^2 := by
  let J := 16*K
  let C := 8 + 28 * (J / σ) + 2304 / (σ / J)^4
  let E := 8*K*(5*(6+C)+1)
  let η := min 1 (ε/E)
  have hJ : 1 ≤ J := by unfold J; omega
  have hc : 0 < C := by unfold C; positivity
  have hE : 0 < E := by unfold E; positivity
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hε : E*η ≤ ε := by rw [mul_comm]; exact (le_div_iff₀ hE).mp (min_le_right ..)
  let τ := min (σ / (8*K)) (σ*η/8)
  refine ⟨η,hη,min_le_left ..,τ,by unfold τ; positivity,?_⟩
  filter_upwards [coupled_span_eventually hs hη,eventually_ge_atTop (4*K),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 / η))]
    with r hspan hr hr' N i k j a b d T L π hn ha hb hk ht hd hL U hu
  obtain ⟨D,hD,hD',hw⟩ := collar hK hr
  have hx := trace_budget hs hK hw (hd.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
    (Nat.cast_nonneg r)))
  have hw' : 2*r ≤ J*D := by unfold J; nlinarith
  have hu' (p) (hp : p ∈ U) : Deep r (corner r) (4*D) p := by
    have hh := hu p hp
    unfold Deep at hh ⊢
    omega
  have hl := ht.coupled_length π (by omega) hn hs ha hb hk hx hD hJ hw'
    (fun p hp => (mem_deepSites (by omega : 0 < 2*D)).mp hp)
  have hb' := hspan π hn ha hb hk ht (hd.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
    (Nat.cast_nonneg r)))
  have hf : #(free r) ≤ r^2 := by
    refine card_image_le.trans ?_
    rw [sites,card_Icc_prod,Int.card_Icc,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨hi,hc'⟩ := shifts r (show 1 ≤ η*r by rw [mul_comm]; exact (div_le_iff₀ hη).mp hr')
    (min_le_left ..)
  refine (defect_bound π hL hD hu' hi).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hε (sq_nonneg _))
  exact scaled_bound (Nat.cast_nonneg _) (Nat.cast_pos.mpr hD) (by exact_mod_cast hw)
    hc.le (Nat.cast_nonneg _) hc' (Nat.cast_nonneg _) (by exact_mod_cast hf) hl hb' hη

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Two consecutive levels for the discrepancy in a fixed window. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Embed

variable {σ ε : ℝ}

theorem two_levels (r : ℕ) (hs : 0 < σ) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ᶠ l : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice}
      [Nonempty (Period N k)] {a b d : ℝ} {T : Tile l} {L : ℕ}
      (π : ∀ u : Period N k, Coupling T L u), l ≤ N →
      a ∈ Set.Icc σ (1-σ) → b ∈ Set.Icc σ (1-σ) → Period.Margin N k σ →
      NearTrace (plane a b) T d → d ≤ τ*l → slopeError N k a b ≤ τ →
      (size l)^2 ≤ L → ∀ {U : Finset Lattice}, Core l U →
      (𝔼 u, Mass (π u) U (rough r)) ≤ ε*(l:ℝ)^2 := by
  obtain ⟨t,ht,hr⟩ := rough_ready r hs he
  obtain ⟨η,hη,_,τ,hτ,hf⟩ := defect_eventually hs ht (show 0 < 8 by decide)
  have hp : 0 < η/3 := by positivity
  refine ⟨min τ (η/3),lt_min hτ hp,?_⟩
  filter_upwards [hr,hf,discrepancy_eventually hη (show 0 < ε/4 by positivity)]
    with l hl h₁ h₂ N i k j a b d T L π hn ha hb hk hT hd hsl hL U hu
  have hL' : 2 ≤ L := by
    apply le_trans _ hL
    unfold size
    nlinarith
  apply hl π ⌈η*l⌉ hn hL' hk hu
  · exact h₂ π hL' hT (hd.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
      (Nat.cast_nonneg _))) (hsl.trans (min_le_right ..)) (Int.le_ceil _)
  · apply h₁ π hn ha hb hk hT (hd.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
      (Nat.cast_nonneg _))) hL
    exact fun _ h => (mem_filter.mp h).2

end AlternatingHeight.Heat.Embed
