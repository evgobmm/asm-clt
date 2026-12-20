module

public import ASMCLT.Heat.MarkWeightedWindow
public import ASMCLT.Heat.PhysicalMatrixSeparate

@[expose] public section

noncomputable section
/-! Summing the local comparison over centers and fillings. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.MarkComponent

open Moves Contour Embed SmoothGrid Edge

variable {n s A j r : ℕ} {S T : Finset Lattice} {W : ASM n} {a z : Lattice}
    {b D L u C c : ℝ}

local notation "Mark" => Edge (Board S W)
local notation "R" => Board.rank S W
local notation "N" => (Fintype.card (Board S W):ℝ)

private theorem atSite_sum (q : Mark → ℝ) (p : Lattice) :
    (∑ x, atSite q x p) ≤ ∑ e, if p ∈ e.support then 2 * q e ^ 2 else 0 := by
  simp only [atSite,through,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases hp : p ∈ e.support
  · simp only [hp,and_true,ite_true]
    have h (x : Board S W) :
        (if e.lo = x ∨ e.hi = x then q e ^ 2 else 0) ≤
          (if e.lo = x then q e ^ 2 else 0) + (if e.hi = x then q e ^ 2 else 0) := by
      split_ifs <;> first | linarith [sq_nonneg (q e)] | tauto
    apply (sum_le_sum (s := univ) fun x _ => h x).trans
    simp [sum_add_distrib,two_mul]
  simp [hp]

theorem sum_atSite (q : Mark → ℝ) (T : Finset Lattice) :
    (∑ p ∈ T, 𝔼 x, atSite q x p) ≤ 2*N⁻¹ * pair (R).graph.mass q q := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,← mul_sum]
  rw [mul_comm (2:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun p _ => atSite_sum q p).trans ?_)
    (by positivity)
  rw [sum_comm,pair,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (#{p ∈ T | p ∈ e.support}:ℝ) ≤ (R).graph.mass e := by
    have hk : #{p ∈ T | p ∈ e.support} ≤ #e.support :=
      card_le_card (fun p hp => (mem_filter.mp hp).2)
    rw [Network.mass,rank_len]
    refine (Nat.cast_le.mpr hk).trans (le_mul_of_one_le_left (by positivity) ?_)
    change (1:ℝ) ≤ if Board.area e.hi - Board.area e.lo ≤ 1 then (2:ℝ) else 1
    split <;> norm_num
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2 * q e ^ 2)).trans_eq (by ring)

def windowLoad (s : ℕ) := 2*(#(sites s):ℝ)*2^(s*s)

theorem sum_cost (q : Mark → ℝ) (fit : ∀ z ∈ T, Fits n (2*r) (lowerCorner z r)) :
    (∑ z ∈ T, 𝔼 x : Board S W, patchCost R q (2*r) (lowerCorner z r) x.val) ≤
      windowLoad (2*r) * N⁻¹ * (R).graph.form (R).z (R).coeff q := by
  have ha : ∀ a ∈ T.image (fun z => lowerCorner z r), Fits n (2*r) a := by
    intro a h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact fit z hz
  have h := sum_patch S W q _ ha
  rw [sum_image] at h
  · simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,← mul_sum]
    rw [mul_comm (windowLoad _),mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  intro u _ v _ huv
  simp only [lowerCorner,Prod.mk.injEq,sub_left_inj] at huv
  exact Prod.ext huv.1 huv.2

def loss (A j s : ℕ) (C c u : ℝ) :=
  8 * (u * budgetCost A ((j+2)*2) C c + u +
    100 / (s:ℝ) * budgetCost A (j+2+1) C c)

theorem center_bound {q : Mark → ℝ} (hs : 8 ≤ s) (fit : Fits n s a)
    (hz : CoreBox a s z) (h : region s a ⊆ S) (hT : RunTail S W z A C c)
    (hb : 0 < b) (hD : 0 < D) (hu : 0 < u) (hq : ∀ e, |q e| ≤ L)
    (good : Board S W → Prop)
    (hg : (𝔼 x : Board S W, if good x then (0:ℝ) else 1) ≤ u^2)
    (hp : ∀ x, good x →
      b ≤ 𝔼 v : Board (region s a) x.val, if z ∈ pits v.val then (1:ℝ) else 0)
    (hm : ∀ x, good x → (𝔼 y : Board (region s a) x.val,
      if budget A y.val z ≤ s/100 then (budget A y.val z:ℝ)^(j+2) else 0) ≤ D) :
    (𝔼 x, weighted q A j x z) ≤
      (16*D/b) * ((𝔼 x, atSite q x z) +
        factor s * (𝔼 x : Board S W, patchCost R q s a x.val)) + L^2 * loss A j s C c u := by
  have hh := expect_le_expect (s := univ) fun x _ =>
    short_average hT.margin hs fit hz h hb hD hu hq good hp hm x
  rw [expect_add_distrib,← mul_expect,← mul_expect,expect_add_distrib,
    expect_add_distrib,← mul_expect,← mul_expect,← expect_div] at hh
  rw [resample h (fun x => short q s A j x z),resample h (fun x => atSite q x z)] at hh
  rw [Board.resample h W (fun M => (budget A M z:ℝ)^((j+2)*2))] at hh
  have hk := (div_le_div_of_nonneg_right hg hu.le).trans_eq (show u^2/u = u by rw [pow_two,mul_div_cancel_right₀ _ hu.ne'])
  have ht := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hT.moment _) hu.le) hk) (by positivity)))
  have he := add_le_add ht (hT.large_clipped j (show 0 < s by omega) hq)
  rw [← expect_add_distrib] at he
  refine le_trans ?_ (he.trans_eq ?_)
  · apply expect_le_expect
    intro x _
    unfold short weighted atSite
    split <;> simp
  · unfold loss
    ring

theorem weighted_sum {q : Mark → ℝ} (fit : ∀ z ∈ T, Fits n (2*r) (lowerCorner z r))
    (hs : 0 < 2*r) {K ε : ℝ} (hK : 0 < K)
    (hz : ∀ z ∈ T, (𝔼 x, weighted q A j x z) ≤
      K * ((𝔼 x, atSite q x z) + factor (2*r) *
        (𝔼 x : Board S W, patchCost R q (2*r) (lowerCorner z r) x.val)) + L^2 * ε) :
    (∑ z ∈ T, 𝔼 x, weighted q A j x z) ≤
      (2*K)*N⁻¹*pair (R).graph.mass q q +
      (K*factor (2*r)*windowLoad (2*r))*N⁻¹*(R).graph.form (R).z (R).coeff q +
      (#T:ℝ)*L^2*ε := by
  refine (sum_le_sum hz).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (add_le_add (sum_atSite q T)
    (mul_le_mul_of_nonneg_left (sum_cost q fit) (factor_pos hs).le)) hK.le
  exact (add_le_add_left h _).trans_eq (by ring)

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! Polynomial local weights charged to the total mark mass and to the energy
of the clipped field. Only the coefficient of the energy depends on the window. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MarkComponent
open Moves SmoothGrid Embed Edge

variable {A : ℕ} {p : Plane}

private theorem small_loss (A j : ℕ) (C c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ s : ℕ in atTop, loss A j s C c u ≤ ε := by
  have hlim : Tendsto (fun u : ℝ => 8 * (u * budgetCost A ((j+2)*2) C c + u))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).mul_const (budgetCost A ((j+2)*2) C c) |>.add
        (tendsto_id.mono_left nhdsWithin_le_nhds) |>.const_mul 8)
  obtain ⟨u,hu,h⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually_lt_const he)).exists
  refine ⟨u,hu,?_⟩
  have hl := ((tendsto_const_div_atTop_nhds_zero_nat (100:ℝ)).mul_const
    (budgetCost A (j+2+1) C c)).const_add (u * budgetCost A ((j+2)*2) C c + u)
  exact ((hl.const_mul 8).eventually_lt_const (by simpa using h)).mono fun _ hi => hi.le

private theorem load_pos {s : ℕ} (hs : 8 ≤ s) : 0 < windowLoad s := by
  have ht : 0 < #(sites s) := card_pos.mpr ⟨(1,1),interior.mpr (by simp; omega)⟩
  unfold windowLoad
  positivity

theorem weighted_bound (hp : p ∈ openSquare) (hA : 0 < A) (j : ℕ) (C c : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ r : ℕ in atTop, ∃ B : ℝ, 0 < B ∧
    ∀ {n : ℕ} {S T : Finset Lattice} {W : ASM n} {L : ℝ} (q : Edge (Board S W) → ℝ),
      (∀ e, |q e| ≤ L) →
      (∀ z ∈ T, Fits n (2*r) (lowerCorner z r)) →
      (∀ z ∈ T, region (2*r) (lowerCorner z r) ⊆ S) →
      (∀ z ∈ T, RunTail S W z A C c) →
      (∀ z ∈ T, (𝔼 x : Board S W, if NearTrace (plane p.1 p.2)
        (Embed.restrict (2*r) (lowerCorner z r) x.val) (η*(2*r:ℕ)) then (0:ℝ) else 1) ≤ δ) →
      (∑ z ∈ T, 𝔼 x : Board S W, weighted q A j x z) ≤
        D * (Fintype.card (Board S W):ℝ)⁻¹ * pair (Board.rank S W).graph.mass q q +
        B * (Fintype.card (Board S W):ℝ)⁻¹ *
          (Board.rank S W).graph.form (Board.rank S W).z (Board.rank S W).coeff q +
        (#T:ℝ)*L^2*ε := by
  obtain ⟨η,b,hη,hb,hpit⟩ := Active.pinned_pits hp
  obtain ⟨θ,D,hθ,hD,hm⟩ := pinned_moment hp hA (j+2)
  let K := 16*D/b
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min η θ,2*K,lt_min hη hθ,by positivity,?_⟩
  intro ε he
  obtain ⟨u,hu,hl⟩ := small_loss A j C c he
  refine ⟨u^2,by positivity,?_⟩
  have ht : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2*r by omega) tendsto_id
  filter_upwards [ht.eventually hpit,ht.eventually hm,ht.eventually hl,
    ht.eventually (eventually_ge_atTop 8)] with r hr hr' hε hs
  have hs' : 0 < 2*r := by omega
  refine ⟨K * factor (2*r) * windowLoad (2*r),
    mul_pos (mul_pos hk (factor_pos hs')) (load_pos hs),?_⟩
  intro n S T W L q hq fit hS hT hg
  refine weighted_sum fit hs' hk fun z hz => ?_
  let good (x : Board S W) := NearTrace (plane p.1 p.2)
    (Embed.restrict (2*r) (lowerCorner z r) x.val) (min η θ*(2*r:ℕ))
  have ht' (x : Board S W) (hx : good x) {a : ℝ} (ha : min η θ ≤ a) :
      NearTrace (plane p.1 p.2) (Embed.restrict (2*r) (lowerCorner z r) x.val) (a*(2*r:ℕ)) :=
    fun w hw => (hx w hw).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  have hi := Active.window_core z r
  have HC := center_bound (j := j) hs (fit z hz) hi (hS z hz) (hT z hz) hb hD hu hq good
    (hg z hz)
    (fun x hx => hr (fit z hz) hi (ht' x hx (min_le_left _ _)))
    (fun x hx => hr' (fit z hz) (MidBox.center z r) (ht' x hx (min_le_right _ _)))
  exact HC.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hε (sq_nonneg L)))

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! A uniform incident-mark estimate on a compact region of regular points. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MarkComponent
open Moves SmoothGrid Embed

theorem compact_weighted {U : Set Plane} (hk : IsCompact U)
    (hu : ∀ z ∈ U, SmoothGrid.Regular z) (j : ℕ) :
    ∃ (A : ℕ) (D : ℝ), 0 < A ∧ 0 < D ∧ ∀ L : ℝ, 0 < L →
      ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ q : Edge (Board (sites n) W) → ℝ,
        (∀ e, |q e| ≤ L) →
        (∑ z ∈ (sites n).filter (fun p => meshPoint n p ∈ U),
          𝔼 x : Board (sites n) W, weighted q A j x z)/(n:ℝ)^2 ≤
          D * (pair ((Board.rank (sites n) W).graph.markWeight ((n:ℝ)^2)
            (Fintype.card (Board (sites n) W):ℝ)⁻¹) q q +
            (Fintype.card (Board (sites n) W):ℝ)⁻¹ *
              (Board.rank (sites n) W).graph.form (Board.rank (sites n) W).z
                (Board.rank (sites n) W).coeff q + 1) := by
  obtain ⟨A,C,c,hA,_,_,hruns⟩ := (IsCompact_runs hk hu).interior hk (fun z hz => (hu z hz).1)
  have hU : WeightedOn U A j := by
    refine hk.induction_on (WeightedOn.empty A j) (fun _ _ hs h => h.subset hs)
      (fun _ _ => WeightedOn.union) ?_
    intro z hz
    obtain ⟨η,D,hη,hD,hw⟩ := weighted_bound (hu z hz).2.2 hA j C c
    obtain ⟨ρ,hρ,hbad⟩ := (hu z hz).bad_trace hη
    refine ⟨U ∩ ball z ρ,inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ)),D+1,by positivity,?_⟩
    intro L hL
    obtain ⟨δ,hδ,hδ'⟩ := hw (1/L^2) (by positivity)
    obtain ⟨r,⟨B,_,h⟩,hbad'⟩ := (hδ'.and (hbad δ hδ)).exists
    have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (r*A),hruns,hbad',
      ht.eventually (eventually_ge_atTop B)] with n hn hm hr hb hB
    intro W q hq T hT hz
    have hfit (a) (ha : a ∈ T) : Fits n (2*r) (lowerCorner a r) := by
      intro p hp
      apply Moves.subset
      apply (hr _ (hz a ha).1).1
      exact smaller_square ((Nat.le_div_iff_mul_le hA).mpr hm) (corner_box.mpr (box_iff.mp hp))
    exact normalize hn hT hD hB hL q
      (h q hq hfit (fun a ha => (hfit a ha).region_subset)
        (fun a ha => (hr _ (hz a ha).1).2 W)
        (fun a ha => hb W a (mem_ball.mp (hz a ha).2)))
  obtain ⟨D,hD,h⟩ := hU
  refine ⟨A,D,hA,hD,fun L hL => ?_⟩
  filter_upwards [h L hL] with n hn W q hq
  exact hn W q hq _ (filter_subset _ _) fun p hp => (mem_filter.mp hp).2

end AlternatingHeight.Heat.MarkComponent

end

noncomputable section
/-! Uniform bounds for the squared distances travelled by clipped
fields of bounded mass and energy on compact regular regions. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Network Moves

variable {ι : Type*} {n : ι → ℕ} {l : Filter ι} {U : Set Plane}
    {W : ∀ i, ASM (n i)} {q : ∀ i, Edge (Board (sites (n i)) (W i)) → ℝ}
    {P F : ℝ}

local notation "R" => fun i => Board.rank (sites (n i)) (W i)
local notation "c" => fun i => (Fintype.card (Board (sites (n i)) (W i)) : ℝ)⁻¹
local notation "b" => fun i => (n i : ℝ)^2

theorem spread_bound (hn : Tendsto n l atTop) (hk : IsCompact U)
    (hu : ∀ z ∈ U, SmoothGrid.Regular z)
    (hp : ∀ᶠ i in l, pair ((R i).graph.markWeight (b i) (c i)) (q i) (q i) ≤ P)
    (hf : ∀ᶠ i in l, pair ((R i).graph.markWeight (b i) (c i)) (q i)
        ((R i).graph.K (R i).z (R i).coeff (b i) (q i)) ≤ F) :
    ∃ M : ℝ, 0 < M ∧ SpreadBound l
      (fun i => c i • (R i).graph.link (R i).z (R i).coeff)
      (fun _ => jumpSq U) q M := by
  obtain ⟨A,D,ha,hd,hw⟩ := MarkComponent.compact_weighted hk hu 40
  refine ⟨max 1 (768*(D*(P+F+1)) + 2*F),lt_max_of_lt_left one_pos,?_⟩
  intro T ht
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hn.eventually (hw T ht),
    hp,hf] with i hi hiw hip hif
  exact (spread_clipped (U := U) hi ha hd.le ht.le (hiw (W i)) (q i) hip hif).trans
    (le_max_right _ _)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Transfer weighted and clipped estimates to the directional mixture. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Network MarkComponent Moves

variable {n : ℕ} {W : ASM n} (T : Reflection) {ε : ℝ} (hε : 0 < ε)
local notation "V" => Board (sites n) W
local notation "R" => Board.rank (sites n) W
local notation "J" => Board.mixRank (sites n) W T.allowed hε
local notation "c" => normalizer (sites n) W
local notation "b" => (n : ℝ)^2

theorem mix_pair (q : Edge V → ℝ) :
    ε * pair (scaledMass R) q q ≤ pair (scaledMass J) q q := by
  have hc := normalizer_pos (sites n) W
  rw [pair,pair,mul_sum]
  refine sum_le_sum fun e _ => ?_
  simp only [scaledMass,markWeight,Pi.smul_apply,smul_eq_mul,← sq]
  rw [← mul_assoc ε,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Board.mix_mass _ _ T.allowed hε e) (by positivity)) (sq_nonneg _)

theorem mix_energy (hn : 0 < n) (q : Edge V → ℝ) :
    ε^2 * pair (scaledMass R) q (operator R q) ≤ pair (scaledMass J) q (operator J q) := by
  have hb : 0 < b := by positivity
  have hρ : ∀ d, UnitDir d → (T.allowed d ↔ T.allowed d) := fun _ _ => Iff.rfl
  rw [scaledMass,scaledMass,operator,operator,(R).graph.scaled_form _ _ hb,
    (J).graph.scaled_form _ _ hb,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Board.mix_form _ _ T.allowed hε hρ q) (normalizer_pos _ _).le

theorem spread_clipped_mix (he : ε ≤ 1) {D P F t : ℝ} {A : ℕ} {U : Set Plane}
    (hn : 0 < n) (ha : 0 < A) (hd : 0 ≤ D) (ht : 0 ≤ t)
    (hw : ∀ v : Edge V → ℝ, (∀ e, |v e| ≤ t) →
      (∑ p ∈ meshRegion n U, 𝔼 x : V, weighted v A 40 x p) / b ≤
        D * (pair (scaledMass R) v v + c * (R).graph.form (R).z (R).coeff v + 1))
    (q : Edge V → ℝ) (hp : pair (scaledMass J) q q ≤ P)
    (hf : pair (scaledMass J) q (operator J q) ≤ F) :
    Links.spread (scaledLink J) (jumpSq U) (clip t ∘ q) ≤
      768*(D*(P/ε+F/ε^2+1)) + 2*F := by
  have h := bulk_mix W T hε he
  have hb : 0 < b := by positivity
  have hl := h.links hn
  have hq := (clip_l2 (fun e => (hl.mass_pos e).le) ht q).trans hp
  have hu := (hl.clip_energy ht q).trans hf
  let v := clip t ∘ q
  have h₁ : pair (scaledMass R) v v ≤ P/ε := by
    rw [le_div_iff₀ hε,mul_comm]
    exact (mix_pair T hε v).trans hq
  have h₂ : pair (scaledMass R) v (operator R v) ≤ F/ε^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε),mul_comm]
    exact (mix_energy T hε hn v).trans hu
  rw [scaledMass,operator,(R).graph.scaled_form _ _ hb] at h₂
  rw [scaledMass,operator,(J).graph.scaled_form _ _ hb] at hu
  have hr := h.toLocalRule
  refine (hr.spread_le hn ha (fun e => hr.link_mass ha e.anchor_mem) h.kill U v).trans ?_
  apply add_le_add _ (mul_le_mul_of_nonneg_left hu (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hw v (fun e => clip_bound ht (q e))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) le_rfl) hd)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! On every compact regular region, a fixed positive admixture of
the four directions suffices for the full clipped spreading bound. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Network Moves

variable {ι : Type*} {n : ι → ℕ} {l : Filter ι} {U : Set Plane}
    {W : ∀ i, ASM (n i)} {q : ∀ i, Edge (Board (sites (n i)) (W i)) → ℝ}
    {P F : ℝ} (T : Reflection) {ε : ℝ} (hε : 0 < ε)

local notation "R" => fun i => Board.mixRank (sites (n i)) (W i) (Reflection.allowed T) hε

theorem spread_bound_mix (he : ε ≤ 1) (hn : Tendsto n l atTop) (hk : IsCompact U)
    (hu : ∀ z ∈ U, SmoothGrid.Regular z)
    (hp : ∀ᶠ i in l, pair (scaledMass (R i)) (q i) (q i) ≤ P)
    (hf : ∀ᶠ i in l, pair (scaledMass (R i)) (q i) (operator (R i) (q i)) ≤ F) :
    ∃ M : ℝ, 0 < M ∧ SpreadBound l
      (fun i => scaledLink (R i)) (fun _ => jumpSq U) q M := by
  obtain ⟨A,D,ha,hd,hw⟩ := MarkComponent.compact_weighted hk hu 40
  refine ⟨max 1 (768*(D*(P/ε+F/ε^2+1)) + 2*F),lt_max_of_lt_left one_pos,?_⟩
  intro t ht
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hn.eventually (hw t ht),
    hp,hf] with i hi hiw hip hif
  exact (spread_clipped_mix T hε he (U := U) hi ha hd.le ht.le (hiw (W i)) (q i) hip hif).trans
    (le_max_right _ _)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Transfer the gradient estimate to readings of arbitrary bounded
labels. It also applies to resolutions indexed by time and board size. -/

open ASM.Paper.Surface Finset Filter Metric MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Descend
open Moves Edge Effective

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
  {l : Filter ℕ} {B C E J L : ℝ} {Ω : Set Plane} {u a : Plane → ℝ}

local notation "e₂" => Basis.finTwoProd ℝ
local notation "R₄" => fun n => Board.rank (sites n) (W n)
local notation "m" => fun n => scaledMass (R n)
local notation "A" => fun n => operator (R n)
local notation "μ" => volume.restrict Ω

def Compares {n : ℕ} {W : ASM n} (R : Rank (Board (sites n) W)) (J : ℝ) : Prop :=
  ∀ q, pair (scaledMass (Board.rank (sites n) W)) q (operator (Board.rank (sites n) W) q)
    ≤ J * pair (scaledMass R) q (operator R q)

theorem compares_four {n : ℕ} (W : ASM n) : Compares (Board.rank (sites n) W) 1 := by
  intro q
  rw [one_mul]

theorem compares_mix {n : ℕ} {ε : ℝ} (W : ASM n) (T : Reflection) (hε : 0 < ε) (hn : 0 < n) :
    Compares (Board.mixRank (sites n) W T.allowed hε) (ε^2)⁻¹ :=
  fun q => (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr (mix_energy T hε hn q)

theorem MeanLaw.gradient {ι : Type*} {r : Filter ι} [r.NeBot] {N : ι → ℕ}
    {q : ∀ j, Edge (Board (sites (N j)) (W (N j))) → ℝ}
    (h : MeanLaw l R Ω a) (hl : l ≤ atTop) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hC : 0 ≤ C) (hc : GradientBound Ω C) (hJ : 0 ≤ J) (hR : ∀ᶠ n in l, Compares (R n) J)
    (ha : Activity μ Ω a L l m (labels R))
    (hn : Tendsto N r l) (hb : ∀ᶠ j in r, ∀ e, |q j e| ≤ B)
    (he : ∀ᶠ j in r, pair (m (N j)) (q j) (A (N j) (q j)) ≤ E)
    (hr : ∀ f, Effective.Test Ω f → Tendsto (fun j => pair (m (N j)) (q j) (labels R f (N j))) r
      (𝓝 (∫ x in Ω, f x * a x * u x))) (hu : MemLp u 2 μ) :
    ∃ V, Sobolev e₂ μ Ω u V ∧ ∀ i, (∫ z in Ω, V z i ^ 2) ≤ (2^27 * (J*E) + 1)*C := by
  refine read_gradient (q := q) ho hk hC hc (hn.mono_right hl) (le_max_left 0 B)
    (hb.mono fun _ hj e => (hj e).trans (le_max_right _ _)) ?_ ⟨ha.mem,ha.pos,?_⟩ hu
  · filter_upwards [he,hn.eventually hR] with j he' hj
    exact (hj _).trans (mul_le_mul_of_nonneg_left he' hJ)
  intro f hf
  have hd : Tendsto (fun j => pair (m (N j)) (q j) (labels R f (N j)) -
      ∫ z in Ω, f z * a z * meanRead (q j) z) r (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb,he,hn.eventually (h (max B E) f hf (ε/2) (half_pos hε))] with j hb' he' hj
    rw [Real.dist_eq,sub_zero]
    exact (hj _ (fun e => (hb' e).trans (le_max_left _ _))
      (he'.trans (le_max_right _ _))).trans_lt (half_lt_self hε)
  simpa only [sub_zero,sub_sub_cancel] using (hr f hf).sub hd

theorem MeanLaw.regular [l.NeBot] (h : MeanLaw l R Ω a) (hl : l ≤ atTop)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hJ : 0 ≤ J) (hR : ∀ᶠ n in l, Compares (R n) J)
    (ha : Activity μ Ω a L l m (labels R)) :
    RegularLabels e₂ μ Ω a l m A (labels R) := by
  intro q u hq _ hr hm
  obtain ⟨B,hb⟩ := hq.sup
  obtain ⟨E,he⟩ := hq.energy
  obtain ⟨C,hC,hc⟩ := gradient_estimate ho hk hu
  obtain ⟨V,hv,_⟩ := h.gradient (q := q) (N := id) hl ho hk hC hc hJ hR ha
    tendsto_id hb he hr hm
  exact ⟨V,hv⟩

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Finite spatial approximations for bounded marked labels. Only the
sum needs energy and amplitude bounds uniform in the accuracy. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves

variable {W : ∀ n, ASM n}
local notation "V" => fun n => Board (sites n) (W n)
local notation "E" => fun n => Edge (V n)
local notation "R₄" => fun n => Board.rank (sites n) (W n)

def lowLift (R : ∀ n, Rank (V n)) {I : Type} [Fintype I] (g : I → Plane → ℝ)
    (H : I → ∀ n, V n → ℝ) (n : ℕ) (e : E n) : ℝ :=
  sampled (R n) (∑ i, H i n e.lo • g i) e

def ApproxLaw (l : Filter ℕ) (R : ∀ n, Rank (V n)) (Ω : Set Plane) : Prop :=
  ∀ χ, Effective.Test Ω χ → (∀ z, χ z ∈ Set.Icc (0:ℝ) 1) →
  ∀ B : ℝ, 0 ≤ B → ∀ q : ∀ n, E n → ℝ, (∀ᶠ n in l, ∀ e, |q n e| ≤ B) →
    (∀ᶠ n in l, pair (scaledMass (R n)) (q n) (operator (R n) (q n)) ≤ B) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (I : Type) (_ : Fintype I) (g : I → Plane → ℝ) (H : I → ∀ n, V n → ℝ),
        (∀ i, Effective.Test Ω (g i)) ∧
        (∀ i, ∃ D : ℝ, ∀ᶠ n in l, (∀ x, |H i n x| ≤ D) ∧
          pair (fun _ => scale W n) (H i n) ((R₄ n).graph.A (diffusive n) (H i n)) ≤ D) ∧
        ∀ᶠ n in l, let Y := lowLift R g H n
          (∀ e, |Y e| ≤ C) ∧ pair (scaledMass (R n)) Y (operator (R n) Y) ≤ C ∧
          (∑ e, scaledMass (R n) e * |labels R χ n e * q n e - Y e|) ≤ ε

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! The mean reading of a smoothed spatial label converges to the
test as time decreases. Its energy converges to the physical form. -/

open ASM.Paper.Surface Finset Filter Metric MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Descend
open Moves Edge Effective

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {C J L δ : ℝ} {Ω : Set Plane} {f g a : Plane → ℝ}

local notation "e₂" => Basis.finTwoProd ℝ
local notation "m" => fun n => scaledMass (R n)
local notation "A" => fun n => operator (R n)
local notation "μ" => volume.restrict Ω
local notation "l" => (U : Filter ℕ)

private theorem smooth_read
    (ht : ∀ᶠ n in l, Links (m n) (A n) (scaledLink (R n)) (scaledKill (R n)))
    (ha : Activity μ Ω a L l m (labels R)) (hf : Effective.Test Ω f)
    (hb : LabelBound l m A (labels R f)) (hg : Effective.Test Ω g) :
    Tendsto (fun p : ℝ × ℕ => pair (m p.2) (smoothed A (labels R f) p) (labels R g p.2))
      (shortTime l) (𝓝 (∫ x in Ω, g x * a x * f x)) := by
  obtain ⟨B,hB⟩ := ha.mass hg
  have hs := hb.close ht
  unfold MassClose at hs
  have hx := hs.mul_const B
  rw [zero_mul] at hx
  have h₁ : Tendsto (fun p : ℝ × ℕ => pair (m p.2) (smoothed A (labels R f) p)
      (labels R g p.2) - pair (m p.2) (labels R f p.2) (labels R g p.2))
      (shortTime l) (𝓝 0) := by
    apply zero_of_sq_le hx
    filter_upwards [shortTime.size.eventually ht,shortTime.size.eventually hB] with p hp hB'
    rw [← pair_sub_left]
    exact (pair_sq_le (fun z => (hp.mass_pos z).le) _ _).trans
      (mul_le_mul_of_nonneg_left hB' (hp.reversible.sq_nonneg _))
  simpa only [zero_add,Function.comp_apply,sub_add_cancel] using h₁.add ((ha.law f g hf hg).comp shortTime.size)

theorem MeanLaw.smooth_cost (h : MeanLaw l R Ω a) (hl : l ≤ atTop)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hu : closure Ω ⊆ liquid)
    (hC : 0 ≤ C) (hc : GradientBound Ω C) (hJ : 0 ≤ J) (hR : ∀ᶠ n in l, Compares (R n) J)
    (ha : Activity μ Ω a L l m (labels R)) (hδ : ∀ᶠ n in l, Bulk (R n) δ)
    (hf : Effective.Test Ω f) (i : Fin 2) :
    (∫ z in Ω, Effective.grad e₂ f z i ^ 2) ≤
      (2^27 * (J*(physicalForm U R f f + 1)) + 1)*C := by
  have : (shortTime l).NeBot := Network.shortTime_neBot
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have hreg (z) (hz : z ∈ Ω) := SmoothGrid.liquid_regular (hu (subset_closure hz))
  have ht : ∀ᶠ n in l, Links (m n) (A n) (scaledLink (R n)) (scaledKill (R n)) :=
    (hδ.and ((eventually_gt_atTop 0).filter_mono hl)).mono fun _ hn => hn.1.links hn.2
  have hb := label_bound hl hδ hreg hf
  obtain ⟨B,hb'⟩ := (hb.smooth ht).sup
  have he := (label_both hl hδ hreg hf hf).eventually_lt_const (lt_add_one _)
  obtain ⟨V,hv,hi⟩ := h.gradient (N := Prod.snd) (q := smoothed A (labels R f))
    hl ho hk hC hc hJ hR ha shortTime.size hb' (he.mono fun _ hp => hp.le)
    (fun g hg => smooth_read ht ha hf hb hg) (u := f) hf.mem
  have hh := hv.unique (hf.sobolev e₂) ho EventuallyEq.rfl i
  refine (integral_congr_ae ?_).trans_le (hi i)
  filter_upwards [hh,ae_restrict_mem ho.measurableSet] with z hz hz'
  rw [hz hz']

end AlternatingHeight.Heat.Descend
