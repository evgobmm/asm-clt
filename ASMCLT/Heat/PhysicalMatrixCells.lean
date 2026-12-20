module

public import ASMCLT.Heat.SpatialBoard

@[expose] public section

noncomputable section
/-! Orient the distance sum at an endpoint in the chosen set. The
cost of changing the endpoint at which the field is read is bounded
by the original marked energy. -/

open Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Links

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
    {c : E → E → ℝ} {k : E → ℝ}

def restricted (U : E → Prop) (d : E → E → ℝ) (x y : E) :=
  if U x ∨ U y then d x y else 0

def localJump (c d : E → E → ℝ) (U : E → Prop) (q : E → ℝ) (x y : E) :=
  if U x then c x y * (q x ^ 2 * d x y) else 0

variable (h : Links μ K c k)
include h

private theorem reorient (U : E → Prop) (d : E → E → ℝ) (q : E → ℝ)
    (hs : ∀ x y, d x y = d y x) (hd : ∀ x y, d x y ∈ Set.Icc (0:ℝ) 1) (x y : E) :
    c x y * (q x ^ 2 * restricted U d x y) ≤
    localJump c d U q x y + 2*localJump c d U q y x +
      2*(c x y * ((q x-q y)*(q x-q y))) := by
  have hn (x y : E) : 0 ≤ localJump c d U q x y := by
    unfold localJump
    split
    · exact mul_nonneg (h.nonneg _ _) (mul_nonneg (sq_nonneg _) (hd _ _).1)
    exact le_rfl
  have ht := mul_nonneg (h.nonneg x y) (mul_self_nonneg (q x-q y))
  by_cases hx : U x
  · have he : c x y * (q x ^ 2 * restricted U d x y) = localJump c d U q x y := by
      simp [restricted,localJump,hx]
    rw [he]
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hn y x))).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) ht))
  by_cases hy : U y
  · simp only [restricted,hy,or_true,ite_true,localJump,hx,ite_false,h.symm y x,hs y x]
    have h₁ := mul_le_mul_of_nonneg_right
      (show q x ^ 2 ≤ 2*q y ^ 2 + 2*(q x-q y)^2 by nlinarith [sq_nonneg (q x-2*q y)])
      (hd x y).1
    have h₂ := mul_le_mul_of_nonneg_left (hd x y).2 (sq_nonneg (q x-q y))
    linarith only [mul_le_mul_of_nonneg_left h₁ (h.nonneg x y),
      mul_le_mul_of_nonneg_left h₂ (h.nonneg x y)]
  simp only [restricted,hx,hy,or_self,ite_false,mul_zero]
  exact add_nonneg (add_nonneg (hn _ _) (mul_nonneg (by norm_num) (hn _ _)))
    (mul_nonneg (by norm_num) ht)

theorem spread_restrict (U : E → Prop) (d : E → E → ℝ) (q : E → ℝ)
    (hs : ∀ x y, d x y = d y x) (hd : ∀ x y, d x y ∈ Set.Icc (0:ℝ) 1) :
    spread c (restricted U d) q ≤
      3/2 * (∑ x, ∑ y, localJump c d U q x y) + 2 * pair μ q (K q) := by
  have ht := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => h.reorient U d q hs hd x y
  have he : (∑ x, ∑ y, localJump c d U q y x) = ∑ x, ∑ y, localJump c d U q x y :=
    sum_comm
  simp only [sum_add_distrib,← mul_sum,he] at ht
  rw [spread,h.form]
  linarith only [ht,show 0 ≤ ∑ x, k x * (q x * q x) from
    sum_nonneg (fun x _ => mul_nonneg (h.kill x) (mul_self_nonneg _))]

end AlternatingHeight.Heat.Links

end

noncomputable section
/-! Squared distance between mark locations. A positive link moves
the anchor by at most the square of the local run budget in lattice
units. Parallel copies contribute exactly zero. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves MarkComponent

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {e f : Edge (Board S W)}
  {R : Rank (Board S W)}
local notation "Mark" => Edge (Board S W)

def jumpSq (U : Set Plane) (e f : Mark) :=
  if e.sitePoint ∈ U ∨ f.sitePoint ∈ U then dist e.sitePoint f.sitePoint ^ 2 else 0

theorem site_dist (hn : 0 < n) (e f : Mark) :
    dist e.sitePoint f.sitePoint ^ 2 ∈ Set.Icc (0:ℝ) 1 := by
  have he := Moves.interior.mp (e.support_site e.anchor_mem)
  have hf := Moves.interior.mp (f.support_site f.anchor_mem)
  have hb : f.anchor ∈ Sweep.square e.anchor n := by
    rw [Sweep.mem_square]
    simp only [abs_le]
    omega
  have h : dist e.sitePoint f.sitePoint ≤ 1 :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact mesh_range hn hb)
      (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  exact ⟨sq_nonneg _,pow_le_one₀ dist_nonneg h⟩

theorem LocalRule.link_jump (h : LocalRule R) (hn : 0 < n) (ha : 0 < A) (e f : Mark) :
    R.graph.link R.z R.coeff e f * dist e.sitePoint f.sitePoint ^ 2 ≤
      (if f.support = e.support then (0:ℝ) else R.graph.link R.z R.coeff e f) *
      ((budget A e.lo.val e.anchor:ℝ)^4 / (n:ℝ)^2) := by
  split
  · next he => rw [sitePoint_eq he,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
  rcases (R.link_nonneg e f).eq_or_lt with h₀|hl
  · rw [← h₀,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2),← mul_pow]
  have hb := h.link_range_side ha e.anchor_mem (Or.inl rfl) hl f.anchor_mem
  have ht := mesh_range hn hb
  rw [Nat.cast_pow] at ht
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans_eq (pow_mul _ 2 2).symm

def marksCost (U : Set Plane) (A : ℕ) (q : Mark → ℝ) (e : Mark) :=
  if e.sitePoint ∈ U then (budget A e.lo.val e.anchor:ℝ)^40 * q e^2 else 0

def meshRegion (n : ℕ) (U : Set Plane) := (sites n).filter fun p => meshPoint n p ∈ U

private def charge (A : ℕ) (q : Mark → ℝ) (e : Mark) (p : Lattice) (x : Board S W) :=
  if e ∈ through x p then (budget A x.val p:ℝ)^40 * q e ^ 2 else 0

private theorem charge_nonneg (A : ℕ) (q : Mark → ℝ) (e : Mark) (p : Lattice) (x : Board S W) :
    0 ≤ charge A q e p x := by unfold charge; split <;> positivity

private theorem at_anchor (U : Set Plane) (A : ℕ) (q : Mark → ℝ) (e : Mark) :
    marksCost U A q e ≤
      ∑ p ∈ meshRegion n U, ∑ x : Board S W, charge A q e p x := by
  unfold marksCost
  split
  · next hu =>
    have ha : e.anchor ∈ meshRegion n U := mem_filter.mpr ⟨e.support_site e.anchor_mem,hu⟩
    have hb := single_le_sum (s := meshRegion n U)
      (f := fun p => ∑ x, charge A q e p x)
      (fun _ _ => sum_nonneg fun _ _ => charge_nonneg ..) ha
    have hc := single_le_sum (s := univ) (f := charge A q e e.anchor)
      (fun _ _ => charge_nonneg ..) (mem_univ e.lo)
    refine le_trans ?_ (hc.trans hb)
    rw [charge,ite_eq_left (mem_through.mpr ⟨Or.inl rfl,e.anchor_mem⟩)]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nonneg ..

theorem sum_marksCost (U : Set Plane) (A : ℕ) (q : Mark → ℝ) :
    ∑ e, marksCost U A q e ≤
      ∑ p ∈ meshRegion n U, ∑ x : Board S W, weighted q A 40 x p := by
  apply (sum_le_sum (s := univ) fun e _ => at_anchor U A q e).trans_eq
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [charge,← sum_filter,weighted,atSite,mul_sum,filter_mem_eq_inter,univ_inter]

theorem avg_marksCost (U : Set Plane) (A : ℕ) (q : Mark → ℝ) :
    (Fintype.card (Board S W):ℝ)⁻¹ * ∑ e, marksCost U A q e ≤
      ∑ p ∈ meshRegion n U, 𝔼 x : Board S W, weighted q A 40 x p := by
  refine (mul_le_mul_of_nonneg_left (sum_marksCost U A q) (by positivity)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by rw [expect_eq_sum_div_card,card_univ,div_eq_inv_mul]

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Physical spreading costs, with both the board counting factor and
the diffusive scaling retained explicitly. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Network MarkComponent

variable {n A : ℕ} {S : Finset Lattice} {W : ASM n} {c : ℝ}
  {R : Rank (Board S W)}
local notation "Mark" => Edge (Board S W)

def Nonparallel (R : Rank (Board S W)) (A : ℕ) :=
  ∀ e : Mark, ∑ f : Mark, (if f.support = e.support then (0:ℝ) else
    R.graph.link R.z R.coeff e f) ≤ 512 * (budget A e.lo.val e.anchor:ℝ)^36

theorem LocalRule.jump_sum (h : LocalRule R) (hn : 0 < n) (ha : 0 < A)
    (hm : Nonparallel R A) (e : Mark) :
    ∑ f, R.graph.link R.z R.coeff e f * dist e.sitePoint f.sitePoint ^ 2 ≤
      512 * (budget A e.lo.val e.anchor:ℝ)^40 / (n:ℝ)^2 := by
  refine (sum_le_sum (fun f _ => h.link_jump hn ha e f)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (hm e) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, mul_assoc,← pow_add]

private theorem factor_local (R : Rank (Board S W)) (U : Set Plane) (q : Mark → ℝ)
    (c : ℝ) (e f : Mark) (he : e.sitePoint ∈ U) :
    Links.localJump (c • R.graph.link R.z R.coeff)
      (fun a b => dist a.sitePoint b.sitePoint ^ 2) (fun a => a.sitePoint ∈ U) q e f =
      (c * q e ^ 2) * (R.graph.link R.z R.coeff e f * dist e.sitePoint f.sitePoint ^ 2) := by
  simp only [Links.localJump,ite_eq_left he,Pi.smul_apply,smul_eq_mul]
  ring

theorem LocalRule.sum_local (h : LocalRule R) (hn : 0 < n) (ha : 0 < A)
    (hm : Nonparallel R A) (hc : 0 ≤ c) (U : Set Plane) (q : Mark → ℝ) :
    (∑ e, ∑ f, Links.localJump (c • R.graph.link R.z R.coeff)
      (fun a b => dist a.sitePoint b.sitePoint ^ 2) (fun a => a.sitePoint ∈ U) q e f) ≤
      512 * (c * ∑ e, marksCost U A q e) / (n:ℝ)^2 := by
  rw [mul_sum,mul_sum,Finset.sum_div]
  refine sum_le_sum fun e _ => ?_
  by_cases he : e.sitePoint ∈ U
  · simp only [factor_local R U q c e _ he,← mul_sum,marksCost,ite_eq_left he]
    exact (mul_le_mul_of_nonneg_left (h.jump_sum hn ha hm e) (by positivity)).trans_eq (by ring)
  simp [Links.localJump,marksCost,he]

theorem LocalRule.spread_le (h : LocalRule R) (hn : 0 < n) (ha : 0 < A)
    (hm : Nonparallel R A) (hk : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e)
    (U : Set Plane) (q : Mark → ℝ) :
    Links.spread ((Fintype.card (Board S W):ℝ)⁻¹ • R.graph.link R.z R.coeff)
        (jumpSq U) q ≤
      768 * ((∑ p ∈ meshRegion n U, 𝔼 x : Board S W, weighted q A 40 x p)/(n:ℝ)^2) +
      2 * ((Fintype.card (Board S W):ℝ)⁻¹ * R.graph.form R.z R.coeff q) := by
  let c := (Fintype.card (Board S W):ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < (n:ℝ)^2 := by positivity
  have hl := R.graph.scaled_links R.z R.coeff hb hc R.M_nonpos hk
  have h₁ := hl.spread_restrict (fun e => e.sitePoint ∈ U)
    (fun e f => dist e.sitePoint f.sitePoint ^ 2) q
    (fun a b => by rw [dist_comm]) (site_dist hn)
  rw [R.graph.scaled_form _ _ hb] at h₁
  refine h₁.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (h.sum_local hn ha hm hc.le U q) (by norm_num)).trans ?_
  exact le_trans (le_of_eq (by unfold c; ring)) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (avg_marksCost U A q) hb.le) (by norm_num : (0:ℝ) ≤ 768))

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! An energy and mass bound on the input controls the spreading
cost of every clipped reading with the same constant. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Edge
open Network MarkComponent Moves

variable {n : ℕ} {W : ASM n}
local notation "V" => Board (sites n) W
local notation "R" => Board.rank (sites n) W
local notation "c" => (Fintype.card V : ℝ)⁻¹
local notation "b" => (n : ℝ)^2

theorem spread_clipped {D P F T : ℝ} {A : ℕ} {U : Set Plane} (hn : 0 < n)
    (ha : 0 < A) (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hw : ∀ v : Edge V → ℝ, (∀ e, |v e| ≤ T) →
      (∑ p ∈ meshRegion n U, 𝔼 x : V, weighted v A 40 x p) / b ≤
        D * (pair ((R).graph.markWeight b c) v v + c * (R).graph.form (R).z (R).coeff v + 1))
    (q : Edge V → ℝ) (hp : pair ((R).graph.markWeight b c) q q ≤ P)
    (hf : pair ((R).graph.markWeight b c) q ((R).graph.K (R).z (R).coeff b q) ≤ F) :
    Links.spread (c • (R).graph.link (R).z (R).coeff) (jumpSq U) (clip T ∘ q) ≤
      768*(D*(P+F+1)) + 2*F := by
  have hk := Board.kappa_nonneg (R).z (R).coeff (R).curl
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hl := (R).graph.scaled_links (R).z (R).coeff hb hc (R).M_nonpos hk
  have hq := (clip_l2 (fun e => (hl.mass_pos e).le) ht q).trans hp
  have he := (hl.clip_energy ht q).trans hf
  rw [(R).graph.scaled_form _ _ hb] at he
  have hR : LocalRule R := four_rule (Finset.Subset.refl _)
  refine (hR.spread_le hn ha (fun e => hR.link_mass ha e.anchor_mem) hk U _).trans ?_
  apply add_le_add _ (mul_le_mul_of_nonneg_left he (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hw (clip T ∘ q) (fun e => clip_bound ht (q e))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hq he) le_rfl) hd)

end AlternatingHeight.Heat.Edge

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Descend
open Moves Sweep

section
/-! Directional energy of the singleton labels, summed over any set of
sites admitting a fixed buffer in the liquid. -/

variable {n D A r : ℕ} {W : ASM n} {T : Finset Lattice} {B : ℝ} {d : Lattice}

theorem finite_energy (W : ASM n) {u : Edge (Board (sites n) W) → ℝ}
    (hd : UnitDir d) (hB : 0 ≤ B) (hu : ∀ e, |u e| ≤ B)
    (hT : T ⊆ sites n)
    (h : ∀ p ∈ T, Sweep.square p (r+1) ⊆ sites n) :
    let R := Board.rank (sites n) W
    (∑ p ∈ T, 𝔼 x, expense u p (p+d) (r+1) x) ≤
      2^27 * (Edge.normalizer (sites n) W * R.graph.form R.z R.coeff u) +
      (n:ℝ)^2 * (4*B^2 / penalty (r+1)) := by
  intro R
  have hk : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e := Board.kappa_nonneg _ _ R.curl
  have hs : (∑ p ∈ T, (baseCharge R u (p+d) + baseCharge R u p)) ≤
      4 * R.graph.form R.z R.coeff u := by
    have he : ∑ p ∈ T, baseCharge R u (p+d) =
        ∑ q ∈ T.image (fun p => p+d), baseCharge R u q :=
      (sum_image (fun _ _ _ _ he => add_right_cancel he)).symm
    rw [sum_add_distrib,he]
    exact (add_le_add (total_charge R u hk _) (total_charge R u hk _)).trans_eq (by ring)
  let Z : ℝ := Fintype.card (Board (sites n) W)
  have hz : 0 < Z := by unfold Z; positivity
  let err := 4*B^2 / penalty (r+1)
  have he : 0 ≤ err := div_nonneg (by positivity) (penalty_pos _).le
  have hm (p : Lattice) (hp : p ∈ T) :
      (𝔼 x, expense u p (p+d) (r+1) x) ≤
        2^25 * Z⁻¹ * (baseCharge R u (p+d) + baseCharge R u p) + err := by
    have ha : Sweep.square p r ⊆ sites n := by
      apply Subset.trans _ (h p hp)
      intro a hv
      rw [Sweep.mem_square] at hv ⊢
      omega
    have hb : Sweep.square (p+d) r ⊆ sites n := by
      apply Subset.trans _ (h p hp)
      intro a hv
      rw [Sweep.mem_square] at hv ⊢
      rcases hd with rfl|rfl|rfl|rfl <;>
        simp only [ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,abs_eq_max_neg]
          at hv ⊢ <;> omega
    have hc := expense_total R u ha ha hb hb (by simpa using hd) hB hu
    rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ hz]
    exact hc.trans_eq (by unfold err Z; field_simp)
  apply (sum_le_sum hm).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hc : (#T:ℝ) ≤ (n:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card hT)).trans (Outer.card_sites_le n)
  exact add_le_add ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (by unfold Z Edge.normalizer; ring)) (mul_le_mul_of_nonneg_right hc he)

theorem cheap (hA : 0 < A) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * (4*B^2 / penalty (n/A)) ≤ 1 := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ) < 2^24 by norm_num)).mul_const ((2*(A:ℝ))^2 * (4*B^2))
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const one_pos)
  filter_upwards [eventually_ge_atTop ((k+1)*A)] with n hn
  have hd : k+1 ≤ n/A := (Nat.le_div_iff_mul_le hA).mpr hn
  have h : n < (n/A+1)*A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  have h' : n ≤ n/A * (2*A) := by
    refine h.le.trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply le_trans (b := ((↑(n/A):ℝ) * (2*A))^2 * (4*B^2 / penalty (n/A)))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (by exact_mod_cast h') _) (div_nonneg (by positivity) (penalty_pos _).le)
  refine le_trans (le_of_eq ?_) (hk (n/A) (by omega)).le
  simp only [penalty,pow_mul]
  ring

theorem gradient {K : Set Plane} (hk : IsCompact K) (hu : ∀ z ∈ K, SmoothGrid.Regular z) :
    ∃ A : ℕ, 0 < A ∧ ∀ D ≥ A, ∀ B : ℝ, 0 ≤ B → ∀ᶠ n : ℕ in atTop,
      ∀ (W : ASM n) (u : Edge (Board (sites n) W) → ℝ), (∀ e, |u e| ≤ B) →
        ∀ d, UnitDir d →
        let R := Board.rank (sites n) W
        (∑ p ∈ Edge.meshRegion n K, 𝔼 x, expense u p (p+d) (n/D) x) ≤
          2^27 * (Edge.normalizer (sites n) W * R.graph.form R.z R.coeff u) + 1 := by
  obtain ⟨A,_,_,ha,_,_,h⟩ := (IsCompact_runs hk hu).interior hk
    (fun z hz => (hu z hz).1)
  refine ⟨A,ha,?_⟩
  intro D hD B hB
  have hd := ha.trans_le hD
  filter_upwards [h,cheap hd B,eventually_ge_atTop D] with n hn he hn'
  intro W u hb d hdir
  have ht (p) (hp : p ∈ Edge.meshRegion n K) :
      Sweep.square p (n/D) ⊆ sites n :=
    (SmoothGrid.smaller_square (Nat.div_le_div_left hD ha)).trans
      (hn p (mem_filter.mp hp).2).1
  have hq : 0 < n/D := Nat.div_pos hn' hd
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [hr] at ht he ⊢
  exact (finite_energy W hdir hB hb (filter_subset _ _) ht).trans (add_le_add le_rfl he)
end

section
/-! A bound on mean variation, followed by a deterministic comparison
of a field to nearby translates. -/

variable {n r D : ℕ} {p q d : Lattice} {W : ASM n} {T U : Finset Lattice}
    {B C : ℝ}

def variation (u : Edge (Board (sites n) W) → ℝ) (p q : Lattice) :=
  𝔼 x, |label u x p - label u x q|

theorem var_nonneg (u : Edge (Board (sites n) W) → ℝ) (p q : Lattice) :
    0 ≤ variation u p q := expect_nonneg fun _ _ => abs_nonneg _

theorem var_triangle (u : Edge (Board (sites n) W) → ℝ) (p q a : Lattice) :
    variation u p a ≤ variation u p q + variation u q a := by
  unfold variation
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => abs_sub_le ..

theorem var_step (u : Edge (Board (sites n) W) → ℝ) (p q : Lattice) (D : ℕ) :
    2*(n:ℝ)*variation u p q ≤ (n:ℝ)^2 * (𝔼 x, expense u p q D x) +
      𝔼 x : Board (sites n) W, costWeight D x.val p q := by
  rw [variation,mul_expect,mul_expect,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  have h := weight_pos D x.val p q
  rw [expense,← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ h,abs_sub_comm]
  nlinarith only [sq_nonneg ((n:ℝ)*|label u x q-label u x p| - costWeight D x.val p q),
    congrArg ((n:ℝ)^2 * ·) (sq_abs (label u x q-label u x p))]

theorem variation_le (hn : 0 < n) (hT : T ⊆ sites n)
    (u : Edge (Board (sites n) W) → ℝ)
    (hC : 0 ≤ C) (hw : ∀ p ∈ T, (𝔼 x : Board (sites n) W, costWeight D x.val p (p+d)) ≤ C)
    (he : (∑ p ∈ T, 𝔼 x, expense u p (p+d) D x) ≤ B) :
    ∑ p ∈ T, variation u p (p+d) ≤ ((B+C)/2)*n := by
  have h := sum_le_sum (s := T) fun p _ => var_step u p (p+d) D
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  have h' := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul] at h'
  have hc := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hT)).trans (Outer.card_sites_le n)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by positivity)
  exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (h'.trans (mul_le_mul_of_nonneg_right hc hC)))).trans_eq (by ring)

private theorem step_back (hd : d ∈ Sweep.square 0 r) (he : d ≠ 0) :
    ∃ a e, a ∈ Sweep.square 0 r ∧ UnitDir e ∧ d = a+e ∧ tax d 0 = tax a 0 + 1 := by
  simp only [Sweep.mem_square,abs_eq_max_neg,Prod.fst_zero,Prod.snd_zero] at hd
  have h : 0 < d.1 ∨ d.1 < 0 ∨ 0 < d.2 ∨ d.2 < 0 := by
    rw [Ne,Prod.ext_iff] at he
    simp only [Prod.fst_zero,Prod.snd_zero] at he
    omega
  rcases h with h|h|h|h
  · refine ⟨d-ex,ex,?_,.inl rfl,(sub_add_cancel ..).symm,?_⟩ <;>
      simp [Sweep.mem_square,tax,ex,abs_eq_max_neg] <;> omega
  · refine ⟨d-(-ex),-ex,?_,.inr (.inr (.inl rfl)),(sub_add_cancel ..).symm,?_⟩ <;>
      simp [Sweep.mem_square,tax,ex,abs_eq_max_neg] <;> omega
  · refine ⟨d-ey,ey,?_,.inr (.inl rfl),(sub_add_cancel ..).symm,?_⟩ <;>
      simp [Sweep.mem_square,tax,ey,abs_eq_max_neg] <;> omega
  · refine ⟨d-(-ey),-ey,?_,.inr (.inr (.inr rfl)),(sub_add_cancel ..).symm,?_⟩ <;>
      simp [Sweep.mem_square,tax,ey,abs_eq_max_neg] <;> omega

theorem var_translate (u : Edge (Board (sites n) W) → ℝ)
    (h : ∀ e, UnitDir e → ∑ p ∈ U, variation u p (p+e) ≤ C)
    (ht : ∀ p ∈ T, Sweep.square p r ⊆ U) (hd : d ∈ Sweep.square 0 r) :
    ∑ p ∈ T, variation u p (p+d) ≤ (tax d 0:ℝ) * C := by
  induction d using (measure (fun z : Lattice => (tax z 0).toNat)).wf.induction with
  | h d ih =>
  by_cases he : d = 0
  · simp [he,variation,tax]
  obtain ⟨a,e,ha,he',rfl,hh⟩ := step_back hd he
  have hu : T.image (·+a) ⊆ U := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact ht b hb (by simpa [Sweep.mem_square] using ha)
  have hv := sum_le_sum_of_subset_of_nonneg (f := fun b => variation u b (b+e))
    hu (fun _ _ _ => var_nonneg ..)
  rw [sum_image (fun _ _ _ _ h => add_right_cancel h)] at hv
  simp only [← add_assoc]
  apply (sum_le_sum (fun p _ => var_triangle u p (p+a) (p+a+e))).trans
  rw [sum_add_distrib,hh,Int.cast_add,Int.cast_one,add_mul,one_mul]
  refine add_le_add (ih a ?_ ha) (hv.trans (h e he'))
  change (tax a 0).toNat < (tax (a+e) 0).toNat
  have := tax_nonneg a 0
  omega

theorem var_pairs (u : Edge (Board (sites n) W) → ℝ) (hC : 0 ≤ C)
    (h : ∀ e, UnitDir e → ∑ p ∈ U, variation u p (p+e) ≤ C)
    (ht : ∀ p ∈ T, Sweep.square p r ⊆ U) :
    ∑ p ∈ T, ∑ q ∈ Sweep.square p r, variation u p q ≤
      (2*(r:ℝ)+1)^2 * (2*r*C) := by
  have he (p : Lattice) : Sweep.square p r = (Sweep.square 0 r).image (p+·) := by
    ext q
    rw [mem_image]
    constructor
    · exact fun hq => ⟨q-p,by simpa [Sweep.mem_square] using hq,add_sub_cancel ..⟩
    · rintro ⟨a,ha,rfl⟩
      simpa [Sweep.mem_square] using ha
  have eq (p : Lattice) : (∑ q ∈ Sweep.square p r, variation u p q) =
      ∑ a ∈ Sweep.square 0 r, variation u p (p+a) := by
    rw [he,sum_image (fun _ _ _ _ h => add_left_cancel h)]
  simp_rw [eq]
  rw [sum_comm]
  apply le_trans (b := ∑ _ ∈ Sweep.square 0 r, (2*(r:ℝ)*C))
  · refine sum_le_sum fun a ha => (var_translate u h ht ha).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast tax_center ha) hC
  rw [sum_const,nsmul_eq_mul,Triangle.card_square]
  push_cast
  rfl
end

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! A regular grid restricted to a compact neighborhood of the region
being tested. -/

open ASM.Paper.Surface Finset Metric Module MeasureTheory
open scoped Classical

namespace AlternatingHeight.Heat.SquareHats
open Moves

abbrev Grid (N : ℕ) (K : Set Plane) := ↥(Edge.meshRegion N K)
abbrev step (N : ℕ) := 1 / (N:ℝ)
variable {N : ℕ} {K : Set Plane}

def node (i : Grid N K) := meshPoint N i.val

def neighbors (N : ℕ) (K : Set Plane) :=
  univ.filter fun ij : Grid N K × Grid N K => ij.2.val ∈ Sweep.square ij.1.val 4

def coord (i : Grid N K) (j : Fin 2) : ℝ := if j = 0 then i.val.1 else i.val.2

theorem site (i : Grid N K) : i.val ∈ sites N := (mem_filter.mp i.property).1

theorem node_mem (i : Grid N K) : node i ∈ K := (mem_filter.mp i.property).2

theorem grid_pos (i : Grid N K) : 0 < N := by
  have := Moves.interior.mp (site i)
  omega

theorem mem_neighbors (i j : Grid N K) :
    (i,j) ∈ neighbors N K ↔ j.val ∈ Sweep.square i.val 4 := by simp [neighbors]

theorem close {i j : Grid N K} (h : (i,j) ∈ neighbors N K) :
    dist (node i) (node j) ≤ 4 * step N := by
  have hn := grid_pos i
  rw [step,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast Edge.mesh_range hn ((mem_neighbors i j).mp h)

theorem apart {i j : Grid N K} (h : (i,j) ∉ neighbors N K) :
    4 * step N < dist (node i) (node j) := by
  have hn := grid_pos i
  by_contra! hd
  apply h
  rw [mem_neighbors,Sweep.mem_square]
  rw [node,node,dist_comm,Prod.dist_eq,step,← mul_div_assoc,mul_one] at hd
  simp only [meshPoint,Real.dist_eq,← sub_div,abs_div,Nat.abs_cast,max_le_iff,
    div_le_div_iff_of_pos_right (by positivity : 0 < (N:ℝ))] at hd
  exact_mod_cast hd

theorem degree (i : Grid N K) : (#{j | (i,j) ∈ neighbors N K}:ℝ) ≤ 81 := by
  have hs : #{j | (i,j) ∈ neighbors N K} ≤ #(Sweep.square i.val 4) :=
    card_le_card_of_injOn Subtype.val (fun _ hj => (mem_neighbors _ _).mp (mem_filter.mp hj).2)
      Subtype.val_injective.injOn
  rw [Triangle.card_square] at hs
  exact_mod_cast hs

theorem degree_coord (i : Grid N K) :
    (#{j | (i,j) ∈ neighbors N K}:ℝ) ≤ 81 ∧
    ∀ j, (i,j) ∈ neighbors N K → ∀ a, |coord i a - coord j a| ≤ 81 := by
  refine ⟨degree i,?_⟩
  intro j hj a
  have hd := Sweep.mem_square.mp ((mem_neighbors _ _).mp hj)
  have hx : |(j.val.1:ℝ) - i.val.1| ≤ 4 ∧ |(j.val.2:ℝ) - i.val.2| ≤ 4 := by
    exact_mod_cast hd
  rw [abs_sub_comm]
  unfold coord
  split <;> linarith

theorem grid_sites (hN : 0 < N) (K : Set Plane) :
    Effective.Sites (Basis.finTwoProd ℝ) (node (N := N) (K := K)) coord
      (neighbors N K) (step N) 81 := by
  refine ⟨by unfold step; positivity,?_,?_⟩
  · rintro ⟨i,j⟩ ht
    rw [← dist_eq_norm]
    exact (close ht).trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold step; positivity))
  rintro ⟨i,j⟩ _
  ext <;> simp [node,meshPoint,coord,step,Fin.sum_univ_two] <;> ring

end AlternatingHeight.Heat.SquareHats

end

noncomputable section
/-! The retained half-open squares have exactly equal area; the outer
boundary is irrelevant since every retained mesh point is interior. -/

open ASM.Paper.Surface Filter Finset Metric MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat.SquareHats
open Moves Embed

variable {N : ℕ} {K Ω : Set Plane} {ρ : ℝ}

def cell (i : Grid N K) := {x : Plane | locator N x = i.val}

def side (N : ℕ) (j : ℤ) := Set.Ico ((j:ℝ)/N) (((j:ℝ)+1)/N)

theorem cell_eq (i : Grid N K) : cell i = side N i.val.1 ×ˢ side N i.val.2 := by
  have hn := grid_pos i
  have h (x : ℝ) (j : ℤ) : ⌊N*x⌋ = j ↔ x ∈ side N j := by
    rw [Int.floor_eq_iff]
    simp only [side,Set.mem_Ico,div_le_iff₀ (by positivity : 0 < (N:ℝ)),
      lt_div_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm x]
  ext x
  exact Prod.ext_iff.trans (and_congr (h _ _) (h _ _))

theorem cell_subset (i : Grid N K) : cell i ⊆ AlternatingHeight.square := by
  have hn := grid_pos i
  have hi := Moves.interior.mp (site i)
  have hs (j : ℤ) (h₁ : 0 < j) (h₂ : j < N) : side N j ⊆ Set.Icc (0:ℝ) 1 := by
    intro x hx
    refine ⟨le_trans (by positivity : (0:ℝ) ≤ j/N) hx.1,hx.2.le.trans ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (show j+1 ≤ (N:ℤ) by omega)
  rw [cell_eq]
  exact Set.prod_mono (hs _ (by omega) (by omega)) (hs _ (by omega) (by omega))

def cells (N : ℕ) (K : Set Plane) :
    Effective.Cells (volume.restrict AlternatingHeight.square) (Grid N K) (step N^2) where
  cell := cell
  meas i := (measurable_locator N) (measurableSet_singleton i.val)
  sep i j h := Set.disjoint_left.mpr fun _ hi hj => h (Subtype.ext (Eq.trans (Eq.symm hi) hj))
  area i := by
    have hm (j : ℤ) : volume (side N j) = ENNReal.ofReal (step N) := by
      rw [side,Real.volume_Ico]
      congr 1
      unfold step
      ring
    rw [Measure.real,Measure.restrict_apply' compact_square.measurableSet,
      Set.inter_eq_self_of_subset_left (cell_subset i),cell_eq,Measure.volume_eq_prod,
      Measure.prod_prod,hm,hm,ENNReal.toReal_mul,ENNReal.toReal_ofReal
        (by unfold step; positivity),sq]

theorem step_limit : Tendsto step atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1

theorem grid_filled (hk : K ⊆ liquid) (hρ : 0 < ρ)
    (h : ∀ x ∈ Ω, ∀ y, dist y x ≤ ρ → y ∈ K) :
    ∀ᶠ N in atTop, Effective.Filled Ω (cells N K) node (81*step N) := by
  filter_upwards [eventually_gt_atTop 0,step_limit.eventually_lt_const hρ] with N hn hN
  have hh (x : Plane) : dist (meshPoint N (locator N x)) x ≤ step N := by
    have hi : (0:Lattice) ∈ Moves.box 1 := by simp [Moves.in_box]
    simpa only [add_zero,Nat.cast_one,step] using dist_locator hn one_pos hi x
  apply Eventually.of_forall
  intro x
  constructor
  · intro i hi
    change locator N x = i.val at hi
    rw [← dist_eq_norm,node,← hi]
    exact (hh x).trans (le_mul_of_one_le_left (by unfold step; positivity) (by norm_num))
  intro hx
  have h₁ := h x hx _ ((hh x).trans hN.le)
  exact ⟨⟨locator N x,mem_filter.mpr ⟨mesh_open_site hn (hk h₁).1,h₁⟩⟩,rfl⟩

theorem neighbor_weight (hn : 0 < N) (K : Set Plane) :
    step N^2 * (#(neighbors N K):ℝ) ≤ 81 := by
  have he : (#(neighbors N K) : ℝ) = ∑ i : Grid N K, (#{j | (i,j) ∈ neighbors N K} : ℝ) := by
    simp_rw [← sum_boole]
    simp only [← Fintype.sum_prod_type']
    simp
  have ht : (Fintype.card (Grid N K):ℝ) ≤ (N:ℝ)^2 := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (Outer.card_sites_le N)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => degree i)) (sq_nonneg _)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,step,div_pow,one_pow,one_div,inv_mul_le_iff₀
    (by positivity)]
  exact mul_le_mul_of_nonneg_right ht (by norm_num)

end AlternatingHeight.Heat.SquareHats
