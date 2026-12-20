module

public import ASMCLT.Heat.SparseCross
public import ASMCLT.Heat.SparseTailMarks

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Sparse

section
/-! Pure plateau conductances on the full edge set of a pinned board.
The forbidden directions have zero multiplicity. -/

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {ε : ℝ}
local notation "V" => Board S W
local notation "R" => Board.rank S W
local notation "ρ" => Reflection.id.allowed

def mult (x y : V) : ℝ := if Board.Admits ρ x y then 1 else 0

theorem mult_nonneg (x y : V) : 0 ≤ mult x y := by unfold mult; split <;> norm_num

theorem mult_arm {x y v w : V} (hl : y ≤ x ⊔ w) (hm : y ⊓ v ≤ x) :
    mult v w ≤ mult x y := by
  unfold mult
  split
  · next hu => rw [ite_eq_left (hu.arm hl hm)]
  split <;> norm_num

theorem mult_flat (e : Edge V) : mult e.lo e.hi = if FlatRule e then 1 else 0 := by
  obtain ⟨_,_,_,he⟩ := e.chain.straight
  unfold mult
  rw [he.admits,he.flat_iff]
  rfl

variable (S W) in
def rate : CrossRate V where
  val a b x y := mult a b * mult x y / ((R).dist a b * (R).dist x y)
  symm := by intro a b x y; rw [mul_comm,mul_comm ((R).dist a b)]
  pos := by
    intro a b x y h k
    exact div_nonneg (mul_nonneg (mult_nonneg ..) (mult_nonneg ..))
      (mul_pos ((R).dist_pos h.1) ((R).dist_pos k.1)).le
  arm := by
    intro a b x y v w h g k hl hm
    have hd := (R).dist_pos h.1
    exact div_le_div₀ (mul_nonneg (mult_nonneg ..) (mult_nonneg ..))
      (mul_le_mul_of_nonneg_left (mult_arm hl hm) (mult_nonneg ..))
      (mul_pos hd ((R).dist_pos g.1)) (mul_le_mul_of_nonneg_left
        ((R).dist_le g.1.le k.1.le hl hm) hd.le)

theorem weight (e f : Edge V) :
    (rate S W).weight R e f = mult e.lo e.hi * mult f.lo f.hi := by
  exact div_mul_cancel₀ _ (mul_pos ((R).graph.len_pos e) ((R).graph.len_pos f)).ne'

def coeff (i : Diagram V) : ℝ :=
  if i.w = i.x ∧ ¬Board.Admits ρ i.x i.y then 0 else (rate S W).cap i

private theorem across_direct {i : Diagram V} (hi : i.w = i.x) {e : Edge V}
    (he : Across i.x i.w i.y e) : e.lo = i.x ∧ e.hi = i.y := by
  rw [hi] at he
  exact he.resolve_left (fun h => e.lt.ne (h.1.trans h.2.symm))

variable (S W) in
theorem good : (rate S W).Good coeff := by
  constructor
  · intro i
    unfold coeff
    split
    · exact le_rfl
    exact (rate S W).cap_nonneg i
  · intro i
    unfold coeff
    split
    · exact (rate S W).cap_nonneg i
    exact le_rfl
  intro e f i hi hp
  have h : 0 < mult e.lo e.hi * mult f.lo f.hi := by
    rw [← weight]
    exact mul_pos hp (mul_pos ((R).graph.len_pos e) ((R).graph.len_pos f))
  unfold coeff
  split
  · next h₁ =>
    exfalso
    rcases hi with ⟨_,k⟩|⟨k,_⟩
    · obtain ⟨a,b⟩ := across_direct h₁.1 k
      rw [a,b,show mult i.x i.y = 0 from ite_eq_right h₁.2,mul_zero] at h
      exact absurd h (lt_irrefl _)
    obtain ⟨a,b⟩ := across_direct h₁.1 k
    rw [a,b,show mult i.x i.y = 0 from ite_eq_right h₁.2,zero_mul] at h
    exact absurd h (lt_irrefl _)
  exact le_rfl

def link (e f : Edge V) : ℝ := (rate S W).link R coeff e f

def loss (e : Edge V) : ℝ := mult e.lo e.hi *
  flatDrift (Reflection.id.lower e.lo e.hi) (Reflection.id.upper e.lo e.hi)

def form (q : Edge V → ℝ) : ℝ :=
  (∑ e, ∑ f, link e f * (q e - q f)^2) / 2 + ∑ e, loss e * q e ^ 2

theorem link_symm (e f : Edge V) : link e f = link f e := (rate S W).link_symm R coeff e f

theorem link_nonneg (e f : Edge V) : 0 ≤ link e f := (good S W).link_nonneg R e f

theorem loss_nonneg (e : Edge V) : 0 ≤ loss e := mul_nonneg (mult_nonneg ..)
  (flatDrift_nonneg (Reflection.id.lower_le_upper.mpr e.lt.le))
end

section
/-! Consecutive single-site rises at neighboring sites. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p d : Lattice}
  {e f : Edge (Board S W)}
local notation "V" => Board S W
local notation "R" => Board.rank S W

theorem successive_single (ha : e.hi = f.lo) (he : e.support = {p})
    (hf : f.support = {p+d}) (hd : UnitDir d) :
    StraightMark e.lo f.hi p d 2 := by
  have a := SpatialBoard.single_iff.mpr he
  have b := SpatialBoard.single_iff.mpr hf
  have hne : p+d ≠ p := by
    intro ht
    have hi : p + (1:ℕ) • d = p + (0:ℕ) • d := by simpa using ht
    exact Nat.one_ne_zero (hd.inj p hi)
  refine ⟨by decide,hd,?_,?_,?_⟩
  · intro k hk
    interval_cases k
    · simpa using a.site
    simpa using b.site
  · intro q hq
    have mem : q ∈ segment p d 2 ↔ q = p ∨ q = p+d := by
      simp [segment,show range 2 = {0,1} by decide]
    rw [b.change _ hq,← ha,a.change q hq]
    simp only [mem]
    split_ifs <;> grind
  intro k hk
  interval_cases k
  · simp
  simp only [one_smul,Nat.cast_one]
  have h₁ := signed_step e.lo.val p hd
  have h₂ := signed_step e.hi.val p hd
  have h₃ := a.change (p+d) (Moves.subset b.site)
  rw [ite_eq_right hne,add_zero] at h₃
  simp only [abs_eq_max_neg,signed,a.at_site,h₃] at h₁ h₂ ⊢
  omega
end

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! A convexity estimate for the score of the positive mixture.
Only the flat score needs a sharp second moment. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Sparse
open Moves Edge

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {δ : ℝ}
local notation "R₄" => Board.rank S W

private theorem div_split (hδ : 0 < δ) (w : Lattice → ℝ) (x : Board S W) :
    (Board.mixRank S W Reflection.id.allowed hδ).graph.lap (Board.linear w) x =
      FlatEdge.Z w x + δ * (R₄).graph.lap (Board.linear w) x := by
  let q := (R₄).graph.d (Board.linear w)
  let D (e : Edge (Board S W)) : ℝ :=
    (if e.hi = x then 1 else 0) - (if e.lo = x then 1 else 0)
  have he : FlatEdge.Z w x =
      ∑ e : Edge (Board S W), if FlatRule e then D e * q e else 0 :=
    FlatEdge.sum_flat (fun e => D e * q e)
  rw [he,Network.lap,Network.div,Network.lap,Network.div,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  let L := (R₄).graph.mult e
  change ((if e.hi = x then δ * L + mult e.lo e.hi else 0) -
      (if e.lo = x then δ * L + mult e.lo e.hi else 0)) * q e =
    (if FlatRule e then D e * q e else 0) + δ * (((if e.hi = x then L else 0) -
      (if e.lo = x then L else 0)) * q e)
  rw [mult_flat]
  unfold D
  split_ifs <;> ring

private theorem mixed_sq (hδ : 0 < δ) (w : Lattice → ℝ) :
    (𝔼 x : Board S W, ((Board.mixRank S W Reflection.id.allowed hδ).graph.lap
      (Board.linear w) x)^2) ≤
    (1+δ)*((𝔼 x : Board S W, FlatEdge.Z w x ^ 2) +
      δ*(𝔼 x : Board S W, ((R₄).graph.lap (Board.linear w) x)^2)) := by
  rw [mul_expect,← expect_add_distrib,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [div_split]
  linarith only [mul_nonneg hδ.le
    (sq_nonneg (FlatEdge.Z w x - (R₄).graph.lap (Board.linear w) x))]

private theorem score_eq (R : Rank (Board S W)) (w : Lattice → ℝ) :
    pair (fun _ => normalizer S W) (R.graph.lap (Board.linear w))
      (R.graph.lap (Board.linear w)) =
    𝔼 x : Board S W, (R.graph.lap (Board.linear w) x)^2 := by
  simp only [pair,normalizer,Fintype.expect_eq_sum_div_card,sq,← mul_sum,div_eq_inv_mul]

theorem mixed_upper {U : Ultrafilter ℕ} (hl : (U : Filter ℕ) ≤ atTop)
    {V : ∀ n, ASM n} {f : Plane → ℝ} {B C : ℝ}
    (hδ : 0 < δ)
    (hf : Network.ScoreBound (U : Filter ℕ)
      (fun n => (Board.rank (sites n) (V n)).graph) (scale V)
      (labels (fun n => Board.rank (sites n) (V n)) f) B)
    (hg : ∀ᶠ n in (U : Filter ℕ), (𝔼 x : Board (sites n) (V n),
      FlatEdge.Z (f ∘ meshPoint n) x ^ 2) ≤ C) :
    physicalForm U (fun n => Board.mixRank (sites n) (V n) Reflection.id.allowed hδ)
      f f ≤ (1+δ)*(C+δ*B) := by
  apply (Network.effective_diag (diffusion_pos hl) (scale_pos V) ?_).2
  filter_upwards [hf,hg] with n hn hm
  apply (score_eq (Board.mixRank (sites n) (V n) Reflection.id.allowed hδ) (f ∘ meshPoint n)).trans_le
  have hn' := (score_eq (Board.rank (sites n) (V n)) (f ∘ meshPoint n)).symm.trans_le hn
  exact le_trans (mixed_sq hδ (f ∘ meshPoint n))
    (mul_le_mul_of_nonneg_left (add_le_add hm (mul_le_mul_of_nonneg_left hn' hδ.le))
      (by positivity))

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Passage from the finite flat score bound to the continuum upper
inequality. The four-rule score stays bounded for each fixed test. -/

open ASM.Paper.Surface Filter MeasureTheory Set
open scoped Topology BigOperators

namespace AlternatingHeight.Heat.Sparse
open Moves Edge

variable {U : Ultrafilter ℕ} {W : ∀ n, ASM n} {a : ℝ}

theorem expense_le (hl : (U : Filter ℕ) ≤ atTop) (h : Prediction U W a)
    {f : Plane → ℝ} (hf : Effective.Test liquid f) {C : ℝ}
    (hC : ∀ᶠ n in (U : Filter ℕ), (𝔼 x : Board (sites n) (W n),
      FlatEdge.Z (f ∘ meshPoint n) x ^ 2) ≤ C) :
    expense a f ≤ C := by
  obtain ⟨B,hB⟩ := score_bound hl (Eventually.of_forall fun n => bulk_four (W n))
    (fun _ hz => SmoothGrid.liquid_regular hz) hf
  have ht : Tendsto (fun δ : ℝ => (1+δ)*(C+δ*B)) (𝓝[>] 0) (𝓝 C) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun δ : ℝ => (1+δ)*(C+δ*B)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
  apply le_of_tendsto_of_tendsto (mixed_limit hl h hf) ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hd : 0 < δ := hδ
  rw [dite_eq_left hd]
  exact mixed_upper hl hd hB hC

theorem upper_of_finite (hl : (U : Filter ℕ) ≤ atTop) (h : Prediction U W a)
    (hZ : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1/8 →
      ∀ f, Effective.Test (region r) f → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ V : ASM n,
      (𝔼 x : Board (sites n) V, FlatEdge.Z (f ∘ meshPoint n) x ^ 2) ≤
        (∫ z, m z * max ((grad f z).1 ^ 2) ((grad f z).2 ^ 2)) +
        C*r^2 * (∫ z, ‖fderiv ℝ f z‖^2) + ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Upper a C r := by
  obtain ⟨C,hc,hZ⟩ := hZ
  refine ⟨C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with r hr hs
  intro f hf
  apply le_of_forall_pos_le_add
  intro ε hε
  exact expense_le hl h (hf.mono (region_liquid r))
    (((hZ hr hs.le f hf ε hε).filter_mono hl).mono fun n hn => hn (W n))

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! The two consecutive branches of a plateau slot have full conductance.
No admissible competing path can contain the forbidden bond. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
local notation "V" => Board S W
local notation "R₄" => Board.rank S W
local notation "ρ" => Reflection.id.allowed
local notation "D" => rate S W

variable {e f : Edge (Board S W)} {x v w y : Board S W}

theorem step_link (hs : e.hi = f.lo) (he : Board.Admits ρ e.lo e.hi)
    (hf : Board.Admits ρ f.lo f.hi) (hc : ∀ i : Diagram V, i.Step e f → coeff i ≤ 0) :
    1 ≤ link e f := by
  have hn := Rank.step_ne hs
  have hm : (D).weight R₄ e f = 1 := by simp only [weight,mult,he,hf,ite_true,mul_one]
  rw [link,CrossRate.link,ite_eq_right hn,CrossRate.matrix,CrossRate.sign_step hs,hm,
    one_mul,neg_add,neg_neg]
  apply le_add_of_nonneg_right
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro i _
  rw [mul_assoc]
  apply le_of_not_gt
  intro hp
  have hm := pos_of_mul_pos_right hp ((good S W).nonneg i)
  have hs' := ((R₄).step_of_pos hn (i := i)
    (by rw [Rank.update,mul_assoc]; exact mul_pos ((R₄).coeff_pos i) hm)).resolve_right
      (fun t => Rank.not_reverse hs t.1)
  exact (hc i hs').not_gt (pos_of_mul_pos_left hp hm.le)

private theorem forbidden (hw : ChainDiamond x v y w) (hc : Contact ρ x y)
    (he : Board.Admits ρ x v) (hf : Board.Admits ρ v y) :
    (D).val x w w y ≤ 0 := by
  change mult x w * mult w y / _ ≤ 0
  rcases hw.2.2.2 with h|h
  · rw [mult,ite_eq_right (hc.left he h).forbidden,zero_mul,zero_div]
  rw [show mult w y = 0 from ite_eq_right (hc.right hf h).forbidden,mul_zero,zero_div]

theorem contact_link (hs : e.hi = f.lo) (hc : Contact ρ e.lo f.hi)
    (he : Board.Admits ρ e.lo e.hi) (hf : Board.Admits ρ f.lo f.hi) :
    1 ≤ link e f := by
  apply step_link hs he hf
  rintro i ⟨_,hx,hy,hv|hv⟩
  · by_cases hr : i.w = i.x
    · rw [coeff,ite_eq_left ⟨hr,by rw [hx,hy]; exact hc.forbidden⟩]
    have hd := i.valid.resolve_left (fun h => hr h.2.2)
    rw [hx,hy,hv] at hd
    refine ((good S W).le i).trans ?_
    rw [CrossRate.cap,ite_eq_right hr,hx,hy]
    exact (min_le_right ..).trans (forbidden hd hc he (hs.symm ▸ hf))
  have hr : i.w ≠ i.x := by rw [hx,hv]; exact e.lt.ne.symm
  have hd := (i.reverse hr).resolve_left (fun h => i.path.1.1.ne h.2.2.symm)
  rw [hx,hy,hv] at hd
  refine ((good S W).le i).trans ?_
  rw [CrossRate.cap,ite_eq_right hr,hx,hy]
  exact (min_le_left ..).trans (forbidden hd hc he (hs.symm ▸ hf))

theorem contact_either
    (h : ((e.hi = f.lo ∧ Contact ρ e.lo f.hi) ∨ (f.hi = e.lo ∧ Contact ρ f.lo e.hi)) ∧
      Board.Admits ρ e.lo e.hi ∧ Board.Admits ρ f.lo f.hi) : 1 ≤ link e f := by
  rcases h with ⟨⟨a,b⟩|⟨a,b⟩,c,d⟩
  · exact contact_link a b c d
  rw [link_symm]
  exact contact_link a b d c

theorem parallel_link {p q : Lattice} (h : ParallelArms e f p q)
    (hs : e.hi = f.lo ∨ f.hi = e.lo) (he : Board.Admits ρ e.lo e.hi)
    (hf : Board.Admits ρ f.lo f.hi) : 1 ≤ link e f := by
  rcases hs with hs|hs
  · exact step_link hs he hf (fun i hi => (h.no_step i hi).elim)
  rw [link_symm]
  exact step_link hs hf he (fun i hi => (h.symm.no_step i hi).elim)

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Two admissible diamonds give at least half a unit of corner conductance. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse
open Moves Contour

variable {n : ℕ} {W : ASM n} {S : Finset Lattice} {x v w y : Board S W}
    {e f : Edge (Board S W)} {i j : Diagram (Board S W)} {K : ℝ}
local notation "V" => Board S W
local notation "T" => Board.rank S W
local notation "D" => rate S W

private def Gain (e f : Edge V) (i : Diagram V) (K : ℝ) : Prop :=
  coeff i * (T).z i e * (T).z i f ≤ -K

private theorem two_diamonds (hne : e ≠ f) (ha : e.lo = f.lo ∨ e.hi = f.hi)
    (hi : Gain e f i ((D).weight T e f)) (hj : Gain e f j (1/2)) (h : i ≠ j) :
    1/2 ≤ link e f := by
  rw [link,CrossRate.link,ite_eq_right hne,CrossRate.matrix,CrossRate.sign_same hne ha,mul_one]
  have b := Rank.apart ha
  have ht : (∑ k, coeff k * (T).z k e * (T).z k f) ≤
      coeff i * (T).z i e * (T).z i f + coeff j * (T).z j e * (T).z j f := by
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
    exact add_le_add le_rfl (add_le_of_nonpos_right
      (sum_nonpos fun k _ => (good S W).apart T hne b.1 b.2 k))
  unfold Gain at hi hj
  linarith only [ht,hi,hj]

private theorem diamond (h : ChainDiamond x v y w) (he : Across x v y e)
    (hf : Across x w y f)
    (hl : K ≤ (D).val x v v y * ((T).graph.len e * (T).graph.len f))
    (hr : K ≤ (D).val x w w y * ((T).graph.len e * (T).graph.len f)) :
    ∃ i, Gain e f i K ∧ i.x = x ∧ i.y = y := by
  obtain ⟨i,hx,hy,hv⟩ := Diagram.diamond h
  have hne : i.w ≠ i.x := by
    rcases hv with ⟨_,ht⟩|⟨_,ht⟩ <;> rw [hx,ht]
    · exact h.2.1.1.1.ne.symm
    exact h.1.1.1.ne.symm
  have ho : Rank.Opposed e f i := by
    rcases hv with ⟨a,b⟩|⟨a,b⟩ <;> rw [Rank.Opposed,hx,hy,a,b]
    · exact .inl ⟨he,hf⟩
    exact .inr ⟨he,hf⟩
  have hc : K ≤ coeff i * ((T).graph.len e * (T).graph.len f) := by
    rw [coeff,ite_eq_right (fun k => hne k.1),CrossRate.cap,ite_eq_right hne,
      min_mul_of_nonneg _ _ (mul_pos ((T).graph.len_pos e) ((T).graph.len_pos f)).le]
    rcases hv with ⟨a,b⟩|⟨a,b⟩ <;> rw [hx,hy,a,b]
    · exact le_min hl hr
    exact le_min hr hl
  refine ⟨i,?_,hx,hy⟩
  unfold Gain
  rcases ho with ⟨u,k⟩|⟨u,k⟩
  · rw [(T).z_left u,(T).z_right k,mul_neg,mul_assoc]
    exact neg_le_neg hc
  rw [(T).z_right u,(T).z_left k,mul_neg,neg_mul,mul_assoc]
  exact neg_le_neg hc

private theorem low (h : e.lo = f.lo) (hne : e ≠ f) (hk : e.hi ⊓ f.hi = e.lo) :
    ∃ i, Gain e f i ((D).weight T e f) ∧ i.y = e.hi ⊔ f.hi := by
  have g : ChainBetween e.lo f.hi := h.symm ▸ f.chain
  rcases e.chain.fork g (fun a => hne (Edge.ext h a)) with ⟨a,_⟩|⟨a,_⟩|d
  · exact (e.lt.ne (hk.symm.trans (inf_eq_left.mpr a.2.1.le))).elim
  · exact (g.1.ne (hk.symm.trans (inf_eq_right.mpr a.2.1.le))).elim
  have hl := (mul_pos ((T).graph.len_pos e) ((T).graph.len_pos f)).le
  obtain ⟨i,hi,_,hy⟩ := diamond d (e := e) (f := f)
    (.inl ⟨rfl,rfl⟩) (.inl ⟨h.symm,rfl⟩)
    (mul_le_mul_of_nonneg_right (show (D).pair e f ≤ _ by
      rw [CrossRate.pair,← h]
      exact (D).arm e.chain d.1.2 g le_rfl (inf_le_right.trans e.lt.le)) hl)
    (mul_le_mul_of_nonneg_right (by
      rw [CrossRate.pair,← h,(D).symm]
      exact (D).arm g d.2.1.2 e.chain (sup_comm _ _).le (inf_le_right.trans g.1.le)) hl)
  exact ⟨i,hi,hy⟩

private theorem high (h : e.hi = f.hi) (hne : e ≠ f) (hk : e.lo ⊔ f.lo = e.hi) :
    ∃ i, Gain e f i ((D).weight T e f) ∧ i.x = e.lo ⊓ f.lo := by
  have g : ChainBetween f.lo e.hi := h.symm ▸ f.chain
  rcases e.chain.cofork g (fun a => hne (Edge.ext a h)) with ⟨a,_⟩|⟨a,_⟩|d
  · exact (e.lt.ne ((sup_eq_left.mpr a.1.1.le).symm.trans hk)).elim
  · exact (g.1.ne ((sup_eq_right.mpr a.1.1.le).symm.trans hk)).elim
  have hl := (mul_pos ((T).graph.len_pos e) ((T).graph.len_pos f)).le
  obtain ⟨i,hi,hx,_⟩ := diamond d (e := e) (f := f)
    (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,h.symm⟩)
    (mul_le_mul_of_nonneg_right (show (D).pair e f ≤ _ by
      rw [CrossRate.pair,← h]
      exact ((D).arm e.chain d.1.1 g (e.lt.le.trans le_sup_right) le_rfl).trans_eq ((D).symm ..)) hl)
    (mul_le_mul_of_nonneg_right (by
      rw [CrossRate.pair,← h,(D).symm]
      exact ((D).arm g d.2.1.1 e.chain (g.1.le.trans le_sup_right)
        (inf_comm _ _).le).trans_eq ((D).symm ..)) hl)
  exact ⟨i,hi,hx⟩

private theorem point_half {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a)
    (hd : d = b+1) : 1/2 ≤ (1*1/(c*d)) * (a*b) := by
  rw [hc,hd,one_mul,div_mul_eq_mul_div,one_mul]
  have hp : 0 < a * (b+1) := mul_pos (by linarith) (by linarith)
  field_simp
  nlinarith

theorem low_link {z : V} (h : e.lo = f.lo) (hk : e.hi ⊓ f.hi = e.lo)
    (hz : e.hi ⊔ f.hi ⋖ z) (a : ChainBetween e.hi z) (b : ChainBetween f.hi z)
    (he : mult e.lo e.hi = 1) (hf : mult f.lo f.hi = 1)
    (ha : mult e.hi z = 1) (hb : mult f.hi z = 1) : 1/2 ≤ link e f := by
  have g : ChainBetween e.lo f.hi := h.symm ▸ f.chain
  have d := Corner.diamond e.chain g hk a b
  have hn : e ≠ f := fun k => d.ne (congrArg Edge.hi k)
  obtain ⟨i,hi,hy⟩ := low h hn hk
  have hd := (T).modular e.hi f.hi
  rw [hk] at hd
  have hm := (T).step hz
  have hl := Contact.one_le T e.chain
  have hr := Contact.one_le T g
  rw [← h] at hf
  have he' : 1/2 ≤ (D).val e.lo e.hi e.hi z * ((T).graph.len e * (T).graph.len f) := by
    change _ ≤ mult e.lo e.hi * mult e.hi z / _ * ((T).dist e.lo e.hi * (T).dist f.lo f.hi)
    rw [he,ha,← h]
    exact point_half hl hr rfl (by unfold Rank.dist; linarith)
  have hf' : 1/2 ≤ (D).val e.lo f.hi f.hi z * ((T).graph.len e * (T).graph.len f) := by
    change _ ≤ mult e.lo f.hi * mult f.hi z / _ * ((T).dist e.lo e.hi * (T).dist f.lo f.hi)
    rw [hf,hb,← h,mul_comm ((T).dist e.lo e.hi)]
    exact point_half hr hl rfl (by unfold Rank.dist; linarith)
  obtain ⟨j,hj,_,heq⟩ := diamond d (e := e) (f := f)
    (.inl ⟨rfl,rfl⟩) (.inl ⟨h.symm,rfl⟩) he' hf'
  exact two_diamonds hn (.inl h) hi hj (by rintro rfl; exact hz.lt.ne (hy.symm.trans heq))

theorem high_link {z : V} (h : e.hi = f.hi) (hk : e.lo ⊔ f.lo = e.hi)
    (hz : z ⋖ e.lo ⊓ f.lo) (a : ChainBetween z e.lo) (b : ChainBetween z f.lo)
    (he : mult e.lo e.hi = 1) (hf : mult f.lo f.hi = 1)
    (ha : mult z e.lo = 1) (hb : mult z f.lo = 1) : 1/2 ≤ link e f := by
  have g : ChainBetween f.lo e.hi := h.symm ▸ f.chain
  have d : ChainDiamond z e.lo e.hi f.lo :=
    (Corner.diamond e.chain.dual g.dual hk a.dual b.dual).dual
  have hn : e ≠ f := fun k => d.ne (congrArg Edge.lo k)
  obtain ⟨i,hi,hx⟩ := high h hn hk
  have hd := (T).modular e.lo f.lo
  rw [hk] at hd
  have hm := (T).step hz
  have hl := Contact.one_le T e.chain
  have hr := Contact.one_le T g
  rw [← h] at hf
  have he' : 1/2 ≤ (D).val z e.lo e.lo e.hi * ((T).graph.len e * (T).graph.len f) := by
    rw [(D).symm]
    change _ ≤ mult e.lo e.hi * mult z e.lo / _ * ((T).dist e.lo e.hi * (T).dist f.lo f.hi)
    rw [he,ha,← h]
    exact point_half hl hr rfl (by unfold Rank.dist; linarith)
  have hf' : 1/2 ≤ (D).val z f.lo f.lo e.hi * ((T).graph.len e * (T).graph.len f) := by
    rw [(D).symm]
    change _ ≤ mult f.lo e.hi * mult z f.lo / _ * ((T).dist e.lo e.hi * (T).dist f.lo f.hi)
    rw [hf,hb,← h,mul_comm ((T).dist e.lo e.hi)]
    exact point_half hr hl rfl (by unfold Rank.dist; linarith)
  obtain ⟨j,hj,heq,_⟩ := diamond d (e := e) (f := f)
    (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,h.symm⟩) he' hf'
  exact two_diamonds hn (.inr h) hi hj (by rintro rfl; exact hz.lt.ne (heq.symm.trans hx))

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! Comparison with every positive mixture, uniform down to zero. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {ε : ℝ}
local notation "V" => Board S W
local notation "R₄" => Board.rank S W
local notation "ρ" => Reflection.id.allowed

variable (S W) (hε : 0 < ε)
local notation "P" => Board.mixRank S W ρ hε

private def excess (a b x y : V) :=
  ε * ((R₄).copies a b * (P).copies x y + mult a b * (R₄).copies x y)

private theorem excess_nonneg (a b x y : V) : 0 ≤ excess S W hε a b x y :=
  mul_nonneg hε.le (add_nonneg (mul_pos ((R₄).copies_pos ..) ((P).copies_pos ..)).le
    (mul_nonneg (mult_nonneg ..) ((R₄).copies_pos ..).le))

private def residual : CrossRate V where
  val a b x y := excess S W hε a b x y / ((R₄).dist a b * (R₄).dist x y)
  symm := by
    intro a b x y
    change ε * ((R₄).copies a b * (ε*(R₄).copies x y + mult x y) +
      mult a b * (R₄).copies x y) / _ =
      ε * ((R₄).copies x y * (ε*(R₄).copies a b + mult a b) +
      mult x y * (R₄).copies a b) / _
    ring
  pos := by
    intro a b x y h k
    exact div_nonneg (excess_nonneg S W hε ..)
      (mul_pos ((R₄).dist_pos h.1) ((R₄).dist_pos k.1)).le
  arm := by
    intro a b x y v w h g k hl hm
    have hd := (R₄).dist_pos h.1
    refine div_le_div₀ (excess_nonneg S W hε ..) ?_
      (mul_pos hd ((R₄).dist_pos g.1)) (mul_le_mul_of_nonneg_left
        ((R₄).dist_le g.1.le k.1.le hl hm) hd.le)
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      ((P).arm g k hl hm) ((R₄).copies_pos ..).le) (mul_le_mul_of_nonneg_left
      ((R₄).arm g k hl hm) (mult_nonneg ..))) hε.le

private theorem splits : (rate S W).Splits (residual S W hε) P coeff := by
  refine ⟨good S W,?_⟩
  intro e f
  change (ε * (R₄).copies e.lo e.hi + mult e.lo e.hi) *
      (ε * (R₄).copies f.lo f.hi + mult f.lo f.hi) =
    (rate S W).weight R₄ e f +
      excess S W hε e.lo e.hi f.lo f.hi / ((R₄).graph.len e * (R₄).graph.len f) *
        ((R₄).graph.len e * (R₄).graph.len f)
  rw [weight,div_mul_cancel₀ _ (mul_pos ((R₄).graph.len_pos e) ((R₄).graph.len_pos f)).ne']
  unfold excess
  rw [show (P).copies f.lo f.hi = ε*(R₄).copies f.lo f.hi + mult f.lo f.hi from rfl]
  ring

variable {S W}

theorem form_le_mix (q : Edge V → ℝ) : form q ≤ (P).graph.form (P).z (P).coeff q := by
  refine (splits S W hε).form loss ?_ q
  intro e
  rw [Rank.kappa_val _ _ _ (P).curl,Board.mix_drift (R := .id) e.lt.le hε (fun _ _ => Iff.rfl)]
  exact mul_le_mul (le_add_of_nonneg_left (mul_pos hε ((R₄).copies_pos ..)).le)
    (le_add_of_nonneg_left (mul_nonneg hε.le (Board.drift_nonneg e.lt.le)))
    (flatDrift_nonneg (Reflection.id.lower_le_upper.mpr e.lt.le)) ((P).copies_pos ..).le

end AlternatingHeight.Heat.Sparse

end

noncomputable section
/-! The positive-coordinate singleton steps can be charged to distinct
singletons by orienting one of the axes backwards. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse.UpperBound
open Moves Contour FlatEdge

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p d : Lattice}
local notation "E" => FlatEdge S W
variable {e f g : FlatEdge S W}

def Step (d : Lattice) (e f : E) : Prop :=
  e.val.hi = f.val.lo ∧ ∃ p, e.val.support = {p} ∧ f.val.support = {p+d}

theorem Step.next (h : Step d e f) (k : Step d e g) : f = g := by
  obtain ⟨a,p,b,c⟩ := h
  obtain ⟨u,q,v,t⟩ := k
  obtain rfl : p = q := Finset.singleton_inj.mp (b.symm.trans v)
  exact Subtype.ext (Edge.eq_of_support (j := false) (a.symm.trans u) (c.trans t.symm))

theorem Step.prev (h : Step d f e) (k : Step d g e) : f = g := by
  obtain ⟨a,p,b,c⟩ := h
  obtain ⟨u,q,v,t⟩ := k
  obtain rfl : p = q := add_right_cancel (show p+d = q+d from Finset.singleton_inj.mp (c.symm.trans t))
  exact Subtype.ext (Edge.eq_of_support (j := true) (a.trans u.symm) (b.trans v.symm))

theorem Step.exclusive (h : Step ex e f) (k : Step ey g e) : False := by
  obtain ⟨a,q,b,c⟩ := h
  obtain ⟨u,p,v,t⟩ := k
  obtain rfl : p+ey = q := Finset.singleton_inj.mp (t.symm.trans b)
  have hg := SpatialBoard.single_iff.mpr v
  have he := SpatialBoard.single_iff.mpr t
  have hf := SpatialBoard.single_iff.mpr c
  have hp := (neighbors hg.site).2.2.1
  have h₁ := (steps g.val.lo.val p).2.1
  have h₂ := (steps g.val.hi.val p).2.2.1
  have h₃ := (steps e.val.hi.val (p+ey)).1
  have h₄ := (steps f.val.hi.val (p+ex)).2.2.2
  rw [add_right_comm p ex ey,hf.at_site,hf.change _ hp,
    ite_eq_right (by simp [ex,ey]),← a] at h₄
  rw [he.at_site] at h₃
  rw [he.change _ hp,ite_eq_right (by simp [ex,ey]),← u,hg.change _ hp,
    ite_eq_right (by simp [ex])] at h₄
  rw [← u] at h₃
  rw [hg.at_site] at h₂
  omega

def gain (w : Lattice → ℝ) (d : Lattice) (e f : E) :=
  if Step d e f then (avg w e - avg w f)^2 else 0

def fee (G : Lattice → ℝ) (e : E) :=
  if e.val.support.card = 1 then G e.property.rise else 0

def UnitEstimate (w G : Lattice → ℝ) : Prop := ∀ p : Lattice,
  0 ≤ G p ∧ (w p - w (p+ex))^2 ≤ G p ∧ (w p - w (p-ey))^2 ≤ G p

private theorem step_bound {w G : Lattice → ℝ} (hw : UnitEstimate w G)
    (h : Step ex e f ∨ Step ey f e) : (avg w e - avg w f)^2 ≤ fee G e := by
  have hp := e.rise_mem
  rcases h with ⟨_,p,a,b⟩|⟨_,p,a,b⟩
  · rw [a,mem_singleton] at hp
    simpa only [fee,avg_eq,a,b,card_singleton,ite_true,sum_singleton,Nat.cast_one,
      div_one,hp] using (hw p).2.1
  rw [b,mem_singleton] at hp
  simpa only [fee,avg_eq,a,b,card_singleton,ite_true,sum_singleton,Nat.cast_one,
    div_one,hp,add_sub_cancel_right] using (hw (p+ey)).2.2

theorem sum_gain {w G : Lattice → ℝ} (hw : UnitEstimate w G) :
    (∑ e : E, ∑ f : E, (gain w ex e f + gain w ey e f)) ≤ ∑ e : E, fee G e := by
  simp only [sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun e f : E => gain w ey e f),← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h : ∃ f, Step ex e f
  · obtain ⟨f,hf⟩ := h
    have hh (g : E) : gain w ey g e = 0 := ite_eq_right (hf.exclusive)
    rw [sum_eq_single f]
    · simpa [hh,gain,hf,fun g => show ¬Step ey g e from hf.exclusive]
        using step_bound hw (.inl hf)
    · exact fun z _ hz => ite_eq_right (fun a => hz (Step.next a hf))
    simp
  have hh (f : E) : gain w ex e f = 0 := ite_eq_right (not_exists.mp h f)
  simp only [hh,sum_const_zero,zero_add]
  by_cases t : ∃ g, Step ey g e
  · obtain ⟨g,hg⟩ := t
    rw [sum_eq_single g]
    · rw [gain,ite_eq_left hg,sub_sq_comm]
      exact step_bound hw (.inr hg)
    · exact fun z _ hz => ite_eq_right (fun a => hz (Step.prev a hg))
    simp
  have ht (g : E) : gain w ey g e = 0 := ite_eq_right (not_exists.mp t g)
  simp only [ht,sum_const_zero,fee]
  split
  · exact (hw _).1
  exact le_rfl

end AlternatingHeight.Heat.Sparse.UpperBound
