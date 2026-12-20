module

public import ASMCLT.Tent
public import Mathlib.MeasureTheory.Integral.Prod
public import ASMCLT.Heat.SpatialMeanLaw

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset MeasureTheory Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat

section
/-! The exact nodal average of a continuous test and the score on a straight mark. -/

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p d : Lattice} {l : ℕ}

private theorem unit_tent {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    (∫ x in a..b, max 0 (1 - |x|)) = 1 := by
  let f (x : ℝ) := max 0 (1 - |x|)
  have hc : Continuous f := by unfold f; fun_prop
  have h (u v : ℝ) (hu : u ≤ -1) (hv : 1 ≤ v) :
      (∫ x in u..v, f x) = ∫ x, f x := by
    rw [intervalIntegral.integral_of_le (by linarith : u ≤ v)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact max_eq_left (by
      by_contra! he
      exact hx ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩)
  have h₁ : (∫ x in (-1:ℝ)..0, f x) = ∫ x in (-1:ℝ)..0, 1+x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    simp [f, abs_of_nonpos hx.2, max_eq_right (by linarith [hx.1] : 0 ≤ 1+x)]
  have h₂ : (∫ x in (0:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, 1-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp [f, abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr hx.2)]
  rw [h a b ha hb, ← h (-1) 1 le_rfl le_rfl,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), h₁, h₂,
    intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable ..)]
  norm_num [integral_id]

theorem tent_mass {i : ℤ} (hi : 0 < i) (hu : i < n) :
    (∫ x in Set.Icc (0:ℝ) 1, tent n i x) = (n:ℝ)⁻¹ := by
  have hn : 0 < n := by omega
  have ha : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hb : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i+1 ≤ (n:ℤ) by omega)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold Moves.tent
  rw [intervalIntegral.integral_comp_mul_sub (fun x => max 0 (1 - |x|))
    (by positivity : (n:ℝ) ≠ 0), mul_zero, mul_one,
    unit_tent (by linarith) (by linarith), smul_eq_mul, mul_one]

theorem basis_mass (hp : p ∈ sites n) : (n:ℝ)^2 * (∫ z in square, basis n p z) = 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := interior.mp hp
  have hn : 0 < n := by omega
  unfold square basis
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (tent n p.1) (tent n p.2),
    tent_mass ha hc, tent_mass hb hd]
  field_simp

def node (n : ℕ) (f : Test) (p : Lattice) :=
  (n:ℝ)^2 * ∫ z in square, extend f z * basis n p z

theorem node_integrable (n : ℕ) (f : Test) (p : Lattice) :
    IntegrableOn (fun z => extend f z * basis n p z) square :=
  ((continuousOnExtend f).mul
    (show Continuous (basis n p) by unfold basis Moves.tent; fun_prop).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)

theorem node_close (hp : p ∈ sites n) {f : Test} {a δ : ℝ}
    (h : ∀ z ∈ square, basis n p z ≠ 0 → |extend f z - a| ≤ δ) :
    |node n f p - a| ≤ δ := by
  have he (r : ℝ) : r = (n:ℝ)^2 * (∫ z in square, r * basis n p z) := by
    rw [integral_const_mul, mul_left_comm, basis_mass hp, mul_one]
  rw [node, he a, ← mul_sub, ← integral_sub (node_integrable _ _ _) ((basis_int n p).const_mul a),
    abs_mul, abs_of_nonneg (sq_nonneg _), he δ]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply abs_integral_le_integral_abs.trans
  apply setIntegral_mono_on ((node_integrable n f p).sub ((basis_int n p).const_mul a)).abs
    ((basis_int n p).const_mul δ) (measurableSet_Icc.prod measurableSet_Icc)
  intro z hz
  have h₀ : 0 ≤ basis n p z := mul_nonneg (le_max_left ..) (le_max_left ..)
  by_cases hm : basis n p z = 0
  · simp [hm]
  simp only [Pi.sub_apply]
  rw [← sub_mul, abs_mul, abs_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_right (h z hz hm) h₀

theorem node_bound (f : Test) (hp : p ∈ sites n) : |node n f p| ≤ ‖f‖ := by
  rw [← sub_zero (node n f p)]
  apply node_close hp
  intro z hz _
  simpa [extend,hz] using f.norm_coe_le_norm ⟨z,hz⟩

theorem node_location (hp : p ∈ sites n) : meshPoint n p ∈ square := by
  obtain ⟨ha,hb,hc,hd⟩ := interior.mp hp
  have hn : 0 < n := by omega
  refine ⟨⟨div_nonneg (by positivity) (by positivity), ?_⟩,
    ⟨div_nonneg (by positivity) (by positivity), ?_⟩⟩
  · exact (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hc.le)
  · exact (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hd.le)

theorem basis_near (hn : 0 < n) {z : Plane} (hz : basis n p z ≠ 0) :
    dist z (meshPoint n p) ≤ 1 / (n:ℝ) := by
  have h (i : ℤ) (x : ℝ) (hx : Moves.tent n i x ≠ 0) :
      dist x ((i:ℝ)/n) ≤ 1 / (n:ℝ) := by
    rw [Real.dist_eq, sub_div' (by positivity : (n:ℝ) ≠ 0), abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm]
    exact le_of_not_ge (fun hu => hx (max_eq_left (sub_nonpos.mpr hu)))
  rw [Prod.dist_eq]
  exact max_le (h _ _ (left_ne_zero_of_mul hz)) (h _ _ (right_ne_zero_of_mul hz))

theorem node_approx (f : Test) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ sites n, |node n f p - extend f (meshPoint n p)| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact_square.uniformContinuousOn_of_continuous (continuousOnExtend f)) ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hδ] with n hn hd
  intro p hp
  apply node_close hp
  intro z hz hm
  rw [← Real.dist_eq]
  exact h z hz _ (node_location hp) ((basis_near hn hm).trans hd.le)

theorem node_score_sub (f : Test) (M N : ASM n) :
    (n:ℝ)^2 * (score n f N - score n f M) =
      ∑ p ∈ sites n, node n f p * deltaAt M N p := by
  rw [score, score, fluctuation, fluctuation,
    ← integral_sub (testIntegrable N f) (testIntegrable M f)]
  have h (z : Plane) : extend f z * centered N z - extend f z * centered M z =
      ∑ p ∈ sites n, extend f z * basis n p z * deltaAt M N p := by
    rw [← mul_sub, centered, centered, sub_sub_sub_cancel_right, nodal,
      ← sum_subset (show sites n ⊆ Moves.box n from fun _ hp => Moves.subset hp) (f := fun p =>
        deltaAt M N p * basis n p z) (by
          intro p hp hn
          have := limits N hp
          have := limits M hp
          rw [interior] at hn
          simp [deltaAt, show table N p = table M p by omega]), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun p _ => (node_integrable n f p).mul_const _, mul_sum]
  exact sum_congr rfl fun p _ => by rw [integral_mul_const, node, mul_assoc]

theorem StraightMark.length_le {x y : Board S W} (h : StraightMark x y p d l) : l ≤ n := by
  have hp := interior.mp (h.segment_subset (segment_start h.pos))
  have hq := interior.mp (h.inside (l-1) (by have := h.pos; omega))
  rcases h.dir with rfl | rfl | rfl | rfl <;> simp [ex, ey] at hq <;> omega

namespace Board

def observable (f : Test) (x : Board S W) := score n f x.val

theorem scaled_sub (f : Test) (x y : Board S W) :
    (n:ℝ)^2 * (observable f y - observable f x) =
      linear (node n f) y - linear (node n f) x := by
  rw [linear_sub]
  exact node_score_sub f _ _

variable (R : Rank (Board S W))

theorem D_observable (f : Test) :
    R.graph.D ((n:ℝ)^2) (observable f) = R.graph.d (linear (node n f)) := by
  funext e
  rw [Network.D_apply, Rank.d_eq, Rank.d_eq, ← mul_div_assoc, scaled_sub]

variable (hR : R.val = area)
include hR

theorem len_eq (e : Edge (Board S W)) (h : StraightMark e.lo e.hi p d l) :
    R.graph.len e = l := by
  change R.dist e.lo e.hi = _
  rw [Rank.dist, hR, area_sub, h.area]

theorem len_le (e : Edge (Board S W)) : R.graph.len e ≤ n := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  rw [len_eq R hR e h]
  exact_mod_cast h.length_le

theorem d_average (g : Lattice → ℝ) (e : Edge (Board S W))
    (h : StraightMark e.lo e.hi p d l) :
    R.graph.d (linear g) e = (∑ q ∈ segment p d l, g q) / l := by
  rw [Network.d, len_eq R hR e h]
  exact congrArg (· / (l:ℝ)) (h.linear_sub g)

theorem d_bound {g : Lattice → ℝ} {A : ℝ} (hg : ∀ p ∈ sites n, |g p| ≤ A)
    (e : Edge (Board S W)) : |R.graph.d (linear g) e| ≤ A := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  rw [d_average R hR g e h, abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast h.pos)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun q hq => hg q (h.segment_subset hq))).trans
  rw [sum_const, h.dir.card_segment, nsmul_eq_mul, mul_comm]

theorem D_bound (f : Test) (e : Edge (Board S W)) :
    |R.graph.D ((n:ℝ)^2) (observable f) e| ≤ ‖f‖ := by
  rw [D_observable]
  exact d_bound R hR (fun _ => node_bound f) e

theorem jump_bound (hn : 0 < n) (f : Test) (e : Edge (Board S W)) :
    |observable f e.hi - observable f e.lo| ≤ ‖f‖ / n := by
  have he := D_bound R hR f e
  rw [Network.D_apply, Network.d, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div,
    abs_of_pos (R.graph.len_pos _), ← mul_div_assoc, div_le_iff₀ (R.graph.len_pos _)] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (len_le R hR e) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  exact hh.trans_eq (by field_simp)

end Board
end

section
/-! Uniform ASM scores and normalized mark estimates on the unpinned board. -/

open Moves Contour

namespace Network

variable {V U E : Type} [Fintype V] [Fintype U] [Fintype E] (G : Network V E)

def totalMass (b : ℝ) := (∑ e, G.mass e) / (b * Fintype.card V)

theorem nu_le_mass {b : ℝ} (hb : 0 ≤ b) {v : E → ℝ} {A : ℝ} (h : ∀ e, |v e| ≤ A) :
    G.nu b v v ≤ A^2 * G.totalMass b := by
  rw [nu, totalMass, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro e _
  rw [mul_comm (A^2), ← sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((h e).trans (le_abs_self _))) (G.mass_pos e).le

theorem nu_cross {b : ℝ} (hb : 0 ≤ b) (v q : E → ℝ) :
    2 * G.nu b v q ≤ G.nu b v v + G.nu b q q := by
  rw [nu, nu, nu, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := pair_nonneg (fun e => (G.mass_pos e).le) (v-q)
  rw [pair_sub_left, pair_sub, pair_sub, pair_comm _ q v] at h
  linarith

theorem nu_energy {b : ℝ} (hb : 0 < b) (F : V → ℝ) :
    G.nu b (G.D b F) (G.D b F) = b * G.energy F / Fintype.card V := by
  rw [G.nu_D hb, G.div_D, ← G.energy_eq, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [G.A_apply, mul_left_comm]

/-- Relabel the vertices, leaving the mark space unchanged. -/
def relabel (e : V ≃ U) : Network U E where
  src i := e (G.src i)
  dst i := e (G.dst i)
  len := G.len
  mult := G.mult
  len_pos := G.len_pos
  mult_pos := G.mult_pos

variable (e : V ≃ U)

omit [Fintype V] [Fintype U] in
theorem relabel_div (v : E → ℝ) (x : V) :
    (G.relabel e).div v (e x) = G.div v x := by
  simp [div, inc, relabel]

theorem relabel_nu (b : ℝ) (v q : E → ℝ) :
    (G.relabel e).nu b v q = G.nu b v q := by
  rw [nu, nu, Fintype.card_congr e]
  rfl

omit [Fintype V] [Fintype U] in
theorem relabel_profile (X : U → ℝ) (v : E → ℝ) (x : V) :
    (G.relabel e).profile X v (e x) = G.profile (X ∘ e) v x := by
  simp [profile, edgeCov, relabel]

theorem relabel_deviation (X : U → ℝ) (v : E → ℝ) (a : ℝ) :
    (G.relabel e).deviation X v a = G.deviation (X ∘ e) v a := by
  rw [deviation, deviation, Fintype.card_congr e, ← e.sum_comp]
  simp only [relabel_profile]

end Network

namespace Board

variable {n : ℕ} {W : ASM n}

/-- A site outside the interior has a fixed height on every board. -/
def full (W : ASM n) : Board (sites n) W ≃ ASM n where
  toFun := val
  invFun M := ⟨M, by
    intro p hp hi
    rw [interior] at hi
    have := limits W hp
    have := limits M hp
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem full_mean (W : ASM n) (F : ASM n → ℝ) :
    (∫ M, F M ∂uniform n) =
      (∑ x : Board (sites n) W, F x.val) / Fintype.card (Board (sites n) W) := by
  rw [uniformIntegral, Fintype.card_congr (full W), ← (full W).sum_comp]
  rfl

theorem observable_sum (W : ASM n) (f : Test) :
    ∑ x : Board (sites n) W, observable f x = 0 := by
  have h := meanZero n f
  rw [full_mean W, div_eq_zero_iff] at h
  exact h.resolve_right (by positivity)

theorem variance_eq (W : ASM n) (f : Test) :
    variance n f = (∑ x : Board (sites n) W, observable f x ^ 2) /
      Fintype.card (Board (sites n) W) :=
  full_mean W _

variable (R : Rank (Board (sites n) W)) {C : ℝ}

/-- A spatial average of products of two mark fields on a fixed board. -/
def localPair (v q : Edge (Board (sites n) W) → ℝ) (x : Board (sites n) W) :=
  (∑ e, if e.lo = x then R.graph.mass e * (v e * q e) else 0) / (n:ℝ)^2

def gradient (f : Test) := R.graph.d (linear (node n f))

theorem profile_observable (hn : 0 < n) (f : Test) (v : Edge (Board (sites n) W) → ℝ) :
    R.graph.profile (observable f) v = localPair R (gradient R f) v := by
  funext x
  rw [R.graph.profile_eq (by positivity : 0 < (n:ℝ)^2), D_observable]
  rfl

theorem mean_pair (hn : 0 < n) (f : Test) (v : Edge (Board (sites n) W) → ℝ) :
    (∑ x, localPair R (gradient R f) v x) / Fintype.card (Board (sites n) W) =
      R.graph.nu ((n:ℝ)^2) (gradient R f) v := by
  rw [← profile_observable R hn f v, R.graph.profile_average (by positivity : 0 < (n:ℝ)^2),
    D_observable]
  rfl

/-- The upper bound on resolvent energy follows from the variational inequality. -/
theorem markTrial (hR : R.val = area) (hn : 0 < n) (f : Test)
    (K : Module.End ℝ (Edge (Board (sites n) W) → ℝ))
    (v : Edge (Board (sites n) W) → ℝ) (a : ℝ)
    {ε r t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (htr : t ≤ r^2) (hr : ‖f‖ / n ≤ r)
    (hK : Reversible R.graph.mass K)
    (hdiv : ∀ w, (n:ℝ)^2 * ∑ x, R.graph.div w x ^ 2 ≤ pair R.graph.mass w (K w))
    (hx : ‖f‖^2 * R.graph.totalMass ((n:ℝ)^2) ≤ C)
    (hv : R.graph.nu ((n:ℝ)^2) v v ≤ C)
    (hu : dirichlet f ≤ 2 * R.graph.nu ((n:ℝ)^2) (gradient R f) v -
      R.graph.nu ((n:ℝ)^2) (K (res K t v)) v + ε)
    (hd : (∑ x, |localPair R (gradient R f) v x - a|) /
      Fintype.card (Board (sites n) W) ≤ r) :
    MarkTrial n f ε (2*C + ε) r := by
  have hb : 0 < (n:ℝ)^2 := by positivity
  have hC := (R.graph.nu_nonneg hb v).trans hv
  have hC' : C ≤ 2*C + ε := by linarith
  have hX : R.graph.nu ((n:ℝ)^2) (gradient R f) (gradient R f) ≤ C :=
    (R.graph.nu_le_mass hb.le (d_bound R hR (fun _ => node_bound f))).trans hx
  refine ⟨_, inferInstance, R.graph.relabel (full W), K, v, (n:ℝ)^2, t, a,
    hb, ht, htr, hK, ?_, fun e => (jump_bound R hR hn f e).trans hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [← (full W).sum_comp]
    simp only [Network.relabel_div]
    exact hdiv w
  · rw [Network.relabel_nu]
    change R.graph.nu _ (R.graph.D _ (observable f)) (R.graph.D _ (observable f)) ≤ _
    rw [D_observable]
    exact hX.trans hC'
  · rw [Network.relabel_nu]
    exact hv.trans hC'
  · rw [Network.relabel_nu]
    have hXV := (R.graph.nu_cross hb.le (gradient R f) v).trans (add_le_add hX hv)
    linarith only [hu, hXV, dirichlet_nonneg f]
  · rw [Network.relabel_nu, Network.relabel_nu]
    change dirichlet f ≤ 2 * R.graph.nu _ (R.graph.D _ (observable f)) v - _ + _
    rw [D_observable]
    exact hu
  · rw [Network.relabel_deviation]
    change R.graph.deviation (observable f) v a ≤ r
    rw [Network.deviation, profile_observable R hn]
    exact hd

private theorem flat_length (S : Finset Lattice) (W : ASM n) :
    (∑ e : Edge (Board S W), (if FlatRule e then (1:ℝ) else 0) *
      (rank S W).dist e.lo e.hi) ≤ 2 * (n:ℝ)^2 * Fintype.card (ASM n) := by
  let f (e : Edge (Board S W)) : Mark n :=
    (e.lo.val, if h : FlatRule e then h.rise else 0)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  apply le_trans _ (length_upper n)
  apply sum_le_sum_of_injOn f
  · intro e he g hg heq
    have h := (mem_filter.mp he).2
    have k := (mem_filter.mp hg).2
    have hx : e.lo.val = g.lo.val := congrArg Prod.fst heq
    have hp : h.rise = k.rise := by simpa [f, h, k] using congrArg Prod.snd heq
    have hl := h.linked
    rw [hx, hp] at hl
    exact Edge.ext (Board.ext hx) (Board.ext (hl.unique k.linked).1)
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have h := (mem_filter.mp he).2
    apply Moves.start.mpr
    simpa [f, h] using h.linked.up
  · intro e he
    have h := (mem_filter.mp he).2
    change area e.hi - area e.lo ≤ _
    rw [area_sub, h.linked.area]
    simp [f, h]
  · intro p _ _
    positivity

theorem rule_length (S : Finset Lattice) (W : ASM n) (T : Reflection) :
    (∑ e : Edge (Board S W), (if FlatRule (T.edge S W e) then (1:ℝ) else 0) *
      (rank S W).dist e.lo e.hi) ≤ 2 * (n:ℝ)^2 * Fintype.card (ASM n) := by
  apply le_trans _ (flat_length (T.free n S) (T.asm W))
  apply le_of_eq
  apply Fintype.sum_equiv (T.edge S W)
  intro e
  rw [T.edge_dist]

theorem sum_mass (S : Finset Lattice) (W : ASM n) :
    (∑ e, (rank S W).graph.mass e) ≤ 4 * (n:ℝ)^2 * Fintype.card (ASM n) := by
  have h := sum_le_sum (s := Reflection.rules) (fun T _ => rule_length S W T)
  rw [sum_comm, Reflection.rules_sum] at h
  simp_rw [← sum_mul, Reflection.sum_flat, mul_assoc, ← mul_sum] at h
  change (∑ e : Edge (Board S W), (rank S W).copies e.lo e.hi * (rank S W).dist e.lo e.hi) ≤ _
  linarith

theorem mix_sum_mass (S : Finset Lattice) (W : ASM n)
    {ρ : Lattice → Prop} {T : Reflection} {ε : ℝ} (hε : 0 < ε)
    (hρ : ∀ d, UnitDir d → (ρ d ↔ T.allowed d)) :
    (∑ e, (mixRank S W ρ hε).graph.mass e) ≤
      (ε*4+2) * (n:ℝ)^2 * Fintype.card (ASM n) := by
  have h (e : Edge (Board S W)) :
      (mixRank S W ρ hε).graph.mass e = ε * (rank S W).graph.mass e +
        (if FlatRule (T.edge S W e) then (1:ℝ) else 0) * (rank S W).dist e.lo e.hi := by
    change (ε * (rank S W).copies e.lo e.hi + (if Admits ρ e.lo e.hi then 1 else 0)) *
      (rank S W).dist e.lo e.hi = ε * ((rank S W).copies e.lo e.hi * (rank S W).dist e.lo e.hi) + _
    rw [admits_iff_flat hρ, add_mul, mul_assoc]
  simp only [h, sum_add_distrib, ← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left (sum_mass S W) hε.le)
    (rule_length S W T)).trans_eq
  ring

theorem totalMass_le (W : ASM n) : (rank (sites n) W).graph.totalMass ((n:ℝ)^2) ≤ 4 := by
  rw [Network.totalMass, Fintype.card_congr (full W)]
  by_cases hn : 0 < n
  · rw [div_le_iff₀ (by positivity), ← mul_assoc]
    exact sum_mass _ _
  · simp [show n = 0 by omega]

theorem mix_totalMass_le (W : ASM n) {ρ : Lattice → Prop} {T : Reflection} {ε : ℝ}
    (hε : 0 < ε) (hρ : ∀ d, UnitDir d → (ρ d ↔ T.allowed d)) :
    (mixRank (sites n) W ρ hε).graph.totalMass ((n:ℝ)^2) ≤ ε*4+2 := by
  rw [Network.totalMass, Fintype.card_congr (full W)]
  by_cases hn : 0 < n
  · rw [div_le_iff₀ (by positivity), ← mul_assoc]
    exact mix_sum_mass _ _ hε hρ
  · rw [show (n:ℝ) = 0 by exact_mod_cast (show n = 0 by omega), zero_pow (by decide : 2 ≠ 0),
      zero_mul, div_zero]
    positivity

end Board
end

end AlternatingHeight.Heat

end

noncomputable section
/-! The macroscopic deviation law also controls the mean uniformly on the grid. -/

open ASM.Paper ASM.Paper.Surface Filter Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour Embed

variable {n : ℕ} {p : Lattice} {ε : ℝ}

theorem mean_full (W : ASM n) (p : Lattice) :
    Board.mean (sites n) W 0 p = 𝔼 M : ASM n, (table M p : ℝ) := by
  have hz (M : ASM n) : table M 0 = 0 := by
    simpa only [H,Nat.cast_zero,Prod.mk_zero_zero] using (wall M (Nat.zero_le n)).1
  refine Fintype.expect_equiv (Board.full W) _ _ ?_
  intro x
  simp only [Board.disp, Board.anchored, zero_add, hz, sub_zero]
  rfl

private theorem mean_error (hn : 0 < n) (hp : p ∈ Moves.box n)
    (hs : (𝔼 M : ASM n, shapeBad (ε/2) M) ≤ min (ε/2) (1/2)) (W : ASM n) :
    |Board.mean (sites n) W 0 p - n*candidate (meshPoint n p)| ≤ ε*n := by
  have hgood : ∃ M : ASM n, ¬ Deviation candidate n (ε/2) (AlternatingHeight.code M) := by
    by_contra! h
    have h' := (le_min_iff.mp hs).2
    simp only [shapeBad, ite_eq_left (h _), Fintype.expect_const] at h'
    norm_num at h'
  obtain ⟨M,hM⟩ := hgood
  have h (N : ASM n) : |(table N p:ℝ) - n*candidate (meshPoint n p)| ≤
      ε/2*n + n*shapeBad (ε/2) N := by
    rw [shapeBad]
    split
    · have ha : |(table N p:ℝ) - table M p| ≤ n := by
        have := in_box.mp hp
        have := limits N hp
        have := limits M hp
        exact_mod_cast (show |table N p - table M p| ≤ (n:ℤ) by rw [abs_le]; omega)
      rw [mul_one, add_comm]
      exact (abs_sub_le _ (table M p:ℝ) _).trans (add_le_add ha (table_close hn hM hp))
    next hN =>
      rw [mul_zero, add_zero]
      exact table_close hn hN hp
  rw [mean_full, ← Fintype.expect_const (ι := ASM n) ((n:ℝ)*candidate (meshPoint n p)),
    ← expect_sub_distrib]
  refine (abs_expect_le ..).trans ((expect_le_expect (fun N _ => h N)).trans ?_)
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  linarith only [mul_le_mul_of_nonneg_left (le_min_iff.mp hs).1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem mean_shape (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ p ∈ Moves.box n,
      |Board.mean (sites n) W 0 p - n*candidate (meshPoint n p)| ≤ ε*n := by
  filter_upwards [eventually_gt_atTop 0, shapeBad_eventually (half_pos hε)
    (lt_min (half_pos hε) (by norm_num : (0:ℝ) < 1/2))] with n hn hs
  exact fun W _ hp => mean_error hn hp hs W

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Initial flatness on all nearby translated squares at a differentiability point. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {n : ℕ} {c p : Lattice} {z : Plane} {ρ η : ℝ}

private theorem mesh_in_box (hn : 0 < n) (hp : meshPoint n p ∈ openSquare) :
    p ∈ Moves.box n := by
  have h (j : ℤ) (hj : (j:ℝ)/n ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ j ∧ j ≤ (n:ℤ) := by
    have ha := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hj.1.le
    have hb := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hj.2.le
    exact_mod_cast (show (0:ℝ) ≤ j ∧ (j:ℝ) ≤ n by constructor <;> linarith)
  have hx := h p.1 hp.1
  have hy := h p.2 hp.2
  exact Moves.in_box.mpr ⟨hx.1,hy.1,hx.2,hy.2⟩

private theorem mesh_near (hn : 0 < n) (hρ : 0 < ρ) (hc : dist (meshPoint n c) z < ρ)
    (hp : p ∈ Sweep.square c ⌊ρ*n⌋₊) : dist (meshPoint n p) z < 2*ρ := by
  have hd : dist (meshPoint n p) (meshPoint n c) ≤ ρ := by
    have ha : |(p.1:ℝ) - c.1| ≤ (⌊ρ*n⌋₊:ℝ) ∧ |(p.2:ℝ) - c.2| ≤ (⌊ρ*n⌋₊:ℝ) := by
      exact_mod_cast Sweep.mem_square.mp hp
    simp only [meshPoint, Prod.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast,
      max_le_iff, div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    exact ⟨ha.1.trans (Nat.floor_le (by positivity)),ha.2.trans (Nat.floor_le (by positivity))⟩
  exact (dist_triangle _ (meshPoint n c) _).trans_lt (by linarith)

theorem plane_mesh (hn : 0 < n) (D : Plane →L[ℝ] ℝ) (p : Lattice) :
    planeAt (D (1,0)) (D (0,1)) p =
      (n:ℝ) * D (meshPoint n p) := by
  have h : (n:ℝ) • meshPoint n p =
      (p.1:ℝ) • ((1,0) : Plane) + (p.2:ℝ) • ((0,1) : Plane) := by
    ext <;> simp [meshPoint] <;> field_simp
  dsimp only [planeAt]
  rw [← smul_eq_mul (n:ℝ), ← map_smul, h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem initial_bound (D : Plane →L[ℝ] ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (h : ∀ y : Plane, dist y z < 2*ρ → y ∈ openSquare ∧
      |candidate y - candidate z - D (y-z)| ≤ η*ρ/2) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Lattice, dist (meshPoint n c) z < ρ →
      ∀ W : ASM n, Fits n (2*⌊ρ*n⌋₊) (lowerCorner c ⌊ρ*n⌋₊) ∧
        Flat (sites n) W c ⌊ρ*n⌋₊ (D (1,0),D (0,1)) η := by
  have ht : Tendsto (fun n : ℕ => ρ * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 2),
    mean_shape (show 0 < η*ρ/2 by positivity)] with n hn hlarge hm
  intro c hc W
  have hloc (p) (hp : p ∈ Sweep.square c ⌊ρ*n⌋₊) := h _ (mesh_near hn hρ hc hp)
  constructor
  · intro p hp
    exact mesh_in_box hn (hloc _ (corner_box.mpr (box_iff.mp hp))).1
  refine ⟨n * (candidate z - D z), fun p hp => ?_⟩
  have h₁ := hm W p (mesh_in_box hn (hloc p hp).1)
  have ha := (hloc p hp).2
  have h₂ : |(n:ℝ)*candidate (meshPoint n p) -
      (planeAt (D (1,0)) (D (0,1)) p +
        n*(candidate z - D z))| ≤ η*ρ/2*n := by
    rw [plane_mesh hn, show (n:ℝ)*candidate (meshPoint n p) -
        (n*D (meshPoint n p) + n*(candidate z - D z)) =
        n*(candidate (meshPoint n p) - candidate z - D (meshPoint n p - z)) by
      rw [map_sub]; ring, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)).trans_eq (by ring)
  have hr : ρ*n ≤ 2*(⌊ρ*n⌋₊:ℝ) := by
    change 2 ≤ ρ * (n:ℝ) at hlarge
    linarith only [hlarge,Nat.lt_floor_add_one (ρ*n)]
  refine (abs_sub_le _ ((n:ℝ)*candidate (meshPoint n p)) _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hr hη.le]

theorem initial_flatness (hz : z ∈ openSquare) (hd : DifferentiableAt ℝ candidate z)
    (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Lattice, dist (meshPoint n c) z < ρ →
      ∀ W : ASM n, Fits n (2*⌊ρ*n⌋₊) (lowerCorner c ⌊ρ*n⌋₊) ∧
        Flat (sites n) W c ⌊ρ*n⌋₊ (AlternatingHeight.grad candidate z) η := by
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ((ho.eventually_mem hz).and
    (hd.hasFDerivAt.isLittleO.bound (show 0 < η/4 by positivity)))
  let ρ := δ/2
  have hρ : 0 < ρ := half_pos hδ
  refine ⟨ρ,hρ,initial_bound (z := z) (fderiv ℝ candidate z) hη hρ ?_⟩
  intro y hy
  obtain ⟨ho',ha⟩ := h (hy.trans_eq (by unfold ρ; ring : 2 * ρ = δ))
  rw [Real.norm_eq_abs, ← dist_eq_norm] at ha
  exact ⟨ho',ha.trans ((mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_eq (by ring))⟩

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Uniform control at all intermediate radii, starting from a
differentiability point of the macroscopic limit shape. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {n R : ℕ} {c : Lattice} {α : ℝ} {p z : Plane}

theorem flat_displacement (hp : p ∈ openSquare) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∃ r₀ : ℕ, 0 < r₀ ∧
    ∀ {n : ℕ} {S : Finset Lattice} {W : ASM n} {c : Lattice} {R : ℕ},
      Fits n (2*R) (lowerCorner c R) → region (2*R) (lowerCorner c R) ⊆ S →
      Flat S W c R p η → ∀ r : ℕ, r₀ ≤ r → r ≤ R → MeanNear S W c p α r := by
  obtain ⟨θ,a,hθ,hu,ha,h⟩ := uniform_flat hp
  obtain ⟨η,hη,r₀,hr₀,hl⟩ := h (θ*α/12) (by positivity)
  refine ⟨η,hη,r₀,hr₀,?_⟩
  intro n S W c R fit hS hb r hr hR
  obtain ⟨t,ht,hT,q,hq,hh⟩ := hl fit hS hr hR (by simpa using ha.le) hb
  exact hh.displacement (by positivity) hq ht hT hu hα rfl

def Regular (z : Plane) : Prop :=
  z ∈ openSquare ∧ DifferentiableAt ℝ candidate z ∧
    AlternatingHeight.grad candidate z ∈ openSquare

theorem Regular.mean (hz : Regular z) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ c : Lattice, dist (meshPoint n c) z < ρ → ∀ W : ASM n,
      ∀ r : ℕ, r₀ ≤ r → r ≤ ⌊ρ*n⌋₊ →
        MeanNear (sites n) W c (AlternatingHeight.grad candidate z) α r := by
  obtain ⟨η,hη,r₀,hr₀,h⟩ := flat_displacement hz.2.2 hα
  obtain ⟨ρ,hρ,ha⟩ := initial_flatness hz.1 hz.2.1 hη
  refine ⟨ρ,hρ,r₀,hr₀,?_⟩
  filter_upwards [ha] with n hn
  intro c hc W
  obtain ⟨fit,hflat⟩ := hn c hc W
  exact h fit fit.region_subset hflat

theorem MeanNear.axis {r : ℕ} {S : Finset Lattice} {W : ASM n} {d : Lattice}
    (h : MeanNear S W c p α r) (hd : UnitDir d) :
    |Board.mean S W 0 (c+r • d) - Board.mean S W 0 c - planeAt p.1 p.2 (r • d)| ≤ α*r := by
  simpa only [add_sub_cancel_left] using h (c+r • d) (by
    rcases hd with rfl|rfl|rfl|rfl <;> simp [ex,ey,Sweep.mem_square])

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Interior displacement estimates for squares with a near-planar trace.
The boundary coupling controls the mean on the initial square. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Finset
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Embed Moves

variable {n s R : ℕ} {a c : Lattice} {W : ASM n} {p p₀ : Plane} {η : ℝ}

theorem pinned_mean (hη : 0 < η) : ∀ᶠ s : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {a : Lattice} {p : Plane}, Fits n s a → p ∈ openSquare →
    NearTrace (plane p.1 p.2) (Embed.restrict s a W) (η*s) →
    ∀ z ∈ latticeBox s s,
      |Board.mean (region s a) W a z - planeAt p.1 p.2 z| ≤ 2*η*s := by
  filter_upwards [uniform_error_eventually hη] with s hs
  intro n W a p fit hp h z hz
  let T := Embed.restrict s a W
  let f (X : boundaryClass T) := error (plane p.1 p.2) X.val
  have e := hs (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2) h
  change (𝔼 x : Fill T, f (trace x)) ≤ _ at e
  rw [Embed.uniform T f,← fit.uniform W f] at e
  rw [← Board.mean_restrict _ _ _ hz,
    ← Fintype.expect_const (ι := Board (region s a) W) (planeAt p.1 p.2 z),
    ← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply (expect_le_expect (g := fun x => f (fit.read x)) ?_).trans (e.trans_eq (by ring))
  intro x _
  exact le_error _ _ (box_iff.mpr hz)

def CoreBox (a : Lattice) (s : ℕ) (c : Lattice) :=
  ∀ z ∈ Sweep.square c (s/8), z-a ∈ latticeBox s s

theorem CoreBox.subregion (hb : CoreBox a s c) :
    region (2*(s/8)) (lowerCorner c (s/8)) ⊆ region s a := by
  intro x hx
  rw [mem_region,Moves.interior]
  have ht (y) (hy : y ∈ Sweep.square c (s/8)) := box_membership.mp (hb y hy)
  have h₁ := ht (lowerCorner c (s/8)) (by simp [Sweep.mem_square,lowerCorner]; rw [abs_le]; omega)
  have h₂ := ht (c.1+↑(s/8),c.2+↑(s/8)) (by simp [Sweep.mem_square]; rw [abs_le]; omega)
  simp only [mem_region,Moves.interior,lowerCorner,Prod.fst_sub,Prod.snd_sub] at hx h₁ h₂ ⊢
  omega

theorem CoreBox.fits (hb : CoreBox a s c) (fit : Fits n s a) :
    Fits n (2*(s/8)) (lowerCorner c (s/8)) := by
  intro x hx
  have hh := fit _ (box_iff.mpr (hb _ (corner_box.mpr (box_iff.mp hx))))
  rwa [add_sub_cancel] at hh

theorem pinned_flat (hη : 0 < η) : ∀ᶠ s : ℕ in atTop,
    ∀ {n : ℕ} {W : ASM n} {a c : Lattice} {p : Plane}, Fits n s a →
    CoreBox a s c → p ∈ openSquare →
    NearTrace (plane p.1 p.2) (Embed.restrict s a W) (η/16*s) →
    Flat (region s a) W c (s/8) p η := by
  filter_upwards [pinned_mean (show 0 < η/16 by positivity),eventually_ge_atTop 16] with s h hs
  intro n W a c p fit hb hp ht
  refine ⟨Board.mean (region s a) W 0 a - planeAt p.1 p.2 a,fun z hz => ?_⟩
  have h₀ := h fit hp ht _ (hb _ hz)
  rw [mean_reanchor,add_sub_cancel] at h₀
  have he : planeAt p.1 p.2 (z-a) = planeAt p.1 p.2 z - planeAt p.1 p.2 a := by
    simp [planeAt]
    ring
  rw [he] at h₀
  refine le_trans (le_of_eq (congrArg abs ?_)) (h₀.trans ?_)
  · ring
  have h₁ : (s:ℝ) ≤ 16 * ↑(s/8) := by exact_mod_cast (show s ≤ 16*(s/8) by omega)
  linarith only [mul_le_mul_of_nonneg_left h₁ hη.le]

end AlternatingHeight.Heat.SmoothGrid
