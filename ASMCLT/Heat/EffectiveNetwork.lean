module

public import ASMCLT.Heat.RecoveryWedge

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat.Network

section
/-! Locality and interpolation of the limiting gradient pairing. -/

variable {I : Type*} [Fintype I] {C : ℝ}

section Single
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    {b c t : ℝ} {F H : V → ℝ} {g : E → ℝ}

omit [Fintype V] [Fintype E] in
theorem bar_abs (h : ∀ x, |H x| ≤ C) (e : E) : |G.bar H e| ≤ C := by
  rw [bar,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_two]
  exact (abs_add_le _ _).trans (add_le_add (h _) (h _))

omit [Fintype V] in
theorem split_estimate {μ D : E → ℝ} (hm : ∀ x, 0 ≤ μ x) (hH : ∀ x, |H x| ≤ C)
    (χ : E → ℝ) :
    pair μ D (g * G.bar H)^2 ≤ 2 * (pair μ ((1 - χ)*D) ((1 - χ)*D) * (C^2 * pair μ g g) +
      pair μ D D * (C^2 * pair μ (χ*g) (χ*g))) := by
  have he : pair μ D (g * G.bar H) = pair μ ((1 - χ)*D) (g * G.bar H) +
      pair μ D ((χ*g) * G.bar H) := by
    rw [pair,pair,pair,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]; ring
  have hh (r q : E → ℝ) : pair μ r (q * G.bar H)^2 ≤ pair μ r r * (C^2 * pair μ q q) :=
    (pair_sq_le hm _ _).trans (mul_le_mul_of_nonneg_left
      (mul_l2 hm (G.bar_abs hH) q) (pair_nonneg hm _))
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (hh ((1 - χ)*D) g) (hh D (χ*g))) (by norm_num))
  linarith only [sq_nonneg (pair μ ((1 - χ)*D) (g * G.bar H) - pair μ D ((χ*g) * G.bar H))]

theorem smoothed_energy (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hf : pair (fun _ => c) F F ≤ C) :
    let u := G.D b (res (G.A b) t F)
    pair (G.markWeight b c) u u ≤ C/t := by
  dsimp only [markWeight]
  rw [← G.dirichlet_pair c hb.ne', le_div_iff₀ ht,mul_comm]
  exact ((G.A_prob hb hc).energy_bound ht.le F).trans hf

omit [Fintype V] in
theorem div_sum_scale (w : I → ℝ) (f : I → E → ℝ) :
    G.div (∑ i, w i • f i) = ∑ i, w i • G.div (f i) := by
  funext x
  simp only [div,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype V] in
theorem div_sum (f : I → E → ℝ) : G.div (∑ i, f i) = ∑ i, G.div (f i) := by
  simpa using G.div_sum_scale (fun _ : I => 1) f

end Single

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {l : Filter ι} {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    {H : ∀ n, V n → ℝ} {f g : ∀ n, E n → ℝ}

abbrev scoreGrad (G : ∀ n, Network (V n) (E n)) (b : ι → ℝ)
    (f : ∀ n, E n → ℝ) (p : ℝ × ι) :=
  (G p.2).D (b p.2) (smoothed (boardOp G b) (source G f) p)

/-- The first test is constant around the second. Marks crossing the fixed
collar may have vanishing total squared mass. -/
def Separated (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (f g : ∀ n, E n → ℝ) : Prop :=
  ∃ χ : ∀ n, E n → ℝ,
    Exterior l G b c χ (smoothed (boardOp G b) (source G f)) ∧
    Tendsto (fun n => pair ((G n).markWeight (b n) (c n)) (χ n * g n) (χ n * g n)) l (𝓝 0)

theorem Separated.zero {B : ℝ} (hs : Separated l G b c f g)
    (hb : ∀ᶠ n in l, 0 < b n) (hc : ∀ᶠ n in l, 0 < c n)
    (hH : ∀ᶠ n in l, ∀ x, |H n x| ≤ C)
    (hf : ∀ᶠ n in l, pair (boardWeight V c n) (source G f n) (source G f n) ≤ B)
    (hg : ∀ᶠ n in l, pair ((G n).markWeight (b n) (c n)) (g n) (g n) ≤ C) :
    Tendsto (weightedGradient G b c H f g) (shortTime l) (𝓝 0) := by
  obtain ⟨χ,hd,ht⟩ := hs
  have hx : Tendsto (fun p : ℝ × ι => B/p.1 * (C^2 *
      pair ((G p.2).markWeight (b p.2) (c p.2)) (χ p.2 * g p.2) (χ p.2 * g p.2)))
      (shortTime l) (𝓝 0) := by
    apply shortTime.limit (g := fun _ => 0) (f := fun t n => B/t * (C^2 *
      pair ((G n).markWeight (b n) (c n)) (χ n * g n) (χ n * g n))) tendsto_const_nhds
    intro t _
    simpa only [mul_zero] using (ht.const_mul (C^2)).const_mul (B/t)
  unfold Exterior at hd
  have hv := ((hd.mul_const (C^2 * C)).add hx).const_mul 2
  simp only [mul_zero,zero_mul,zero_add] at hv
  apply zero_of_sq_le hv
  filter_upwards [shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc,
    shortTime.size.eventually hH,shortTime.size.eventually hf,shortTime.size.eventually hg]
    with p hp h1 h2 h3 h4 h5
  have hm e := ((G p.2).markWeight_pos h1 h2 e).le
  apply ((G p.2).split_estimate (D := scoreGrad G b f p) (g := g p.2) hm h3 (χ p.2)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) (pair_nonneg hm _))
    (mul_le_mul_of_nonneg_right ((G p.2).smoothed_energy h1 h2 hp h4)
      (mul_nonneg (sq_nonneg _) (pair_nonneg hm _)))) (by norm_num)

def interpolate (a : I → ℝ) (f : I → ∀ n, E n → ℝ) (n : ι) := ∑ i, a i • f i n

omit [∀ n, Fintype (V n)] in
theorem weightedGradient_left (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (H : ∀ n, V n → ℝ) (f : I → ∀ n, E n → ℝ) (g : ∀ n, E n → ℝ)
    (a : I → ℝ) (p : ℝ × ι) :
    weightedGradient G b c H (interpolate a f) g p =
      ∑ i, a i * weightedGradient G b c H (f i) g p := by
  simp only [weightedGradient,smoothed,source,interpolate,div_sum_scale,map_sum,map_smul,
    pair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => by ring

omit [∀ n, Fintype (V n)] in
theorem weightedGradient_right (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (H : ∀ n, V n → ℝ) (f : ∀ n, E n → ℝ) (g : I → ∀ n, E n → ℝ)
    (a : I → ℝ) (p : ℝ × ι) :
    weightedGradient G b c H f (interpolate a g) p =
      ∑ i, a i * weightedGradient G b c H f (g i) p := by
  simp only [weightedGradient,interpolate,pair,Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => by ring

omit [∀ n, Fintype (V n)] in
theorem interpolate_limit {u : I → ∀ n, E n → ℝ} {A : I → I → ℝ}
    (h : ∀ i j, Tendsto (weightedGradient G b c H (u i) (u j)) (shortTime l) (𝓝 (A i j)))
    (d e : I → ℝ) :
    Tendsto (weightedGradient G b c H (interpolate d u) (interpolate e u))
      (shortTime l) (𝓝 (Effective.eval A d e)) := by
  have hh := tendsto_finsetSum univ fun i _ =>
    (tendsto_finsetSum univ fun j _ => (h i j).const_mul (e j)).const_mul (d i)
  have hu : (∑ i, d i * ∑ j, e j * A i j) = Effective.eval A d e := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hu] at hh
  apply hh.congr
  intro p
  rw [weightedGradient_left]
  exact sum_congr rfl fun i _ => by rw [weightedGradient_right]

variable {u : I → ∀ n, E n → ℝ} {A : I → I → ℝ} {d e : I → ℝ} {S : Finset (I × I)}
    {K w : ℝ}

/-- Geometry of a partition with support restricted to a liquid compact.
Only the sum of the retained hats needs to be constant where tested. -/
structure PartitionTest (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (u : I → ∀ n, E n → ℝ) (S : Finset (I × I)) (d e : I → ℝ) (w K C : ℝ) : Prop where
  norm : ∀ i, ∀ᶠ n in l, pair ((G n).markWeight (b n) (c n)) (u i n) (u i n) ≤ C
  off : ∀ i j, (i,j) ∉ S → Separated l G b c (u i) (u j)
  row : ∀ i, d i * e i ≠ 0 → Separated l G b c (interpolate 1 u) (u i)
  bound : ∀ p ∈ S, |Effective.bracket d e p| ≤ K * w
  size : w * (#S : ℝ) ≤ K
  pos : 0 ≤ w

theorem PartitionTest.mesh [l.NeBot] (h : PartitionTest l G b c u S d e w K C)
    (hh : BoardControl l G b c H C) (hs : ∀ᶠ n in l, ∀ x, |H n x| ≤ C)
    (hu : ∀ i, MarkControl l G b c (u i) C)
    (hlim : ∀ i j, Tendsto (weightedGradient G b c H (u i) (u j)) (shortTime l) (𝓝 (A i j)))
    (hlim' : ∀ i j, Tendsto (weightedGradient G b c H (u j) (u i)) (shortTime l) (𝓝 (A i j))) :
    Effective.Mesh A S d e w K := by
  have hn := shortTime_neBot (l := l)
  refine ⟨fun i j => tendsto_nhds_unique (hlim' i j) (hlim j i),?_,?_,h.bound,h.size,h.pos⟩
  · intro i hi
    have hrow : ∀ᶠ n in l, pair (boardWeight V c n) (source G (interpolate 1 u) n)
        (source G (interpolate 1 u) n) ≤ (Fintype.card I:ℝ) * (Fintype.card I * C) := by
      filter_upwards [hh.weight,eventually_all.mpr fun j => (hu j).second] with n hc hn
      have hm := sum_le_sum (s := univ) fun j _ => hn j
      rw [sum_const, card_univ, nsmul_eq_mul] at hm
      apply le_trans _ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
      simp only [pair,source,interpolate,Pi.one_apply,one_smul,div_sum,Finset.sum_apply] at hm ⊢
      rw [sum_comm (f := fun j x => boardWeight V c n x *
        ((G n).div (u j n) x * (G n).div (u j n) x)),mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum,mul_left_comm (Fintype.card I:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have he : (∑ _ : I, (1:ℝ)) = Fintype.card I := by simp
      rw [← sq,← he]
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun _ _ => zero_le_one) (fun _ _ => mul_self_nonneg _)
        (fun _ _ => le_of_eq (by rw [one_mul,sq]))
    have he := (h.row i hi).zero hh.pos hh.weight hs hrow (h.norm i)
    apply tendsto_nhds_unique _ he
    apply (tendsto_finsetSum univ fun j _ => hlim' i j).congr
    intro p
    rw [weightedGradient_left]
    simp
  · intro i j hij
    by_contra he
    exact hij (tendsto_nhds_unique (hlim i j)
      ((h.off i j he).zero hh.pos hh.weight hs (hu i).second (h.norm j)))
end

section
/-! Removing the centered board factor on a partition of the liquid. -/

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {l : Filter ι} {U : Ultrafilter ι} {G : ∀ n, Network (V n) (E n)}
    {b c : ι → ℝ} {H : ∀ n, V n → ℝ} {q f g : ∀ n, E n → ℝ} {K C B R : ℝ}

section Partition

variable {I : Type*} [Fintype I] {u : I → ∀ n, E n → ℝ} {S : Finset (I × I)}
    {d e : I → ℝ} {w : ℝ} {χ : ↥S → ∀ n, E n → ℝ}

/-- Data at one mesh size. The index S records only nearby pairs.
Quantities C, K are uniform in the mesh. The two budgets B, R go to zero. -/
structure LocalPartition (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (H : ∀ n, V n → ℝ) (q : ∀ n, E n → ℝ) (u : I → ∀ n, E n → ℝ)
    (S : Finset (I × I)) (χ : ↥S → ∀ n, E n → ℝ) (d e : I → ℝ)
    (w K C B R : ℝ) : Prop where
  mesh : PartitionTest l G b c u S d e w K C
  mark : ∀ i, MarkControl l G b c (u i) C
  direction : ∀ i, DirectionControl l G b c H (u i) C
  raw : ∀ i j, RawSymmetry l G b c H (u i) (u j)
  left : ∀ p : ↥S, BoxTest l G b c (χ p) (smoothed (boardOp G b) (source G (u p.val.1))) C
  right : ∀ p : ↥S, BoxTest l G b c (χ p) (smoothed (boardOp G b) (source G (u p.val.2))) C
  cuts : DivBudget l G c q χ w B
  density : DensityBudget l G b c (fun p : ↥S => u p.val.2) w R

def meshError (C K B R : ℝ) := K^3 * (2 * (4 * (C * B) + √(K * (C^3 * R))))

theorem LocalPartition.estimate
    (h : LocalPartition (U : Filter ι) G b c H q u S χ d e w K C B R)
    (hh : BoardControl (U : Filter ι) G b c H C)
    (hp : PoissonControl (U : Filter ι) G b c H q C)
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ x : ℝ, Tendsto (weightedGradient G b c H (interpolate d u) (interpolate e u))
      (shortTime (U : Filter ι)) (𝓝 x) ∧ x^2 ≤ meshError C K B R := by
  choose X Y hX hY h1 h2 using fun i j => weightedGradient_limits hh hp.bound
    (h.mark i) (h.mark j) (h.direction i) (h.direction j) (h.raw i j)
  let A := fun i j => X i j - Y i j
  have hm := h.mesh.mesh (A := A) hh hp.bound h.mark h1 h2
  refine ⟨Effective.eval A d e,interpolate_limit h1 d e,hm.estimate.trans ?_⟩
  have hx := defect_mass (I := ↥S) (f := fun p => u p.val.1) (g := fun p => u p.val.2)
    (X := fun p => X p.val.1 p.val.2) (Y := fun p => Y p.val.1 p.val.2)
    hm.pos hC hp hh h.cuts h.density h.left h.right
    (fun p => hX p.val.1 p.val.2) (fun p => hY p.val.1 p.val.2)
  rw [Fintype.card_coe] at hx
  have hk := (mul_nonneg hm.pos (Nat.cast_nonneg _)).trans hm.size
  exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right hm.size (mul_nonneg (pow_nonneg hC 3) hR))) _) (by norm_num)))
    (pow_nonneg hk _)

end Partition

theorem meshError_limit {α : Type*} {l : Filter α} {B R : α → ℝ}
    (hb : Tendsto B l (𝓝 0)) (hr : Tendsto R l (𝓝 0)) (C K : ℝ) :
    Tendsto (fun a => meshError C K (B a) (R a)) l (𝓝 0) := by
  have hv := ((((hb.const_mul C).const_mul 4).add
    (((hr.const_mul (C^3)).const_mul K).sqrt)).const_mul 2).const_mul (K^3)
  simpa only [meshError,mul_zero,Real.sqrt_zero,add_zero] using hv

section Single

variable {X Y : Type} [Fintype X] [Fintype Y] (P : Network X Y)
    {β γ t δ : ℝ} {F : X → ℝ} {u v : Y → ℝ}

/-- Two deterministic products of moments suffice for continuity.
In the first slot use C¹ smallness, in the second uniform smallness
and the same second-moment estimate. -/
def size (β γ : ℝ) (u v : Y → ℝ) :=
  let μ := fun _ : X => γ
  pair μ (P.div u) (P.div u) * pair μ (P.div v) (P.div v) +
    (∑ x, γ * P.div u x ^ 4) * pair μ (P.density β v) (P.density β v)

def continuityCost (C δ : ℝ) := 2 * (C^2 * δ + √(C^2 * δ))

theorem gradient_size (hb : 0 < β) (hc : 0 < γ) (ht : 0 ≤ t)
    (hH : ∀ x, |F x| ≤ C) (he : pair (fun _ => γ) F (P.A β F) ≤ C)
    (hs : P.size β γ u v ≤ δ) :
    let Z := res (P.A β) t (P.div u)
    pair (P.markWeight β γ) (P.D β Z) (v * P.bar F) ^ 2 ≤ continuityCost C δ := by
  let μ := fun _ : X => γ
  let Z := res (P.A β) t (P.div u)
  let W := P.density β v
  let D := pair μ (P.div v) (P.div v)
  let Y := pair μ W W
  let L := ∑ x, γ * P.div u x ^ 4
  have hp := P.A_prob hb hc
  have hm (x : X) : 0 ≤ μ x := hc.le
  have hD : 0 ≤ D := hp.sq_nonneg _
  have hY : 0 ≤ Y := hp.sq_nonneg _
  have hL : 0 ≤ L := sum_nonneg fun _ _ => by positivity
  have h1 : pair μ (P.div u) (P.div u) * D ≤ δ :=
    (le_add_of_nonneg_right (mul_nonneg hL hY)).trans hs
  have h2 : L * Y ≤ δ :=
    (le_add_of_nonneg_left (mul_nonneg (hp.sq_nonneg _) hD)).trans hs
  have h3 : pair μ (F * Z) (P.div v)^2 ≤ C^2 * δ := by
    apply (pair_sq_le hm _ _).trans
    apply (mul_le_mul_of_nonneg_right (pair_mul_le hm hH Z) hD).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (hp.res_l2 ht _) hD).trans h1) (sq_nonneg _)
  have h4 : pair μ Z (P.direction v F)^2 ≤ √(C^2 * δ) := by
    apply Real.le_sqrt_of_sq_le
    apply (pow_le_pow_left₀ (sq_nonneg _) (P.direction_sq hb hc Z F v) 2).trans
    rw [mul_pow]
    apply mul_le_mul (pow_le_pow_left₀ (hp.psd _) he 2) _ (sq_nonneg _) (sq_nonneg _)
    apply (pair_sq_le hm (Z * Z) W).trans
    have hz : pair μ (Z * Z) (Z * Z) ≤ L := by
      apply le_trans _ (hp.res_four ht (P.div u))
      exact le_of_eq (sum_congr rfl fun _ _ => by simp only [Z,μ,Pi.mul_apply]; ring)
    exact (mul_le_mul_of_nonneg_right hz hY).trans h2
  change pair ((γ / β) • P.mass) (P.D β Z) (v * P.bar F) ^ 2 ≤ _
  rw [P.product_rule γ hb.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by norm_num : (0:ℝ) ≤ 2))
  dsimp only [μ]
  linarith only [sq_nonneg (pair (fun _ => γ) (F * Z) (P.div v) +
    pair (fun _ => γ) Z (P.direction v F))]

end Single

variable {f' g' : ∀ n, E n → ℝ}

omit [∀ n, Fintype (V n)] in
theorem weightedGradient_sub (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (H : ∀ n, V n → ℝ) (f f' g g' : ∀ n, E n → ℝ) (p : ℝ × ι) :
    weightedGradient G b c H f g p - weightedGradient G b c H f' g' p =
      weightedGradient G b c H (f-f') g p + weightedGradient G b c H f' (g-g') p := by
  have hd (n : ι) : (G n).div ((f-f') n) = (G n).div (f n) - (G n).div (f' n) := by
    funext x
    simp only [div,Pi.sub_apply,mul_sub,sum_sub_distrib]
  dsimp only [weightedGradient,smoothed,source]
  rw [hd,map_sub,map_sub,Pi.sub_apply,sub_mul,pair_sub_left,pair_sub]
  ring

/-- One mesh at a prescribed accuracy. All moment and localization
statements only concern fixed tests as the board size increases. -/
inductive Approximation (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (H : ∀ n, V n → ℝ) (q f g : ∀ n, E n → ℝ) (C δ : ℝ) : Prop where
  | of_partition {I : Type} [Fintype I] {u : I → ∀ n, E n → ℝ} {S : Finset (I × I)}
      {χ : ↥S → ∀ n, E n → ℝ} {d e : I → ℝ} {w K B R : ℝ}
      (mesh : LocalPartition l G b c H q u S χ d e w K C B R)
      (pos : 0 ≤ R) (error : meshError C K B R ≤ δ)
      (left : ∀ᶠ n in l, (G n).size (b n) (c n) ((f - interpolate d u) n) (g n) ≤ δ)
      (right : ∀ᶠ n in l, (G n).size (b n) (c n) (interpolate d u n)
        ((g - interpolate e u) n) ≤ δ)

theorem Approximation.close {δ : ℝ} (h : Approximation (U : Filter ι) G b c H q f g C δ)
    (hh : BoardControl (U : Filter ι) G b c H C)
    (hp : PoissonControl (U : Filter ι) G b c H q C) (hC : 0 ≤ C) :
    ∃ f' g' : ∀ n, E n → ℝ, ∃ x : ℝ,
      Tendsto (weightedGradient G b c H f' g') (shortTime (U : Filter ι)) (𝓝 x) ∧
      x^2 ≤ δ ∧ (∀ᶠ n in (U : Filter ι), (G n).size (b n) (c n) ((f - f') n) (g n) ≤ δ) ∧
      ∀ᶠ n in (U : Filter ι), (G n).size (b n) (c n) (f' n) ((g - g') n) ≤ δ := by
  cases h with
  | of_partition mesh pos error left right =>
    obtain ⟨x,hx,hx'⟩ := mesh.estimate hh hp hC pos
    exact ⟨_,_,x,hx,hx'.trans error,left,right⟩

private theorem abs_small {x ε : ℝ} (he : 0 < ε) (h : x^2 < ε^2) : |x| < ε := by
  rwa [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' he]

/-- The conclusion of the centered small-box argument. -/
theorem centered_zero (hh : BoardControl (U : Filter ι) G b c H C)
    (hp : PoissonControl (U : Filter ι) G b c H q C) (hC : 0 ≤ C)
    (h : ∀ δ : ℝ, 0 < δ → Approximation (U : Filter ι) G b c H q f g C δ) :
    Tendsto (weightedGradient G b c H f g) (shortTime (U : Filter ι)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε/4 := by positivity
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun δ => continuityCost C δ) (𝓝[>] 0) (𝓝 0) := by
    have hc := h0.const_mul (C^2)
    simpa only [continuityCost,mul_zero,Real.sqrt_zero,add_zero] using (hc.add hc.sqrt).const_mul 2
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hd',hsmall⟩ := (hδ.and ((h0.eventually (gt_mem_nhds (pow_pos ep 2))).and
    (h1.eventually (gt_mem_nhds (pow_pos ep 2))))).exists
  obtain ⟨u,v,x,hx,hx',hu,hv⟩ := (h δ hd).close hh hp hC
  have h2 := abs_small ep (hx'.trans_lt hd')
  filter_upwards [shortTime.pos,shortTime.size.eventually hh.pos,shortTime.size.eventually hh.weight,
    shortTime.size.eventually hp.bound,shortTime.size.eventually hh.energy,
    shortTime.size.eventually hu,shortTime.size.eventually hv,Metric.tendsto_nhds.mp hx _ ep]
    with p ht hb hc hH hE hu' hv' hx''
  have h3 : |weightedGradient G b c H (f-u) g p| < ε/4 :=
    abs_small ep (((G p.2).gradient_size hb hc ht.le hH hE hu').trans_lt hsmall)
  have h4 : |weightedGradient G b c H u (g-v) p| < ε/4 :=
    abs_small ep (((G p.2).gradient_size hb hc ht.le hH hE hv').trans_lt hsmall)
  rw [Real.dist_eq,abs_lt] at hx''
  rw [abs_lt] at h2 h3 h4
  rw [Real.dist_eq,sub_zero,abs_lt]
  have hs := weightedGradient_sub G b c H f u g v p
  constructor <;> linarith only [h2,h3,h4,hs,hx'']
end

section
/-! The deterministic form of the two spatial tests, and its
factorization from a bounded random board field. -/

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {U : Ultrafilter ι} {G : ∀ n, Network (V n) (E n)}
    {b c : ι → ℝ} {H : ∀ n, V n → ℝ} {q f g : ∀ n, E n → ℝ} {C K L : ℝ}

def meanTerm (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (f g : ∀ n, E n → ℝ) (p : ℝ × ι) :=
  pair (boardWeight V c p.2) (source G g p.2) (smoothed (boardOp G b) (source G f) p)

def effective (U : Ultrafilter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (f g : ∀ n, E n → ℝ) := limUnder (shortTime (U : Filter ι)) (meanTerm G b c f g)

def ScoreBound (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (c : ι → ℝ)
    (f : ∀ n, E n → ℝ) (K : ℝ) :=
  ∀ᶠ n in l, pair (boardWeight V c n) (source G f n) (source G f n) ≤ K

section Limit

variable (hb : ∀ᶠ n in (U : Filter ι), 0 < b n) (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hf : ScoreBound (U : Filter ι) G c f K) (hg : ScoreBound (U : Filter ι) G c g L)

include hb hc hf

theorem effective_limit (hg : ScoreBound (U : Filter ι) G c g L) :
    Tendsto (meanTerm G b c f g) (shortTime (U : Filter ι)) (𝓝 (effective U G b c f g)) :=
  tendsto_nhds_limUnder (res_pair_ultra ((hb.and hc).mono fun n h => (G n).A_prob h.1 h.2) hf hg)

theorem effective_diag : 0 ≤ effective U G b c f f ∧ effective U G b c f f ≤ K := by
  have hn := shortTime_neBot (l := (U : Filter ι))
  have hx := effective_limit hb hc hf hf
  constructor
  · apply ge_of_tendsto hx
    filter_upwards [shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc]
      with p ht h1 h2
    exact ((G p.2).A_prob h1 h2).res_pair_nonneg ht.le _
  apply le_of_tendsto hx
  filter_upwards [shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc,
    shortTime.size.eventually hf] with p ht h1 h2 h3
  exact (((G p.2).A_prob h1 h2).res_pair_le ht.le _).trans h3

include hg

theorem effective_symm : effective U G b c f g = effective U G b c g f := by
  have hn := shortTime_neBot (l := (U : Filter ι))
  apply tendsto_nhds_unique (effective_limit hb hc hf hg)
  apply (effective_limit hb hc hg hf).congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc]
    with p ht h1 h2
  exact (((G p.2).A_prob h1 h2).res_symm ht.le _ _).trans (pair_comm _ _ _)

theorem effective_sq : effective U G b c f g ^ 2 ≤ L * K := by
  have hn := shortTime_neBot (l := (U : Filter ι))
  apply le_of_tendsto ((effective_limit hb hc hf hg).pow 2)
  filter_upwards [shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc,
    shortTime.size.eventually hf, shortTime.size.eventually hg] with p ht h1 h2 h3 h4
  have ha := (G p.2).A_prob h1 h2
  exact (pair_sq_le (fun _ => h2.le) _ _).trans
    (mul_le_mul h4 ((ha.res_l2 ht.le _).trans h3) (ha.sq_nonneg _)
      ((ha.sq_nonneg _).trans h4))

end Limit

def subtract (H : ∀ n, V n → ℝ) (m : ι → ℝ) (n : ι) (x : V n) := H n x - m n

theorem weightedGradient_subtract (G : ∀ n, Network (V n) (E n)) {b c : ι → ℝ}
    (H : ∀ n, V n → ℝ) (m : ι → ℝ) (f g : ∀ n, E n → ℝ)
    (p : ℝ × ι) (hb : 0 < b p.2) :
    weightedGradient G b c H f g p =
      weightedGradient G b c (subtract H m) f g p + m p.2 * meanTerm G b c f g p := by
  have he := (G p.2).adjoint_scaled (c p.2) hb.ne'
    (smoothed (boardOp G b) (source G f) p) (g p.2)
  rw [pair_comm _ _ ((G p.2).div _)] at he
  unfold meanTerm source
  rw [← he]
  simp only [weightedGradient,pair,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,bar,subtract]; ring

theorem factorization {m : ι → ℝ} {a : ℝ}
    (hh : BoardControl (U : Filter ι) G b c (subtract H m) C)
    (hp : PoissonControl (U : Filter ι) G b c (subtract H m) q C)
    (hC : 0 ≤ C) (hm : Tendsto m (U : Filter ι) (𝓝 a))
    (hf : ScoreBound (U : Filter ι) G c f K) (hg : ScoreBound (U : Filter ι) G c g L)
    (h : ∀ δ : ℝ, 0 < δ →
      Approximation (U : Filter ι) G b c (subtract H m) q f g C δ) :
    Tendsto (weightedGradient G b c H f g) (shortTime (U : Filter ι))
      (𝓝 (a * effective U G b c f g)) := by
  have hx := (centered_zero hh hp hC h).add ((hm.comp shortTime.size).mul
    (effective_limit hh.pos hh.weight hf hg))
  rw [zero_add] at hx
  apply hx.congr'
  exact (shortTime.size.eventually hh.pos).mono fun p hb =>
    (weightedGradient_subtract G H m f g p hb).symm
end

section
/-! Connect the localized marked resolvent to the estimates for
smooth fields used to remove the random factor. -/

variable {ι : Type*} {V E J : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
  [∀ n, Fintype (J n)] {l : Filter ι} {U : Ultrafilter ι} {G : ∀ n, Network (V n) (E n)}
  {b c : ι → ℝ} {H : ∀ n, V n → ℝ} {q f g χ : ∀ n, E n → ℝ} {C K L : ℝ}
  {A : ∀ n, Module.End ℝ (E n → ℝ)}

abbrev weights (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ) (n : ι) :=
  (G n).markWeight (b n) (c n)

def Evolves (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b : ι → ℝ)
    (A : ∀ n, Module.End ℝ (E n → ℝ)) (f : ∀ n, E n → ℝ) : Prop :=
  ∀ᶠ n in l, ∀ t, 0 ≤ t → scoreGrad G b f (t,n) = A n (res (A n) t (f n))

theorem evolves_gradient {z : ∀ n, J n → E n → ℝ} {a : ∀ n, J n → ℝ}
    (hb : ∀ᶠ n in l, 0 < b n)
    (hz : ∀ᶠ n in l, ∀ (F : V n → ℝ) i, ∑ e, z n i e * (G n).d F e = 0)
    (hM : ∀ᶠ n in l, ∀ e e', e ≠ e' → (G n).M (z n) (a n) e e' ≤ 0)
    (hk : ∀ᶠ n in l, ∀ e, 0 ≤ (G n).kappa (z n) (a n) e)
    (hf : ∀ᶠ n in l, ∃ X, f n = (G n).D (b n) X) :
    Evolves l G b (fun n => (G n).K (z n) (a n) (b n)) f := by
  filter_upwards [hb,hz,hM,hk,hf] with n hn h1 h2 h3 h4
  obtain ⟨X,hX⟩ := h4
  intro t ht
  dsimp only [scoreGrad,smoothed,source,boardOp]
  rw [hX]
  exact (G n).D_res_div_D (z n) (a n) (b n) hn h1 h2 h3 ht X

omit [∀ n, Fintype (V n)] in
theorem Evolves.exterior (he : Evolves l G b A f)
    (hl : Localized l (weights G b c) A f (1-χ)) :
    Exterior l G b c χ (smoothed (boardOp G b) (source G f)) := by
  apply hl.congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually he] with p hp hn
  rw [localMass,← hn _ hp.le]
  rfl

theorem Evolves.box (he : Evolves l G b A f) (hb : ∀ᶠ n in l, 0 < b n)
    (hc : ∀ᶠ n in l, 0 < c n)
    (hr : ∀ᶠ n in l, Reversible (weights G b c n) (A n))
    (hm : MarkControl l G b c f C) (hf : ∀ᶠ n in l, ∀ e, |f n e| ≤ C / 2)
    (hl : Localized l (weights G b c) A f (1-χ)) :
    BoxTest l G b c χ (smoothed (boardOp G b) (source G f)) C := by
  refine ⟨?_,he.exterior hl⟩
  intro t ht
  filter_upwards [he,hb,hc,hr,hm.second,hm.fourth,hf] with n he' hb' hc' hr' h2 h4 hf'
  have ha := (G n).A_prob hb' hc'
  refine ⟨(ha.res_l2 ht.le _).trans h2,(ha.res_four ht.le _).trans h4,?_⟩
  intro e
  change |scoreGrad G b f (t,n) e| ≤ C/t
  rw [he' t ht.le,le_div_iff₀ ht,mul_comm]
  exact (hr'.grad_bound ht.le hf' e).trans_eq (by ring)

def markedPair (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (A : ∀ n, Module.End ℝ (E n → ℝ)) (H : ∀ n, V n → ℝ) (f g : ∀ n, E n → ℝ)
    (p : ℝ × ι) := pair (weights G b c p.2) (A p.2 (res (A p.2) p.1 (f p.2)))
      (g p.2 * (G p.2).bar (H p.2))

theorem Evolves.factor {m : ι → ℝ} {a : ℝ} (he : Evolves (U : Filter ι) G b A f)
    (hh : BoardControl (U : Filter ι) G b c (subtract H m) C)
    (hp : PoissonControl (U : Filter ι) G b c (subtract H m) q C)
    (hC : 0 ≤ C) (hm : Tendsto m (U : Filter ι) (𝓝 a))
    (hf : ScoreBound (U : Filter ι) G c f K) (hg : ScoreBound (U : Filter ι) G c g L)
    (h : ∀ δ : ℝ, 0 < δ →
      Approximation (U : Filter ι) G b c (subtract H m) q f g C δ) :
    Tendsto (markedPair G b c A H f g) (shortTime (U : Filter ι))
      (𝓝 (a * effective U G b c f g)) := by
  apply (factorization hh hp hC hm hf hg h).congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually he] with p hp hn
  rw [markedPair,← hn _ hp.le]
  rfl
end

end AlternatingHeight.Heat.Network

end

noncomputable section
/-! Deterministic sampled matrix. Its coefficients come from the same
resolvent as the centered defect, evaluated at board weight one. -/

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace AlternatingHeight.Heat.Network

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {U : Ultrafilter ι} {G : ∀ n, Network (V n) (E n)}
    {b c : ι → ℝ} {f g : ∀ n, E n → ℝ} {C K L : ℝ}

section Fixed

variable {I : Type*} [Fintype I] {u : I → ∀ n, E n → ℝ} {S : Finset (I × I)}
    {d e : I → ℝ} {w : ℝ}
    (hb : ∀ᶠ n in (U : Filter ι), 0 < b n) (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)

include hb hc

theorem effective_one (hf : ScoreBound (U : Filter ι) G c f K)
    (hg : ScoreBound (U : Filter ι) G c g L) :
    Tendsto (weightedGradient G b c 1 f g) (shortTime (U : Filter ι))
      (𝓝 (effective U G b c f g)) := by
  apply (effective_limit hb hc hf hg).congr'
  filter_upwards [shortTime.size.eventually hb] with p hp
  have h1 : (G p.2).bar 1 = 1 := by funext e; simp [bar]
  dsimp only [weightedGradient,meanTerm,source,Pi.one_apply]
  rw [h1,mul_one,(G p.2).adjoint_scaled (c p.2) hp.ne',pair_comm]

theorem PartitionTest.effective_mesh (h : PartitionTest (U : Filter ι) G b c u S d e w K C)
    (hC : 1 ≤ C) (hμ : ∀ᶠ n in (U : Filter ι), (Fintype.card (V n) : ℝ) * c n ≤ C)
    (hu : ∀ i, MarkControl (U : Filter ι) G b c (u i) C) :
    Effective.Mesh (fun i j => effective U G b c (u i) (u j)) S d e w K := by
  have hh : BoardControl (U : Filter ι) G b c 1 C := by
    refine ⟨hb,hc,Eventually.of_forall fun n => ?_,?_⟩
    · simp [pair,boardOp,A_apply,lap,div,Network.d]
      exact zero_le_one.trans hC
    filter_upwards [hμ] with n hn
    simpa using hn
  have hs : ∀ᶠ n in (U : Filter ι), ∀ x : V n, |(1 : V n → ℝ) x| ≤ C :=
    Eventually.of_forall fun _ _ => by simpa using hC
  apply h.mesh hh hs hu
  · exact fun i j => effective_one hb hc (hu i).second (hu j).second
  intro i j
  rw [effective_symm hb hc (hu i).second (hu j).second]
  exact effective_one hb hc (hu j).second (hu i).second

theorem effective_interpolate (hu : ∀ i, ScoreBound (U : Filter ι) G c (u i) C)
    (d e : I → ℝ) :
    Tendsto (weightedGradient G b c 1 (interpolate d u) (interpolate e u))
      (shortTime (U : Filter ι))
      (𝓝 (Effective.eval (fun i j => effective U G b c (u i) (u j)) d e)) :=
  interpolate_limit (fun i j => effective_one hb hc (hu i) (hu j)) d e

end Fixed

theorem effective_abs (hb : ∀ᶠ n in (U : Filter ι), 0 < b n)
    (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hf : ScoreBound (U : Filter ι) G c f C) (hg : ScoreBound (U : Filter ι) G c g C)
    (hC : 0 ≤ C) : |effective U G b c f g| ≤ C := by
  rw [← Real.sqrt_sq_eq_abs,Real.sqrt_le_iff]
  exact ⟨hC,(effective_sq hb hc hf hg).trans_eq (sq _).symm⟩

theorem effective_error {f' g' : ∀ n, E n → ℝ} {δ x : ℝ}
    (hb : ∀ᶠ n in (U : Filter ι), 0 < b n) (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hf : ScoreBound (U : Filter ι) G c f K) (hg : ScoreBound (U : Filter ι) G c g L)
    (hx : Tendsto (weightedGradient G b c 1 f' g') (shortTime (U : Filter ι)) (𝓝 x))
    (hl : ∀ᶠ n in (U : Filter ι), (G n).size (b n) (c n) ((f-f') n) (g n) ≤ δ)
    (hr : ∀ᶠ n in (U : Filter ι), (G n).size (b n) (c n) (f' n) ((g-g') n) ≤ δ) :
    (x - effective U G b c f g)^2 ≤ 4 * continuityCost 1 δ := by
  have hn := shortTime_neBot (l := (U : Filter ι))
  apply le_of_tendsto ((hx.sub (effective_one hb hc hf hg)).pow 2)
  filter_upwards [shortTime.pos,shortTime.size.eventually hb,shortTime.size.eventually hc,
    shortTime.size.eventually hl,shortTime.size.eventually hr] with p ht hb' hc' hl' hr'
  have h1 : ∀ x, |(1 : V p.2 → ℝ) x| ≤ 1 := by simp
  have h2 : pair (fun _ => c p.2) 1 ((G p.2).A (b p.2) 1) ≤ 1 := by
    simp [pair,A_apply,lap,div,Network.d]
  have h3 : weightedGradient G b c 1 (f-f') g p ^ 2 ≤ continuityCost 1 δ :=
    (G p.2).gradient_size hb' hc' ht.le h1 h2 hl'
  have h4 : weightedGradient G b c 1 f' (g-g') p ^ 2 ≤ continuityCost 1 δ :=
    (G p.2).gradient_size hb' hc' ht.le h1 h2 hr'
  rw [sub_sq_comm,weightedGradient_sub]
  linarith only [h3,h4,sq_nonneg (weightedGradient G b c 1 (f-f') g p -
    weightedGradient G b c 1 f' (g-g') p)]

variable {α : Type*} {I : α → Type*} [∀ a, Fintype (I a)]
    {l : Filter α} {δ : α → ℝ} {u : ∀ a, I a → ∀ n, E n → ℝ}
    {d e : ∀ a, I a → ℝ}

def sampled (U : Ultrafilter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (u : ∀ a, I a → ∀ n, E n → ℝ) (a : α) (i j : I a) :=
  effective U G b c (u a i) (u a j)

theorem sampled_limit (hb : ∀ᶠ n in (U : Filter ι), 0 < b n)
    (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hf : ScoreBound (U : Filter ι) G c f K) (hg : ScoreBound (U : Filter ι) G c g L)
    (hu : ∀ᶠ a in l, ∀ i, ScoreBound (U : Filter ι) G c (u a i) C)
    (hd : Tendsto δ l (𝓝 0))
    (hl : ∀ᶠ a in l, ∀ᶠ n in (U : Filter ι), (G n).size (b n) (c n)
      ((f-interpolate (d a) (u a)) n) (g n) ≤ δ a)
    (hr : ∀ᶠ a in l, ∀ᶠ n in (U : Filter ι), (G n).size (b n) (c n)
      (interpolate (d a) (u a) n) ((g-interpolate (e a) (u a)) n) ≤ δ a) :
    Tendsto (fun a => Effective.eval (sampled U G b c u a) (d a) (e a))
      l (𝓝 (effective U G b c f g)) := by
  have hz : Tendsto (fun a => 4 * continuityCost 1 (δ a)) l (𝓝 0) := by
    simpa [continuityCost] using ((hd.add hd.sqrt).const_mul 2).const_mul 4
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply zero_of_sq_le hz
  filter_upwards [hu,hl,hr] with a hv h1 h2
  rw [Real.norm_eq_abs,sq_abs]
  exact effective_error hb hc hf hg (effective_interpolate hb hc hv (d a) (e a)) h1 h2

end AlternatingHeight.Heat.Network

end

noncomputable section
/-! Local matrix representation of the deterministic resolvent form.
The inputs concern the board moments, mesh geometry, localization
and interpolation errors at fixed mesh, independently of any board
field. -/

open Finset Filter MeasureTheory Module
open scoped Classical Topology

namespace AlternatingHeight.Heat.Network
open Effective

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Fintype D]
    {e : Basis D ℝ X} {Ω : Set X} {ι α : Type*} {U : Ultrafilter ι} {l : Ultrafilter α}
    {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ} {C L : ℝ}
    {I : α → Type*} [∀ i, Fintype (I i)] {r : α → ℝ}
    {P : ∀ i, Cells μ (I i) (r i ^ 2)} {p : ∀ i, I i → X}
    {S : ∀ i, Finset (I i × I i)} {z : ∀ i, I i → D → ℝ}
    {u : ∀ i, I i → ∀ n, E n → ℝ} {F : (X → ℝ) → ∀ n, E n → ℝ}

def limitForm (U : Ultrafilter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (F : (X → ℝ) → ∀ n, E n → ℝ) (φ ψ : X → ℝ) :=
  effective U G b c (F φ) (F ψ)

def ApproxInterpolants (U : Ultrafilter ι) (l : Ultrafilter α)
    (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (F : (X → ℝ) → ∀ n, E n → ℝ) (u : ∀ i, I i → ∀ n, E n → ℝ)
    (p : ∀ i, I i → X) (φ ψ : X → ℝ) :=
  ∃ δ : α → ℝ, Tendsto δ (l : Filter α) (𝓝 0) ∧
    (∀ᶠ i in (l : Filter α), ∀ᶠ n in (U : Filter ι),
      (G n).size (b n) (c n) ((F φ - interpolate (nodes (p i) φ) (u i)) n) (F ψ n) ≤ δ i) ∧
    (∀ᶠ i in (l : Filter α), ∀ᶠ n in (U : Filter ι),
      (G n).size (b n) (c n) (interpolate (nodes (p i) φ) (u i) n)
        ((F ψ - interpolate (nodes (p i) ψ) (u i)) n) ≤ δ i)

theorem local_matrix (ho : IsOpen Ω) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hb : ∀ᶠ n in (U : Filter ι), 0 < b n) (hc : ∀ᶠ n in (U : Filter ι), 0 < c n)
    (hμ : ∀ᶠ n in (U : Filter ι), (Fintype.card (V n) : ℝ) * c n ≤ C)
    (hf : ∀ φ, Effective.Test Ω φ → ∃ K, ScoreBound (U : Filter ι) G c (F φ) K)
    (hr : Tendsto r (l : Filter α) (𝓝 0))
    (hp : ∀ᶠ i in (l : Filter α), Filled Ω (P i) (p i) (L*r i))
    (hz : ∀ᶠ i in (l : Filter α), Sites e (p i) (z i) (S i) (r i) L)
    (hd : ∀ᶠ i in (l : Filter α), ∀ j,
      ((#{k | (j,k) ∈ S i} : ℝ) ≤ L) ∧
      ∀ k, (j,k) ∈ S i → ∀ a, |z i j a - z i k a| ≤ L)
    (hu : ∀ᶠ i in (l : Filter α), ∀ j, MarkControl (U : Filter ι) G b c (u i j) C)
    (hm : ∀ φ ψ, Effective.Test Ω φ → Effective.Test Ω ψ → ∃ K, ∀ᶠ i in (l : Filter α),
      PartitionTest (U : Filter ι) G b c (u i) (S i)
        (nodes (p i) φ) (nodes (p i) ψ) (r i ^ 2) K C)
    (ha : ∀ φ ψ, Effective.Test Ω φ → Effective.Test Ω ψ → ApproxInterpolants U l G b c F u p φ ψ) :
    ∃ A, OnRegion e μ Ω A (limitForm U G b c F) (L * ((1/2)*C*(L*L))) := by
  have h0 := zero_le_one.trans hC
  let B := sampled U G b c u
  have hB : ∀ᶠ i in (l : Filter α), ∀ j k, |B i j k| ≤ C :=
    hu.mono fun _ hi j k => effective_abs hb hc (hi j).second (hi k).second h0
  have hTest : Effective.Test Ω 0 := by
    refine ⟨contDiff_const,?_,?_⟩
    · simp [HasCompactSupport]
    · simp
  obtain ⟨K,hK⟩ := hm 0 0 hTest hTest
  have ht : ∀ᶠ i in (l : Filter α), ∀ j a b', |tensor (B i) (z i) j a b'| ≤
      L * ((1/2)*C*(L*L)) := by
    filter_upwards [hd,hB,hK,hu] with i hi hA hx ht
    have hm := hx.effective_mesh hb hc hC hμ ht
    intro j a b'
    apply (tensor_bound h0 hL (hA j) (fun k hk => (hi j).2 k (hm.locality _ _ hk)) a b').trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (hi j).1
    apply Nat.cast_le.mpr
    refine card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact hm.locality j k (mem_filter.mp hk).2
  apply local_field (P := P) e ho (by positivity) ht
  · intro φ h
    obtain ⟨K,hK⟩ := hf φ h
    exact (effective_diag hb hc hK).1
  intro φ ψ h h'
  obtain ⟨K,hφ⟩ := hf φ h
  obtain ⟨M,hψ⟩ := hf ψ h'
  obtain ⟨N,hN⟩ := hm φ ψ h h'
  obtain ⟨δ,hδ,h1,h2⟩ := ha φ ψ h h'
  apply smooth_consistent (K := N) h h' hr hL h0 hp hz
  · exact (hN.and hu).mono fun _ hi => hi.1.effective_mesh hb hc hC hμ hi.2
  · exact hB.mono fun _ hi t _ => hi t.1 t.2
  exact sampled_limit hb hc hφ hψ (hu.mono fun _ hi j => (hi j).second) hδ h1 h2

end AlternatingHeight.Heat.Network
