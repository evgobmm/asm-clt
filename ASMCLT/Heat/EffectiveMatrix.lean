module

public import ASMCLT.Heat.DirectionApprox
public import ASMCLT.Heat.NearPair

@[expose] public section

noncomputable section
/-! Symmetry and convergence of the weighted gradient pairing.
The raw cancellation is expressed in the form used by the square comparisons. -/

open Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Network

section Single

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

omit [Fintype V] in
theorem direction_eq_along (q : E → ℝ) (H : V → ℝ) : G.direction q H = G.along q H := by
  funext x
  refine sum_congr rfl fun e _ => ?_
  have ht : ((if G.src e = x then G.mass e else 0) +
      (if G.dst e = x then G.mass e else 0)) = G.touch x e * G.len e := by
    rw [touch,add_mul,ite_mul,ite_mul,zero_mul,add_comm,mass]
  rw [ht,Pi.mul_apply,d,jump]
  have := G.len_pos e
  field_simp

theorem direction_cancel (c : ℝ) (f g : E → ℝ) (H : V → ℝ) :
    pair (fun _ => c) (G.div f) (G.direction g H) -
      pair (fun _ => c) (G.div g) (G.direction f H) =
    c * ∑ x, (G.div f x * G.along g H x - G.div g x * G.along f H x) := by
  rw [G.direction_eq_along,G.direction_eq_along,pair,pair,← mul_sum,← mul_sum,
    ← mul_sub,← sum_sub_distrib]

end Single

variable {ι : Type*} {V E : ι → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {U : Ultrafilter ι} {G : ∀ i, Network (V i) (E i)}
    {b c : ι → ℝ} {H : ∀ i, V i → ℝ} {f g : ∀ i, E i → ℝ} {K C : ℝ}

def weightedGradient (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (f g : ∀ i, E i → ℝ) (p : ℝ × ι) :=
  let i := p.2
  pair ((c i / b i) • (G i).mass) ((G i).D (b i) (smoothed (boardOp G b) (source G f) p))
    (g i * (G i).bar (H i))

def firstTerm (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (f g : ∀ i, E i → ℝ) (p : ℝ × ι) :=
  pair (boardWeight V c p.2) (H p.2 * smoothed (boardOp G b) (source G f) p)
    (source G g p.2)

def projectedTerm (G : ∀ i, Network (V i) (E i)) (b c : ι → ℝ)
    (H : ∀ i, V i → ℝ) (f g : ∀ i, E i → ℝ) (p : ℝ × ι) :=
  pair (boardWeight V c p.2) (H p.2 * smoothed (boardOp G b) (source G f) p)
    (smoothed (boardOp G b) (source G g) p)

theorem weightedGradient_limit {l : Filter ι} {x y : ℝ}
    (hb : ∀ᶠ i in l, 0 < b i)
    (h1 : Tendsto (firstTerm G b c H f g) (shortTime l) (𝓝 x))
    (h2 : Tendsto (secondTerm G b c H f g) (shortTime l) (𝓝 y)) :
    Tendsto (weightedGradient G b c H f g) (shortTime l) (𝓝 (x-y)) := by
  apply (h1.sub h2).congr'
  filter_upwards [shortTime.size.eventually hb] with p hp
  exact ((G p.2).product_rule (c p.2) hp.ne' _ (H p.2) (g p.2)).symm

/-- All remaining hypotheses involve the board geometry or its moment
estimates. Both terms converge separately, and the first limit also
uses the product of the two resolvents, as needed for localization. -/
theorem weightedGradient_limits (hh : BoardControl (U : Filter ι) G b c H K)
    (hH : ∀ᶠ i in (U : Filter ι), ∀ x, |H i x| ≤ C)
    (hf : MarkControl (U : Filter ι) G b c f K) (hg : MarkControl (U : Filter ι) G b c g K)
    (df : DirectionControl (U : Filter ι) G b c H f K)
    (dg : DirectionControl (U : Filter ι) G b c H g K)
    (hraw : RawSymmetry (U : Filter ι) G b c H f g) :
    ∃ x y : ℝ,
      Tendsto (projectedTerm G b c H f g) (shortTime (U : Filter ι)) (𝓝 x) ∧
      Tendsto (secondTerm G b c H f g) (shortTime (U : Filter ι)) (𝓝 y) ∧
      Tendsto (weightedGradient G b c H f g) (shortTime (U : Filter ι)) (𝓝 (x-y)) ∧
      Tendsto (weightedGradient G b c H g f) (shortTime (U : Filter ι)) (𝓝 (x-y)) := by
  have hL := (hf.fourth.and hg.fourth).mono fun _ h => add_le_add h.1 h.2
  obtain ⟨x,h₁,h₁',hp⟩ := first_limits hh.rev hf.second hg.second hL hH hh.energy
  obtain ⟨y,h₂⟩ := second_limit hh hf hg
  have h₂' : Tendsto (secondTerm G b c H g f) (shortTime (U : Filter ι)) (𝓝 y) := by
    simpa only [sub_zero,sub_sub_cancel] using h₂.sub (second_symm hh hf hg df dg hraw)
  exact ⟨x,y,hp,h₂,weightedGradient_limit hh.pos h₁ h₂,
    weightedGradient_limit hh.pos h₁' h₂'⟩

end AlternatingHeight.Heat.Network

end

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat

section
/-! Localizing one marked field simultaneously at a family of centers. -/

namespace Links

variable {E I : Type*} [Fintype E] [Fintype I] {μ : E → ℝ} {A : Module.End ℝ (E → ℝ)}
  {c : E → E → ℝ} {k : E → ℝ} {w R L : ℝ} (h : Links μ A c k)

/-- Weighted second moment of the jump lengths (d already denotes
squared distance). The spatial weight can vanish off a compact set. -/
def spread (c d : E → E → ℝ) (p : E → ℝ) :=
  (∑ x, ∑ y, c x y * (p x ^ 2 * d x y)) / 2

include h

private theorem cut_move (p : E → ℝ) (χ : I → E → ℝ)
    (hw : 0 ≤ w) (hχ : ∀ x, w * ∑ i, χ i x ^ 2 ≤ R)
    (d : E → E → ℝ) (hd : ∀ x y, w * ∑ i, (χ i x - χ i y) ^ 2 ≤ L * d x y)
    (x y : E) :
    w * ∑ i, c x y * (((p * χ i) x - (p * χ i) y) * ((p * χ i) x - (p * χ i) y)) ≤
      2 * (R * (c x y * ((p x - p y) * (p x - p y))) +
        L * (c x y * (p x ^ 2 * d x y))) := by
  let u := fun i => 2 * c x y * (χ i y ^ 2 * (p x - p y) ^ 2 +
    (χ i x - χ i y) ^ 2 * p x ^ 2)
  apply le_trans (b := w * ∑ i, u i)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hw
    dsimp only [u,Pi.mul_apply]
    linarith only [mul_nonneg (h.nonneg x y)
      (sq_nonneg (χ i y * (p x - p y) - p x * (χ i x - χ i y)))]
  dsimp only [u]
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (hχ y)
    (mul_nonneg (h.nonneg x y) (sq_nonneg (p x - p y))),
    mul_le_mul_of_nonneg_right (hd x y) (mul_nonneg (h.nonneg x y) (sq_nonneg (p x)))]

theorem cutoffs (p : E → ℝ) (χ : I → E → ℝ) (hw : 0 ≤ w) (hr : 0 ≤ R)
    (hχ : ∀ x, w * ∑ i, χ i x ^ 2 ≤ R)
    (d : E → E → ℝ) (hd : ∀ x y, w * ∑ i, (χ i x - χ i y) ^ 2 ≤ L * d x y) :
    w * ∑ i, pair μ (p * χ i) (A (p * χ i)) ≤ 2 * (R * pair μ p (A p) + L * spread c d p) := by
  have hk : w * (∑ i, ∑ x, k x * ((p * χ i) x * (p * χ i) x)) ≤
      2 * R * ∑ x, k x * (p x * p x) := by
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [Pi.mul_apply,← sq,mul_pow,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ((hχ x).trans (show R ≤ 2*R by linarith))
      (mul_nonneg (h.kill x) (sq_nonneg (p x)))]
  have hm := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => h.cut_move p χ hw hχ d hd x y
  simp only [← mul_sum, sum_add_distrib] at hm
  simp only [h.form, sum_add_distrib, div_eq_mul_inv, ← sum_mul, spread]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun i x => ∑ y, c x y * (((p * χ i) x - (p * χ i) y) * ((p * χ i) x - (p * χ i) y)))]
  have he (x : E) :
      ∑ i, ∑ y, c x y * (((p * χ i) x - (p * χ i) y) * ((p * χ i) x - (p * χ i) y)) =
      ∑ y, ∑ i, c x y * (((p * χ i) x - (p * χ i) y) * ((p * χ i) x - (p * χ i) y)) := sum_comm
  simp_rw [he]
  simp only [← mul_sum]
  linarith only [hk,hm]

end Links
end

section
/-! Testing the divergence against a clipped product in a small box. -/

variable {X : Type*} [Fintype X] {m : X → ℝ}

theorem clip_l2_tail (hm : ∀ x, 0 ≤ m x) {J : ℝ} (hj : 0 ≤ J) (F : X → ℝ) :
    J ^ 2 * pair m (F - clip J ∘ F) (F - clip J ∘ F) ≤ ∑ x, m x * F x ^ 4 := by
  rw [pair,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm,← sq]
  apply mul_le_mul_of_nonneg_left _ (hm x)
  have h := pow_le_pow_left₀ (mul_nonneg hj (abs_nonneg _)) (clip_error hj (F x)) 2
  rw [mul_pow,sq_abs,← sq (F x),← pow_mul] at h
  exact h

theorem clip_moment (hm : ∀ x, 0 ≤ m x) {J : ℝ} (hj : 0 ≤ J) (F : X → ℝ) :
    ∑ x, m x * (clip J (F x)) ^ 4 ≤ ∑ x, m x * F x ^ 4 := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hm x)
  have hv := pow_le_pow_left₀ (abs_nonneg _) (clip_abs hj (F x)) 4
  simpa only [(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs] using hv

theorem product_moment (hm : ∀ x, 0 ≤ m x) {F G : X → ℝ} {C : ℝ}
    (hf : ∑ x, m x * F x ^ 4 ≤ C) (hg : ∑ x, m x * G x ^ 4 ≤ C) :
    pair m (F * G) (F * G) ≤ C := by
  have h : 2 * pair m (F * G) (F * G) ≤
      (∑ x, m x * F x ^ 4) + ∑ x, m x * G x ^ 4 := by
    rw [pair,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [Pi.mul_apply]
    linarith only [mul_nonneg (hm x) (sq_nonneg (F x ^ 2 - G x ^ 2))]
  linarith

def clipProd (J : ℝ) (F G : X → ℝ) := (clip J ∘ F) * (clip J ∘ G)

private theorem clip_left (hm : ∀ x, 0 ≤ m x) {J C : ℝ} (hj : 0 < J)
    {H F G : X → ℝ} (hH : ∀ x, |H x| ≤ C)
    (hf : ∑ x, m x * F x ^ 4 ≤ C) (hg : pair m G G ≤ C) :
    |pair m (F - clip J ∘ F) (H * G)| ≤ C ^ 2 / J := by
  have hw := (pair_mul_le hm hH G).trans
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  rw [le_div_iff₀ hj,mul_comm,← abs_of_pos hj,← abs_mul,abs_of_pos hj]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs,mul_pow]
  apply (mul_le_mul_of_nonneg_left (pair_sq_le hm _ _) (sq_nonneg J)).trans
  rw [← mul_assoc]
  have h := (clip_l2_tail hm hj.le F).trans hf
  exact (mul_le_mul h hw (pair_nonneg hm _) ((pair_nonneg hm _).trans hg)).trans_eq (by ring)

theorem clip_defect (hm : ∀ x, 0 ≤ m x) {J C : ℝ} (hj : 0 < J)
    {H F G : X → ℝ} (hH : ∀ x, |H x| ≤ C)
    (hf : ∑ x, m x * F x ^ 4 ≤ C) (hg : ∑ x, m x * G x ^ 4 ≤ C)
    (hf' : pair m F F ≤ C) (hg' : pair m G G ≤ C) :
    |pair m (H * F) G - pair m H (clipProd J F G)| ≤ 2 * (C ^ 2 / J) := by
  have he : pair m (H * F) G - pair m H (clipProd J F G) =
      pair m (F - clip J ∘ F) (H * G) + pair m (G - clip J ∘ G) (H * (clip J ∘ F)) := by
    rw [pair,pair,pair,pair,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,Pi.sub_apply,clipProd]; ring
  rw [he,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (clip_left hm hj hH hf hg')
    (clip_left hm hj hH hg ((clip_l2 hm hj.le F).trans hf')))

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E) {b c J : ℝ}

omit [Fintype V] [Fintype E] in
theorem D_clip (b : ℝ) (J : ℝ) (F : V → ℝ) (e : E) :
    |G.D b (clip J ∘ F) e| ≤ |G.D b F e| := by
  simp only [D_apply,d,Function.comp_apply,abs_mul,abs_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (clip_diff _ _ _)
    (abs_nonneg _)) (abs_nonneg _)

omit [Fintype V] [Fintype E] in
theorem bar_clip (hj : 0 ≤ J) (F : V → ℝ) (e : E) : |G.bar (clip J ∘ F) e| ≤ J := by
  rw [bar,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    mul_two]
  exact (abs_add_le _ _).trans (add_le_add (clip_bound hj _) (clip_bound hj _))

omit [Fintype V] [Fintype E] in
theorem D_clipProd (b : ℝ) (hj : 0 ≤ J) (F H : V → ℝ) (e : E) :
    |G.D b (clipProd J F H) e| ≤ (|G.D b F e| + |G.D b H e|) * J := by
  rw [clipProd,G.D_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,add_mul,add_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (G.D_clip b J _ _) (G.bar_clip hj _ _)
    (abs_nonneg _) (abs_nonneg _)) (mul_le_mul (G.D_clip b J _ _)
      (G.bar_clip hj _ _) (abs_nonneg _) (abs_nonneg _))

omit [Fintype V] in
theorem clipProd_energy (b : ℝ) {μ : E → ℝ} (hm : ∀ e, 0 ≤ μ e) (hj : 0 ≤ J)
    (φ : E → ℝ) (F H : V → ℝ) :
    let u := φ * G.D b (clipProd J F H)
    let f := φ * G.D b F
    let g := φ * G.D b H
    pair μ u u ≤ (pair μ f f + pair μ g g) * (2 * J ^ 2) := by
  dsimp only [pair]
  rw [← sum_add_distrib,sum_mul]
  refine sum_le_sum fun e _ => ?_
  simp only [Pi.mul_apply,← sq,mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (G.D_clipProd b hj F H e) 2
  rw [sq_abs,mul_pow] at hh
  have he : (|G.D b F e| + |G.D b H e|)^2 ≤
      2 * ((G.D b F e)^2 + (G.D b H e)^2) := by
    rw [add_sq,sq_abs,sq_abs]
    have h := sq_nonneg (|G.D b F e| - |G.D b H e|)
    rw [sub_sq,sq_abs,sq_abs] at h
    linarith
  have hv := hh.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (hm e) (sq_nonneg (φ e)))]

omit [Fintype V] in
private theorem tail_sq {μ q v : E → ℝ} (hm : ∀ e, 0 ≤ μ e) {T C S : ℝ} (ht : 0 < T)
    (hS : 0 ≤ S) (hv : ∀ e, |v e| ≤ S) (hq : pair μ q q ≤ C) :
    pair μ v (q - clip T ∘ q) ^ 2 ≤ (S * (C / T)) ^ 2 := by
  have hc : ∑ e, μ e * |q e - clip T (q e)| ≤ C / T := by
    rw [le_div_iff₀ ht,mul_comm]
    exact (clip_l1 hm ht.le q).trans hq
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hS)
  rw [pair,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e _ => ?_
  rw [abs_mul,abs_of_nonneg (hm e),abs_mul,mul_left_comm S]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv e) (abs_nonneg _)) (hm e)

def energyOff (b : ℝ) (μ χ : E → ℝ) (F : V → ℝ) :=
  pair μ ((1 - χ) * G.D b F) ((1 - χ) * G.D b F)

omit [Fintype V] in
private theorem exterior_sq {μ p : E → ℝ} (hm : ∀ e, 0 ≤ μ e)
    (b : ℝ) {C : ℝ} (hj : 0 ≤ J) (χ : E → ℝ) (F H : V → ℝ) (hp : pair μ p p ≤ C) :
    pair μ (G.D b (clipProd J F H)) (p - p * χ) ^ 2 ≤
      (G.energyOff b μ χ F + G.energyOff b μ χ H) * (2 * J ^ 2) * C := by
  have he (v : E → ℝ) : pair μ v (p - p * χ) = pair μ ((1 - χ) * v) p := by
    exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]; ring
  rw [he]
  have hh := G.clipProd_energy b hm hj (1 - χ) F H
  exact (pair_sq_le hm _ _).trans (mul_le_mul hh hp (pair_nonneg hm _) ((pair_nonneg hm _).trans hh))

def markWeight (b c : ℝ) := (c / b) • G.mass

omit [Fintype V] [Fintype E] in
theorem markWeight_pos (hb : 0 < b) (hc : 0 < c) (e : E) : 0 < G.markWeight b c e :=
  mul_pos (div_pos hc hb) (G.mass_pos _)

def divNorm (c : ℝ) (p : E → ℝ) := pair (fun _ => c) (G.div p) (G.div p)

structure SmoothedBound (G : Network V E) (b c C S : ℝ) (F : V → ℝ) : Prop where
  second : pair (fun _ => c) F F ≤ C
  fourth : ∑ x, c * F x ^ 4 ≤ C
  grad : ∀ e, |G.D b F e| ≤ S

/-- Main estimate at fixed size, clipping levels J,T and resolvent
time (encoded by S). -/
theorem box_defect {C S T : ℝ} (hb : 0 < b) (hc : 0 < c) (hj : 0 < J)
    (ht : 0 < T) (hs : 0 ≤ S) {F U H : V → ℝ} (hf : G.SmoothedBound b c C S F)
    (hu : G.SmoothedBound b c C S U) (hH : ∀ x, |H x| ≤ C)
    {q : E → ℝ} (hd : G.div q = H) (hq : pair (G.markWeight b c) q q ≤ C) (χ : E → ℝ) :
    let m := G.markWeight b c
    pair (fun _ => c) (H * F) U ^ 2 ≤ 4 * ((2 * (C ^ 2 / J)) ^ 2 +
      ((2*S*J) * (C / T)) ^ 2 +
      (G.energyOff b m χ F + G.energyOff b m χ U) * (2 * J ^ 2) * C +
      C * G.divNorm c ((clip T ∘ q) * χ)) := by
  let m := G.markWeight b c
  let μ := fun _ : V => c
  let p := clip T ∘ q
  let v := clipProd J F U
  let a := pair μ (H * F) U - pair μ H v
  let d := pair m (G.D b v) (q - p)
  let w := pair m (G.D b v) (p - p * χ)
  let y := pair μ v (G.div (p * χ))
  have hm (e : E) : 0 ≤ m e := (G.markWeight_pos hb hc e).le
  have hμ (x : V) : 0 ≤ μ x := hc.le
  have ha : a^2 ≤ (2 * (C^2/J))^2 := sq_le_sq.mpr
    ((clip_defect hμ hj hH hf.fourth hu.fourth hf.second hu.second).trans (le_abs_self _))
  have hv (e : E) : |G.D b v e| ≤ 2*S*J := by
    apply (G.D_clipProd b hj.le F U e).trans
    rw [two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add (hf.grad e) (hu.grad e)) hj.le
  have hd' : d^2 ≤ ((2*S*J) * (C / T))^2 := tail_sq hm ht (by positivity) hv hq
  have hw := G.exterior_sq hm b hj.le χ F U ((clip_l2 hm ht.le q).trans hq)
  have hm' : pair μ v v ≤ C := product_moment hμ
    ((clip_moment hμ hj.le F).trans hf.fourth) ((clip_moment hμ hj.le U).trans hu.fourth)
  have hy : y^2 ≤ C * G.divNorm c (p * χ) := (pair_sq_le hμ v _).trans
    (mul_le_mul_of_nonneg_right hm' (pair_nonneg hμ _))
  have he : pair μ (H * F) U = a + d + w + y := by
    unfold a d w y
    rw [pair_sub,pair_sub]
    have ea : pair m (G.D b v) q = pair μ H v := by
      exact (G.adjoint_scaled c hb.ne' v q).trans (by rw [hd,pair_comm])
    have eb : pair m (G.D b v) (p * χ) = pair μ v (G.div (p * χ)) :=
      G.adjoint_scaled c hb.ne' v _
    linarith only [ea,eb]
  dsimp only
  rw [he]
  have h4 : (a + d + w + y)^2 ≤ 4 * (a^2 + d^2 + w^2 + y^2) := by
    linarith only [sq_nonneg (a - d),sq_nonneg (w - y),sq_nonneg (a+d-w-y)]
  exact h4.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add ha hd') hw) hy) (by norm_num))

end Network
end

end AlternatingHeight.Heat

end

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat.Network

section
/-! The two limits of the small box argument, keeping the clipping of
the Poisson field inside the limit in time. -/

variable {I : Type*} [Fintype I] {w C B : ℝ}

section Single
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    {b c S J T D : ℝ} {F U : I → V → ℝ} {H : V → ℝ} {q : E → ℝ} {χ : I → E → ℝ}

theorem family_defect (hb : 0 < b) (hc : 0 < c) (hj : 0 < J)
    (ht : 0 < T) (hs : 0 ≤ S) (hw : 0 ≤ w) (hC : 0 ≤ C) (hD : 2*S*J * (C / T) ≤ D)
    (hf : ∀ i, G.SmoothedBound b c C S (F i)) (hu : ∀ i, G.SmoothedBound b c C S (U i))
    (hH : ∀ x, |H x| ≤ C) (hd : G.div q = H) (hq : pair (G.markWeight b c) q q ≤ C)
    (hp : w * ∑ i, G.divNorm c ((clip T ∘ q) * χ i) ≤ B) :
    let m := G.markWeight b c
    w * ∑ i, pair (fun _ => c) (H * F i) (U i) ^ 2 ≤
      4 * (w * Fintype.card I * ((2 * (C ^ 2 / J)) ^ 2 + D ^ 2) +
        w * (∑ i, (G.energyOff b m (χ i) (F i) + G.energyOff b m (χ i) (U i))) *
          (2 * J ^ 2) * C + C * B) := by
  have h := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ =>
      G.box_defect hb hc hj ht hs (hf i) (hu i) hH hd hq (χ i)) hw
  simp only [← mul_sum, sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at h
  dsimp only
  rw [sum_add_distrib]
  have h1 := pow_le_pow_left₀ (by positivity) hD 2
  linarith only [h,mul_le_mul_of_nonneg_left hp hC,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ w * Fintype.card I by positivity)]

end Single

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {l : Filter ι} {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    {H : ∀ n, V n → ℝ} {q : ∀ n, E n → ℝ}
    {χ : I → ∀ n, E n → ℝ} {F U : I → ∀ p : ℝ × ι, V p.2 → ℝ} {X : I → ℝ}

structure PoissonControl (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (H : ∀ n, V n → ℝ) (q : ∀ n, E n → ℝ) (C : ℝ) : Prop where
  pos : ∀ᶠ n in l, 0 < b n
  weight : ∀ᶠ n in l, 0 < c n
  bound : ∀ᶠ n in l, ∀ x, |H n x| ≤ C
  div : ∀ᶠ n in l, (G n).div (q n) = H n
  norm : ∀ᶠ n in l, pair ((G n).markWeight (b n) (c n)) (q n) (q n) ≤ C

def DivBudget (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (c : ι → ℝ)
    (q : ∀ n, E n → ℝ) (χ : I → ∀ n, E n → ℝ) (w B : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ᶠ n in l,
    w * ∑ i, (G n).divNorm (c n) ((clip T ∘ q n) * χ i n) ≤ B

def Exterior (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (χ : ∀ n, E n → ℝ) (F : ∀ p : ℝ × ι, V p.2 → ℝ) : Prop :=
  Tendsto (fun p : ℝ × ι => (G p.2).energyOff (b p.2)
    ((G p.2).markWeight (b p.2) (c p.2)) (χ p.2) (F p)) (shortTime l) (𝓝 0)

structure BoxTest (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (χ : ∀ n, E n → ℝ) (F : ∀ p : ℝ × ι, V p.2 → ℝ) (C : ℝ) : Prop where
  bound : ∀ t, 0 < t → ∀ᶠ n in l, (G n).SmoothedBound (b n) (c n) C (C/t) (F (t,n))
  exterior : Exterior l G b c χ F

private theorem choose_T {C S J ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ 2*S*J * (C / T) ≤ ε := by
  let T := max 1 (2*S*J*C/ε)
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨T,ht,?_⟩
  rw [← mul_div_assoc, div_le_iff₀ ht, mul_comm ε]
  exact (div_le_iff₀ he).mp (le_max_right _ _)

theorem projected_budget [l.NeBot] (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hh : PoissonControl l G b c H q C) (hb : DivBudget l G c q χ w B)
    (hf : ∀ i, BoxTest l G b c (χ i) (F i) C) (hu : ∀ i, BoxTest l G b c (χ i) (U i) C)
    (hx : ∀ i, Tendsto (fun p : ℝ × ι => pair (boardWeight V c p.2)
      (H p.2 * F i p) (U i p)) (shortTime l) (𝓝 (X i))) :
    w * ∑ i, X i ^ 2 ≤ 4 * (C * B) := by
  have hne := shortTime_neBot (l := l)
  have h1 := (tendsto_finsetSum univ fun i _ => (hx i).pow 2).const_mul w
  have h2 := tendsto_finsetSum univ fun i _ =>
    (show Tendsto _ _ _ from (hf i).exterior).add (hu i).exterior
  simp only [zero_add, sum_const_zero] at h2
  have eh (δ : ℝ) (hd : 0 < δ) :
      w * ∑ i, X i ^ 2 ≤ 4 * (w * Fintype.card I * ((2 * (C ^ 2 / (1/δ))) ^ 2 + δ ^ 2) +
        C * B) := by
    let J := 1/δ
    have hj : 0 < J := by unfold J; positivity
    let R := w * Fintype.card I * ((2 * (C ^ 2 / J)) ^ 2 + δ ^ 2)
    have h3 := (((((h2.const_mul w).mul_const (2 * J ^ 2)).mul_const C).const_add R).add_const
      (C * B)).const_mul 4
    simp only [mul_zero,zero_mul,add_zero] at h3
    apply le_of_tendsto_of_tendsto h1 h3
    unfold EventuallyLE
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    obtain ⟨T,hT,hD⟩ := choose_T (C := C) (S := C/t) (J := J) hd
    filter_upwards [hh.pos,hh.weight,hh.bound,hh.div,hh.norm,hb T hT,
      eventually_all.mpr fun i => (hf i).bound t ht',eventually_all.mpr fun i =>
        (hu i).bound t ht'] with n hb' hc hH hq hn hp hf' hu'
    exact (G n).family_defect hb' hc hj hT (div_nonneg hC ht'.le) hw hC hD
      (F := fun i => F i (t,n)) (U := fun i => U i (t,n)) (χ := fun i => χ i n)
      hf' hu' hH hq hn hp
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have h4 := ((((((h0.const_mul (C^2)).const_mul 2).pow 2).add (h0.pow 2)).const_mul
    (w * Fintype.card I)).add_const (C*B)).const_mul 4
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add] at h4
  apply ge_of_tendsto h4
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simpa only [one_div,div_inv_eq_mul] using eh δ hδ
end

section
/-! The centered weighted-gradient matrix has negligible total mass
against products of first differences. -/

variable {I : Type*} [Fintype I] {w C B R : ℝ}

section Single
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    {b c : ℝ} {F H : V → ℝ}

theorem direction_fourth (hb : 0 < b) (hc : 0 < c)
    (hf : ∑ x, c * F x ^ 4 ≤ C) (hH : pair (fun _ => c) H (G.A b H) ≤ C) (g : E → ℝ) :
    pair (fun _ => c) F (G.direction g H)^4 ≤
      C^3 * pair (fun _ => c) (G.density b g) (G.density b g) := by
  let m := fun _ : V => c
  have he : pair m (F * F) (F * F) ≤ C := by
    apply le_trans _ hf
    exact le_of_eq (sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,m]; ring)
  rw [show 4 = 2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (G.direction_sq hb hc F H g) 2).trans
  rw [mul_pow, show C^3 = C^2 * C by ring, mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ ((G.A_prob hb hc).psd _) hH 2) ?_ (sq_nonneg _) (sq_nonneg _)
  exact (pair_sq_le (fun _ => hc.le) _ _).trans
    (mul_le_mul_of_nonneg_right he (pair_nonneg (fun _ => hc.le) _))

end Single

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {l : Filter ι} {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    {H : ∀ n, V n → ℝ} {q : ∀ n, E n → ℝ}
    {χ f g : I → ∀ n, E n → ℝ} {X Y : I → ℝ}

def DensityBudget (l : Filter ι) (G : ∀ n, Network (V n) (E n)) (b c : ι → ℝ)
    (g : I → ∀ n, E n → ℝ) (w R : ℝ) : Prop :=
  ∀ᶠ n in l, w * (∑ i, pair (boardWeight V c n)
    ((G n).density (b n) (g i n)) ((G n).density (b n) (g i n))) ≤ R

theorem second_budget [l.NeBot] (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hh : BoardControl l G b c H C)
    (hf : ∀ i, BoxTest l G b c (χ i) (smoothed (boardOp G b) (source G (f i))) C)
    (hd : DensityBudget l G b c g w R)
    (hy : ∀ i, Tendsto (secondTerm G b c H (f i) (g i)) (shortTime l) (𝓝 (Y i))) :
    w * ∑ i, Y i ^ 4 ≤ C^3 * R := by
  have hne := shortTime_neBot (l := l)
  apply le_of_tendsto ((tendsto_finsetSum univ fun i _ => (hy i).pow 4).const_mul w)
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with t ht
  filter_upwards [hh.pos,hh.weight,hh.energy,hd,
    eventually_all.mpr fun i => (hf i).bound t ht] with n hb hc hH hd' hf'
  apply le_trans _ (mul_le_mul_of_nonneg_left hd' (pow_nonneg hC 3))
  rw [mul_left_comm (C^3), mul_sum (s := univ) (a := C^3)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    (G n).direction_fourth hb hc (hf' i).fourth hH (g i n)) hw

theorem mass_cauchy (w : ℝ) (Y : I → ℝ) :
    w * ∑ i, Y i ^ 2 ≤ √(w * Fintype.card I * (w * ∑ i, Y i ^ 4)) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, mul_mul_mul_comm, ← sq w]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h : (∑ i, Y i ^ 2)^2 ≤ (∑ _i : I, (1 : ℝ)) * ∑ i, Y i ^ 4 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => zero_le_one)
      (fun _ _ => by positivity) (fun _ _ => le_of_eq (by ring))
  simpa using h

theorem defect_mass [l.NeBot] (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hh : PoissonControl l G b c H q C) (he : BoardControl l G b c H C)
    (hb : DivBudget l G c q χ w B) (hd : DensityBudget l G b c g w R)
    (hf : ∀ i, BoxTest l G b c (χ i) (smoothed (boardOp G b) (source G (f i))) C)
    (hg : ∀ i, BoxTest l G b c (χ i) (smoothed (boardOp G b) (source G (g i))) C)
    (hx : ∀ i, Tendsto (projectedTerm G b c H (f i) (g i)) (shortTime l) (𝓝 (X i)))
    (hy : ∀ i, Tendsto (secondTerm G b c H (f i) (g i)) (shortTime l) (𝓝 (Y i))) :
    w * ∑ i, (X i - Y i)^2 ≤
      2 * (4 * (C * B) + √(w * Fintype.card I * (C^3 * R))) := by
  have h1 := projected_budget hw hC hh hb hf hg (X := X) hx
  have h2 := second_budget hw hC he hf hd hy
  have h3 := (mass_cauchy w Y).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left h2 (by positivity)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h1 h3) (show (0:ℝ) ≤ 2 by norm_num))
  rw [← mul_add,mul_left_comm (2:ℝ), ← sum_add_distrib,mul_sum (s := univ) (a := 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hw
  linarith only [sq_nonneg (X i + Y i)]
end

section
/-! The two energy estimates required by the small-box argument,
with exact normalization for the board and marked measures. -/

variable {I : Type*} [Fintype I] {w R L C M : ℝ}

section Single

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J] (G : Network V E)
    {b c : ℝ} {A : Module.End ℝ (E → ℝ)} {m d : E → E → ℝ} {k q : E → ℝ}

theorem scaled_form (z : J → E → ℝ) (a : J → ℝ) (hb : 0 < b) (c : ℝ) (q : E → ℝ) :
    pair (G.markWeight b c) q (G.K z a b q) = c * G.form z a q := by
  rw [markWeight,pair_scale,G.K_energy,← mul_assoc,div_mul_cancel₀ _ hb.ne']

theorem scaled_div (z : J → E → ℝ) (a : J → ℝ) (hb : 0 < b) (hc : 0 < c)
    (ha : ∀ i, 0 ≤ a i) (q : E → ℝ) :
    G.divNorm c q ≤ pair (G.markWeight b c) q (G.K z a b q) := by
  rw [G.scaled_form z a hb,divNorm,pair,← mul_sum]
  simp_rw [← sq]
  exact mul_le_mul_of_nonneg_left (G.div_sq_le_form z a ha q) hc.le

theorem scaled_links (z : J → E → ℝ) (a : J → ℝ) (hb : 0 < b) (hc : 0 < c)
    (hM : ∀ e f, e ≠ f → G.M z a e f ≤ 0) (hk : ∀ e, 0 ≤ G.kappa z a e) :
    Links (G.markWeight b c) (G.K z a b) (c • G.link z a) (c • G.kappa z a) := by
  have h := (G.K_links z a b hb hM hk).scale (div_pos hc hb)
  change Links _ _ ((c / b) • b • G.link z a) ((c / b) • b • G.kappa z a) at h
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hb.ne'] at h
  exact h

theorem budget_cut (ha : Links (G.markWeight b c) A m k)
    (hv : ∀ u, G.divNorm c u ≤ pair (G.markWeight b c) u (A u))
    (hq : pair (G.markWeight b c) q (A q) ≤ C)
    (χ : I → E → ℝ) (hw : 0 ≤ w) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hχ : ∀ e, w * ∑ i, χ i e ^ 2 ≤ R)
    (hd : ∀ x y, w * ∑ i, (χ i x - χ i y) ^ 2 ≤ L * d x y)
    {T : ℝ} (ht : 0 < T) (hs : Links.spread m d (clip T ∘ q) ≤ M) :
    w * ∑ i, G.divNorm c ((clip T ∘ q) * χ i) ≤ 2 * (R * C + L * M) := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hv _) hw).trans
  apply (ha.cutoffs _ χ hw hr hχ d hd).trans
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((ha.clip_energy ht.le q).trans hq) hr)
    (mul_le_mul_of_nonneg_left hs hl)) (by norm_num)

end Single

section Density
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    {b c : ℝ} {g : I → E → ℝ} {U : E → ℝ}

omit [Fintype V] in
theorem density_overlap (hb : 0 < b) (h : ∀ e, ∑ i, g i e ^ 2 ≤ U e) (x : V) :
    ∑ i, G.density b (g i) x ≤ b⁻¹ * G.read U x := by
  simp only [density,sample,read,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,← sq]
  have := G.mass_pos e
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h e)
    (add_nonneg (by split <;> positivity) (by split <;> positivity))) (by positivity)

theorem density_family (hb : 0 < b) (hc : 0 < c) (h : ∀ e, ∑ i, g i e ^ 2 ≤ U e) :
    (∑ i, pair (fun _ => c) (G.density b (g i)) (G.density b (g i))) ≤
      ∑ x, c * (b⁻¹ * G.read U x) ^ 2 := by
  unfold pair
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hn i := G.density_nonneg hb (g i) x
  apply le_trans _ (pow_le_pow_left₀ (sum_nonneg fun i _ => hn i) (G.density_overlap hb h x) 2)
  rw [sq,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (single_le_sum (f := fun i => G.density b (g i) x) (fun i _ => hn i) (mem_univ i)) (hn i)

end Density

variable {ι : Type*} {V E : ι → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    {l : Filter ι} {G : ∀ n, Network (V n) (E n)} {b c : ι → ℝ}
    {q k : ∀ n, E n → ℝ} {m d : ∀ n, E n → E n → ℝ}
    {A : ∀ n, Module.End ℝ (E n → ℝ)} {χ : I → ∀ n, E n → ℝ}

/-- Weighted spatial moment of the clipped labels; the bound M may not
depend on the clipping threshold. The size threshold may depend on it. -/
def SpreadBound (l : Filter ι) (m d : ∀ n, E n → E n → ℝ)
    (q : ∀ n, E n → ℝ) (M : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ᶠ n in l, Links.spread (m n) (d n) (clip T ∘ q n) ≤ M

theorem divBudget_of_spread
    (ha : ∀ᶠ n in l, Links ((G n).markWeight (b n) (c n)) (A n) (m n) (k n))
    (hv : ∀ᶠ n in l, ∀ u, (G n).divNorm (c n) u ≤
      pair ((G n).markWeight (b n) (c n)) u (A n u))
    (hq : ∀ᶠ n in l, pair ((G n).markWeight (b n) (c n)) (q n) (A n (q n)) ≤ C)
    (hw : 0 ≤ w) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hχ : ∀ᶠ n in l, ∀ e, w * ∑ i, χ i n e ^ 2 ≤ R)
    (hd : ∀ᶠ n in l, ∀ x y, w * ∑ i, (χ i n x - χ i n y) ^ 2 ≤ L * d n x y)
    (hs : SpreadBound l m d q M) : DivBudget l G c q χ w (2 * (R*C + L*M)) := by
  intro T ht
  filter_upwards [ha,hv,hq,hχ,hd,hs T ht] with n h1 h2 h3 h4 h5 h6
  exact (G n).budget_cut h1 h2 h3 (fun i => χ i n) hw hr hl h4 h5 ht h6
end

end AlternatingHeight.Heat.Network

end

noncomputable section
/-! A symmetric matrix with zero relevant row sums acts through first
differences. Apply this to the centered form on partition functions. -/

open Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Effective

section Finite

variable {I : Type*} [Fintype I] {A : I → I → ℝ} {f g : I → ℝ}
  {S : Finset (I × I)} {K w : ℝ}

def eval (A : I → I → ℝ) (f g : I → ℝ) := ∑ i, ∑ j, A i j * (f i * g j)

def bracket (f g : I → ℝ) (p : I × I) := (f p.1 - f p.2) * (g p.1 - g p.2)

/-- Near the artificial boundary of a partition, rows need only vanish
when the corresponding nodal product is nonzero. -/
structure Mesh (A : I → I → ℝ) (S : Finset (I × I)) (f g : I → ℝ) (w K : ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  row : ∀ i, f i * g i ≠ 0 → ∑ j, A i j = 0
  locality : ∀ i j, A i j ≠ 0 → (i,j) ∈ S
  bound : ∀ p ∈ S, |bracket f g p| ≤ K * w
  size : w * (#S : ℝ) ≤ K
  pos : 0 ≤ w

theorem Mesh.diff (h : Mesh A S f g w K) :
    ∑ p : ↥S, A p.val.1 p.val.2 * bracket f g p.val = -2 * eval A f g := by
  have he : ∑ i, ∑ j, A i j * (f i * g i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul]
    by_cases hx : f i * g i = 0
    · rw [hx, mul_zero]
    rw [h.row i hx, zero_mul]
  have he' : ∑ i, ∑ j, A i j * (f j * g j) = 0 := by
    rw [sum_comm]
    simp_rw [show ∀ i j, A i j * (f j * g j) = A j i * (f j * g j) from fun i j => by
      rw [h.symm i j]]
    exact he
  have ht : ∑ i, ∑ j, A i j * (f j * g i) = eval A f g := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
  rw [sum_coe_sort S (fun p => A p.1 p.2 * bracket f g p)]
  rw [sum_subset (subset_univ S) (fun p _ hp =>
    show A p.1 p.2 * bracket f g p = 0 by
      rw [show A p.1 p.2 = 0 from by_contra fun h' => hp (h.locality _ _ h'), zero_mul])]
  rw [Fintype.sum_prod_type]
  have hx (i j : I) : A i j * bracket f g (i,j) =
      A i j * (f i * g i) + A i j * (f j * g j) - A i j * (f i * g j) - A i j * (f j * g i) := by
    dsimp only [bracket]
    ring
  simp only [hx,sum_sub_distrib,sum_add_distrib,he,he',ht]
  unfold eval
  ring

theorem Mesh.estimate (h : Mesh A S f g w K) :
    eval A f g ^ 2 ≤ K ^ 3 * (w * ∑ p : ↥S, A p.val.1 p.val.2 ^ 2) := by
  let r := fun p : ↥S => A p.val.1 p.val.2
  let v := fun p : ↥S => bracket f g p.val
  have hc : (∑ p, r p * v p)^2 ≤ (∑ p, r p ^ 2) * ∑ p : ↥S, (K*w)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      (fun p _ => by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr ((h.bound _ p.property).trans (le_abs_self _))) (sq_nonneg _))
  dsimp only [r,v] at hc
  rw [h.diff,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hc
  have hw := h.pos
  have hs := mul_le_mul_of_nonneg_right h.size
    (show 0 ≤ K^2 * (w * ∑ p : ↥S, A p.val.1 p.val.2 ^ 2) by positivity)
  linarith only [hc,hs,sq_nonneg (eval A f g)]

end Finite

section Limits

variable {ι : Type*} {l : Filter ι} {I : ι → Type*} [∀ a, Fintype (I a)]
    {A : ∀ a, I a → I a → ℝ} {f g : ∀ a, I a → ℝ}
    {S : ∀ a, Finset (I a × I a)} {w B R : ι → ℝ} {K C : ℝ}

end Limits

end AlternatingHeight.Heat.Effective
