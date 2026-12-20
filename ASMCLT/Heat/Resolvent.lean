module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
/-! A finite network with a length and a multiplicity on each oriented edge. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

structure Network (V E : Type) where
  src : E → V
  dst : E → V
  len : E → ℝ
  mult : E → ℝ
  len_pos : ∀ e, 0 < len e
  mult_pos : ∀ e, 0 < mult e

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

def mass (e : E) := G.mult e * G.len e

omit [Fintype V] [Fintype E] in
theorem mass_pos (e : E) : 0 < G.mass e := mul_pos (G.mult_pos e) (G.len_pos e)

def inc (x : V) (e : E) :=
  (if G.dst e = x then G.mult e else 0) - (if G.src e = x then G.mult e else 0)

def d (F : V → ℝ) (e : E) := (F (G.dst e) - F (G.src e)) / G.len e

def div (q : E → ℝ) (x : V) := ∑ e, G.inc x e * q e

def lap (F : V → ℝ) := G.div (G.d F)

def energy (F : V → ℝ) := ∑ e, G.mass e * G.d F e ^ 2

omit [Fintype E] in
theorem sum_inc (F : V → ℝ) (e : E) :
    ∑ x, F x * G.inc x e = G.mass e * G.d F e := by
  simp [inc, mul_sub, sum_sub_distrib, mul_ite, mass, d]
  have := G.len_pos e
  field_simp

theorem adjoint (F : V → ℝ) (q : E → ℝ) :
    ∑ x, F x * G.div q x = ∑ e, G.mass e * G.d F e * q e := by
  simp only [div, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, G.sum_inc]

theorem energy_eq (F : V → ℝ) : ∑ x, F x * G.lap F x = G.energy F := by
  simp only [lap, adjoint, energy, sq, mul_assoc]

omit [Fintype V] in
theorem energy_nonneg (F : V → ℝ) : 0 ≤ G.energy F :=
  sum_nonneg fun e _ => mul_nonneg (G.mass_pos e).le (sq_nonneg _)

theorem sum_lap (F : V → ℝ) : ∑ x, G.lap F x = 0 := by
  simpa [lap, d] using G.adjoint (fun _ => 1) (G.d F)

theorem cauchy (F H : V → ℝ) :
    (∑ x, F x * G.lap H x) ^ 2 ≤ G.energy F * G.energy H := by
  rw [lap, adjoint]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun e _ => mul_nonneg (G.mass_pos e).le (sq_nonneg _))
    (fun e _ => mul_nonneg (G.mass_pos e).le (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

def Connected : Prop := ∀ F, G.d F = 0 → ∀ x y, F x = F y

theorem const_of_lap_eq_zero (hc : G.Connected) (F : V → ℝ) (h : G.lap F = 0) :
    ∀ x y, F x = F y := by
  apply hc
  have h0 : G.energy F = 0 := by rw [← G.energy_eq, h]; simp
  funext e
  have he := (sum_eq_zero_iff_of_nonneg
    fun i _ => mul_nonneg (G.mass_pos i).le (sq_nonneg (G.d F i))).mp h0 e (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (G.mass_pos e).ne')

def lapMap : Module.End ℝ (V → ℝ) where
  toFun := G.lap
  map_add' F H := by
    funext x
    simp only [lap, div, d, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' a F := by
    funext x
    simp only [lap, div, d, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- Add the constant mode to invert the Laplacian on the whole space. -/
private def regular : Module.End ℝ (V → ℝ) where
  toFun F x := G.lapMap F x + ∑ y, F y
  map_add' F H := by
    ext x
    simp [map_add, sum_add_distrib, add_add_add_comm]
  map_smul' a F := by
    ext x
    simp [mul_add, mul_sum]

theorem poisson_centered (hc : G.Connected) (F : V → ℝ) (hF : ∑ x, F x = 0) :
    ∃ u, G.lap u = F ∧ ∑ x, u x = 0 := by
  have hz (u : V → ℝ) (hu : ∑ x, G.regular u x = 0) : ∑ x, u x = 0 := by
    cases isEmpty_or_nonempty V with
    | inl h => simp
    | inr h =>
      change ∑ x, (G.lap u x + ∑ y, u y) = 0 at hu
      rw [sum_add_distrib, G.sum_lap, zero_add, sum_const, card_univ, nsmul_eq_mul] at hu
      exact (mul_eq_zero.mp hu).resolve_left (by positivity)
  have hi : Function.Injective G.regular := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have h := hz u (by simp [hu])
    have hl : G.lap u = 0 := by
      funext x
      simpa only [h, add_zero, Pi.zero_apply] using
        (show G.lap u x + ∑ y, u y = (0 : ℝ) from congrFun hu x)
    funext x
    have : Nonempty V := ⟨x⟩
    rw [show u = fun _ => u x from funext fun y => G.const_of_lap_eq_zero hc u hl y x,
        sum_const, card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hi F
  have h := hz u (by rw [hu]; exact hF)
  refine ⟨u, funext fun x => ?_,h⟩
  simpa only [h, add_zero, Pi.zero_apply] using
    (show G.lap u x + ∑ y, u y = F x from congrFun hu x)

theorem poisson (hc : G.Connected) (F : V → ℝ) (hF : ∑ x, F x = 0) :
    ∃ u, G.lap u = F := by
  obtain ⟨u,hu,_⟩ := G.poisson_centered hc F hF
  exact ⟨u,hu⟩

theorem poincare (hc : G.Connected) {C : ℝ}
    (h : ∀ u, G.energy u ≤ C * ∑ x, G.lap u x ^ 2)
    (F : V → ℝ) (hF : ∑ x, F x = 0) : ∑ x, F x ^ 2 ≤ C * G.energy F := by
  obtain ⟨u, hu⟩ := G.poisson hc F hF
  have hi := (G.cauchy F u).trans (mul_le_mul_of_nonneg_left (h u) (G.energy_nonneg F))
  simp only [hu, ← sq] at hi
  rcases (show 0 ≤ ∑ x, F x ^ 2 from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h0|hp
  · have hzero : F = 0 := funext fun x =>
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun i _ =>
        sq_nonneg (F i)).mp h0.symm x (mem_univ _))
    simp [hzero, energy, d]
  apply le_of_mul_le_mul_right _ hp
  simpa only [sq, mul_left_comm, mul_assoc, mul_comm] using hi

end Network

end AlternatingHeight.Heat

end

noncomputable section
/-! The corrected edge form and its action on exact differences. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Network

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Network V E) (z : I → E → ℝ) (a : I → ℝ)

def M (e f : E) : ℝ :=
  (∑ x, G.inc x e * G.inc x f) + ∑ i, a i * z i e * z i f

def Mmul (q : E → ℝ) (e : E) : ℝ := ∑ f, G.M z a e f * q f

def pairing (q r : E → ℝ) : ℝ := ∑ e, q e * G.Mmul z a r e

def form (q : E → ℝ) : ℝ := G.pairing z a q q

def kappa (e : E) : ℝ := ∑ f, G.M z a e f

def link (e f : E) : ℝ := if e = f then 0 else -G.M z a e f

section
omit [Fintype E]

theorem M_symm (e f : E) : G.M z a e f = G.M z a f e := by
  unfold M
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem link_symm (e f : E) : G.link z a e f = G.link z a f e := by
  rw [link, link, eq_comm (a := e), G.M_symm z a e f]

@[simp] theorem link_self (e : E) : G.link z a e e = 0 := by simp [link]

theorem link_nonneg (h : ∀ e f, e ≠ f → G.M z a e f ≤ 0) (e f : E) :
    0 ≤ G.link z a e f := by
  unfold link
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (h e f ‹_›)

end

theorem Mmul_eq (q : E → ℝ) (e : E) :
    G.Mmul z a q e = (∑ x, G.inc x e * G.div q x) +
      ∑ i, a i * z i e * (∑ f, z i f * q f) := by
  simp only [Mmul, M, add_mul, sum_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp only [div, mul_sum, mul_assoc]
  · rw [sum_comm]
    simp only [mul_sum, mul_assoc]

theorem pairing_eq (q r : E → ℝ) :
    G.pairing z a q r = (∑ x, G.div q x * G.div r x) +
      ∑ i, a i * (∑ e, z i e * q e) * (∑ e, z i e * r e) := by
  simp only [pairing, Mmul_eq, mul_add, mul_sum, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro x _
    change _ = (∑ e, G.inc x e * q e) * G.div r x
    rw [sum_mul]
    apply sum_congr rfl
    intros
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intros
    rw [sum_mul]
    apply sum_congr rfl
    intros
    ring

theorem form_eq (q : E → ℝ) :
    G.form z a q = (∑ x, G.div q x ^ 2) + ∑ i, a i * (∑ e, z i e * q e) ^ 2 := by
  simp only [form, pairing_eq, sq, mul_assoc]

theorem div_sq_le_form (ha : ∀ i, 0 ≤ a i) (q : E → ℝ) :
    ∑ x, G.div q x ^ 2 ≤ G.form z a q := by
  rw [G.form_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))

theorem form_nonneg (ha : ∀ i, 0 ≤ a i) (q : E → ℝ) : 0 ≤ G.form z a q :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (G.div_sq_le_form z a ha q)

theorem Mmul_d (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * G.d F e = 0)
    (F : V → ℝ) (e : E) :
    G.Mmul z a (G.d F) e = G.mass e * G.d (G.lap F) e := by
  rw [G.Mmul_eq, ← G.sum_inc]
  simp only [hz, mul_zero, sum_const_zero, add_zero, lap, mul_comm (G.inc _ _)]

theorem pairing_d (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * G.d F e = 0)
    (q : E → ℝ) (F : V → ℝ) :
    G.pairing z a q (G.d F) = ∑ x, G.div q x * G.lap F x := by
  simp only [pairing_eq, hz, mul_zero, sum_const_zero, add_zero, lap]

theorem form_d (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * G.d F e = 0)
    (F : V → ℝ) :
    G.form z a (G.d F) = ∑ x, G.lap F x ^ 2 := by
  simp only [form, G.pairing_d z a hz, lap, sq]

theorem kappa_eq (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * G.d F e = 0)
    (S : V → ℝ) (hS : ∀ e, G.d S e = 1) (e : E) :
    G.kappa z a e = G.mass e * G.d (G.lap S) e := by
  rw [← G.Mmul_d z a hz S]
  simp only [Mmul, kappa, hS, mul_one]

theorem pairing_dirichlet (q r : E → ℝ) :
    G.pairing z a q r =
      (∑ e, ∑ f, G.link z a e f * (q e - q f) * (r e - r f)) / 2 +
      ∑ e, G.kappa z a e * q e * r e := by
  let A (e f : E) := q e * (G.M z a e f * r f) - G.M z a e f * q e * r e
  have hp (e f : E) :
      G.link z a e f * (q e - q f) * (r e - r f) = A e f + A f e := by
    by_cases h : e = f
    · subst f
      simp [A, mul_left_comm, mul_comm]
    · rw [link, ite_eq_right h]
      unfold A
      rw [G.M_symm z a f e]
      ring
  have hs : (∑ e, ∑ f, A e f) =
      G.pairing z a q r - ∑ e, G.kappa z a e * q e * r e := by
    simp only [A, pairing, Mmul, kappa, sum_mul, mul_sum, sum_sub_distrib]
  simp only [hp, sum_add_distrib]
  rw [show (∑ e, ∑ f, A f e) = ∑ e, ∑ f, A e f from sum_comm, hs]
  ring

theorem form_dirichlet (q : E → ℝ) :
    G.form z a q =
      (∑ e, ∑ f, G.link z a e f * (q e - q f) ^ 2) / 2 +
      ∑ e, G.kappa z a e * q e ^ 2 := by
  simpa only [form, sq, mul_assoc] using G.pairing_dirichlet z a q q

end AlternatingHeight.Heat.Network

end

noncomputable section
/-! Resolvents for finite reversible generators, allowing killing. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat

variable {E : Type*} [Fintype E] {μ : E → ℝ} {K : Module.End ℝ (E → ℝ)}
  {s t : ℝ} {f g : E → ℝ}

def pair (μ f g : E → ℝ) : ℝ := ∑ x, μ x * (f x * g x)

theorem pair_comm (μ f g : E → ℝ) : pair μ f g = pair μ g f := by
  unfold pair
  simp_rw [mul_comm (f _) (g _)]

theorem pair_add (μ f g h : E → ℝ) :
    pair μ f (g + h) = pair μ f g + pair μ f h := by
  simp [pair, mul_add, sum_add_distrib]

theorem pair_sub (μ f g h : E → ℝ) :
    pair μ f (g - h) = pair μ f g - pair μ f h := by
  simp [pair, mul_sub, sum_sub_distrib]

theorem pair_smul (μ f : E → ℝ) (a : ℝ) (g : E → ℝ) :
    pair μ f (a • g) = a * pair μ f g := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_sub_left (μ f g h : E → ℝ) :
    pair μ (f - g) h = pair μ f h - pair μ g h := by
  rw [pair_comm, pair_sub, pair_comm μ h f, pair_comm μ h g]

theorem pair_nonneg (hμ : ∀ x, 0 ≤ μ x) (f : E → ℝ) : 0 ≤ pair μ f f :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (mul_self_nonneg _)

/-- Reversibility with the sign convention of a positive Laplacian. -/
structure Reversible (μ : E → ℝ) (K : Module.End ℝ (E → ℝ)) : Prop where
  mass_pos : ∀ x, 0 < μ x
  symm : ∀ f g, pair μ f (K g) = pair μ (K f) g
  psd : ∀ f, 0 ≤ pair μ f (K f)
  maximum : ∀ (f : E → ℝ) x, 0 ≤ f x → (∀ y, f y ≤ f x) → 0 ≤ K f x

/-- The weights c are conductances, already including the mass at the root. -/
structure Links (μ : E → ℝ) (K : Module.End ℝ (E → ℝ))
    (c : E → E → ℝ) (k : E → ℝ) : Prop where
  mass_pos : ∀ x, 0 < μ x
  nonneg : ∀ x y, 0 ≤ c x y
  symm : ∀ x y, c x y = c y x
  kill : ∀ x, 0 ≤ k x
  action : ∀ (f : E → ℝ) x, μ x * K f x = k x * f x + ∑ y, c x y * (f x - f y)

namespace Links

variable {c : E → E → ℝ} {k : E → ℝ} (h : Links μ K c k)
include h

theorem form (f g : E → ℝ) :
    pair μ f (K g) = (∑ x, k x * (f x * g x)) +
      (∑ x, ∑ y, c x y * ((f x - f y) * (g x - g y))) / 2 := by
  let L := fun x y => f x * (c x y * (g x - g y))
  have A : pair μ f (K g) = (∑ x, k x * (f x * g x)) + ∑ x, ∑ y, L x y := by
    rw [pair, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp [L]
    rw [mul_left_comm, h.action, mul_add, mul_sum, mul_left_comm (f x) (k x)]
  rw [A]
  congr 1
  have B : (∑ x, ∑ y, c x y * ((f x - f y) * (g x - g y))) =
      (∑ x, ∑ y, L x y) + ∑ x, ∑ y, L y x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    dsimp [L]
    rw [h.symm y x]
    ring
  rw [B, sum_comm (f := fun x y => L y x)]
  ring

theorem reversible : Reversible μ K where
  mass_pos := h.mass_pos
  symm f g := by
    rw [pair_comm μ (K f), h.form, h.form]
    simp_rw [mul_comm (f _) (g _), mul_comm (f _ - f _) (g _ - g _)]
  psd f := by
    rw [h.form]
    exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (h.kill x) (mul_self_nonneg _))
      (div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (h.nonneg x y) (mul_self_nonneg _)) (by norm_num))
  maximum f x hx hmax := by
    apply nonneg_of_mul_nonneg_right _ (h.mass_pos x)
    rw [h.action]
    exact add_nonneg (mul_nonneg (h.kill x) hx)
      (sum_nonneg fun y _ => mul_nonneg (h.nonneg x y) (sub_nonneg.mpr (hmax y)))

end Links

def shift (K : Module.End ℝ (E → ℝ)) (t : ℝ) : Module.End ℝ (E → ℝ) :=
  LinearMap.id + t • K

omit [Fintype E] in
theorem shift_apply (K : Module.End ℝ (E → ℝ)) (t : ℝ) (f : E → ℝ) :
    shift K t f = f + t • K f := rfl

def res (K : Module.End ℝ (E → ℝ)) (t : ℝ) : Module.End ℝ (E → ℝ) :=
  if h : Function.Bijective (shift K t) then
    (LinearEquiv.ofBijective (shift K t) h).symm.toLinearMap
  else 0

namespace Reversible

variable (h : Reversible μ K)
include h

theorem shift_nonpos (ht : 0 ≤ t) (hf : shift K t f ≤ 0) : f ≤ 0 := by
  intro x
  obtain ⟨y, _, hy⟩ := univ.exists_max_image f ⟨x, mem_univ _⟩
  apply (hy x (mem_univ _)).trans
  by_contra! hy'
  have hK := h.maximum f y hy'.le fun z => hy z (mem_univ _)
  have hp : 0 < f y + t * K f y := add_pos_of_pos_of_nonneg hy' (mul_nonneg ht hK)
  exact hp.not_ge (hf y)

theorem shift_reflect (ht : 0 ≤ t) (hle : shift K t f ≤ shift K t g) : f ≤ g := by
  apply sub_nonpos.mp
  apply h.shift_nonpos ht
  rw [map_sub]
  exact sub_nonpos.mpr hle

theorem bijective (ht : 0 ≤ t) : Function.Bijective (shift K t) := by
  have hi : Function.Injective (shift K t) :=
    fun _ _ e => le_antisymm (h.shift_reflect ht e.le) (h.shift_reflect ht e.ge)
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem shift_res (ht : 0 ≤ t) (f : E → ℝ) : shift K t (res K t f) = f := by
  rw [res, dite_eq_left (h.bijective ht)]
  exact (LinearEquiv.ofBijective (shift K t) (h.bijective ht)).apply_symm_apply f

theorem equation (ht : 0 ≤ t) (f : E → ℝ) :
    res K t f + t • K (res K t f) = f := h.shift_res ht f

theorem res_mono (ht : 0 ≤ t) : Monotone (res K t) := by
  intro f g hfg
  apply h.shift_reflect ht
  rwa [h.shift_res ht, h.shift_res ht]

theorem res_nonneg (ht : 0 ≤ t) (hf : 0 ≤ f) : 0 ≤ res K t f := by
  simpa using h.res_mono ht hf

theorem res_le_const (ht : 0 ≤ t) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x, f x ≤ a) (x : E) :
    res K t f x ≤ a := by
  suffices res K t f ≤ (fun _ => a) from this x
  apply h.shift_reflect ht
  rw [h.shift_res ht]
  exact fun y => (hf y).trans (le_add_of_nonneg_right (mul_nonneg ht
    (h.maximum (fun _ => a) y ha fun _ => le_rfl)))

theorem res_abs (ht : 0 ≤ t) (f : E → ℝ) (x : E) :
    |res K t f x| ≤ res K t (fun y => |f y|) x := by
  refine abs_le.mpr ⟨?_, h.res_mono ht (show f ≤ (fun y => |f y|) from
    fun y => le_abs_self _) x⟩
  apply neg_le.mp
  have H : -f ≤ (fun y => |f y|) := fun y => neg_le_abs _
  simpa using h.res_mono ht H x

theorem res_bound (ht : 0 ≤ t) {a : ℝ} (hf : ∀ x, |f x| ≤ a) (x : E) :
    |res K t f x| ≤ a :=
  (h.res_abs ht f x).trans (h.res_le_const ht ((abs_nonneg _).trans (hf x)) hf x)

theorem shift_symm (t : ℝ) (f g : E → ℝ) :
    pair μ f (shift K t g) = pair μ (shift K t f) g := by
  rw [pair_comm μ (shift K t f), shift_apply, shift_apply, pair_add, pair_add,
    pair_smul, pair_smul, pair_comm μ g f, h.symm f g, pair_comm μ g (K f)]

theorem res_symm (ht : 0 ≤ t) (f g : E → ℝ) :
    pair μ f (res K t g) = pair μ (res K t f) g := by
  have H := h.shift_symm t (res K t f) (res K t g)
  rw [h.shift_res ht, h.shift_res ht] at H
  exact H.symm

theorem res_mass_le (ht : 0 ≤ t) (hf : 0 ≤ f) :
    ∑ x, μ x * res K t f x ≤ ∑ x, μ x * f x := by
  have H := h.res_symm ht 1 f
  simp only [pair, Pi.one_apply, one_mul] at H
  rw [H]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (h.mass_pos x).le
  exact mul_le_of_le_one_left (hf x) (h.res_le_const ht zero_le_one (fun _ => le_rfl) x)

omit h in
private theorem row (L : Module.End ℝ (E → ℝ)) (f : E → ℝ) (x : E) :
    ∑ y, L (Pi.single y 1) x * f y = L f x := by
  have hv : (∑ y, f y • (Pi.single y (1 : ℝ))) = f := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  have H := congrArg (fun g => L g x) hv
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at H
  simpa only [mul_comm (f _)] using H

theorem res_rpow (ht : 0 ≤ t) {p : ℝ} (hp : 1 ≤ p) (f : E → ℝ) (x : E) :
    |res K t f x| ^ p ≤ res K t (fun y => |f y| ^ p) x := by
  let a := fun y => res K t (Pi.single y 1) x
  have ha (y : E) : 0 ≤ a y := by
    apply h.res_nonneg ht _ x
    intro z
    simp only [Pi.zero_apply, Pi.single_apply]
    split <;> norm_num
  have hb : ∑ y, a y ≤ 1 := by
    have H := h.res_le_const (f := 1) ht zero_le_one (fun _ => le_rfl) x
    rw [← row] at H
    simpa [a] using H
  apply (Real.rpow_le_rpow (abs_nonneg _) (h.res_abs ht f x) (zero_le_one.trans hp)).trans
  have H := (convexOn_rpow hp).map_add_sum_le (t := univ)
    (fun y _ => ha y) (sub_add_cancel 1 (∑ y, a y))
    (fun y _ => show |f y| ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (abs_nonneg _))
    (sub_nonneg.mpr hb) (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
  simp only [smul_eq_mul, Real.zero_rpow (zero_lt_one.trans_le hp).ne',
    mul_zero, zero_add] at H
  rw [← row, ← row (res K t) (fun y => |f y| ^ p)]
  exact H

theorem res_lp (ht : 0 ≤ t) {p : ℝ} (hp : 1 ≤ p) (f : E → ℝ) :
    ∑ x, μ x * |res K t f x| ^ p ≤ ∑ x, μ x * |f x| ^ p := by
  refine le_trans ?_ (h.res_mass_le (f := fun x => |f x| ^ p) ht
    (fun x => Real.rpow_nonneg (abs_nonneg _) _))
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (h.res_rpow ht hp f x) (h.mass_pos x).le

theorem res_pow (ht : 0 ≤ t) {p : ℕ} (hp : 1 ≤ p) (f : E → ℝ) :
    ∑ x, μ x * |res K t f x| ^ p ≤ ∑ x, μ x * |f x| ^ p := by
  simpa only [Real.rpow_natCast] using
    h.res_lp ht (p := (p : ℝ)) (by exact_mod_cast hp) f

theorem res_four (ht : 0 ≤ t) (f : E → ℝ) :
    ∑ x, μ x * res K t f x ^ 4 ≤ ∑ x, μ x * f x ^ 4 := by
  simpa only [(show Even (4 : ℕ) from ⟨2,rfl⟩).pow_abs] using h.res_pow ht (p := 4) (by decide) f

theorem intertwine {F : Type*} [Fintype F] {ν : F → ℝ} {A : Module.End ℝ (F → ℝ)}
    (ha : Reversible ν A) (D : (F → ℝ) →ₗ[ℝ] (E → ℝ)) (hd : ∀ u, K (D u) = D (A u))
    (ht : 0 ≤ t) (u : F → ℝ) : D (res A t u) = res K t (D u) := by
  apply (h.bijective ht).1
  rw [h.shift_res ht, shift_apply, hd, ← map_smul, ← map_add, ha.equation ht]

theorem commute (ht : 0 ≤ t) (f : E → ℝ) : K (res K t f) = res K t (K f) :=
  h.intertwine h K (fun _ => rfl) ht f

theorem gradient {F : Type*} [Fintype F] {ν : F → ℝ} {A : Module.End ℝ (F → ℝ)}
    (ha : Reversible ν A) (D : (F → ℝ) →ₗ[ℝ] (E → ℝ)) (hd : ∀ u, K (D u) = D (A u))
    (ht : 0 ≤ t) (u : F → ℝ) : D (res A t (A u)) = K (res K t (D u)) := by
  rw [h.intertwine ha D hd ht, ← hd, ← h.commute ht]

theorem diff_eq (ht : 0 ≤ t) (f : E → ℝ) :
    f - res K t f = t • K (res K t f) :=
  sub_eq_iff_eq_add.mpr ((h.equation ht f).symm.trans (add_comm _ _))

theorem grad_bound (ht : 0 ≤ t) {a : ℝ} (hf : ∀ x, |f x| ≤ a) (x : E) :
    t * |K (res K t f) x| ≤ 2 * a := by
  have he : f x - res K t f x = t * K (res K t f) x := congrFun (h.diff_eq ht f) x
  rw [← abs_of_nonneg ht, ← abs_mul, abs_of_nonneg ht, ← he, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (h.res_bound ht hf x))

theorem weak (ht : 0 ≤ t) (f v : E → ℝ) :
    pair μ v f = pair μ v (res K t f) + t * pair μ v (K (res K t f)) := by
  have e := congrArg (pair μ v) (h.equation ht f)
  rw [pair_add, pair_smul] at e
  exact e.symm

theorem energy_symm (f g : E → ℝ) : pair μ f (K g) = pair μ g (K f) := by
  rw [h.symm, pair_comm]

theorem sq_nonneg (f : E → ℝ) : 0 ≤ pair μ f f :=
  pair_nonneg (fun x => (h.mass_pos x).le) f

/-- The cost of using a general trial v instead of the resolvent. -/
theorem trial (ht : 0 ≤ t) (f v : E → ℝ) :
    pair μ (f - v) (f - v) + t * pair μ v (K v) =
    pair μ f f - pair μ f (res K t f) +
      pair μ (v - res K t f) (v - res K t f) +
      t * pair μ (v - res K t f) (K (v - res K t f)) := by
  simp only [map_sub, pair_sub_left, pair_sub]
  rw [pair_comm μ (res K t f) v, pair_comm μ f v, pair_comm μ f (res K t f),
    h.energy_symm (res K t f) v]
  linarith only [h.weak ht f v, h.weak ht f (res K t f)]

theorem dissipation (ht : 0 ≤ t) (f : E → ℝ) :
    pair μ f f - pair μ f (res K t f) =
    pair μ (f - res K t f) (f - res K t f) + t * pair μ (res K t f) (K (res K t f)) := by
  simpa [pair] using (h.trial ht f (res K t f)).symm

theorem res_pair_nonneg (ht : 0 ≤ t) (f : E → ℝ) : 0 ≤ pair μ f (res K t f) := by
  rw [pair_comm, h.weak ht f]
  exact add_nonneg (h.sq_nonneg _) (mul_nonneg ht (h.psd _))

theorem res_pair_le (ht : 0 ≤ t) (f : E → ℝ) : pair μ f (res K t f) ≤ pair μ f f := by
  rw [← sub_nonneg, h.dissipation ht]
  exact add_nonneg (h.sq_nonneg _) (mul_nonneg ht (h.psd _))

theorem res_sq_le (ht : 0 ≤ t) (f : E → ℝ) :
    pair μ (res K t f) (res K t f) ≤ pair μ f (res K t f) := by
  rw [pair_comm μ f, h.weak ht f]
  exact le_add_of_nonneg_right (mul_nonneg ht (h.psd _))

theorem res_l2 (ht : 0 ≤ t) (f : E → ℝ) :
    pair μ (res K t f) (res K t f) ≤ pair μ f f :=
  (h.res_sq_le ht f).trans (h.res_pair_le ht f)

theorem energy_bound (ht : 0 ≤ t) (f : E → ℝ) :
    t * pair μ (res K t f) (K (res K t f)) ≤ pair μ f f := by
  linarith only [h.dissipation ht f, h.res_pair_nonneg ht f,
    h.sq_nonneg (f - res K t f)]

theorem op_bound (ht : 0 ≤ t) (f : E → ℝ) :
    t^2 * pair μ (K (res K t f)) (K (res K t f)) ≤ pair μ f f := by
  have hd := h.dissipation ht f
  rw [h.diff_eq ht, pair_smul, pair_comm μ (t • _), pair_smul] at hd
  linarith only [hd, h.res_pair_nonneg ht f, mul_nonneg ht (h.psd (res K t f))]

theorem res_drop (ht : 0 ≤ t) (f : E → ℝ) :
    pair μ f f - pair μ f (res K t f) ≤ t * pair μ f (K f) := by
  have A := h.trial ht f f
  rw [sub_self, show pair μ 0 0 = 0 by simp [pair]] at A
  linarith only [A, h.sq_nonneg (f - res K t f), mul_nonneg ht (h.psd (f - res K t f))]

theorem res_close (ht : 0 ≤ t) (f : E → ℝ) :
    pair μ (f - res K t f) (f - res K t f) ≤ t * pair μ f (K f) := by
  linarith only [h.res_drop ht f, h.dissipation ht f, mul_nonneg ht (h.psd (res K t f))]

theorem energy_le (ht : 0 ≤ t) (f : E → ℝ) :
    pair μ (res K t f) (K (res K t f)) ≤ pair μ f (K f) := by
  rcases ht.eq_or_lt with e | hp
  · subst t
    have H : res K 0 f = f := by simpa using h.equation le_rfl f
    rw [H]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h.res_drop ht f, h.dissipation ht f, h.sq_nonneg (f - res K t f)]

theorem res_compare (hs : 0 ≤ s) (hst : s ≤ t) (f : E → ℝ) :
    pair μ (res K s f - res K t f) (res K s f - res K t f) ≤
      pair μ f (res K s f) - pair μ f (res K t f) := by
  have A := h.trial hs f (res K t f)
  rw [← neg_sub (res K t f) (res K s f)]
  have ne (g : E → ℝ) : pair μ (-g) (-g) = pair μ g g := by simp [pair]
  rw [ne]
  linarith only [A, h.dissipation (hs.trans hst) f,
    mul_nonneg hs (h.psd (res K t f - res K s f)),
    mul_nonneg (sub_nonneg.mpr hst) (h.psd (res K t f))]

theorem res_pair_anti (hs : 0 ≤ s) (hst : s ≤ t) (f : E → ℝ) :
    pair μ f (res K t f) ≤ pair μ f (res K s f) :=
  sub_nonneg.mp ((h.sq_nonneg _).trans (h.res_compare hs hst f))

end Reversible

theorem pair_sq_le (hμ : ∀ x, 0 ≤ μ x) (f g : E → ℝ) :
    pair μ f g ^ 2 ≤ pair μ f f * pair μ g g := by
  unfold pair
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (hμ x) (mul_self_nonneg _)
  · exact fun x _ => mul_nonneg (hμ x) (mul_self_nonneg _)
  · exact fun x _ => le_of_eq (by ring)

/-- Hölder in fourth powers, for estimating a transition layer. -/
theorem pair_mul_four (hμ : ∀ x, 0 ≤ μ x) (f g : E → ℝ) :
    pair μ f (f * g) ^ 4 ≤ pair μ f f ^ 3 * ∑ x, μ x * (f x ^ 2 * g x ^ 4) := by
  have A := pair_sq_le hμ f (f * g)
  have B := pair_sq_le hμ f (f * (g * g))
  have e : pair μ f (f * (g * g)) = pair μ (f * g) (f * g) := by
    unfold pair
    exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  have e' : pair μ (f * (g * g)) (f * (g * g)) = ∑ x, μ x * (f x ^ 2 * g x ^ 4) := by
    unfold pair
    exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [e, e'] at B
  calc
    _ = (pair μ f (f * g) ^ 2)^2 := by ring
    _ ≤ (pair μ f f * pair μ (f * g) (f * g))^2 := pow_le_pow_left₀ (sq_nonneg _) A _
    _ = pair μ f f ^ 2 * pair μ (f * g) (f * g) ^ 2 := mul_pow _ _ _
    _ ≤ _ := by
      rw [show pair μ f f ^ 3 = pair μ f f ^ 2 * pair μ f f by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left B (sq_nonneg _)

namespace Links

variable {c : E → E → ℝ} {k : E → ℝ} (h : Links μ K c k)
include h

theorem cutoff_identity (w χ : E → ℝ) :
    pair μ (χ * w) (K (χ * w)) = pair μ (χ * (χ * w)) (K w) +
      (∑ x, ∑ y, c x y * (w x * w y * (χ x - χ y)^2)) / 2 := by
  rw [h.form, h.form, add_assoc, ← add_div, ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by simp only [Pi.mul_apply]; ring

theorem cutoff_cross_le (w χ : E → ℝ) :
    ∑ x, ∑ y, c x y * (w x * w y * (χ x - χ y)^2) ≤
      ∑ x, w x ^ 2 * ∑ y, c x y * (χ x - χ y)^2 := by
  let L := fun x y => w x ^ 2 * (c x y * (χ x - χ y)^2)
  simp_rw [mul_sum]
  suffices 2 * (∑ x, ∑ y, c x y * (w x * w y * (χ x - χ y)^2)) ≤
      (∑ x, ∑ y, L x y) + ∑ x, ∑ y, L y x by
    rw [sum_comm (f := fun x y => L y x), ← two_mul] at this
    exact le_of_mul_le_mul_left this (by norm_num)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  dsimp [L]
  rw [h.symm y x]
  nlinarith only [mul_nonneg (h.nonneg x y)
    (mul_nonneg (sq_nonneg (χ x - χ y)) (sq_nonneg (w x - w y)))]

/-- Testing the equation against χ²w. The rightmost sum involves only
links on which the cutoff actually moves. -/
theorem cutoff (ht : 0 ≤ t) (w χ : E → ℝ) :
    pair μ (χ * w) (χ * w) + t * pair μ (χ * w) (K (χ * w)) ≤
      pair μ (χ * (χ * w)) (shift K t w) +
        t / 2 * ∑ x, w x ^ 2 * ∑ y, c x y * (χ x - χ y)^2 := by
  have e : pair μ (χ * w) (χ * w) = pair μ (χ * (χ * w)) w := by
    unfold pair
    exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [e, h.cutoff_identity, shift_apply, pair_add, pair_smul]
  linarith only [mul_le_mul_of_nonneg_left (h.cutoff_cross_le w χ) ht]

end Links

end AlternatingHeight.Heat
