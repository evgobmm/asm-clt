module

public import ASMCLT.Heat.Resolvent

@[expose] public section

/-! Scaled board and mark operators and the intertwining of their resolvents. -/

noncomputable section

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.Network

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Network V E) (z : I → E → ℝ) (a : I → ℝ) (b : ℝ)

def D : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun F e := b * G.d F e
  map_add' F H := by
    funext e
    simp only [d, Pi.add_apply]
    ring
  map_smul' t F := by
    funext e
    simp only [d, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

def A : Module.End ℝ (V → ℝ) := b • G.lapMap

def K : Module.End ℝ (E → ℝ) where
  toFun q e := b * G.Mmul z a q e / G.mass e
  map_add' q r := by
    funext e
    simp only [Mmul, Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' t q := by
    funext e
    simp only [Mmul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ t,
      ← mul_sum]
    ring

omit [Fintype V] [Fintype E] in
theorem D_apply (F : V → ℝ) (e : E) : G.D b F e = b * G.d F e := rfl

omit [Fintype V] in
theorem A_apply (F : V → ℝ) (x : V) : G.A b F x = b * G.lap F x := rfl

theorem K_apply (q : E → ℝ) (e : E) :
    G.K z a b q e = b * G.Mmul z a q e / G.mass e := rfl

omit [Fintype V] in
theorem div_D (F : V → ℝ) : G.div (G.D b F) = G.A b F := by
  funext x
  simp only [div, D_apply, A_apply, lap, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem D_adjoint (F : V → ℝ) (q : E → ℝ) :
    pair G.mass (G.D b F) q = b * pair (fun _ => 1) F (G.div q) := by
  simp only [pair, one_mul, D_apply, G.adjoint, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_A (F H : V → ℝ) :
    pair (fun _ => 1) F (G.A b H) = b * ∑ e, G.mass e * G.d F e * G.d H e := by
  rw [← G.adjoint]
  simp only [pair, A_apply, lap, one_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem A_reversible (hb : 0 < b) : Reversible (fun _ => 1) (G.A b) where
  mass_pos _ := zero_lt_one
  symm F H := by
    rw [pair_comm _ (G.A b F), G.pair_A, G.pair_A]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  psd F := by
    rw [G.pair_A]
    exact mul_nonneg hb.le (sum_nonneg fun e _ => by
      rw [mul_assoc]
      exact mul_nonneg (G.mass_pos e).le (mul_self_nonneg _))
  maximum F x _ hm := by
    rw [G.A_apply, lap, div]
    apply mul_nonneg hb.le
    refine sum_nonneg fun e _ => ?_
    unfold inc d
    rw [sub_mul]
    apply sub_nonneg.mpr
    apply le_trans (b := 0)
    · split
      · rename_i h
        rw [h]
        exact mul_nonpos_of_nonneg_of_nonpos (G.mult_pos e).le
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _)) (G.len_pos e).le)
      · simp
    · split
      · rename_i h
        rw [h]
        exact mul_nonneg (G.mult_pos e).le
          (div_nonneg (sub_nonneg.mpr (hm _)) (G.len_pos e).le)
      · simp

theorem pair_K (q r : E → ℝ) :
    pair G.mass q (G.K z a b r) = b * G.pairing z a q r := by
  simp only [pair, K_apply, pairing, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have := G.mass_pos e
  field_simp

theorem Mmul_link (q : E → ℝ) (e : E) :
    G.Mmul z a q e =
      G.kappa z a e * q e + ∑ f, G.link z a e f * (q e - q f) := by
  have h (f : E) : G.link z a e f * (q e - q f) =
      G.M z a e f * q f - G.M z a e f * q e := by
    by_cases he : e = f
    · simp [he]
    · rw [link, ite_eq_right he]
      ring
  simp only [h, Mmul, kappa, sum_mul, sum_sub_distrib, add_sub_cancel]

theorem K_links (hb : 0 < b) (hM : ∀ e f, e ≠ f → G.M z a e f ≤ 0)
    (hk : ∀ e, 0 ≤ G.kappa z a e) :
    Links G.mass (G.K z a b) (fun e f => b * G.link z a e f)
      (fun e => b * G.kappa z a e) where
  mass_pos := G.mass_pos
  nonneg e f := mul_nonneg hb.le (G.link_nonneg z a hM e f)
  symm e f := by rw [G.link_symm z a e f]
  kill e := mul_nonneg hb.le (hk e)
  action q e := by
    rw [K_apply, mul_div_cancel₀ _ (G.mass_pos e).ne', G.Mmul_link, mul_add, mul_sum]
    simp only [mul_assoc]

theorem K_reversible (hb : 0 < b) (hM : ∀ e f, e ≠ f → G.M z a e f ≤ 0)
    (hk : ∀ e, 0 ≤ G.kappa z a e) :
    Reversible G.mass (G.K z a b) :=
  (G.K_links z a b hb hM hk).reversible

theorem K_D (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * G.d F e = 0) (F : V → ℝ) :
    G.K z a b (G.D b F) = G.D b (G.A b F) := by
  change G.K z a b (b • G.d F) = _
  rw [map_smul]
  funext e
  rw [Pi.smul_apply, smul_eq_mul, K_apply, G.Mmul_d z a hz, D_apply]
  have hm := G.mass_pos e
  simp only [d, A_apply]
  have hl := G.len_pos e
  field_simp

theorem K_energy (q : E → ℝ) :
    pair G.mass q (G.K z a b q) = b * G.form z a q :=
  G.pair_K z a b q q

theorem div_bound (hb : 0 < b) (ha : ∀ i, 0 ≤ a i) (q : E → ℝ) :
    b * ∑ x, G.div q x ^ 2 ≤ pair G.mass q (G.K z a b q) := by
  rw [G.K_energy]
  exact mul_le_mul_of_nonneg_left (G.div_sq_le_form z a ha q) hb.le

variable (hb : 0 < b) (hz : ∀ (F : V → ℝ) i, ∑ e, z i e * G.d F e = 0)
    (hM : ∀ e f, e ≠ f → G.M z a e f ≤ 0) (hk : ∀ e, 0 ≤ G.kappa z a e)
    {t : ℝ}

include hb hz hM hk

theorem D_res (ht : 0 ≤ t) (F : V → ℝ) :
    G.D b (res (G.A b) t F) = res (G.K z a b) t (G.D b F) :=
  (G.K_reversible z a b hb hM hk).intertwine (G.A_reversible b hb) (G.D b)
    (G.K_D z a b hz) ht F

theorem div_res (ht : 0 ≤ t) (q : E → ℝ) :
    G.div (res (G.K z a b) t q) = res (G.A b) t (G.div q) := by
  have h (F : V → ℝ) : pair (fun _ => 1) F (G.div (res (G.K z a b) t q)) =
      pair (fun _ => 1) F (res (G.A b) t (G.div q)) := by
    apply mul_left_cancel₀ hb.ne'
    rw [← G.D_adjoint, (G.K_reversible z a b hb hM hk).res_symm ht,
      ← G.D_res z a b hb hz hM hk ht, G.D_adjoint, (G.A_reversible b hb).res_symm ht]
  funext x
  simpa [pair, Pi.single_apply] using h (Pi.single x 1)

theorem D_res_A (ht : 0 ≤ t) (F : V → ℝ) :
    G.D b (res (G.A b) t (G.A b F)) = G.K z a b (res (G.K z a b) t (G.D b F)) :=
  (G.K_reversible z a b hb hM hk).gradient (G.A_reversible b hb) (G.D b)
    (G.K_D z a b hz) ht F

theorem D_res_div_D (ht : 0 ≤ t) (F : V → ℝ) :
    G.D b (res (G.A b) t (G.div (G.D b F))) =
      G.K z a b (res (G.K z a b) t (G.D b F)) := by
  rw [G.div_D, G.D_res_A z a b hb hz hM hk ht]

theorem pair_K_res_D (ht : 0 ≤ t) (F : V → ℝ) (q : E → ℝ) :
    pair G.mass (G.K z a b (res (G.K z a b) t (G.D b F))) q =
      b * pair (fun _ => 1) (res (G.A b) t (G.div (G.D b F))) (G.div q) := by
  rw [← G.D_res_div_D z a b hb hz hM hk ht, G.D_adjoint]

end AlternatingHeight.Heat.Network
