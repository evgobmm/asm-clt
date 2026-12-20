module

public import ASMPoint.FluxOmitted

/-! The remote part of a local test only changes under moves touching its
fixed view. Long moves at such contacts have uniformly integrable cost. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Charges

variable {n k A r : ℕ} {W : ASM n} {p : Lattice} {x : States W} {e f u : Rises W}
    {B : Background} {z : Plane} {α : Fin k → Weights} {C c : ℝ}
variable {L : ℕ} {h : Lattice} {b : Labels W} {M : ℝ}

def touches (p : Lattice) (r : ℕ) (u : Rises W) :=
  ∃ y ∈ u.support, y ∈ Sweep.square p r

theorem remote_weight {F : Rises W → ℝ} (e : Rises W) (j : ℕ) (hM : 0 ≤ M)
    (hf : ∀ u f, carries u e f → F f ≠ 0 →
      touches (root e) r u ∧ F f ≤ M * (net W).mass e * (#u.support:ℝ)^j) :
    ∑ f, (if Remote e f then F f else 0) ≤ (2*M) * charge r j e := by
  let G := fun u : Rises W => ∑ y ∈ Sweep.square (root e) r,
    if u ∈ Edge.through e.lo y then M * (net W).mass e * (#u.support:ℝ)^j else 0
  have hn (u : Rises W) (y : Lattice) : 0 ≤
      if u ∈ Edge.through e.lo y then M * (net W).mass e * (#u.support:ℝ)^j else 0 :=
    ite_nonneg (mul_nonneg (mul_nonneg hM (mass_nn _)) (by positivity)) le_rfl
  have hg (u) : 0 ≤ G u := sum_nonneg fun y _ => hn u y
  apply (remote_row e hg ?_).trans_eq
  · unfold G
    rw [sum_comm]
    simp only [← sum_filter]
    simp only [charge,reach,filter_mem_eq_inter,univ_inter,mul_sum,mul_assoc]
  intro u f hu
  by_cases h : F f = 0
  · rw [h]
    exact hg _
  obtain ⟨⟨y,hy,hp⟩,hf⟩ := hf u f hu h
  apply le_trans _ (single_le_sum (fun i _ => hn u i) hp)
  rwa [ite_eq_left (Edge.mem_through.mpr ⟨hu.incident,hy⟩)]

structure Sees (r : ℕ) (M : ℝ) (b : Labels W) : Prop where
  bound : ∀ e, |b e| ≤ M
  small : ∀ e, r < #e.support → b e = 0
  same : ∀ e f, Match r (origin e) (origin f) → Twin (origin e) (origin f) e f → b e = b f

theorem carries.step (hc : carries u e f) (h : Lattice) (b : Labels W) :
    testDiff h b e f = b e - b f := by rw [testDiff,hc.remote.root,sub_self,zero_add]

theorem Sees.touch (hb : Sees r M b) (hw : Wide (origin e) r)
    (hc : carries u e f) (hd : testDiff h b e f ≠ 0) :
    #e.support ≤ r ∧ touches (root e) (r+1) u := by
  rw [hc.step] at hd
  have he := sub_ne_zero.mp hd
  constructor
  · by_contra! hn
    exact he ((hb.small _ hn).trans (hb.small _ (by rwa [← hc.remote.support])).symm)
  by_contra hn
  have h₁ := hc.match_env (p:=root e) hw (fun y hy hy' => hn ⟨y,hy,hy'⟩)
  apply he
  refine hb.same e f ?_ ?_
  · rw [origin,origin,← hc.remote.root]
    exact h₁
  rw [origin,origin,← hc.remote.root]
  exact same_twin hc.remote.support _

theorem remote_exact (hc : carries u e f) (he : #e.support ≤ r)
    (ht : touches (root e) (r+1) u) (hu : r+1+#u.support ≤ L) :
    missed L e f = 0 := by
  have hs : u.support ⊆ Sweep.square (root e) L := by
    obtain ⟨p,hp,hq⟩ := ht
    exact fun _ hy => subdomain (X:=origin e) hq hu (Edge.small_diam hp hy).mem
  have hm : #e.support ≤ L := by omega
  have hf := hc.inside hs (own hm)
  exact missed_zero hm hf (hc.remote.inner (own hm) hf)

theorem remote_sum (hb : Sees r M b) (hw : Wide (origin e) r) (L : ℕ) (h : Lattice) :
    ∑ f, (if Remote e f then tailRow L h b e f else 0) ≤
      (2*((r+2:ℝ)*4*(2*M)^2)) * charge (r+1) 1 e := by
  apply remote_weight e 1 (by positivity)
  intro u f hc ht
  have hm : missed L e f ≠ 0 := by intro h; simp [tailRow,h] at ht
  have hd : testDiff h b e f ≠ 0 := by intro h; simp [tailRow,h] at ht
  obtain ⟨he,hu⟩ := hb.touch hw hc hd
  refine ⟨hu,?_⟩
  have hk := lt_of_not_ge (mt (remote_exact hc he hu) hm)
  have h₁ := u.support_pos
  have hr : (L:ℝ) ≤ ((r:ℝ)+2) * #u.support := by
    exact_mod_cast (show L ≤ (r+2) * #u.support from by
      have hx := Nat.mul_le_mul_left (r+1) h₁
      rw [show r+2 = (r+1)+1 by omega,Nat.add_mul]
      omega)
  have hv : |testDiff h b e f| ≤ 2*M := by
    rw [hc.step,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb.bound _) (hb.bound _))
  rw [tailRow,← sq_abs]
  exact (mul_le_mul (mul_le_mul hr ((missed_le ..).trans hc.bound)
    (missed_nn ..) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hv 2)
    (sq_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mass_nn _)))).trans_eq
      (by ring)

theorem tail_sum (ha : 0 < A) (hh : h = ex ∨ h = ey) (hb : Sees r M b)
    (hw : Wide (origin e) r) (L : ℕ) :
    ∑ f, tailRow L h b e f ≤
      (512 * (3+2*M)^2) * budget A e ^ 42 +
      (2*((r+2:ℝ)*4*(2*M)^2)) * charge (r+1) 1 e := by
  refine le_trans ?_ (add_le_add (near_sum ha hh hb.bound L e) (remote_sum hb hw L h))
  rw [← sum_add_distrib]
  exact sum_le_sum fun f _ => by split <;> simp

end Charges
end AlternatingHeight.Point.Cell
