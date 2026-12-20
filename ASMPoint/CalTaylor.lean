module

public import ASMPoint.CalMesh

/-! The first differences of the test equal the prescribed combination of
the two weights, up to an error small in lattice square sum. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Cal
open Heat Contour Moves Green

variable {n : ℕ} {t p : Lattice} {a f : Plane → ℝ} {ξ : Plane} {L ε : ℝ}

def axis (t : Lattice) (ξ : Plane) : ℝ := if t = ex then ξ.1 else ξ.2

@[simp] theorem axis_x (ξ : Plane) : axis ex ξ = ξ.1 := ite_eq_left rfl

@[simp] theorem axis_y (ξ : Plane) : axis ey ξ = ξ.2 := by
  simp [axis,ex,ey]

theorem axis_error (t : Lattice) (x ξ : Plane) (c : ℝ) :
    |axis t x - c * axis t ξ| ≤ ‖x - c • ξ‖ := by
  simp only [axis,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Real.norm_eq_abs]
  split <;> first | exact le_max_left .. | exact le_max_right ..

theorem forward (ht : t = ex ∨ t = ey) : UnitDir t :=
  ht.elim Or.inl (fun he => Or.inr (Or.inl he))

theorem mesh_d (ht : t = ex ∨ t = ey) (n : ℕ) (f : Plane → ℝ) (p : Lattice) :
    fderiv ℝ f (meshPoint n p) (meshPoint n p - meshPoint n (p+t)) =
      -axis t (grad f (meshPoint n p)) / n := by
  rcases ht with rfl | rfl
  · have hh : meshPoint n p - meshPoint n (p+ex) = (-(1/(n:ℝ))) • ((1,0):Plane) := by
      ext <;> simp [meshPoint,ex]
      ring
    rw [hh,map_smul,axis_x,smul_eq_mul,grad]
    dsimp
    ring
  have hh : meshPoint n p - meshPoint n (p+ey) = (-(1/(n:ℝ))) • ((0,1):Plane) := by
    ext <;> simp [meshPoint,ey]
    ring
  rw [hh,map_smul,axis_y,smul_eq_mul,grad]
  dsimp
  ring

theorem mesh_diff (hn : 0 < n) (ht : UnitDir t) (p : Lattice) :
    ‖meshPoint n p - meshPoint n (p+t)‖ ≤ 1/(n:ℝ) := by
  rw [← dist_eq_norm,dist_comm]
  simpa using (Point.mesh_close hn (p := p+t) (q := p) (r := 1)
    (by rw [radius,add_sub_cancel_left,unit_rad ht]))

theorem variation (hn : 0 < n) (ht : UnitDir t) (ha : Effective.Regular a L) (p : Lattice) :
    |inc t (wt a n) p| ≤ (L/n)/n := by
  rw [inc,wt,wt,← sub_div,abs_div,Nat.abs_cast,abs_sub_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (ha.lip _ _).trans
  exact (mul_le_mul_of_nonneg_left (mesh_diff hn ht p) ha.pos).trans_eq (by ring)

theorem slow_bound (hn : 0 < n) (ha : Effective.Regular a L)
    (hc : Covers (sites n) (wt a n)) (hL : L/n ≤ ε) (ht : UnitDir t) :
    Cap (inc t (wt a n)) (ε^2) := by
  apply cap_from_point hn (fun _ hp => not_ne_iff.mp fun h => hp (hc.delta ht h))
  intro p
  exact (variation hn ht ha p).trans (div_le_div_of_nonneg_right hL (by positivity))

theorem taylor (hn : 0 < n) (ht : t = ex ∨ t = ey)
    (hf : Effective.Regular f L) (p : Lattice) :
    |inc t (site f n) p - axis t (grad f (meshPoint n p))/n| ≤ (L/n)/n := by
  have hh := hf.taylor (meshPoint n p) (meshPoint n (p+t))
  rw [mesh_d ht,neg_div] at hh
  rw [abs_sub_comm,inc,site,site,show ∀ x y z : ℝ, z-(y-x) = x-y- -z from
    fun _ _ _ => by ring]
  apply hh.trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (mesh_diff hn (forward ht) p) 2) hf.pos).trans_eq (by ring)

theorem gradient_bound (hn : 0 < n) (ht : t = ex ∨ t = ey)
    (hf : Effective.Regular f L) (hc : Covers (sites n) (site f n))
    (ha : Covers (sites n) (wt a n)) (hL : L/n ≤ ε)
    (hg : ∀ x, ‖grad f x - a x • ξ‖ ≤ ε) :
    Cap (fun p => inc t (site f n) p - axis t ξ * wt a n p) ((2*ε)^2) := by
  apply cap_from_point hn
  · intro p hp
    have hi : inc t (site f n) p = 0 := not_ne_iff.mp fun h => hp (hc.delta (forward ht) h)
    rw [hi,ha.support p hp,mul_zero,sub_zero]
  intro p
  apply (abs_sub_le _ (axis t (grad f (meshPoint n p))/n) _).trans
  rw [two_mul,add_div]
  apply add_le_add ((taylor hn ht hf p).trans (div_le_div_of_nonneg_right hL (by positivity)))
  rw [wt,← mul_div_assoc,← sub_div,abs_div,Nat.abs_cast,mul_comm]
  exact div_le_div_of_nonneg_right ((axis_error _ _ _ _).trans (hg _)) (by positivity)

end AlternatingHeight.Point.Cell.Cal
