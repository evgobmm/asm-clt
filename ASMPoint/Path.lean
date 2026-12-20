module

public import ASMPoint.Shift

/-! An elementary two-dimensional point estimate. A coordinate path uses a prescribed row and column. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

open Real

variable {r d : ℕ} {v p t : Lattice} {S : Finset Lattice}
    {f b : Lattice → ℝ}

theorem square_sub (v : Lattice) (hr : r ≤ d) : Sweep.square v r ⊆ Sweep.square v d := by
  intro p hp
  rw [Sweep.mem_square] at hp ⊢
  omega

theorem square_center (v : Lattice) (r : ℕ) : v ∈ Sweep.square v r := by
  simp [Sweep.mem_square]

def axis (i : ℤ) (r : ℕ) := Icc (i-r) (i+r)

theorem axis_card (i : ℤ) (r : ℕ) : #(axis i r) = 2*r+1 := by
  rw [axis,Int.card_Icc]; omega

theorem axes (v : Lattice) (r : ℕ) :
    Sweep.square v r = axis v.1 r ×ˢ axis v.2 r := by
  ext p
  simp only [Sweep.mem_square,mem_product,axis,mem_Icc,abs_le]
  omega

theorem coord_path {i j c : ℤ} {u g : ℤ → ℝ} (hn : ∀ a, 0 ≤ g a)
    (h : ∀ a ∈ axis c r, a+1 ∈ axis c r → |u a - u (a+1)| ≤ g a + g (a+1))
    (hi : i ∈ axis c r) (hj : j ∈ axis c r) :
    |u i - u j| ≤ 2 * ∑ a ∈ axis c r, g a := by
  have e (i j : ℤ) (hi : i ∈ axis c r) (hj : j ∈ axis c r) (hij : i ≤ j) :
      |u i - u j| ≤ 2 * ∑ a ∈ axis c r, g a := by
    let L := (j-i).toNat
    have hl : i + L = j := by unfold L; omega
    let p (a : ℕ) := i + a
    have hp (a : ℕ) (ha : a ≤ L) : p a ∈ axis c r := by
      simp only [axis,mem_Icc] at hi hj ⊢
      unfold p
      omega
    have hs (s : ℕ → ℤ) (hs : ∀ a ∈ range L, s a ∈ axis c r) (he : Function.Injective s) :
        (∑ a ∈ range L, g (s a)) ≤ ∑ a ∈ axis c r, g a := by
      rw [← sum_image he.injOn]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hs) (fun _ _ _ => hn _)
    have he (a) (ha : a ∈ range L) :
        |u (p a) - u (p (a+1))| ≤ g (p a) + g (p (a+1)) := by
      have ha' := mem_range.mp ha
      have hh : p (a+1) = p a+1 := by simp [p,add_assoc]
      rw [hh]
      exact h _ (hp _ ha'.le) (hh ▸ hp _ ha')
    have h₀ : p 0 = i := by simp [p]
    have hL : p L = j := hl
    have ht := abs_sum_le_sum_abs (fun a => u (p a) - u (p (a+1))) (range L)
    rw [sum_range_sub',h₀,hL] at ht
    apply ht.trans ((sum_le_sum he).trans _)
    rw [sum_add_distrib,two_mul]
    have hpi : Function.Injective p := by intro a b h; unfold p at h; omega
    exact add_le_add (hs p (fun _ ha => hp _ (mem_range.mp ha).le) hpi)
      (hs (fun a => p (a+1)) (fun _ ha => hp _ (mem_range.mp ha))
        (hpi.comp (by intro a b h; exact Nat.succ.inj h)))
  rcases le_total i j with hle|hle
  · exact e i j hi hj hle
  · rw [abs_sub_comm]; exact e j i hj hi hle

structure Controlled (f b : Lattice → ℝ) (S : Finset Lattice) : Prop where
  nn : ∀ p, 0 ≤ b p
  step : ∀ p ∈ S, ∀ t ∈ S, UnitDir (t-p) → |f t - f p| ≤ b t + b p

theorem Controlled.restrict (h : Controlled f b S) {T : Finset Lattice} (ht : T ⊆ S) :
    Controlled f b T :=
  ⟨h.nn, fun _ hp _ hs => h.step _ (ht hp) _ (ht hs)⟩

theorem Controlled.path (h : Controlled f b (Sweep.square v r))
    (hp : p ∈ Sweep.square v r) (ht : t ∈ Sweep.square v r) :
    |f p - f t| ≤ 2 * (∑ a ∈ axis v.1 r, b (a,p.2)) +
      2 * ∑ a ∈ axis v.2 r, b (t.1,a) := by
  rw [axes,mem_product] at hp ht
  apply (abs_sub_le _ (f (t.1,p.2)) _).trans
  apply add_le_add
  · refine coord_path (u := fun i => f (i,p.2)) (g := fun i => b (i,p.2))
      (fun _ => h.nn _) ?_ hp.1 ht.1
    intro a ha ha'
    rw [abs_sub_comm, add_comm (b _)]
    exact h.step _ (by rw [axes]; exact mk_mem_product ha hp.2)
      _ (by rw [axes]; exact mk_mem_product ha' hp.2)
      (Or.inl (by simp [ex,Prod.mk_sub_mk]))
  · refine coord_path (u := fun i => f (t.1,i)) (g := fun i => b (t.1,i))
      (fun _ => h.nn _) ?_ hp.2 ht.2
    intro a ha ha'
    rw [abs_sub_comm, add_comm (b _)]
    exact h.step _ (by rw [axes]; exact mk_mem_product ht.1 ha)
      _ (by rw [axes]; exact mk_mem_product ht.1 ha')
      (Or.inr (Or.inl (by simp [ey,Prod.mk_sub_mk])))

theorem sum_square_bound {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    (∑ a ∈ s, g a)^2 ≤ (#s:ℝ) * ∑ a ∈ s, (g a)^2 := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := fun _ => (1:ℝ))
      (g := fun i => (g i)^2) (r := g) (fun _ _ => zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by simp))

theorem line_estimate {ι : Type} (s : Finset ι) (g : ι → Lattice) (hi : Function.Injective g)
    (h : ∀ a ∈ s, g a ∈ S) (b : Lattice → ℝ) :
    (∑ a ∈ s, b (g a)) ≤ √(#s:ℝ) * √(∑ p ∈ S, (b p)^2) := by
  rw [← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  refine (sum_square_bound s _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sum_image (s:=s) (f:=fun p => (b p)^2) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr h) (fun _ _ _ => sq_nonneg _)

theorem Controlled.near (h : Controlled f b S) (hs : Sweep.square v r ⊆ S)
    (hp : p ∈ Sweep.square v r) (ht : t ∈ Sweep.square v r) :
    |f p - f t| ≤ 4 * √(2*(r:ℝ)+1) * √(∑ p ∈ S, (b p)^2) := by
  apply ((h.restrict hs).path hp ht).trans
  rw [axes,mem_product] at hp ht
  have h₁ := line_estimate (axis v.1 r) (fun i => (i,p.2))
    (fun _ _ e => (Prod.mk.inj e).1)
    (fun _ ha => hs (by rw [axes]; exact mk_mem_product ha hp.2)) b
  have h₂ := line_estimate (axis v.2 r) (fun i => (t.1,i))
    (fun _ _ e => (Prod.mk.inj e).2)
    (fun _ ha => hs (by rw [axes]; exact mk_mem_product ht.1 ha)) b
  simp only [axis_card,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁,h₂]

end AlternatingHeight.Point
