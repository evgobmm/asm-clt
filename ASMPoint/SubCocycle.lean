module

public import ASMPoint.SubDual

/-! Zero mean in each coordinate gives sublinear growth against all bounded local signs. Spatial averaging suffices since a transverse translation contributes only a difference at the two ends. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell.Sublinear
open Heat Contour Moves Embed SmoothGrid Green

variable {W : Background} {μ L : Obs W → ℝ} {ε : ℝ}

theorem Paired.mean (h : Paired μ L) (hm : Law μ) (h₀ : L 1 = 0) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ F, UnitTest F →
      |𝔼 s ∈ Sweep.square 0 r, L (shift (-s) F)| ≤ ε := by
  have hm₀ := hm.mass
  let δ := ε / (2 * (μ 1 + 3))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨T,ht,hb,hT⟩ := h.approx hm hδ
  filter_upwards [hm.average T ht hb δ hδ] with r hr
  obtain ⟨c,hc⟩ := hr
  have hu (F : Obs W) (hf : UnitTest F) :
      |(𝔼 s ∈ Sweep.square 0 r, L (shift (-s) F)) - c * μ F| ≤ (μ 1 + 2)*δ + δ := by
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ (hc F hf))
    rw [← expect_sub_distrib]
    exact (abs_expect_le ..).trans (expect_le (square_ne ..)
      (fun s _ => hT _ (hf.translate _)))
  have h₁ := hu 1 UnitTest.one
  simp only [shift_one,h₀,expect_const (square_ne ..),zero_sub,abs_neg,abs_mul,
    abs_of_nonneg hm₀] at h₁
  intro F hf
  have h₂ : |c * μ F| ≤ (μ 1 + 2)*δ + δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hm.mean F hf) (abs_nonneg _)).trans h₁
  have h₃ : 2 * (μ 1 + 3) * δ = ε := mul_div_cancel₀ _ (by positivity)
  have h₄ := abs_sub_le (𝔼 s ∈ Sweep.square 0 r, L (shift (-s) F)) (c * μ F) 0
  rw [sub_zero,sub_zero] at h₄
  exact h₄.trans (by linarith only [hu F hf,h₂,h₃])

abbrev Current (W : Background) := Lattice → Obs W → ℝ

def Cocycle (J : Current W) : Prop := ∀ z w F, UnitTest F →
  J (z+w) F = J z F + J w (shift (-z) F)

def blur (J : Current W) (r : ℕ) (z : Lattice) (F : Obs W) :=
  𝔼 s ∈ Sweep.square 0 r, J z (shift (-s) F)

def dir (d : Bool) : Lattice := if d then ey else ex

theorem dir_ok (d : Bool) : dir d = ex ∨ dir d = ey := by cases d <;> simp [dir]

variable {J : Current W} {F : Obs W} {C : ℝ}

theorem Cocycle.average (h : Cocycle J) (r : ℕ) : Cocycle (blur J r) := by
  intro z w F hf
  unfold blur
  rw [← expect_add_distrib]
  refine expect_congr rfl fun s _ => ?_
  rw [h _ _ _ (hf.translate _)]
  simp only [shift_shift,add_comm (-s) (-z)]

@[simp] theorem shift_zero (F : Obs W) : shift 0 F = F := by
  funext n X
  simp [shift,focus]

theorem Cocycle.zero (h : Cocycle J) (hf : UnitTest F) : J 0 F = 0 := by
  simpa using h 0 0 F hf

theorem Cocycle.axis_bound (h : Cocycle J) (ha : ∀ d F, UnitTest F → |J (dir d) F| ≤ C)
    (d) (n : ℤ) (hf : UnitTest F) : |J (n • dir d) F| ≤ n.natAbs * C := by
  have hb (m : ℕ) (G : Obs W) (hg : UnitTest G) : |J (m • dir d) G| ≤ m * C := by
    induction m with
    | zero => simp [h.zero hg]
    | succ k ih =>
      rw [succ_nsmul,h _ _ _ hg,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add ih (ha d _ (hg.translate _)))
  rcases Int.eq_nat_or_neg n with ⟨k,rfl|rfl⟩
  · simpa using hb k F hf
  rw [neg_smul,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast]
  have he := h (-(k • dir d)) (k • dir d) F hf
  rw [neg_add_cancel,h.zero hf] at he
  rw [eq_neg_of_add_eq_zero_left he.symm,abs_neg]
  exact hb _ _ (hf.translate _)

theorem Cocycle.bound (h : Cocycle J) (hc : 0 ≤ C)
    (ha : ∀ d F, UnitTest F → |J (dir d) F| ≤ C)
    (z : Lattice) (hf : UnitTest F) : |J z F| ≤ 2 * C * rad z := by
  have eq : z.1 • dir false + z.2 • dir true = z := by ext <;> simp [dir,ex,ey]
  have he := h (z.1 • dir false) (z.2 • dir true) F hf
  rw [eq] at he
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add (h.axis_bound ha _ _ hf)
    (h.axis_bound ha _ _ (hf.translate _))).trans ?_)
  rw [← add_mul,mul_comm (2*C),mul_comm 2,← mul_assoc]
  have hu : z.1.natAbs + z.2.natAbs ≤ 2 * rad z := by unfold rad; omega
  rw [mul_right_comm _ C,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hc

def Growth (J : Current W) := ∀ ε > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ z F, UnitTest F →
  |J z F| ≤ ε * rad z + K

theorem Cocycle.sublinear (h : Cocycle J) (hm : Law μ)
    (hp : ∀ d, Paired μ (J (dir d))) (hv : ∀ d, J (dir d) 1 = 0) :
    Growth J := by
  intro ε he
  choose C hc hC using fun d => (hp d).uniform hm
  let A := max (C false) (C true)
  have ha : 0 ≤ A := (hc false).trans (le_max_left _ _)
  have hb (d) (F) (hf : UnitTest F) : |J (dir d) F| ≤ A := by
    refine (hC d F hf).trans ?_
    cases d
    · exact le_max_left _ _
    exact le_max_right _ _
  obtain ⟨r,hr⟩ := (eventually_all.mpr fun d =>
    (hp d).mean hm (hv d) (show 0 < ε/2 by positivity)).exists
  refine ⟨4*A*r,by positivity,fun z F hf => ?_⟩
  have he' : |blur J r z F| ≤ ε * rad z := by
    rw [show ε = 2*(ε/2) by ring]
    exact (h.average r).bound (by positivity) hr _ hf
  have hx : |J z F - blur J r z F| ≤ 4*A*r := by
    have hu := square_ne 0 r
    rw [blur,← expect_const hu (J z F),← expect_sub_distrib]
    refine (abs_expect_le ..).trans (expect_le hu (fun b hbr => ?_))
    have ha' (G) (hg : UnitTest G) : |J b G| ≤ 2*A*r :=
      (h.bound ha hb b hg).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (by simpa only [radius,sub_zero] using hbr)) (by positivity))
    have eq := h z b F hf
    rw [add_comm z b,h b z F hf] at eq
    rw [show J z F - J z (shift (-b) F) =
      J b F - J b (shift (-z) F) by linarith only [eq]]
    exact (abs_sub ..).trans ((add_le_add (ha' _ hf) (ha' _ (hf.translate _))).trans_eq (by ring))
  have H := abs_sub_le (J z F) (blur J r z F) 0
  rw [sub_zero,sub_zero] at H
  exact H.trans ((add_le_add hx he').trans_eq (add_comm _ _))

end AlternatingHeight.Point.Cell.Sublinear
