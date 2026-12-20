module

public import ASMCLT.Heat.TiltRead
public import ASMCLT.Heat.TiltLocalLaw

@[expose] public section

noncomputable section
/-! Four-quarter ramp. The slope rises and falls during quarters
one and three (numbered from zero), and the test during zero and two. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open SmoothGrid (vec)

def Dir (v : Lattice) : Prop := v = ex ∨ v = ey ∨ v = ex + ey

def axis (v : Lattice) := if v = ey then ey else ex

def phase (N : ℕ) (v x : Lattice) : ℤ := dotZ v x % N

def quarter (N : ℕ) (v : Lattice) (j : ℕ) (x : Lattice) : ℝ :=
  if (j:ℤ)*N ≤ 4*phase N v x ∧ 4*phase N v x < (j+1:ℤ)*N then 1 else 0

def sign (N : ℕ) (v x : Lattice) : ℝ := quarter N v 0 x - quarter N v 2 x

def rampSign (N : ℕ) (v x : Lattice) : ℝ := quarter N v 1 x - quarter N v 3 x

def rise (N : ℕ) (i : ℤ) : ℤ :=
  if 4*i < N then 0 else if 4*i < 2*N then 4*i-N
  else if 4*i < 3*N then N else 4*N-4*i

def peak (N : ℕ) (i : ℤ) : ℤ :=
  if 4*i < N then 4*i else if 4*i < 2*N then N
  else if 4*i < 3*N then 3*N-4*i else 0

def level (N : ℕ) (v x : Lattice) : ℝ := (rise N (phase N v x) : ℝ) / N

def test (N : ℕ) (v x : Lattice) : ℝ := (peak N (phase N v x) : ℝ) / N

def area (N : ℕ) := ∑ i ∈ range N, (rise N i : ℝ) / N

def primitive (N : ℕ) (z : ℤ) :=
  (∑ i ∈ range (z % N).toNat, (rise N i : ℝ) / N) + (↑(z / (N:ℤ)) : ℝ) * area N

def wind (N : ℕ) (p : Plane) (h : ℝ) (v : Lattice) : Lattice :=
  (⌊(N:ℝ) * p.1 + h * area N * v.1⌋, ⌊(N:ℝ) * p.2 + h * area N * v.2⌋)

def base (N : ℕ) (p : Plane) (h : ℝ) (v : Lattice) : Plane :=
  ((((wind N p h v).1:ℝ) - h * area N * v.1)/N,
    (((wind N p h v).2:ℝ) - h * area N * v.2)/N)

def C (N : ℕ) (p : Plane) (h : ℝ) (v : Lattice) (x : Lattice) : ℝ :=
  planeAt (base N p h v).1 (base N p h v).2 x + h * primitive N (dotZ v x)

def t (N : ℕ) (p : Plane) (h : ℝ) (v : Lattice) (x : Lattice) :=
  fderiv ℝ tension (SmoothGrid.grad (C N p h v) x)

def g (N : ℕ) (p : Plane) (h : ℝ) (v : Lattice) (x : Lattice) :=
  (N:ℝ) * field (t N p h v) x

variable {N : ℕ} {v : Lattice}

theorem Dir.dot_axis (hv : Dir v) : dotZ v (axis v) = 1 := by
  rcases hv with rfl|rfl|rfl <;> decide

theorem Dir.norm (hv : Dir v) : ‖vec v‖ = 1 := by
  rcases hv with rfl|rfl|rfl <;> simp [vec,Prod.norm_def,ex,ey]

theorem phase_range (hn : 0 < N) (v x : Lattice) :
    0 ≤ phase N v x ∧ phase N v x < N :=
  ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem phase_cycle (N : ℕ) (v : Lattice) : Cycle N (phase N v) := by
  intro p i
  have he : dotZ v (p + N • i) = dotZ v p + (N:ℤ) * dotZ v i := by
    simp [dotZ]
    ring
  rw [phase,he,Int.add_mul_emod_self_left]
  rfl

theorem test_cycle (N : ℕ) (v : Lattice) : Cycle N (test N v) := by
  intro p i
  rw [test,phase_cycle N v p i]
  rfl

theorem quarter_cycle (N : ℕ) (v : Lattice) (j : ℕ) : Cycle N (quarter N v j) := by
  intro p i
  rw [quarter,phase_cycle N v p i]
  rfl

theorem quarter_bit (N : ℕ) (v : Lattice) (j : ℕ) (x : Lattice) :
    quarter N v j x = 0 ∨ quarter N v j x = 1 := by
  unfold quarter
  split <;> simp

theorem sign_abs (N : ℕ) (v x : Lattice) : |sign N v x| ≤ 1 := by
  unfold sign
  rcases quarter_bit N v 0 x with h|h <;> rcases quarter_bit N v 2 x with e|e <;>
    norm_num [h,e]

theorem rampSign_abs (N : ℕ) (v x : Lattice) : |rampSign N v x| ≤ 1 := by
  unfold rampSign
  rcases quarter_bit N v 1 x with h|h <;> rcases quarter_bit N v 3 x with e|e <;>
    norm_num [h,e]

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! The current as a function of the imposed slope, at finite truncation. -/

open ASM.Paper.Surface

namespace AlternatingHeight.Heat.Torus.Ramp
open Embed

def J (K : ℕ) (v : Lattice) (p : Plane) :=
  (1 - localLimit dyTile p.1 p.2) * v.1 -
  localLimit frontTile p.1 p.2 * ((v.1:ℝ) + v.2) -
  localLimit (moveTile K (fun _ d => (dotZ v d : ℝ))) p.1 p.2

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)

section
/-! Integration by parts in a single direction without
differentiability of the other component of the current. -/

variable {m φ ψ : Plane → ℝ} {J : Plane → Plane} {v : Lattice}

namespace Weak

def d (a : Plane) (φ : Plane → ℝ) (p : Plane) := fderiv ℝ φ p a

theorem test (a : Plane) (h : Effective.Test openSquare φ) :
    Effective.Test openSquare (d a φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (by simp)
  exact ⟨hd.clm_apply contDiff_const,h.2.1.fderiv_apply ℝ a,
    (tsupport_fderiv_apply_subset ℝ a).trans h.2.2⟩

theorem dd (a b : Plane) (h : Effective.Test openSquare φ) (p : Plane) :
    d a (d b φ) p = fderiv ℝ (fderiv ℝ φ) p a b := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (by simp)
  unfold d
  rw [fderiv_clm_apply (hd.differentiable (by simp) p) (differentiableAt_const b)]
  simp

theorem commute (a b : Plane) (h : Effective.Test openSquare φ) :
    d a (d b φ) = d b (d a φ) := by
  ext p
  rw [dd _ _ h,dd _ _ h]
  exact (h.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

private theorem int_mul {f : Plane → ℝ} (hf : ContinuousOn f openSquare)
    (hφ : Effective.Test openSquare φ) : Integrable (fun p => f p * φ p) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact ((hf.mono hφ.2.2).mul hφ.1.continuous.continuousOn).integrableOn_compact hφ.2.1
  intro p hp
  exact subset_tsupport φ (right_ne_zero_of_mul hp)

def relation (J : Plane → Plane) (m : Plane → ℝ) (v : Lattice) (φ : Plane → ℝ)
    (p : Plane) :=
  ((J p).1 * v.1 + (J p).2 * v.2) * d (SmoothGrid.vec v) φ p +
    m p * fderiv ℝ (fderiv ℝ tension) p (SmoothGrid.vec v) (SmoothGrid.vec v) * φ p

theorem parts (hJ : ContinuousOn J openSquare) (hm : ContinuousOn m openSquare)
    (hd : ∀ p ∈ openSquare, HasDerivAt (fun h : ℝ =>
      (J (p+h • SmoothGrid.vec v)).1 * v.1 + (J (p+h • SmoothGrid.vec v)).2 * v.2)
      (m p * fderiv ℝ (fderiv ℝ tension) p (SmoothGrid.vec v) (SmoothGrid.vec v)) 0)
    (hφ : Effective.Test openSquare φ) :
    Integrable (relation J m v φ) ∧ (∫ p, relation J m v φ p) = 0 := by
  let f (p : Plane) := (J p).1 * v.1 + (J p).2 * v.2
  let g (p : Plane) := m p * fderiv ℝ (fderiv ℝ tension) p (SmoothGrid.vec v) (SmoothGrid.vec v)
  have hf : ContinuousOn f openSquare :=
    (hJ.fst.mul continuousOn_const).add (hJ.snd.mul continuousOn_const)
  have hg : ContinuousOn g openSquare := by
    apply hm.mul
    intro p hp
    exact (((Tension.continuous_hessian hp).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have h₁ := int_mul hg hφ
  have h₂ := int_mul hf (test (SmoothGrid.vec v) hφ)
  have he : (∫ p, f p * d (SmoothGrid.vec v) φ p) = -(∫ p, g p * φ p) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := g) (g := φ) (g' := d (SmoothGrid.vec v) φ)
      (v := SmoothGrid.vec v) h₁ h₂ (int_mul hf hφ) (fun p hp => hd p (hφ.2.2 hp))
      (fun p _ => (hφ.1.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt _)
  exact ⟨h₂.add h₁,by change (∫ p, f p * d (SmoothGrid.vec v) φ p + g p * φ p) = 0; rw [integral_add h₂ h₁,he,neg_add_cancel]⟩

end Weak
end

section
/-! Compatibility of the three directional current identities.
The differentiated current terms cancel by commutation on the test. -/

variable {m φ ψ : Plane → ℝ} {J : Plane → Plane} {v : Lattice}

open Weak

local notation "X" => ((1,0) : Plane)
local notation "Y" => ((0,1) : Plane)
local notation "H" => fderiv ℝ (fderiv ℝ tension)
local notation "G" => fderiv ℝ (fderiv ℝ ψ)

private theorem identity (hψ : Effective.Test openSquare ψ)
    (J : Plane → Plane) (m : Plane → ℝ) (p : Plane) :
    m p * (H p X X * G p Y Y + H p Y Y * G p X X - 2 * H p X Y * G p X Y) =
      relation J m ex (d Y (d Y ψ)) p + relation J m ey (d X (d X ψ)) p +
      relation J m ex (d X (d Y ψ)) p + relation J m ey (d X (d Y ψ)) p -
      relation J m (ex+ey) (d X (d Y ψ)) p := by
  have hx : d X (d Y (d Y ψ)) = d Y (d X (d Y ψ)) := commute X Y (Weak.test Y hψ)
  have hy : d Y (d X (d X ψ)) = d X (d X (d Y ψ)) := by
    rw [commute Y X (Weak.test X hψ),commute Y X hψ]
  have hxy (f : Plane → ℝ) : d (X+Y) f p = d X f p + d Y f p := map_add _ _ _
  have ht : H p Y X * G p X Y = H p X Y * G p X Y := by
    by_cases hp : p ∈ openSquare
    · rw [((Tension.interior_C2 hp).isSymmSndFDerivAt (by simp)).eq Y X]
    rw [← dd _ _ hψ, (Weak.test X (Weak.test Y hψ)).out hp,mul_zero,mul_zero]
  simp only [relation,show SmoothGrid.vec (ex+ey) = X+Y by
      ext <;> simp [SmoothGrid.vec,ex,ey],
    show SmoothGrid.vec ex = X by simp [SmoothGrid.vec,ex],
    show SmoothGrid.vec ey = Y by simp [SmoothGrid.vec,ey],
    hxy,hx,hy]
  simp only [ex,ey,Prod.fst_add,Prod.snd_add,Int.cast_zero,Int.cast_one,
    zero_add,add_zero,dd _ _ hψ,map_add,add_apply]
  linear_combination m p * ht

theorem compatibility (hJ : ContinuousOn J openSquare) (hm : ContinuousOn m openSquare)
    (hd : ∀ v : Lattice, Dir v → ∀ p ∈ openSquare, HasDerivAt (fun h : ℝ =>
      (J (p+h • SmoothGrid.vec v)).1 * v.1 + (J (p+h • SmoothGrid.vec v)).2 * v.2)
      (m p * H p (SmoothGrid.vec v) (SmoothGrid.vec v)) 0)
    (hψ : Effective.Test openSquare ψ) :
    (∫ p, m p * (H p X X * G p Y Y + H p Y Y * G p X X - 2 * H p X Y * G p X Y)) = 0 := by
  have hx := hd ex (Or.inl rfl)
  have hy := hd ey (Or.inr (Or.inl rfl))
  have hz := hd (ex+ey) (Or.inr (Or.inr rfl))
  have hg := Weak.test X (Weak.test Y hψ)
  obtain ⟨i₁,h₁⟩ := parts hJ hm hx (Weak.test Y (Weak.test Y hψ))
  obtain ⟨i₂,h₂⟩ := parts hJ hm hy (Weak.test X (Weak.test X hψ))
  obtain ⟨i₃,h₃⟩ := parts hJ hm hx hg
  obtain ⟨i₄,h₄⟩ := parts hJ hm hy hg
  obtain ⟨i₅,h₅⟩ := parts hJ hm hz hg
  simp_rw [identity hψ J m]
  erw [integral_sub (((i₁.add i₂).add i₃).add i₄) i₅,integral_add ((i₁.add i₂).add i₃) i₄,
    integral_add (i₁.add i₂) i₃,integral_add i₁ i₂,h₁,h₂,h₃,h₄,h₅]
  norm_num
end

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Endpoint-exact first differences for the two periodic waves. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open SmoothGrid (vec)

variable {v d x : Lattice} {N : ℕ}

theorem Dir.dot_step (hv : Dir v) (hd : d = ex ∨ d = ey) :
    dotZ v d = 0 ∨ dotZ v d = 1 := by
  rcases hv with rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> decide

theorem dot_add (v x d : Lattice) : dotZ v (x+d) = dotZ v x + dotZ v d := by
  simp [dotZ]
  ring

theorem phase_add (N : ℕ) (v x d : Lattice) :
    phase N v (x+d) = (phase N v x + dotZ v d) % N := by
  simp [phase,dot_add]

theorem level_unit (hn : 0 < N) (v x : Lattice) : level N v x ∈ Set.Icc (0:ℝ) 1 := by
  have hp := phase_range hn v x
  have h : 0 ≤ rise N (phase N v x) ∧ rise N (phase N v x) ≤ N := by
    unfold rise
    split_ifs <;> omega
  rw [level,Set.mem_Icc,div_le_iff₀ (by positivity),one_mul]
  exact ⟨div_nonneg (by exact_mod_cast h.1) (by positivity), by exact_mod_cast h.2⟩

theorem test_unit (hn : 0 < N) (v x : Lattice) : test N v x ∈ Set.Icc (0:ℝ) 1 := by
  have hp := phase_range hn v x
  have h : 0 ≤ peak N (phase N v x) ∧ peak N (phase N v x) ≤ N := by
    unfold peak
    split_ifs <;> omega
  rw [test,Set.mem_Icc,div_le_iff₀ (by positivity),one_mul]
  exact ⟨div_nonneg (by exact_mod_cast h.1) (by positivity), by exact_mod_cast h.2⟩

theorem quarter_iff {j : ℕ} : quarter N v j x = 1 ↔
    (j:ℤ)*N ≤ 4*phase N v x ∧ 4*phase N v x < (j+1:ℤ)*N := by
  unfold quarter
  split <;> simp_all

theorem level_zero (hq : quarter N v 0 x = 1) : level N v x = 0 := by
  have he : 4 * phase N v x < N := by simpa using (quarter_iff.mp hq).2
  simp [level,rise,he]

theorem level_one (hq : quarter N v 2 x = 1) : level N v x = 1 := by
  have hh := quarter_iff.mp hq
  norm_num at hh
  have he : rise N (phase N v x) = N := by unfold rise; split_ifs <;> omega
  have hn : 0 < N := by omega
  rw [level,he,Int.cast_natCast,div_self (by positivity)]

theorem test_one (hq : quarter N v 1 x = 1) : test N v x = 1 := by
  have hh := quarter_iff.mp hq
  norm_num at hh
  have he : peak N (phase N v x) = N := by unfold peak; split_ifs <;> omega
  have hn : 0 < N := by omega
  rw [test,he,Int.cast_natCast,div_self (by positivity)]

theorem test_zero (hq : quarter N v 3 x = 1) : test N v x = 0 := by
  have hh := quarter_iff.mp hq
  norm_num at hh
  have he : peak N (phase N v x) = 0 := by unfold peak; split_ifs <;> omega
  simp [test,he]

theorem test_mul (_hn : 0 < N) (v x : Lattice) :
    test N v x * rampSign N v x = quarter N v 1 x := by
  rw [rampSign,mul_sub]
  have h₁ : test N v x * quarter N v 1 x = quarter N v 1 x := by
    rcases quarter_bit N v 1 x with h|h
    · simp [h]
    rw [test_one h,one_mul]
  rw [h₁]
  rcases quarter_bit N v 3 x with h|h
  · simp [h]
  simp [test_zero h]

private def bit (N j : ℕ) (i : ℤ) : ℤ :=
  if (j:ℤ)*N ≤ 4*i ∧ 4*i < (j+1:ℤ)*N then 1 else 0

private theorem cast_bit (N : ℕ) (v : Lattice) (j : ℕ) (x : Lattice) :
    (bit N j (phase N v x) : ℝ) = quarter N v j x := by
  simp [bit,quarter,apply_ite]

private theorem peak_step (hd : 4 ∣ N) {i : ℤ} (hi : 0 ≤ i) (ht : i < N) :
    peak N ((i+1) % N) - peak N i = 4*(bit N 0 i - bit N 2 i) := by
  obtain ⟨w,rfl⟩ := hd
  by_cases he : i+1 = ((4*w:ℕ):ℤ)
  · rw [he,Int.emod_self]
    norm_num [peak,bit]
    split_ifs <;> omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  norm_num [peak,bit]
  split_ifs <;> omega

private theorem rise_step (hd : 4 ∣ N) {i : ℤ} (hi : 0 ≤ i) (ht : i < N) :
    rise N ((i+1) % N) - rise N i = 4*(bit N 1 i - bit N 3 i) := by
  obtain ⟨w,rfl⟩ := hd
  by_cases he : i+1 = ((4*w:ℕ):ℤ)
  · rw [he,Int.emod_self]
    norm_num [rise,bit]
    split_ifs <;> omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  norm_num [rise,bit]
  split_ifs <;> omega

theorem diff_test (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (x d : Lattice)
    (he : d = ex ∨ d = ey) :
    (N:ℝ) * (test N v (x+d) - test N v x) = 4 * sign N v x * dotZ v d := by
  obtain ⟨hl,hu⟩ := phase_range hn v x
  rw [test,test,← sub_div,mul_div_cancel₀ _ (by positivity)]
  rcases hv.dot_step he with h|h
  · simp [phase,dot_add,h]
  rw [phase_add,h,Int.cast_one,mul_one,← Int.cast_sub,peak_step hd hl hu]
  simp [sign,cast_bit]

theorem diff_level (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (x d : Lattice)
    (he : d = ex ∨ d = ey) :
    (N:ℝ) * (level N v (x+d) - level N v x) = 4 * rampSign N v x * dotZ v d := by
  obtain ⟨hl,hu⟩ := phase_range hn v x
  rw [level,level,← sub_div,mul_div_cancel₀ _ (by positivity)]
  rcases hv.dot_step he with h|h
  · simp [phase,dot_add,h]
  rw [phase_add,h,Int.cast_one,mul_one,← Int.cast_sub,rise_step hd hl hu]
  simp [rampSign,cast_bit]

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Every phase has the same multiplicity. Translating a quarter
changes its indicator by a telescoping sum of single-phase indicators. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)

variable {N : ℕ} {v : Lattice}

def spike (N : ℕ) (v : Lattice) (i : ℤ) (x : Lattice) : ℝ :=
  if phase N v x = i % N then 1 else 0

theorem spike_cycle (N : ℕ) (v : Lattice) (i : ℤ) : Cycle N (spike N v i) := by
  intro x p
  rw [spike,phase_cycle N v x p]
  rfl

theorem spike_shift (N : ℕ) (v : Lattice) (i : ℤ) (x d : Lattice) :
    spike N v i (x+d) = spike N v (i-dotZ v d) x := by
  simp only [spike,phase,dot_add,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show dotZ v x + dotZ v d - i = dotZ v x - (i-dotZ v d) by ring]

theorem spike_sum (N : ℕ) (v : Lattice) (x : Lattice) {l u : ℤ}
    (hl : 0 ≤ l) (hu : u ≤ N) :
    ∑ i ∈ Ico l u, spike N v i x =
      if l ≤ phase N v x ∧ phase N v x < u then 1 else 0 := by
  calc
    _ = ∑ i ∈ Ico l u, if phase N v x = i then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨ha,hb⟩ := mem_Ico.mp hi
      rw [spike,Int.emod_eq_of_lt (hl.trans ha) (hb.trans_le hu)]
    _ = _ := by simp

theorem spike_mean (hv : Dir v) (hn : 0 < N) (i : ℤ) :
    (𝔼 x ∈ fund N, spike N v i x) = 1/(N:ℝ) := by
  have he (j : ℤ) : (𝔼 x ∈ fund N, spike N v j x) = 𝔼 x ∈ fund N, spike N v i x := by
    let d := (j-i) • axis v
    have hd : dotZ v d = j-i := by
      have e := hv.dot_axis
      simp only [dotZ] at e
      simp only [d,dotZ,Prod.smul_fst,Prod.smul_snd]
      simp only [zsmul_eq_mul,Int.cast_id]
      linear_combination (j-i) * e
    rw [← (spike_cycle N v j).expect_shift hn d]
    simp only [spike_shift,hd,sub_sub_cancel]
  have h (x : Lattice) (_ : x ∈ fund N) :
      ∑ j ∈ Ico (0:ℤ) N, spike N v j x = 1 := by
    rw [spike_sum _ _ _ le_rfl le_rfl,ite_eq_left (phase_range hn v x)]
  have hh := expect_congr rfl h
  rw [expect_sum_comm,expect_const (fund_pos hn)] at hh
  simp only [he,sum_const,nsmul_eq_mul,Int.card_Ico,sub_zero,Int.toNat_natCast] at hh
  rw [eq_div_iff (by positivity),mul_comm]
  exact hh

theorem quarter_sum (N : ℕ) (v : Lattice) (j : ℕ) (hj : j < 4) (hd : 4 ∣ N) (x : Lattice) :
    quarter N v j x = ∑ i ∈ Ico ((j:ℤ)*(N/4:ℕ)) (((j:ℤ)+1)*(N/4:ℕ)), spike N v i x := by
  obtain ⟨w,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4),spike_sum _ _ _ (by positivity) (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity))]
  unfold quarter
  push_cast
  rw [show (j:ℤ)*(4*w) = 4*(j*w:ℤ) by ring,show ((j:ℤ)+1)*(4*w) = 4*((j+1:ℤ)*w) by ring]
  simp

theorem quarter_mean (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (j : ℕ) (hj : j < 4) :
    (𝔼 x ∈ fund N, quarter N v j x) = 1/4 := by
  simp only [quarter_sum N v j hj hd,expect_sum_comm,spike_mean hv hn,sum_const,
    nsmul_eq_mul,Int.card_Ico,add_mul,one_mul,add_sub_cancel_left,Int.toNat_natCast]
  obtain ⟨w,rfl⟩ := hd
  have hw : 0 < w := by omega
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  push_cast
  field_simp

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Translating a quarter by a fixed lattice vector changes its
indicator by a vanishing amount in normalized mean absolute value. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp

variable {v : Lattice} {N : ℕ}

private theorem telescoping (F : ℤ → ℝ) {l u : ℤ} (h : l ≤ u) :
    ∑ i ∈ Ico l u, (F (i+1)-F i) = F u - F l := by
  have hs := sum_range_sub (fun i => F (l+i)) (u-l).toNat
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h),add_sub_cancel,
    Int.natCast_zero,add_zero] at hs
  refine Eq.trans ?_ hs
  symm
  refine sum_bij (fun i _ => l + (i:ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i _ j _ he
    omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨(i-l).toNat, mem_range.mpr (by omega),by omega⟩
  intro i _
  simp [add_assoc]

private theorem spike_abs (hv : Dir v) (hn : 0 < N) (i : ℤ) :
    (𝔼 x ∈ fund N, |spike N v i x|) = 1/(N:ℝ) := by
  refine Eq.trans ?_ (spike_mean hv hn i)
  exact expect_congr rfl fun x _ => abs_of_nonneg (by unfold spike; split <;> norm_num)

private theorem step_cost (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (j : ℕ) (hj : j < 4)
    (d : Lattice) :
    (𝔼 x ∈ fund N, |quarter N v j (x+d-axis v) - quarter N v j (x+d)|) ≤ 2/(N:ℝ) := by
  let u := ((j:ℤ)+1)*(N/4:ℕ)
  let l := (j:ℤ)*(N/4:ℕ)
  have hc : Cycle N (fun x => |quarter N v j (x-axis v) - quarter N v j x|) := by
    intro x i
    dsimp only
    rw [add_sub_right_comm,quarter_cycle N v j _ i,quarter_cycle N v j x i]
  rw [hc.expect_shift hn d]
  have he (x : Lattice) :
      quarter N v j (x-axis v) - quarter N v j x = spike N v u x - spike N v l x := by
    have ha : dotZ v (-axis v) = -1 := by
      simpa [dotZ,add_comm] using congrArg Neg.neg hv.dot_axis
    rw [quarter_sum N v j hj hd,quarter_sum N v j hj hd,← sum_sub_distrib,sub_eq_add_neg x]
    simp only [spike_shift,ha,sub_neg_eq_add]
    exact telescoping (fun i => spike N v i x) (l := l) (u := u)
      (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  simp only [he]
  refine (expect_le_expect (fun x _ => abs_sub (spike N v u x) (spike N v l x))).trans ?_
  rw [expect_add_distrib,spike_abs hv hn,spike_abs hv hn,← add_div,one_add_one_eq_two]

private theorem shift_cost (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (j : ℕ) (hj : j < 4)
    (k : ℕ) (d : Lattice) (hk : |dotZ v d| ≤ k) :
    (𝔼 x ∈ fund N, |quarter N v j (x+d) - quarter N v j x|) ≤ k*(2/(N:ℝ)) := by
  induction k generalizing d with
  | zero =>
    have he : dotZ v d = 0 := by rw [abs_le] at hk; omega
    have hu (x) : quarter N v j (x+d) = quarter N v j x := by
      rw [quarter,quarter,phase,dot_add,he,add_zero]
      rfl
    simp only [hu,sub_self,abs_zero,expect_const (fund_pos hn),Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    by_cases hz : dotZ v d = 0
    · have hu (x) : quarter N v j (x+d) = quarter N v j x := by
        rw [quarter,quarter,phase,dot_add,hz,add_zero]
        rfl
      simp only [hu,sub_self,abs_zero,expect_const (fund_pos hn)]
      positivity
    obtain ⟨e,he,hs⟩ : ∃ e : Lattice, |dotZ v e| ≤ k ∧
        (𝔼 x ∈ fund N, |quarter N v j (x+d) - quarter N v j (x+e)|) ≤ 2/(N:ℝ) := by
      by_cases h : 0 < dotZ v d
      · refine ⟨d-axis v,?_,?_⟩
        · have he : dotZ v (d-axis v) + 1 = dotZ v d := by
            rw [← hv.dot_axis,← dot_add,sub_add_cancel]
          rw [abs_le] at hk ⊢
          omega
        simp only [← add_sub_assoc,abs_sub_comm (quarter N v j (_+d))]
        exact step_cost hv hn hd j hj d
      refine ⟨d+axis v,?_,?_⟩
      · rw [dot_add,hv.dot_axis]
        rw [abs_le] at hk ⊢
        omega
      simpa [← add_assoc] using step_cost hv hn hd j hj (d+axis v)
    refine (expect_le_expect fun x _ => abs_sub_le (quarter N v j (x+d))
      (quarter N v j (x+e)) (quarter N v j x)).trans ?_
    rw [expect_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add hs (ih e he)

theorem quarter_slow (hv : Dir v) (j : ℕ) (hj : j < 4) (d : Lattice) :
    Tendsto (fun N => 𝔼 x ∈ fund N, |quarter N v j (x+d) - quarter N v j x|) large (𝓝 0) := by
  let k := (dotZ v d).natAbs
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_mul (k:ℝ)).mono_left large_le
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => expect_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono large_le,large_dvd (by decide : 0 < 4)]
    with N hn hd
  exact shift_cost hv hn hd j hj k d (by simp [k])

private theorem two_slow (hv : Dir v) (i j : ℕ) (hi : i < 4) (hj : j < 4) (d : Lattice) :
    let f := fun N x => quarter N v i x - quarter N v j x
    Tendsto (fun N => 𝔼 x ∈ fund N, |f N (x+d) - f N x|) large (𝓝 0) := by
  have hh := (quarter_slow hv i hi d).add (quarter_slow hv j hj d)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => expect_nonneg fun _ _ => abs_nonneg _) ?_
  intro N
  dsimp only
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [sub_sub_sub_comm]
  exact abs_sub ..

theorem sign_slow (hv : Dir v) (d : Lattice) :
    Tendsto (fun N => 𝔼 x ∈ fund N, |sign N v (x+d) - sign N v x|) large (𝓝 0) :=
  two_slow hv 0 2 (by decide) (by decide) d

theorem rampSign_slow (hv : Dir v) (d : Lattice) :
    Tendsto (fun N => 𝔼 x ∈ fund N, |rampSign N v (x+d) - rampSign N v x|) large (𝓝 0) :=
  two_slow hv 1 3 (by decide) (by decide) d

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! A lattice primitive of the slope ramp, with an adjustment of at
most one mesh unit in the slope to impose exact integer windings. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open SmoothGrid (vec)

variable {v x : Lattice} {N : ℕ}

theorem primitive_shift (hn : 0 < N) (z i : ℤ) :
    primitive N (z + N*i) = primitive N z + i*area N := by
  rw [primitive,primitive,Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ (by positivity),
    Int.cast_add]
  ring

private theorem primitive_piece (hn : 0 < N) {z : ℤ} (hz : 0 ≤ z) (hz' : z ≤ N) :
    primitive N z = ∑ i ∈ range z.toNat, (rise N i : ℝ) / N := by
  rcases hz'.lt_or_eq with h|rfl
  · rw [primitive,Int.emod_eq_of_lt hz h,Int.ediv_eq_zero_of_lt hz h]
    simp
  rw [primitive,Int.emod_self,Int.ediv_self (by positivity)]
  simp [area]

theorem primitive_step (hn : 0 < N) (z : ℤ) :
    primitive N (z+1) - primitive N z = (rise N (z % N) : ℝ) / N := by
  let m := z % (N:ℤ)
  let i := z / (N:ℤ)
  have hm : 0 ≤ m := Int.emod_nonneg _ (by positivity)
  have hm' : m < N := Int.emod_lt_of_pos _ (by positivity)
  have he : z = m + N*i := (Int.emod_add_mul_ediv ..).symm
  calc
    _ = primitive N (m+1 + N*i) - primitive N (m + N*i) := by
      rw [add_right_comm m 1,← he]
    _ = _ := by
      rw [primitive_shift hn,primitive_shift hn,add_sub_add_right_eq_sub,
        primitive_piece hn (by omega) (by omega),primitive_piece hn hm hm'.le,
        show (m+1).toNat = m.toNat+1 by omega,sum_range_succ,
        add_sub_cancel_left,Int.toNat_of_nonneg hm]

theorem trace_C (hn : 0 < N) (p : Plane) (h : ℝ) (v : Lattice) :
    Trace N (wind N p h v) (C N p h v) := by
  intro x i
  have he : dotZ v (x + N • i) = dotZ v x + (N:ℤ) * dotZ v i := by
    simp [dotZ]
    ring
  rw [C,C,he,primitive_shift hn]
  simp only [base,planeAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  simp only [nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,dotZ]
  field_simp
  ring

theorem base_error (hn : 0 < N) (p : Plane) (h : ℝ) (v : Lattice) :
    ‖base N p h v - p‖ ≤ 1/(N:ℝ) := by
  have he (b d : ℝ) : |((⌊(N:ℝ)*b+d⌋:ℝ)-d)/N-b| ≤ 1/(N:ℝ) := by
    rw [div_sub' (by positivity : (N:ℝ) ≠ 0),abs_div,Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le ((N:ℝ)*b+d),Int.lt_floor_add_one ((N:ℝ)*b+d)]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (he _ _) (he _ _)

theorem base_limit (p : Plane) (h : ℝ) (v : Lattice) :
    Tendsto (fun N => base N p h v) large (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(eventually_gt_atTop 0).filter_mono large_le,
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const he).filter_mono large_le]
    with N hn hd
  rw [dist_eq_norm]
  exact (base_error hn p h v).trans_lt hd

theorem grad_C (hv : Dir v) (hn : 0 < N) (p : Plane) (h : ℝ) (x : Lattice) :
    SmoothGrid.grad (C N p h v) x = base N p h v + (h*level N v x) • vec v := by
  have he (d : Lattice) (hd : d = ex ∨ d = ey) :
      primitive N (dotZ v (x+d)) - primitive N (dotZ v x) = level N v x * dotZ v d := by
    rw [dot_add]
    rcases hv.dot_step hd with e|e
    · simp [e]
    rw [e,Int.cast_one,mul_one]
    exact primitive_step hn _
  have hx := he ex (Or.inl rfl)
  have hy := he ey (Or.inr rfl)
  simp [dotZ,ex,ey] at hx hy
  ext <;> simp [SmoothGrid.grad,SmoothGrid.diff,C,planeAt,vec,ex,ey,dotZ] <;>
    linarith only [congrArg (h * ·) hx,congrArg (h * ·) hy]

theorem grad_near (hv : Dir v) (hn : 0 < N) (p : Plane) (h : ℝ) (x : Lattice) :
    ‖SmoothGrid.grad (C N p h v) x - p‖ ≤ 1/(N:ℝ)+|h| := by
  rw [grad_C hv hn,add_sub_right_comm]
  refine (norm_add_le ..).trans (add_le_add (base_error hn p h v) ?_)
  rw [norm_smul,hv.norm,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (level_unit hn v x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (level_unit hn v x).2

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! The rescaled tilted identity, normalized against the tilted law.
The equation is an equality of site averages even before taking a limit. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open TiltLocal

variable {N K : ℕ} {k x y v : Lattice} {u : Period N k} {w : Lattice → ℝ}

def osc (N K : ℕ) (v x : Lattice) :=
  ∑ d ∈ fund (K+1), (|sign N v (x+d) - sign N v x| +
    |rampSign N v (x+(d-axis v)) - rampSign N v x|)

def cost (N K : ℕ) (v x : Lattice) :=
  4 * |sign N v (x+ey) - sign N v x| + (12*K * osc N K v x + 33*(K:ℝ)^2/N)

theorem osc_nonneg (N K : ℕ) (v x : Lattice) : 0 ≤ osc N K v x := by
  unfold osc
  positivity

theorem osc_le {d : Lattice} (hd : d ∈ latticeBox K K) (N : ℕ) (v x : Lattice) :
    |sign N v (x+d) - sign N v x| +
    |rampSign N v (x+(d-axis v)) - rampSign N v x| ≤ osc N K v x := by
  apply single_le_sum (f := fun d => |sign N v (x+d) - sign N v x| +
    |rampSign N v (x+(d-axis v)) - rampSign N v x|) (fun _ _ => by positivity)
  rw [mem_fund]
  have := box_membership.mp hd
  omega

def cell (v : Lattice) (u : Period N k) (x : Lattice) :=
  (1 - dy u x) * v.1 - B u x * ((v.1:ℝ) + v.2)

def charge (hk : Positive k) (w : Lattice → ℝ) (v : Lattice) (a : Root N k) :=
  (N:ℝ) * (test N v (tip hk a) - test N v a.2) +
  (N:ℝ) * (Real.exp (gain hk w a) - 1) * test N v (tip hk a)

def output (hk : Positive k) (w : Lattice → ℝ) (v : Lattice) (u : Period N k) (x : Lattice) :=
  (N:ℝ) * cellWork (test N v) u x - if Rise u x then charge hk w v (u,x) else 0

variable [NeZero N]

theorem site_rise (hk : Positive k) (w : Lattice → ℝ) (F : Root N k → ℝ) :
    siteAvg N w (fun u x => if Rise u x then F (u,x) else 0) = moveAvg N hk w F := by
  unfold siteAvg moveAvg sources
  rw [sum_filter,sum_product]
  simp only [mul_sum,mul_ite_zero]

theorem output_zero (hk : Positive k) (hw : ∑ p ∈ fund N, w p = 0) (v : Lattice) :
    siteAvg N w (output hk w v) = 0 := by
  unfold output
  rw [site_sub,site_mul,site_rise hk]
  have h := tilted_test hk hw (test_cycle N v)
  have ht := congrArg ((N:ℝ) * ·) (sub_eq_iff_eq_add'.mp h)
  rw [siteAvg,moveAvg,← mul_div_assoc,← sub_div]
  apply div_eq_zero_iff.mpr
  left
  apply sub_eq_zero.mpr
  rw [ht,mul_add,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun a _ => by unfold charge; ring

end AlternatingHeight.Heat.Torus.Ramp
