module

public import ASMPoint.FluxSteps
public import ASMPoint.Sampling
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Simultaneous control of Taylor errors at every displacement. The
summable majorant is deterministic. Only the support and moment estimates
in the next step will depend on the law of the random medium. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Taylor

structure Regular (z : Plane) (f a b : Weights) : Prop where
  focus : Medium.Focus z f
  first : Medium.Weight z a
  second : Medium.Weight z b
  x : Tiny (fun n p => inc ex (f n) p - a n p)
  y : Tiny (fun n p => inc ey (f n) p - b n p)

variable {z : Plane} {f a b : Weights}

def rem (f a b : Weights) (t : Lattice) : Weights :=
  fun n => error (f n) (a n) (b n) t

theorem Regular.reverse (h : Regular z f a b) {t : Lattice}
    (he : Tiny (rem f a b t)) : Tiny (rem f a b (-t)) := by
  have hx := (h.first.slow (-t)).scale t.1
  have hy := (h.second.slow (-t)).scale t.2
  refine (((he.translate (-t)).neg.sub hx).sub hy).congr fun n p => ?_
  simp only [rem,error,inc,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_add_cancel_right]
  ring

theorem Regular.tiny (h : Regular z f a b) : ∀ t, Tiny (rem f a b t) := by
  have hx : Tiny (rem f a b ex) := h.x.congr fun _ _ => by simp [rem,error,ex]
  have hy : Tiny (rem f a b ey) := h.y.congr fun _ _ => by simp [rem,error,ey]
  apply walk
  · intro ε hε
    refine Eventually.of_forall fun n s => ?_
    simpa [rem,error,inc] using hε.le
  intro t ht s hs
  have hk : Tiny (rem f a b s) := by
    rcases hs with rfl|rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact h.reverse hx
    · exact h.reverse hy
  have h₁ := (h.first.slow t).scale s.1
  have h₂ := (h.second.slow t).scale s.2
  refine (((ht.add (hk.translate t)).add h₁).add h₂).congr fun n p => ?_
  simp only [rem,error,inc,Prod.fst_add,Prod.snd_add,Int.cast_add,add_assoc]
  ring

theorem cap_sticky {K : ℝ} {g a : Lattice → ℝ}
    (h : Cap (fun p => g p - a p) K) (k : Cap a K) : Cap g (2*(K+K)) := by
  simpa only [sub_add_cancel] using h.add k

theorem Regular.energy (h : Regular z f a b) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, Cap (inc ex (f n)) K ∧ Cap (inc ey (f n)) K ∧
      Cap (a n) K ∧ Cap (b n) K := by
  obtain ⟨A,hA,ha⟩ := h.first.stable
  obtain ⟨B,hB,hb⟩ := h.second.stable
  let L := A+B+1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨2*(L+L),by positivity,?_⟩
  filter_upwards [ha,hb,h.x 1 one_pos,h.y 1 one_pos] with n h₁ h₂ h₃ h₄
  have ha' := h₁.mono (show A ≤ L by unfold L; linarith only [hB])
  have hb' := h₂.mono (show B ≤ L by unfold L; linarith only [hA])
  have hc : 1 ≤ L := by unfold L; linarith only [hA,hB]
  have hd : L ≤ 2*(L+L) := by linarith only [hl]
  exact ⟨cap_sticky (h₃.mono hc) ha',cap_sticky (h₄.mono hc) hb',
    ha'.mono hd,hb'.mono hd⟩

theorem summable_span : Summable (fun t : Lattice => 1 / (span t)^4) := by
  let F (i : ℤ) : ℝ := 1 / ((i.natAbs:ℝ)+1)^2
  have h : Summable F := by
    have he := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply Summable.of_nat_of_neg <;> simpa [F] using he
  have hn : 0 ≤ F := fun _ => by unfold F; positivity
  apply Summable.of_nonneg_of_le _ _ (h.mul_of_nonneg h hn hn)
  · intro t
    positivity
  intro t
  unfold F
  rw [one_div_mul_one_div]
  have h₁ : (t.1.natAbs:ℝ)+1 ≤ span t := by
    unfold span
    exact_mod_cast (show t.1.natAbs+1 ≤ t.1.natAbs + t.2.natAbs + 1 by omega)
  have h₂ : (t.2.natAbs:ℝ)+1 ≤ span t := by
    unfold span
    exact_mod_cast (show t.2.natAbs+1 ≤ t.1.natAbs + t.2.natAbs + 1 by omega)
  rw [show span t ^ 4 = span t ^ 2 * span t ^ 2 by ring]
  gcongr

def both (f a b : Weights) (t : Lattice) (n : ℕ) (p : Lattice) :=
  (rem f a b t n p)^2 + (rem f a b (-t) n (p+t))^2

def sumAt (f a b : Weights) (n : ℕ) (t : Lattice) : ℝ :=
  (∑ p ∈ sites n, both f a b t n p) / span t ^ 6

theorem sumAt_nn (f a b : Weights) (n : ℕ) (t : Lattice) : 0 ≤ sumAt f a b n t :=
  div_nonneg (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by positivity)

theorem Regular.each (h : Regular z f a b) (t : Lattice) :
    Tendsto (fun n => sumAt f a b n t) atTop (𝓝 0) := by
  have single {g : Weights} (hg : Tiny g) :
      Tendsto (fun n => ∑ p ∈ sites n, g n p ^ 2) atTop (𝓝 0) := by
    simpa only [sq] using hg.vanish (s:=sites) (g:=g) one_pos
      ((hg 1 one_pos).mono fun n hn => hn (sites n))
  have h₁ := single (h.tiny t)
  have h₂ := single ((h.tiny (-t)).translate t)
  simpa only [sumAt,both,sum_add_distrib,add_zero,zero_div] using
    (h₁.add h₂).div_const (span t ^ 6)

theorem Regular.major (h : Regular z f a b) :
    ∃ D : ℝ, ∀ᶠ n in atTop, ∀ t, ‖sumAt f a b n t‖ ≤ D * (1 / span t ^ 4) := by
  obtain ⟨K,hK,hk⟩ := h.energy
  refine ⟨20*K,?_⟩
  filter_upwards [hk] with n hn t
  have hc := cap_error hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hK.le
  have h₁ := hc t (sites n)
  have h₂ := (hc (-t)).translate t (sites n)
  rw [span_neg] at h₂
  rw [Real.norm_eq_abs,abs_of_nonneg (sumAt_nn ..),sumAt]
  simp only [both,sum_add_distrib,rem]
  apply (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by positivity : 0 ≤ span t ^ 6)).trans_eq
  have hp := span_pos t
  field_simp
  ring

def envelope (f a b : Weights) : Weights := fun n p =>
  ∑ t ∈ Sweep.square 0 n, both f a b t n p / span t ^ 6

theorem envelope_nn (f a b : Weights) (n : ℕ) (p : Lattice) :
    0 ≤ envelope f a b n p :=
  sum_nonneg fun _ _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)

theorem Regular.total (h : Regular z f a b) :
    Tendsto (fun n => ∑ p ∈ sites n, envelope f a b n p) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := h.major
  have hs := summable_span.mul_left D
  have hh := tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ)) hs h.each hD
  simp only [tsum_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => envelope_nn ..) _ hh
  filter_upwards [hD] with n hn
  unfold envelope
  rw [sum_comm]
  simp only [← sum_div]
  exact (hs.of_norm_bounded hn).sum_le_tsum _ (fun _ _ => sumAt_nn ..)

end Taylor
end AlternatingHeight.Point.Cell
