module

public import ASMPoint.Slow

/-! Bounds on translations from the two forward differences. The square
sum for a displacement grows at most quadratically with its path length. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

namespace Taylor

variable {f g a b : Lattice → ℝ} {V W K : ℝ} {t : Lattice}

def span (t : Lattice) : ℝ := ↑(t.1.natAbs + t.2.natAbs + 1 : ℕ)

theorem span_pos (t : Lattice) : 0 < span t := by
  unfold span
  positivity

theorem span_neg (t : Lattice) : span (-t) = span t := by simp [span]

theorem span_first (t : Lattice) : |(t.1:ℝ)| ≤ span t := by
  rw [span,← Int.cast_abs,← Nat.cast_natAbs]
  exact Nat.cast_le.mpr (by omega)

theorem span_second (t : Lattice) : |(t.2:ℝ)| ≤ span t := by
  rw [span,← Int.cast_abs,← Nat.cast_natAbs]
  exact Nat.cast_le.mpr (by omega)

theorem journey {P : Lattice → Prop} (h : P 0)
    (k : ∀ p, P p → ∀ q, UnitDir q → span (p+q) = span p + 1 → P (p+q)) :
    ∀ p, P p := by
  have step (p q : Lattice)
      (e : (p+q).1.natAbs + (p+q).2.natAbs = p.1.natAbs + p.2.natAbs + 1) :
      span (p+q) = span p + 1 := by
    rw [span,span,e,Nat.cast_add,Nat.cast_one]
  have ha (i : ℤ) : P (i,0) := by
    induction i using Int.induction_on with
    | zero => exact h
    | succ i ih =>
      simpa [ex] using k _ ih ex (.inl rfl)
        (step _ _ (by simp only [ex,Prod.fst_add,Prod.snd_add]; omega))
    | pred i ih =>
      simpa [ex,sub_eq_add_neg] using k _ ih (-ex) (.inr (.inr (.inl rfl)))
        (step _ _ (by simp only [ex,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]; omega))
  rintro ⟨i,j⟩
  induction j using Int.induction_on with
  | zero => exact ha i
  | succ j ih =>
    simpa [ey] using k _ ih ey (.inr (.inl rfl))
      (step _ _ (by simp only [ey,Prod.fst_add,Prod.snd_add]; omega))
  | pred j ih =>
    simpa [ey,sub_eq_add_neg] using k _ ih (-ey) (.inr (.inr (.inr rfl)))
      (step _ _ (by simp only [ey,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]; omega))

theorem cap_triangle (h : Cap f (V^2*K)) (k : Cap g (W^2*K))
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hk : 0 ≤ K) :
    Cap (fun p => f p + g p) ((V+W)^2*K) := by
  intro s
  have hh : (∑ p ∈ s, f p * g p) ≤ V*W*K := by
    apply (le_abs_self _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (sum_mul_sq_le_sq_mul_sq s f g).trans
      ((mul_le_mul (h s) (k s) (sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)).trans_eq (by ring))
  simp only [add_sq, mul_assoc (2:ℝ), sum_add_distrib, ← mul_sum]
  linarith only [h s,k s,hh]

theorem cap_neg (h : Cap f K) : Cap (fun p => - f p) K :=
  h.le (fun _ => le_of_eq (abs_neg _))

theorem cap_back (h : Cap (inc t f) K) : Cap (inc (-t) f) K := by
  have he : inc (-t) f = fun p => -inc t f (p+ -t) := by
    ext p
    simp [inc]
  rw [he]
  exact cap_neg (h.translate _)

theorem cap_move (hx : Cap (inc ex f) K) (hy : Cap (inc ey f) K) (hk : 0 ≤ K) :
    ∀ t, Cap (inc t f) (span t ^ 2 * K) := by
  apply journey
  · intro S
    simpa [inc,span] using hk
  intro p hp q hq he
  have h : Cap (inc q f) K := by
    rcases hq with rfl|rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact cap_back hx
    · exact cap_back hy
  have hu : Cap (fun x => inc q f (x+p)) ((1:ℝ)^2*K) := by simpa using h.translate p
  have eq : inc (p+q) f = fun x => inc p f x + inc q f (x+p) := by
    ext x
    simp only [inc,add_assoc]
    ring
  rw [he,eq]
  exact cap_triangle hp hu (span_pos _).le zero_le_one hk

def error (f a b : Lattice → ℝ) (t p : Lattice) :=
  inc t f p - a p * t.1 - b p * t.2

theorem cap_error (hx : Cap (inc ex f) K) (hy : Cap (inc ey f) K)
    (ha : Cap a K) (hb : Cap b K) (hk : 0 ≤ K) (t : Lattice) :
    Cap (error f a b t) (span t ^ 2 * (10*K)) := by
  have h₁ := (ha.scale (t.1 : ℝ)).mono (mul_le_mul_of_nonneg_right
    (show (t.1:ℝ)^2 ≤ span t ^ 2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (span_first t) 2) hk)
  have h₂ := (hb.scale (t.2 : ℝ)).mono (mul_le_mul_of_nonneg_right
    (show (t.2:ℝ)^2 ≤ span t ^ 2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (span_second t) 2) hk)
  have h := ((cap_move hx hy hk t).add (cap_neg h₁)).add (cap_neg h₂)
  have he : error f a b t =
      fun x => inc t f x + -((t.1:ℝ)*a x) + -((t.2:ℝ)*b x) := by
    ext x
    unfold error
    ring
  rw [he]
  exact h.mono (le_of_eq (by ring))

theorem cap_sites {n : ℕ} (hx : Cap (inc ex f) K) (hy : Cap (inc ey f) K) (hk : 0 ≤ K)
    (hs : ∀ p, f p ≠ 0 → p ∈ sites n) :
    (∑ p ∈ sites n, f p ^ 2) ≤ ((n:ℝ)+1)^2*K := by
  have hh := cap_move hx hy hk (n,0) (sites n)
  have equ (p) (hp : p ∈ sites n) : f p ^ 2 = inc (n,0) f p ^ 2 := by
    have he : f (p + ((n,0) : Lattice)) = 0 := by
      by_contra hn
      have hh := Moves.interior.mp (hs _ hn)
      have h₁ := Moves.interior.mp hp
      simp only [Prod.fst_add] at hh
      omega
    rw [inc,he,zero_sub,neg_sq]
  rw [sum_congr rfl equ]
  simpa only [span,Int.natAbs_natCast,Int.natAbs_zero,add_zero,
    Nat.cast_add,Nat.cast_one] using hh

end Taylor
end AlternatingHeight.Point.Cell
