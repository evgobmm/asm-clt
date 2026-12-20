module

public import ASMPoint.Assembly

/-! Square-sum estimates for finite selections of lattice sites. No extension of a field across the boundary of its domain is required. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green

abbrev Weights := ℕ → Lattice → ℝ

def Cap (f : Lattice → ℝ) (a : ℝ) : Prop :=
  ∀ s : Finset Lattice, (∑ p ∈ s, (f p)^2) ≤ a

def Tiny (f : Weights) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, Cap (f n) ε

def Stable (f : Weights) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ n in atTop, Cap (f n) B

variable {a b : ℝ} {f g : Lattice → ℝ} {u v : Weights}
    {n : ℕ} {p q : Lattice}

theorem Cap.mono (h : Cap f a) (hh : a ≤ b) : Cap f b := fun s => (h s).trans hh

theorem Cap.le (h : Cap f a) (hg : ∀ p, |g p| ≤ |f p|) : Cap g a := fun s =>
  (sum_le_sum fun p _ => by
    rw [← sq_abs,← sq_abs (f p)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg p) 2).trans (h s)

theorem Cap.point (h : Cap f a) (p : Lattice) : |f p| ≤ Real.sqrt a := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simpa using h {p})

theorem Cap.translate (h : Cap f a) (t : Lattice) : Cap (fun p => f (p+t)) a := fun s =>
  translated_sum (T := s.image (·+t)) (fun _ hp => mem_image_of_mem _ hp) (h _)

theorem Cap.add (h : Cap f a) (k : Cap g b) : Cap (fun p => f p + g p) (2*(a+b)) := by
  intro s
  apply (sum_le_sum fun p _ => show (f p + g p)^2 ≤ 2*((f p)^2+(g p)^2) by
    nlinarith only [sq_nonneg (f p - g p)]).trans
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (h s) (k s)) (by norm_num)

theorem Cap.scale (h : Cap f a) (t : ℝ) : Cap (fun p => t*f p) (t^2*a) := by
  intro s
  simp only [mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h s) (sq_nonneg _)

theorem compact_cap {r : ℕ} (hc : CompactAt f p r)
    (he : (∑ t ∈ Sweep.square p r, (f t)^2) ≤ a) : Cap f a := by
  intro s
  rw [← sum_subset (inter_subset_left (s₂:=Sweep.square p r) (s₁:=s)) (by
    intro q hq hh
    have ho : q ∉ Sweep.square p r := fun hq' => hh (mem_inter.mpr ⟨hq,hq'⟩)
    rw [hc q (lt_of_not_ge (mt radius.mpr ho)),zero_pow (by decide : 2 ≠ 0)])]
  exact restricted inter_subset_right he

theorem tiny_of_bound {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Cap (u n) (a n)) : Tiny u := by
  intro ε he
  filter_upwards [h,ha.eventually_le_const he] with n hn hh
  exact hn.mono hh

theorem Tiny.congr (h : Tiny u) (he : ∀ n p, u n p = v n p) : Tiny v :=
  (show u = v from funext fun n => funext (he n)) ▸ h

theorem Tiny.of_le (h : Tiny u) (he : ∀ᶠ n in atTop, ∀ p, |v n p| ≤ |u n p|) : Tiny v :=
  fun ε hε => ((h ε hε).and he).mono fun _ hn => hn.1.le hn.2

theorem Tiny.translate (h : Tiny u) (t : Lattice) : Tiny (fun n p => u n (p+t)) :=
  fun ε hε => (h ε hε).mono fun _ hn => hn.translate t

theorem Tiny.add (h : Tiny u) (k : Tiny v) : Tiny (fun n p => u n p + v n p) := by
  intro ε he
  filter_upwards [h (ε/4) (by positivity),k (ε/4) (by positivity)] with n hn hk
  exact (hn.add hk).mono (by linarith only)

theorem Tiny.neg (h : Tiny u) : Tiny (fun n p => -u n p) :=
  h.of_le (Eventually.of_forall fun _ _ => le_of_eq (abs_neg _))

theorem Tiny.sub (h : Tiny u) (k : Tiny v) : Tiny (fun n p => u n p - v n p) :=
  (h.add k.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem Tiny.scale (h : Tiny u) (c : ℝ) : Tiny (fun n p => c*u n p) := by
  intro ε he
  have hp : 0 < c^2+1 := by positivity
  filter_upwards [h (ε/(c^2+1)) (by positivity)] with n hn
  exact (hn.scale c).mono ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ ε/(c^2+1))).trans_eq (mul_div_cancel₀ _ hp.ne'))

theorem Tiny.stable (h : Tiny u) : Stable u := ⟨1,one_pos,h 1 one_pos⟩

theorem Stable.add (h : Stable u) (k : Stable v) : Stable (fun n p => u n p+v n p) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨_,show 0 < 2*(a+b) by positivity,(h.and k).mono fun _ hn => hn.1.add hn.2⟩

theorem Tiny.vanish (h : Tiny u) {s : ℕ → Finset Lattice} {g : Weights}
    {B : ℝ} (hb : 0 < B)
    (k : ∀ᶠ n in atTop, (∑ p ∈ s n, (g n p)^2) ≤ B) :
    Tendsto (fun n => ∑ p ∈ s n, u n p * g n p) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε^2/(2*B)) (by positivity),k] with n hn hk
  rw [Real.dist_eq,sub_zero]
  apply lt_of_not_ge
  intro hf
  apply not_lt.mpr (pow_le_pow_left₀ he.le hf 2)
  rw [sq_abs]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans_lt
  apply (mul_le_mul (hn (s n)) hk (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_lt
  field_simp
  norm_num

end Green
end AlternatingHeight.Point
