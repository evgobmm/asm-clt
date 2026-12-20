module

public import ASMPoint.Constitutive

/-! The Poisson responses at the observation point are probes for every
weight in a shrinking liquid neighborhood. Bounded edge tests need only
be bounded along the chosen ultrafilter. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}
    {x : ℕ → Plane} {P D : ℝ → ℝ} {K : ℝ} {a : Weights}

theorem polynomial_sup (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, supBound n (K+1) ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (8*9216*(K+1)))]
    with n hn hm
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 2*(n:ℝ)^2+2 ≤ 4*(n:ℝ)^2 := by nlinarith only [one_le_pow₀ hh (n:=2)]
  unfold supBound
  apply (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ 2*(9216*(n:ℝ)^2)*(K+1))).trans
  exact (le_of_eq (by ring :
    4*(n:ℝ)^2 * (2*(9216*(n:ℝ)^2)*(K+1)) = (n:ℝ)^4 * (8*9216*(K+1)))).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring))

theorem current_modest (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (B : Background) (hp : SmoothProbe P D K) :
    Modest ω (current B (location x) P) := by
  constructor
  · obtain ⟨C,hC,hc⟩ := bounded_source hz hx B hp
    refine ⟨C^2,by positivity,?_⟩
    filter_upwards [hc.filter_mono hω] with n hn
    rw [(current_response B (location x) P n).energy,← div_le_iff₀ (by positivity),
      ← Fintype.expect_eq_sum_div_card]
    have he := pow_le_pow_left₀ (sd_pos _).le hn 2
    rw [sd_sq] at he
    exact (le_add_of_nonneg_left zero_le_one).trans he
  obtain ⟨A,C,_,hh⟩ := buffered hz hx B hp
  refine ⟨5,?_⟩
  filter_upwards [hh.filter_mono hω,(polynomial_sup hp.nonneg).filter_mono hω]
    with n hn hu e
  exact (hn.sup e).trans hu

theorem current_probe (hω : (ω : Filter ℕ) ≤ atTop) (hz : z ∈ liquid)
    (hx : Tendsto x atTop (𝓝 z)) (B : Background) (hp : SmoothProbe P D K)
    (ha : Medium.Weight z a) : Probe ω z a (current B (location x) P) := by
  refine ⟨ha,current_modest hω hz hx B hp,?_⟩
  intro b C hb
  let d : Field B := fun n e => if |b n e| ≤ C then b n e else 0
  have hd (n) (e) : |d n e| ≤ |C| := by
    unfold d
    split
    · next h => exact h.trans (le_abs_self _)
    rw [_root_.abs_zero]
    exact abs_nonneg _
  obtain ⟨A,_,he⟩ := ha.stable
  have hm := local_activity hz hx B
  have hf : FlatAt (W:=B) (location x) 0 (fun n e => a n (root e) * d n e) := by
    refine bounded_flat (B:=Real.sqrt A * |C|) hm ?_
    filter_upwards [he] with n hn e
    rw [abs_mul]
    exact mul_le_mul (hn.point _) (hd n e) (abs_nonneg _) (Real.sqrt_nonneg _)
  apply ((hf.corrector (block_inside hz hx) hm hp).mono_left hω).congr'
  filter_upwards [hb] with n hn
  simp only [d,ite_eq_left (hn _)]

end AlternatingHeight.Point.Cell
