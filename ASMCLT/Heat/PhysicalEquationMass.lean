module

public import ASMCLT.Heat.MassLaw

@[expose] public section

noncomputable section
/-! Removing the length cutoff in spatially averaged activity readings. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MassLaw
open Moves Edge SmoothGrid

variable {n k A : ℕ} {W : ASM n} {p : Lattice} {C c : ℝ} {g : Plane → ℝ} (L : Rule)

private theorem tail_mean (h : RunTail (sites n) W p A C c) (hk : 0 < k) :
    |(𝔼 x : Board (sites n) W, L.read n x p) - 𝔼 x : Board (sites n) W, L.read k x p| ≤
      L.top / k * (8 * budgetCost A 3 C c) := by
  have ht := L.top_pos
  rw [← expect_sub_distrib]
  refine (abs_expect_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (moment_bound h 1) (by positivity)))
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [Rule.read,Rule.read,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => ?_)
  by_cases hx : e.lo = x
  · simp only [hx,true_and,e.support_bound,ite_true,pow_one]
    split
    · rw [sub_self,abs_zero]; positivity
    · rename_i hl
      rw [sub_zero,abs_of_nonneg (L.nonneg e),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul (L.le_top e) (by exact_mod_cast le_of_not_ge hl) (by positivity) ht.le
  · simp only [hx,false_and,ite_false,sub_self,abs_zero]
    positivity

private theorem tail_sum (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) :
    ∃ D : ℝ, ∀ᶠ n in atTop, ∀ W : ASM n, ∀ k : ℕ, 0 < k →
      |L.sum n W g - L.sum k W g| ≤ D / k := by
  have hr := IsCompact_runs (U := tsupport g) hc (fun z hz => liquid_regular (hd hz))
  obtain ⟨a,C,c,_,hC,_,he⟩ := hr
  have hK : IsCompact (tsupport g) := hc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let D := |B| * L.top * (8 * budgetCost a 3 C c)
  have hD : 0 ≤ D := by
    have := L.top_pos
    have := budgetCost_nonneg a 3 hC.le c
    unfold D
    positivity
  refine ⟨D,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro W k hk
  rw [Rule.sum,Rule.sum,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) (by positivity))
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sub,abs_mul]
  by_cases hx : meshPoint n p ∈ tsupport g
  · have hb := hB _ hx
    rw [Real.norm_eq_abs] at hb
    refine (mul_le_mul (hb.trans (le_abs_self B)) (tail_mean L (hn p hx W) hk)
      (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
    unfold D
    ring
  rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,zero_mul]
  positivity

theorem Rule.sum_diagonal (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (W : ∀ n, ASM n) :
    Tendsto (fun n => L.sum n (W n) g) atTop (𝓝 (∫ z, g z * L.activity z)) := by
  obtain ⟨D,hD⟩ := tail_sum L hg hc hd
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨k,hk,hk'⟩ := ((Metric.tendsto_nhds.mp (L.integral_limit hg hc hd) _ hp).and
    (((tendsto_const_div_atTop_nhds_zero_nat D).comp
      (tendsto_add_atTop_nat 1)).eventually_lt_const hp)).exists
  have ht := L.sum_tendsto (Nat.succ_pos k) hg hc hd W
  filter_upwards [hD,Metric.tendsto_nhds.mp ht _ hp] with n hn hn'
  have hd' := hn (W n) (k+1) (Nat.succ_pos _)
  rw [← Real.dist_eq] at hd'
  change D / ((k+1:ℕ):ℝ) < ε/3 at hk'
  refine (dist_triangle _ (L.sum (k+1) (W n) g) _).trans_lt ?_
  refine lt_of_lt_of_le (add_lt_add (hd'.trans_lt hk') (lt_of_le_of_lt
    (dist_triangle _ _ _) (add_lt_add hn' hk))) ?_
  linarith

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! A bounded board weight at the bottom of a mark factors out of the
spatial pairing. The weight can depend on the whole board. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Edge Embed SmoothGrid

variable {n k : ℕ} {W : ASM n} {L : Rule} {R : Rank (Board (sites n) W)}
    {f g : Plane → ℝ} {A B D : ℝ}

def weighted (L : Rule) (k : ℕ) (g : Plane → ℝ) (H : Board (sites n) W → ℝ) :=
  (∑ p ∈ sites n, g (meshPoint n p) * 𝔼 x, H x * L.read k x p) / (n:ℝ)^2

private theorem weighted_pair (hr : HasRuns (tsupport g)) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hf : ∀ x, |f x| ≤ A) (hl : ∀ x y, |f x - f y| ≤ A * dist x y)
    (hg : ∀ x, |g x| ≤ B) (L : Rule) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ R : Rank (Board (sites n) W),
      L.Realizes R → ∀ H : Board (sites n) W → ℝ, (∀ x, |H x| ≤ D) → ∀ k : ℕ, 0 < k →
      |pair (scaledMass R) (fun e => sampled R f e * H e.lo) (sampled R g)
        - weighted L k (f*g) H| ≤ M * (1/(n:ℝ) + 1/(k:ℝ)) := by
  obtain ⟨a,C,c,_,hC,_,he⟩ := hr
  let M := B * D * (L.top * A) * (8 * budgetCost a 3 C c)
  have ht := L.top_pos
  have hc := budgetCost_nonneg a 3 hC.le c
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro W R h H hH k hk
  rw [scaledMass,h.pair_sum,weighted,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) (by positivity))
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [Pi.mul_apply,mul_comm (f _),mul_assoc,← mul_sub,abs_mul]
  by_cases hx : meshPoint n p ∈ tsupport g
  · have hs : |(𝔼 x, L.markRead (fun e => sampled R f e * H e.lo) x p) -
        f (meshPoint n p) * 𝔼 x, H x * L.read k x p| ≤
        D * (L.top*A*(1/(n:ℝ)+1/(k:ℝ))) * (8*budgetCost a 3 C c) := by
      rw [mul_expect,← expect_sub_distrib]
      refine (abs_expect_le ..).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_bound (hn p hx W) 1) (by positivity))
      rw [mul_expect]
      apply expect_le_expect
      intro x _
      have hh : L.markRead (fun e => sampled R f e * H e.lo) x p =
          H x * L.markRead (sampled R f) x p := by
        rw [Rule.markRead,Rule.markRead,mul_sum]
        refine sum_congr rfl fun e _ => ?_
        split
        · rename_i hh
          rw [hh]
          ring
        · rw [mul_zero]
      rw [hh,mul_left_comm (f _),← mul_sub,abs_mul,mul_assoc D]
      exact mul_le_mul (hH x) (h.error hn' hk ha hf hl x p) (abs_nonneg _) hd
    refine (mul_le_mul (hg _) hs (abs_nonneg _) hb).trans_eq ?_
    unfold M
    ring
  rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,zero_mul]
  positivity

private theorem weighted_limit {l : Filter ℕ} (hl : l ≤ atTop)
    {W : ∀ n, ASM n} {H : ∀ n, Board (sites n) (W n) → ℝ} {b : ℝ}
    (L : Rule) (hk : 0 < k)  (hH : ∀ᶠ n in l, ∀ x, |H n x| ≤ D)
    (hb : Tendsto (fun n => 𝔼 x, H n x) l (𝓝 b))
    (hg : Continuous g) (hc : HasCompactSupport g) (hd : tsupport g ⊆ liquid) :
    Tendsto (fun n => weighted L k g (H n)) l (𝓝 (b * ∫ z, g z * L.level k z)) := by
  have hr := IsCompact_runs (U := tsupport g) hc (fun z hz => liquid_regular (hd hz))
  obtain ⟨A,C,c,hA,_,_,h⟩ := hr.interior hc (fun z hz => (hd hz).1)
  let v := ∫ z, g z * L.level k z
  let F (n) (x : Board (sites n) (W n)) := weightedLocal (L.tile k) ((k:ℤ),(k:ℤ)) g x.val
  have hu : Tendsto (fun n => 𝔼 x, |F n x - v|) l (𝓝 0) :=
    (weightedLocal_board (L.tile k) ((k:ℤ),(k:ℤ)) hg hc hd W).mono_left hl
  have he : Tendsto (fun n => 𝔼 x, H n x * (F n x - v)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hH,(hu.const_mul D).eventually_lt_const (by simpa using hε : D*0 < ε)]
      with n hn hn'
    rw [Real.dist_eq,sub_zero]
    refine (abs_expect_le ..).trans_lt (lt_of_le_of_lt ?_ hn')
    rw [mul_expect]
    exact expect_le_expect fun x _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hn x) (abs_nonneg _)
  have hh := he.add (hb.mul_const v)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [h.filter_mono hl,(eventually_ge_atTop (k*A)).filter_mono hl] with n hn hn'
  simp only [mul_sub,expect_sub_distrib,← expect_mul,sub_add_cancel]
  simp only [F,weightedLocal,← mul_div_assoc,mul_sum,← expect_div,expect_sum_comm,weighted]
  apply congrArg (· / (n:ℝ)^2)
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : meshPoint n p ∈ tsupport g
  · have hf : Fits n (2*k) (lowerCorner p k) := by
      intro i hi
      apply Moves.subset
      apply (hn _ hp).1
      exact smaller_square ((Nat.le_div_iff_mul_le hA).mpr hn') (corner_box.mpr (box_iff.mp hi))
    rw [mul_expect]
    exact expect_congr rfl fun x _ => by rw [L.read_tile hk x hf,mul_left_comm]; rfl
  simp [image_eq_zero_of_notMem_tsupport hp]

private theorem two_limits {l : Filter ℕ} (hl : l ≤ atTop)
    {F H : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ n : ℕ in l, ∀ k : ℕ, 0 < k →
      |F n - G n k| ≤ D * (1/(n:ℝ) + 1/(k:ℝ)))
    (hg : ∀ k, 0 < k → Tendsto (fun n => G n k) l (𝓝 (H k)))
    (hh : Tendsto (fun k => H (k+1)) atTop (𝓝 a)) : Tendsto F l (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => D * (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_mul D
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/4 := by positivity
  obtain ⟨k,hk,hk'⟩ := ((Metric.tendsto_nhds.mp hh _ hp).and
    ((ht.comp (tendsto_add_atTop_nat 1)).eventually_lt_const hp)).exists
  filter_upwards [h,Metric.tendsto_nhds.mp (hg (k+1) (Nat.succ_pos _)) _ hp,
    (ht.mono_left hl).eventually_lt_const hp] with n hn hn' hD
  have he' := hn (k+1) (Nat.succ_pos _)
  rw [mul_add,← Real.dist_eq] at he'
  change D * (1/((k+1:ℕ):ℝ)) < ε/4 at hk'
  linarith only [hk,hk',hn',he',hD,dist_triangle (F n) (G n (k+1)) a,
    dist_triangle (G n (k+1)) (H (k+1)) a]

theorem Rule.weighted_law {l : Filter ℕ} {Ω : Set Plane} {W : ∀ n, ASM n}
    {R : ∀ n, Rank (Board (sites n) (W n))} {H : ∀ n, Board (sites n) (W n) → ℝ} {b : ℝ}
    (L : Rule) (hR : ∀ n, L.Realizes (R n)) (hl : l ≤ atTop) (hu : Ω ⊆ liquid)
    (hD : 0 ≤ D) (hH : ∀ᶠ n in l, ∀ x, |H n x| ≤ D)
    (hb : Tendsto (fun n => 𝔼 x, H n x) l (𝓝 b))
    (hf : Effective.Test Ω f) (hg : Effective.Test Ω g) :
    Tendsto (fun n => pair (scaledMass (R n)) (fun e => sampled (R n) f e * H n e.lo)
      (sampled (R n) g)) l (𝓝 (b * ∫ z, (f*g) z * L.activity z)) := by
  obtain ⟨A,hA,fa⟩ := test_bound hf
  obtain ⟨B,hB,gb⟩ := test_bound hg
  obtain ⟨C,hC⟩ := hf.regular
  have hr := IsCompact_runs (U := tsupport g) hg.2.1 (fun z hz => liquid_regular (hu (hg.2.2 hz)))
  obtain ⟨M,hm⟩ := weighted_pair hr (le_max_of_le_left hA) hB hD
    (fun x => (fa x).trans (le_max_left _ C)) (fun x y => by
      rw [dist_eq_norm]
      exact (hC.lip x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    gb L
  have h := hf.mul hg.1
  exact two_limits hl (G := fun n k => weighted L k (f*g) (H n))
    (((hm.filter_mono hl).and hH).mono fun n hn => hn.1 (W n) (R n) (hR n) (H n) hn.2)
    (fun _ hk => weighted_limit hl L hk hH hb h.1.continuous h.2.1 (h.2.2.trans hu))
    ((L.integral_limit h.1.continuous h.2.1 (h.2.2.trans hu)).const_mul b)

end AlternatingHeight.Heat.MassLaw
