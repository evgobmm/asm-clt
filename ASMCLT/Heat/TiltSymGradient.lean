module

public import ASMCLT.Heat.TiltCut
public import ASMCLT.Heat.TiltRampTestDefs

@[expose] public section

noncomputable section
/-! The current and the mean length are continuous functions of the
slope, since the first moments converge uniformly in the interior. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed Moves

variable {F : ℕ → Lattice → ℝ} {p : Plane} {ε σ : ℝ} {v : Lattice}

def statistic (F : ℕ → Lattice → ℝ) (p : Plane) :=
  limUnder atTop (fun K => level K F p)

theorem CostBound.limit (hf : CostBound F) (hp : p ∈ openSquare) :
    Tendsto (fun K => level K F p) atTop (𝓝 (statistic F p)) := by
  let d := min 1 (depth p/2)
  have h := Tension.depth_iff.mpr hp
  have hd : 0 < d := lt_min one_pos (half_pos h)
  have ha : 2*d ≤ depth p := by unfold d; linarith [min_le_right (1:ℝ) (depth p/2)]
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hf.cauchy hd (min_le_left ..) (half_pos he))
  refine ⟨K,?_⟩
  intro i hi j hj
  rw [Real.dist_eq]
  rcases le_total i j with hij|hij
  · rw [abs_sub_comm]
    exact (hK i hi j hij p ha).trans_lt (half_lt_self he)
  exact (hK j hj i hij p ha).trans_lt (half_lt_self he)

theorem CostBound.uniform (hf : CostBound F) (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ p : Plane, 2*σ ≤ depth p → |level K F p - statistic F p| ≤ ε := by
  filter_upwards [hf.cauchy hs hs' he] with K hK
  intro p hp
  rw [abs_sub_comm]
  have ht := hf.limit (Tension.depth_iff.mp ((by positivity : 0 < 2*σ).trans_le hp))
  exact le_of_tendsto ((ht.sub_const _).abs)
    ((eventually_ge_atTop K).mono fun M hm => hK M hm p hp)

theorem CostBound.near (hf : CostBound F) (hp : p ∈ openSquare) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ K in atTop, ∀ s : Plane, ‖s-p‖ ≤ r →
      |level K F s - statistic F p| ≤ ε := by
  let d := min 1 (depth p/4)
  have h := Tension.depth_iff.mpr hp
  have hd : 0 < d := lt_min one_pos (by positivity)
  have ha : 2*d < depth p := by unfold d; linarith [min_le_right (1:ℝ) (depth p/4)]
  have ht := hf.uniform hd (min_le_left ..) (by positivity : 0 < ε/4)
  obtain ⟨K,hK⟩ := ht.exists
  have hc : ContinuousAt (level K F) p := localLimit_continuousAt _ hp.1 hp.2
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((Tension.continuous_depth.continuousAt.eventually
      (lt_mem_nhds ha)).and (hc.eventually (ball_mem_nhds _ (by positivity : 0 < ε/4))))
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [ht] with M hM
  intro s hs'
  obtain ⟨hd',hd''⟩ := hs (show s ∈ ball p r from
    mem_ball.mpr (by rw [dist_eq_norm]; exact hs'.trans_lt (half_lt_self hr)))
  have hh : |level K F s - level K F p| ≤ ε/4 := by
    rw [← Real.dist_eq]
    exact (mem_ball.mp hd'').le
  have hx := hM s hd'.le
  have hy := hK s hd'.le
  have hz := hK p ha.le
  rw [abs_le] at hh hx hy hz ⊢
  constructor <;> linarith

theorem CostBound.continuous (hf : CostBound F) (hp : p ∈ openSquare) :
    ContinuousAt (statistic F) p := by
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨r,hr,ht⟩ := hf.near hp (half_pos he)
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp
    (Tension.continuous_depth.continuousAt.eventually (lt_mem_nhds (Tension.depth_iff.mpr hp)))
  refine ⟨min d r,lt_min hd hr,?_⟩
  intro s hs'
  have hm := hs (mem_ball.mpr (lt_min_iff.mp hs').1)
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto ((hf.limit (Tension.depth_iff.mp hm)).sub_const _).abs
  rw [dist_eq_norm] at hs'
  exact ht.mono fun _ hk => hk s (lt_min_iff.mp hs').2.le

theorem length_cost : CostBound (fun l _ => (l:ℝ)) :=
  fun l _ _ _ => (Nat.abs_cast l).le

theorem dot_cost (hv : Ramp.Dir v) : CostBound (fun _ d => (dotZ v d : ℝ)) := by
  intro l d hd hl
  have hx : 0 ≤ (d.1:ℝ) := by exact_mod_cast (show 0 ≤ d.1 from hd.1)
  have hy : 0 ≤ (d.2:ℝ) := by exact_mod_cast (show 0 ≤ d.2 from hd.2)
  rcases hv with rfl|rfl|rfl <;>
    simp only [dotZ,ex,ey,Prod.fst_add,Prod.snd_add] <;> push_cast <;>
    rw [abs_le] <;> constructor <;> linarith

def intensity := statistic (fun l _ => (l:ℝ))

theorem intensity_eq {z : Plane} (hz : SmoothGrid.Regular z) (hp : AlternatingHeight.grad candidate z = p) :
    intensity p = (Side.rule .id).activity z :=
  tendsto_nhds_unique (length_cost.limit (hp ▸ hz.2.2)) (lengthTile_tendsto hz hp)

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Directional currents are the projections of one continuous
vector field on the open slope square. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed Moves

variable {p : Plane} {v : Lattice} {r : ℕ}

theorem local_sample_slope (hp : p ∈ openSquare) :
    ∃ k : ℕ → Lattice, (∀ n, Nonempty (Period (n+1) (k n))) ∧
      Tendsto (fun n => (((k n).1:ℝ)/((n+1:ℕ):ℝ),((k n).2:ℝ)/((n+1:ℕ):ℝ))) atTop (𝓝 p) ∧
      ∀ (r : ℕ) (F : Tile r → ℝ),
      Tendsto (fun n : ℕ => torus F (n+1) (k n)) atTop (𝓝 (localLimit F p.1 p.2)) := by
  choose k hk hv using fun n => winding_exists (Nat.succ_pos n)
    (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2)
  obtain ⟨σ,hs,ha,hb⟩ := interior_margin hp.1 hp.2
  refine ⟨k,hk,Metric.tendsto_nhds.mpr ?_,fun r F => Metric.tendsto_nhds.mpr ?_⟩
  · intro ε he
    have ht : Tendsto (fun n : ℕ => ε * ((n+1:ℕ):ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop he
    filter_upwards [ht.eventually (eventually_gt_atTop 2)] with n hn
    have hm := lt_of_mul_lt_mul_right ((hv n).trans_lt hn) (by positivity)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    unfold slopeError at hm
    exact max_lt (by linarith [abs_nonneg (((k n).2:ℝ)/((n+1:ℕ):ℝ)-p.2)])
      (by linarith [abs_nonneg (((k n).1:ℝ)/((n+1:ℕ):ℝ)-p.1)])
  intro ε he
  obtain ⟨δ,hδ,l,h⟩ := torus_localLimit F hs (half_pos he)
  have ht : Tendsto (fun n : ℕ => δ * ((n+1:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hδ
  filter_upwards [eventually_ge_atTop l,ht.eventually (eventually_ge_atTop 2)] with n hn hδ'
  have := hk n
  rw [Real.dist_eq]
  exact (h (k := k n) (by omega) ha hb
    (le_of_mul_le_mul_right ((hv n).trans hδ') (by positivity))).trans_lt (half_lt_self he)

theorem local_sample (hp : p ∈ openSquare) :
    ∃ k : ℕ → Lattice, ∀ (r : ℕ) (F : Tile r → ℝ),
      Tendsto (fun n : ℕ => torus F (n+1) (k n)) atTop (𝓝 (localLimit F p.1 p.2)) := by
  obtain ⟨k,_,_,h⟩ := local_sample_slope hp
  exact ⟨k,h⟩

theorem local_add (hp : p ∈ openSquare) {F G H : Tile r → ℝ}
    (h : ∀ x, F x = G x + H x) :
    localLimit F p.1 p.2 = localLimit G p.1 p.2 + localLimit H p.1 p.2 := by
  obtain ⟨k,hk⟩ := local_sample hp
  apply tendsto_nhds_unique (hk _ F)
  apply ((hk _ G).add (hk _ H)).congr
  intro n
  simp only [torus,← expect_add_distrib]
  exact expect_congr rfl fun u _ => (h _).symm

def component (v : Lattice) (p : Plane) :=
  (1 - localLimit dyTile p.1 p.2) * v.1 -
    localLimit frontTile p.1 p.2 * ((v.1:ℝ) + v.2) -
    statistic (fun _ d => (dotZ v d : ℝ)) p

theorem component_limit (hv : Ramp.Dir v) (hp : p ∈ openSquare) :
    Tendsto (fun K => Ramp.J K v p) atTop (𝓝 (component v p)) :=
  tendsto_const_nhds.sub ((dot_cost hv).limit hp)

theorem component_continuous (hv : Ramp.Dir v) (hp : p ∈ openSquare) :
    ContinuousAt (component v) p := by
  have h₁ := localLimit_continuousAt dyTile hp.1 hp.2
  have h₂ := localLimit_continuousAt frontTile hp.1 hp.2
  exact (((continuousAt_const.sub h₁).mul continuousAt_const).sub
    (h₂.mul continuousAt_const)).sub ((dot_cost hv).continuous hp)

private theorem diag (hp : p ∈ openSquare) :
    component (ex+ey) p = component ex p + component ey p := by
  apply tendsto_nhds_unique (component_limit (Or.inr (Or.inr rfl)) hp)
  apply ((component_limit (Or.inl rfl) hp).add
    (component_limit (Or.inr (Or.inl rfl)) hp)).congr
  intro K
  let F (v : Lattice) := moveTile K (fun _ d => (dotZ v d : ℝ))
  have h : ∀ x, F (ex+ey) x = F ex x + F ey x := by
    intro x
    simp only [F,moveTile]
    split
    · simp [dotZ,ex,ey]
    · simp
  have eq := local_add hp h
  unfold F at eq
  simp only [Ramp.J,eq,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

def flux (p : Plane) : Plane := (component ex p, component ey p)

theorem flux_continuous : ContinuousOn flux openSquare := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  exact ((component_continuous (.inl rfl) hp).prodMk_nhds
    (component_continuous (.inr (.inl rfl)) hp))

theorem flux_dir (hv : Ramp.Dir v) (hp : p ∈ openSquare) :
    (flux p).1 * v.1 + (flux p).2 * v.2 = component v p := by
  rcases hv with rfl|rfl|rfl
  · simp [flux,ex]
  · simp [flux,ey]
  · rw [diag hp]; simp [flux,ex,ey]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The local law at an arbitrary fixed offset of the observation window
for a bias produced by a smooth imposed profile. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed TiltLocal

variable {a c L B : ℝ} {q : ℕ} {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} [∀ i, NeZero (N i)] {k : ι → Lattice}
    [∀ i, Nonempty (Period (N i) (k i))]
    {C g w : ι → Lattice → ℝ} {t : ι → Lattice → Plane →L[ℝ] ℝ}

theorem profile_local (hN : Tendsto N l large) (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (hp : ∀ i, Profile (N i) (k i) (C i) (t i) a c L)
    (hg : ∀ i x, g i x = (N i:ℝ) * field (t i) x) (hw : ∀ i x, |w i x| ≤ B)
    (hcy : ∀ i, Cycle (N i) (w i))
    (hslow : ∀ d : Lattice, Tendsto (fun i => 𝔼 x ∈ fund (N i), |w i (x+d) - w i x|) l (𝓝 0))
    (z : Lattice) (F : Tile q → ℝ) :
    Tendsto (fun i => siteAvg (N i) (k := k i) (g i) (fun u x =>
      w i x * (F (sample q (Period.shift (x-z) u)) -
        localLimit F (SmoothGrid.grad (C i) x).1 (SmoothGrid.grad (C i) x).2))) l (𝓝 0) := by
  have hsum (i) : ∑ x ∈ fund (N i), g i x = 0 := by
    simp only [hg,← mul_sum,field_sum (hp i).cycle (hp i).rounded,mul_zero]
  have hbound (i x) (_ : x ∈ fund (N i)) : |g i x| ≤ max (2*L) B := by
    rw [hg,abs_mul,Nat.abs_cast]
    exact ((mul_le_mul_of_nonneg_left (field_bound (hp i) x)
      (Nat.cast_nonneg _)).trans_eq (mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne (N i)) : (N i:ℝ) ≠ 0))).trans
        (le_max_left _ _)
  have hd := local_law N k g w (hN.mono_right large_le) ha hL.le
    (by positivity : 0 ≤ max (2*L) B) hp hsum hbound
    (fun i x => (hw i x).trans (le_max_right _ _)) hcy hslow
    (fun _ => profile_slope hN ha hc hL hp hg) F
  obtain ⟨D,hD,hF⟩ := tile_bounded F
  have hmove : Tendsto (fun i => siteAvg (N i) (k := k i) (g i) (fun u x =>
      w i x * (F (sample q (Period.shift x u)) -
        F (sample q (Period.shift (-z) (Period.shift x u)))))) l (𝓝 0) := by
    have hlim := (hslow (-z)).const_mul D
    rw [mul_zero] at hlim
    apply squeeze_zero_norm (fun i => ?_) hlim
    rw [Real.norm_eq_abs]
    exact translated _ (hcy i) hD.le hF _ le_rfl
  have he := hd.sub hmove
  rw [sub_zero] at he
  apply he.congr
  intro i
  rw [← site_sub]
  congr 1
  funext u x
  rw [shift_add,sub_eq_add_neg x z]
  ring

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! A fixed tile test on either constant-slope quarter of the ramp
converges to one quarter of its local reading at that slope. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Embed TiltLocal

variable {ι : Type*} {l : Filter ι} {a c L h : ℝ} {q : ℕ} {v : Lattice} {p : Plane}
    {X : ι → Ensemble a c L}

theorem quarter_local (hX : Tendsto X l Ensemble.law) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 < L) (hv : Dir v) (j : ℕ) (hj : j < 4) (z : Lattice) (F : Tile q → ℝ) :
    Tendsto (fun i => siteAvg (X i).n (k := (X i).k) (X i).g
      (fun u x => quarter (X i).n v j x * F (sample q (Period.shift (x-z) u))) -
        𝔼 x ∈ fund (X i).n, quarter (X i).n v j x * target F (X i).C x) l (𝓝 0) := by
  have hn : Tendsto (fun i => (X i).n) l large := Ensemble.size.comp hX
  have hb (i x) : |quarter (X i).n v j x| ≤ 1 := by
    rcases quarter_bit (X i).n v j x with hx|hx <;> simp [hx]
  have ht := profile_local (k := fun i => (X i).k) (C := fun i => (X i).C)
    (t := fun i => (X i).t) (g := fun i => (X i).g) (w := fun i => quarter (X i).n v j)
    hn ha hc hL (fun i => (X i).profile) (fun _ _ => rfl) hb
    (fun i => quarter_cycle (X i).n v j) (fun d => (quarter_slow hv j hj d).comp hn) z F
  simp only [mul_sub,site_sub,site_free] at ht
  exact ht

private theorem plateau (hX : Tendsto X l Ensemble.law) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 < L) (hv : Dir v) (j : ℕ) (hj : j < 4) (z : Lattice) (F : Tile q → ℝ)
    {P : ι → Plane} (hP : Tendsto P l (𝓝 p)) (hp : p ∈ openSquare)
    (hg : ∀ i x, quarter (X i).n v j x = 1 → SmoothGrid.grad (X i).C x = P i) :
    Tendsto (fun i => siteAvg (X i).n (k := (X i).k) (X i).g
      (fun u x => quarter (X i).n v j x * F (sample q (Period.shift (x-z) u))))
      l (𝓝 (localLimit F p.1 p.2 / 4)) := by
  have hn : Tendsto (fun i => (X i).n) l large := Ensemble.size.comp hX
  have hlim : Tendsto (fun i => localLimit F (P i).1 (P i).2 / 4)
      l (𝓝 (localLimit F p.1 p.2 / 4)) :=
    ((localLimit_continuousAt F hp.1 hp.2).tendsto.comp hP).div_const 4
  have hl := (quarter_local hX ha hc hL hv j hj z F).add hlim
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [hn.eventually (large_dvd (by decide : 0 < 4))] with i hi
  have he : (𝔼 x ∈ fund (X i).n, quarter (X i).n v j x * target F (X i).C x) =
      localLimit F (P i).1 (P i).2 / 4 := by
    calc
      _ = 𝔼 x ∈ fund (X i).n, quarter (X i).n v j x * localLimit F (P i).1 (P i).2 := by
        apply expect_congr rfl
        intro x _
        rcases quarter_bit (X i).n v j x with hx|hx
        · simp [hx]
        rw [target,hg i x hx]
      _ = _ := by
        rw [← expect_mul,quarter_mean hv (NeZero.pos _) hi j hj]
        ring
  rw [he,sub_add_cancel]

theorem sign_local (hX : Tendsto X l Ensemble.law) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 < L) (hv : Dir v) (hp : p ∈ openSquare) (hq : p+h • SmoothGrid.vec v ∈ openSquare)
    (hh : ∀ i, (X i).C = C (X i).n p h v) (z : Lattice) (F : Tile q → ℝ) :
    Tendsto (fun i => siteAvg (X i).n (k := (X i).k) (X i).g
      (fun u x => sign (X i).n v x * F (sample q (Period.shift (x-z) u))))
      l (𝓝 ((localLimit F p.1 p.2 - localLimit F (p+h • SmoothGrid.vec v).1 (p+h • SmoothGrid.vec v).2) / 4)) := by
  have hn : Tendsto (fun i => (X i).n) l large := Ensemble.size.comp hX
  have hb : Tendsto (fun i => base (X i).n p h v) l (𝓝 p) := (base_limit p h v).comp hn
  have h₀ := plateau hX ha hc hL hv 0 (by decide) z F hb hp (by
    intro i x hx
    rw [hh,grad_C hv (NeZero.pos _) p h x,level_zero hx,mul_zero,zero_smul,add_zero])
  have h₂ := plateau hX ha hc hL hv 2 (by decide) z F (hb.add_const (h • SmoothGrid.vec v)) hq (by
    intro i x hx
    rw [hh,grad_C hv (NeZero.pos _) p h x,level_one hx,mul_one])
  simp only [sign,sub_mul,site_sub,sub_div]
  exact h₀.sub h₂

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Reflections of anchored periodic heights, with their transformed
winding numbers and mean slopes. -/

open ASM.Paper.Surface
open scoped Classical

namespace AlternatingHeight.Heat.Reflection

variable (R : Reflection) {N : ℕ} {k j : Lattice}

def slope (R : Reflection) (p : Plane) : Plane :=
  match R with
  | .id => p
  | .row => (p.1,1-p.2)
  | .col => (1-p.1,p.2)
  | .half => (1-p.1,1-p.2)
  | .transpose => p.swap
  | .anti => (1-p.2,1-p.1)

def winding (R : Reflection) (N : ℕ) (k : Lattice) : Lattice :=
  match R with
  | .id => k
  | .row => (k.1,N-k.2)
  | .col => (N-k.1,k.2)
  | .half => (N-k.1,N-k.2)
  | .transpose => k.swap
  | .anti => (N-k.2,N-k.1)

theorem slope_mem {p : Plane} (hp : p ∈ openSquare) : R.slope p ∈ openSquare := by
  cases R <;> simp only [slope,openSquare,Set.mem_prod,Set.mem_Ioo,Prod.fst_swap,
    Prod.snd_swap] at * <;> constructor <;> constructor <;> linarith

theorem slope_error (hn : 0 < N) (k : Lattice) (p : Plane) :
    Embed.slopeError N (R.winding N k) (R.slope p).1 (R.slope p).2 =
      Embed.slopeError N k p.1 p.2 := by
  have h (x : ℤ) (a : ℝ) : |(((N:ℤ)-x:ℤ):ℝ)/N - (1-a)| = |(x:ℝ)/N - a| := by
    rw [Int.cast_sub,Int.cast_natCast,sub_div,div_self (by positivity : (N:ℝ) ≠ 0),
      sub_sub_sub_cancel_left,abs_sub_comm]
  cases R <;> simp only [Embed.slopeError,slope,winding,Prod.fst_swap,Prod.snd_swap,h,add_comm]

theorem winding_invol (N : ℕ) (k : Lattice) : R.winding N (R.winding N k) = k := by
  cases R <;> simp [winding]

theorem vec_wind (N : ℕ) (p q : Lattice) : R.vec (p + N • q) = R.vec p + N • R.vec q := by
  cases R <;> ext <;> simp [vec] <;> ring

def actPeriod (u : Period N k) : Period N (R.winding N k) where
  H p := R.height 0 (R.vec p) (u.H (R.vec p))
  zero := by cases R <;> simp [height,vec,u.zero] <;> exact u.zero
  valid p _ q _ := by
    have h := u.valid (R.vec p) trivial (R.vec q) trivial
    have h' := u.valid (R.vec q) trivial (R.vec p) trivial
    cases R <;> simp only [height,vec,distanceCost,Prod.fst_swap,Prod.snd_swap,
      Prod.fst_neg,Prod.snd_neg,Nat.cast_zero] at h h' ⊢ <;> omega
  wind p q := by
    rw [R.vec_wind,u.wind]
    cases R <;> simp [height,vec,dotZ,winding] <;> ring

def transport (u : Period N k) (h : R.winding N k = j) : Period N j :=
  h ▸ R.actPeriod u

private theorem transport_read (u : Period N k) (h : R.winding N k = j) (p : Lattice) :
    (R.transport u h).H p = R.height 0 (R.vec p) (u.H (R.vec p)) := by
  subst j
  rfl

def periods (N : ℕ) (k : Lattice) : Period N k ≃ Period N (R.winding N k) where
  toFun := R.actPeriod
  invFun u := R.transport u (R.winding_invol N k)
  left_inv u := by
    ext p
    rw [transport_read]
    cases R <;> simp [actPeriod,height,vec]
    ring
  right_inv u := by
    ext p
    change R.height 0 (R.vec p) ((R.transport u _).H (R.vec p)) = _
    rw [transport_read]
    cases R <;> simp [height,vec]
    ring

end AlternatingHeight.Heat.Reflection

end

noncomputable section
/-! Counting every retained edge from its lower endpoint makes the
expected reading invariant even under an order-reversing reflection. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Reflection
open Moves Contour Edge Embed

variable (R : Reflection) {n K : ℕ} {S : Finset Lattice} {W : ASM n} {p : Lattice}

private theorem read_total (L : MassLaw.Rule) (K : ℕ) (p : Lattice) :
    (∑ x : Board S W, L.read K x p) =
      ∑ e : Edge (Board S W), if p ∈ e.support ∧ #e.support ≤ K then L.val e else 0 := by
  simp only [MassLaw.Rule.read,through,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single e.lo]
  · by_cases h : p ∈ e.support <;> simp [h]
  · intro x _ hx
    simp [Ne.symm hx]
  simp

theorem side_val (e : Edge (Board S W)) :
    (Side.rule R).val e = (Side.rule .id).val (R.edge S W e) := by
  have hf := Board.admits_iff_flat (R := R) (ρ := R.allowed) (fun _ _ => Iff.rfl) e
  have hi : Board.Admits id.allowed (R.edge S W e).lo (R.edge S W e).hi ↔
      FlatRule (R.edge S W e) := by
    obtain ⟨_,_,_,h⟩ := (R.edge S W e).chain.straight
    rw [h.admits,h.flat_iff]
    rfl
  simp only [Side.rule,MassLaw.Rule.val,zero_mul,zero_add,hf,hi]

theorem read_reflect (S : Finset Lattice) (W : ASM n) (K : ℕ) (p : Lattice) :
    (𝔼 x : Board S W, (Side.rule R).read K x p) =
      𝔼 y : Board (R.free n S) (R.asm W), (Side.rule .id).read K y (R.site n p) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.card_congr (R.board S W),read_total,read_total]
  congr 1
  apply Fintype.sum_equiv (R.edge S W)
  intro e
  have hv : (R.edge S W e).support = R.free n e.support := by
    obtain ⟨a,d,l,h⟩ := e.chain.straight
    rw [support_eq (R.edge_straight h),support_eq h,R.segment_eq]
  have hc : #(R.free n e.support) = #e.support := card_image_of_injective _ (R.site_inj n)
  simp only [hv,hc,site_free,R.side_val e]

private theorem flat_transpose : transpose.allowed = id.allowed := by
  funext d
  apply propext
  simp only [allowed,dir,neg,vec,Bool.false_eq_true,ite_false,Prod.ext_iff,
    Prod.fst_swap,Prod.snd_swap,Prod.fst_neg,Prod.snd_neg,ex,ey]
  omega

theorem transpose_rule : Side.rule .transpose = Side.rule .id := by
  unfold Side.rule
  rw [flat_transpose]

end AlternatingHeight.Heat.Reflection

end

noncomputable section
/-! Reflect a periodic sample after resampling its interior. The reflected
square has a shifted lower corner, but the same law of uniform fillings. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Reflection
open Moves Contour Embed SmoothGrid

variable (R : Reflection) {n N r K : ℕ} {a p k : Lattice}

def origin (n r : ℕ) (a : Lattice) := R.site n a - R.site r 0

theorem site_origin (n r : ℕ) (a p : Lattice) :
    R.site n (a+p) = R.origin n r a + R.site r p := by
  have ht := R.site_add r 0 p
  rw [zero_add] at ht
  rw [origin,R.site_add,ht,← add_assoc,sub_add_cancel]

theorem site_center (n K : ℕ) (a : Lattice) :
    R.site n (a+((K:ℤ),(K:ℤ))) = R.origin n (2*K) a + ((K:ℤ),(K:ℤ)) := by
  rw [site_origin R n (2*K)]
  congr 1
  cases R <;> ext <;> simp [site,rev] <;> ring

theorem free_region (n r : ℕ) (a : Lattice) :
    R.free n (region r a) = region r (R.origin n r a) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨R.site r i,R.site_sites.mpr hi,(R.site_origin ..).symm⟩
  intro hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  refine mem_image.mpr ⟨a+R.site r i,add_mem_region.mpr (R.site_sites.mpr hi),?_⟩
  rw [R.site_origin n r,R.site_site]

theorem origin_fits (hf : Fits n r a) : Fits n r (R.origin n r a) := by
  intro p hp
  have hh := R.site_box.mpr (hf _ (R.site_box.mpr hp))
  rwa [R.site_origin n r,R.site_site] at hh

theorem sample_origin (u : Period N k) (r : ℕ) :
    restrict r (R.origin (size r) r (Embed.corner r)) (R.asm (Embed.board (sample r u))) =
      sample r (R.actPeriod (Period.shift (R.site r 0) u)) := by
  have ht (p) (hp : p ∈ Moves.box r) :
      table (R.asm (Embed.board (sample r u))) (R.origin (size r) r (Embed.corner r)+p) =
        R.height (size r) (Embed.corner r + R.site r p) (base r + u.H (R.site r p)) := by
    have h := R.site_box.mpr hp
    have e := R.table_asm (Embed.board (sample r u)) (Moves.subset (inside h))
    rw [site_origin _ _ r,site_site,board_read _ h,sample_read _ h] at e
    exact e
  have hz := ht 0 (box_iff.mpr (box_origin ..))
  rw [add_zero] at hz
  apply ASM.Paper.Surface.Patch.ext_val
  intro p hp
  have hm := box_iff.mpr hp
  rw [restrict_read _ _ hm,ht _ hm,hz,sample_read _ hm]
  have ha := R.site_add r 0 p
  rw [zero_add] at ha
  simp only [actPeriod,Period.shift_H,← ha]
  cases R <;> simp [height,site,vec,rev] <;> ring

def filled (L : MassLaw.Rule) (K : ℕ) (T : Tile (2*K)) :=
  𝔼 x : Fill T, L.tile K (trace x).val

theorem filled_eq (L : MassLaw.Rule) (W : ASM n) (hf : Fits n (2*K) a) :
    (𝔼 x : Board (region (2*K) a) W, L.read K x (a+((K:ℤ),(K:ℤ)))) =
      filled L K (restrict (2*K) a W) := by
  rw [filled,Embed.uniform _ (fun C => L.tile K C.val),← hf.uniform W (fun C => L.tile K C.val)]
  refine expect_congr rfl fun x _ => ?_
  have h : lowerCorner (a+((K:ℤ),(K:ℤ))) K = a := by ext <;> simp [lowerCorner]
  rw [L.read_patch _ (by rwa [h]) (by rw [h]),h]
  rfl

theorem sample_filled (u : Period N k) (K : ℕ) :
    filled (Side.rule R) K (sample (2*K) u) =
      filled (Side.rule .id) K (sample (2*K)
        (R.actPeriod (Period.shift (R.site (2*K) 0) u))) := by
  have hf : Fits (size (2*K)) (2*K) (Embed.corner (2*K)) :=
    fun _ h => Moves.subset (inside h)
  have h := R.read_reflect (region (2*K) (Embed.corner (2*K))) (Embed.board (sample (2*K) u)) K
    (Embed.corner (2*K)+((K:ℤ),(K:ℤ)))
  rw [filled_eq _ _ hf,restrict_board,free_region,site_center,
    filled_eq _ _ (origin_fits R hf),sample_origin] at h
  exact h

end AlternatingHeight.Heat.Reflection

end

noncomputable section
/-! Identification of all reflected physical activity fields with a
single continuous intensity on the open square of slopes. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat
open Embed

namespace Reflection
variable (R : Reflection) {N K : ℕ} {p : Plane}

theorem torus_side [NeZero N] (k : Lattice) (h : 2*K ≤ N) :
    torus ((Side.rule R).tile K) N k =
      torus ((Side.rule .id).tile K) N (R.winding N k) := by
  rw [torus,torus,← sample_uniform h,← sample_uniform h]
  refine Fintype.expect_equiv
    ((Period.translate (R.site (2*K) 0)).trans (R.periods N k)) _ _ fun u => ?_
  exact R.sample_filled u K

theorem local_side (hp : p ∈ openSquare) (K : ℕ) :
    localLimit ((Side.rule R).tile K) p.1 p.2 =
      localLimit ((Side.rule .id).tile K) (R.slope p).1 (R.slope p).2 := by
  obtain ⟨σ,hs,ha,hb⟩ := interior_margin hp.1 hp.2
  obtain ⟨τ,ht,ha',hb'⟩ := interior_margin (R.slope_mem hp).1 (R.slope_mem hp).2
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,hd,i,hi⟩ := torus_localLimit ((Side.rule R).tile K) hs (half_pos he)
  obtain ⟨η,hη,j,hj⟩ := torus_localLimit ((Side.rule .id).tile K) ht (half_pos he)
  have hu : Tendsto (fun n : ℕ => min δ η * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (lt_min hd hη)
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (max (max i j) (2*K))).and
    (hu.eventually (eventually_ge_atTop 2))).exists
  have hn₀ : 0 < n := by omega
  obtain ⟨k,hk,he'⟩ := winding_exists hn₀
    (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2)
  let : NeZero n := ⟨hn₀.ne'⟩
  have : Nonempty (Period n (R.winding n k)) := hk.map (R.periods n k)
  have h : slopeError n k p.1 p.2 ≤ min δ η :=
    le_of_mul_le_mul_right (he'.trans hn') (by positivity : (0:ℝ)<n)
  have h₁ := hi (N := n) (k := k) (by omega) ha hb (h.trans (min_le_left ..))
  have h₂ := hj (N := n) (k := R.winding n k) (by omega) ha' hb'
    ((R.slope_error hn₀ k p).trans_le (h.trans (min_le_right ..)))
  rw [R.torus_side k (by omega),abs_sub_comm] at h₁
  exact (abs_sub_le ..).trans ((add_le_add h₁ h₂).trans_eq (by rw [zero_add,add_halves]))

end Reflection

namespace Torus

variable {p z : Plane}

theorem local_intensity (R : Reflection) (hp : p ∈ openSquare) :
    Tendsto (fun K => localLimit ((Side.rule R).tile K) p.1 p.2) atTop
      (𝓝 (intensity (R.slope p))) := by
  apply (length_cost.limit (R.slope_mem hp)).congr
  intro K
  exact (localLimit_lengthTile (R.slope_mem hp) K).trans (R.local_side hp K).symm

theorem intensity_swap (hp : p ∈ openSquare) : intensity (p.2,p.1) = intensity p := by
  have h := local_intensity .transpose hp
  rw [Reflection.transpose_rule] at h
  exact tendsto_nhds_unique h (local_intensity .id hp)

theorem side_activity (R : Reflection) (hz : SmoothGrid.Regular z) :
    (Side.rule R).activity z = intensity (R.slope (AlternatingHeight.grad candidate z)) :=
  tendsto_nhds_unique ((Side.rule R).level_tendsto hz) (local_intensity R hz.2.2)

end Torus
end AlternatingHeight.Heat

end

noncomputable section
/-! The transformation of the physical coordinate and that of the
slope flip opposite axes. Transposition acts identically on both. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Resolvent
open ASM.Paper.Calibration Set Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Reflection

variable {z : Plane}

private theorem quarter_value (hz : quarterLiquid z) : quarterValue z = candidate z := by
  obtain ⟨b,_,_,_,he,hu⟩ := candidate_first z hz
  obtain ⟨hb,hx,hy⟩ := (unique_stationary_point hz).exists.choose_spec
  rw [quarterValue,dite_eq_left hz,criticalValue,hu _ hb hx hy,he]

private theorem quarter_swap (x y : ℝ) : quarterValue (x,y) = quarterValue (y,x) := by
  by_cases h : quarterLiquid (y,x)
  · have hv := (liquid_spec h).1
    have hx := quarterLiquid_swap h
    change quarterValue (Prod.swap (y,x)) = _
    rw [quarter_value hx,quarter_value h,candidate_at_parameter hx,candidate_at_parameter h,
      candidate_swap_liquid h]
    exact reflect_phase _ _ (abs_lt.mpr ⟨hv.2.1,hv.2.2⟩)
  have h' : ¬ quarterLiquid (x,y) := fun e => h (quarterLiquid_swap e)
  rw [quarterValue,quarterValue,dite_eq_right h',dite_eq_right h]

theorem candidate_swap (z : Plane) : candidate z.swap = candidate z := by
  simp only [candidate,Prod.fst_swap,Prod.snd_swap]
  conv_lhs => rw [quarter_swap]
  ring

theorem grad_swap (hz : SmoothGrid.Regular z) :
    grad candidate z.swap = (grad candidate z).swap := by
  have hd : HasFDerivAt Prod.swap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) z.swap :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have he : candidate ∘ Prod.swap = candidate := funext candidate_swap
  have hg := hz.2.1.hasFDerivAt.comp z.swap hd
  rw [he] at hg
  simp only [grad,hg.fderiv]
  rfl

theorem regular_swap (hz : SmoothGrid.Regular z) : SmoothGrid.Regular z.swap := by
  refine ⟨⟨hz.1.2,hz.1.1⟩,?_,?_⟩
  · have he : candidate ∘ Prod.swap = candidate := funext candidate_swap
    rw [← he]
    exact hz.2.1.comp z.swap (differentiableAt_snd.prodMk differentiableAt_fst)
  rw [grad_swap hz]
  exact ⟨hz.2.2.2,hz.2.2.1⟩

theorem grad_flip (v : Bool) (hz : SmoothGrid.Regular z) :
    grad candidate (flipPoint v z) = flipPoint (!v) (grad candidate z) := by
  have he : candidate =ᶠ[𝓝 (flipPoint v z)] mirrorHeight v candidate := by
    filter_upwards [square_nhds (flip_open v hz.1)] with p hp
    have hx : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.1,hp.2.1⟩
    have hy : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.2,hp.2.2⟩
    cases v
    · change candidate (p.1,p.2) = p.2 - candidate (1-p.1,p.2)
      rw [candidate_extension.2.2.2.1 _ hx _ hy,sub_sub_cancel]
    change candidate (p.1,p.2) = p.1 - candidate (p.1,1-p.2)
    rw [candidate_extension.2.2.2.2 _ hx _ hy,sub_sub_cancel]
  have hg := mirror_gradient v (p := flipPoint v z) (f := candidate)
    (by rw [flip_involution]; exact hz.2.1)
  rw [flip_involution] at hg
  change gradientOf candidate _ = flipPoint _ (gradientOf candidate _)
  rw [← hg]
  simp only [gradientOf,he.fderiv_eq]

theorem regular_flip (v : Bool) (hz : SmoothGrid.Regular z) :
    SmoothGrid.Regular (flipPoint v z) :=
  LiquidRegular.regular_mirror v (flip_open v hz.1) (by rw [flip_involution]; exact hz)

def place (R : Reflection) (z : Plane) : Plane :=
  match R with
  | .id => z
  | .row => flipPoint false z
  | .col => flipPoint true z
  | .half => flipPoint true (flipPoint false z)
  | .transpose => z.swap
  | .anti => flipPoint true (flipPoint false z.swap)

theorem grad_place (R : Reflection) (hz : SmoothGrid.Regular z) :
    grad candidate (R.place z) = R.slope (grad candidate z) := by
  cases R
  · rfl
  · exact grad_flip true hz
  · exact grad_flip false hz
  · rw [place,grad_flip _ (regular_flip false hz),grad_flip _ hz]
    rfl
  · exact grad_swap hz
  rw [place,grad_flip _ (regular_flip false (regular_swap hz)),grad_flip _ (regular_swap hz),
    grad_swap hz]
  rfl

theorem regular_place (R : Reflection) (hz : SmoothGrid.Regular z) :
    SmoothGrid.Regular (R.place z) := by
  cases R
  · exact hz
  · exact regular_flip true hz
  · exact regular_flip false hz
  · exact regular_flip true (regular_flip false hz)
  · exact regular_swap hz
  exact regular_flip true (regular_flip false (regular_swap hz))

end AlternatingHeight.Heat.Reflection
