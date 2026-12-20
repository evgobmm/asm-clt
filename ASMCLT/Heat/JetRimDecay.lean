module

public import ASMCLT.Heat.JetPhysicalOnto

@[expose] public section

noncomputable section
/-! Boundary estimates uniform in the period, from the current identity.
An outgoing flat pair has probability in the Fréchet interval for its
marginals. A rise uses an incoming flat pair and no outgoing flat pair. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus
open Moves (ex ey)

variable {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]

theorem rise_front :
    riseRate N k ≤ frontRate N k ∧ riseRate N k ≤ 1-frontRate N k := by
  have hr : (#(sources N k) : ℝ) =
      ∑ u : Period N k, ∑ x ∈ fund N, if Rise u x then (1:ℝ) else 0 := by
    rw [sources,← sum_boole]
    exact sum_product ..
  rw [riseRate,hr,frontRate]
  constructor
  · apply div_le_div_of_nonneg_right _ (size_pos ..).le
    apply sum_le_sum
    intro u _
    have he := sum_flux (NeZero.pos N) u
    rw [sum_sub_distrib, sub_eq_zero] at he
    rw [he]
    refine sum_le_sum fun x _ => ?_
    unfold A Rise
    split_ifs <;> norm_num
    tauto
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ (size_pos ..),one_mul,← sum_add_distrib]
  have h (u : Period N k) (x : Lattice) :
      (if Rise u x then (1:ℝ) else 0) + B u x ≤ 1 := by
    unfold B Rise
    split_ifs <;> norm_num
    tauto
  simp only [← sum_add_distrib]
  apply (sum_le_sum fun u _ => sum_le_sum fun x _ => h u x).trans_eq
  simp [size,card_fund]

theorem front_range :
    1 - (k.1:ℝ)/N - (k.2:ℝ)/N ≤ frontRate N k ∧
    frontRate N k ≤ 1 - (k.1:ℝ)/N ∧ frontRate N k ≤ 1 - (k.2:ℝ)/N := by
  let D (u : Period N k) (x : Lattice) := (u.H (x+ex):ℝ) - u.H x
  have hd (u : Period N k) : (∑ x ∈ fund N, D u x) = (N:ℝ)^2 * ((k.1:ℝ)/N) := by
    have he (x : Lattice) : D u x = offset u (x+ex) - offset u x + (k.1:ℝ)/N := by
      simp [D,offset,plane,ex]
      ring
    simp only [he,sum_add_distrib,sum_sub_distrib,(offset_cycle (NeZero.pos N) u).sum_shift
      (NeZero.pos N) ex,sub_self,zero_add,sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow]
  have h (u : Period N k) (x : Lattice) :
      1 - D u x - dy u x ≤ B u x ∧ B u x ≤ 1 - D u x ∧ B u x ≤ 1 - dy u x := by
    have := steps u x
    unfold B Front dy D
    split <;> refine ⟨?_,?_,?_⟩ <;> norm_cast <;> omega
  rw [frontRate,le_div_iff₀ (size_pos ..),div_le_iff₀ (size_pos ..),div_le_iff₀ (size_pos ..)]
  refine ⟨le_trans ?_ (sum_le_sum fun u _ => sum_le_sum fun x _ => (h u x).1),
    (sum_le_sum fun u _ => sum_le_sum fun x _ => (h u x).2.1).trans ?_,
    (sum_le_sum fun u _ => sum_le_sum fun x _ => (h u x).2.2).trans ?_⟩
  all_goals
    simp only [sum_sub_distrib,hd,dy_sum (NeZero.pos N),sum_const,card_univ,nsmul_eq_mul,
      card_fund,Nat.cast_pow,size]
    exact le_of_eq (by ring)

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! A quadratic estimate for displacement gives a linear estimate at
mixed corners of the slope square. This uses only one-sided truncation. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed

def scale (p : Plane) := min (min (1-p.1) (1-p.2)) (p.1+p.2)

private theorem gap_le {x y P b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hb : b ≤ P) (hb' : b ≤ 1-P)
    (h : 1-x-y ≤ P) (hu : P ≤ 1-x) (hv : P ≤ 1-y) :
    b ≤ scale (x,y) ∧
    b - ((x+y-1)*P + (1-x)*(1-y)) ≤ scale (x,y)^2 := by
  simp only [scale,le_min_iff]
  refine ⟨⟨⟨hb.trans hu,hb.trans hv⟩,by linarith⟩,?_⟩
  have hc : 0 ≤ 2-x-y := by linarith
  rcases min_choice (min (1-x) (1-y)) (x+y) with ht|ht
  · rw [ht]
    rcases min_choice (1-x) (1-y) with he|he <;> rw [he]
    · linarith only [hb,mul_le_mul_of_nonneg_left hu hc]
    · linarith only [hb,mul_le_mul_of_nonneg_left hv hc]
  rw [ht]
  linarith only [hb',mul_le_mul_of_nonneg_left h (add_nonneg hx hy),mul_nonneg hx hy]

private theorem cut_bound {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
    (K : ℕ) {p : Plane} (hp : p ∈ openSquare)
    (he : p = ((k.1:ℝ)/N,(k.2:ℝ)/N)) :
    0 ≤ torus (lengthTile K) N k ∧
    torus (lengthTile K) N k ≤ scale p + scale p^2 / min p.1 p.2 := by
  subst p
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hp
  have hk : Positive k := by
    have hh : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    rw [lt_div_iff₀ hh,zero_mul] at hx hy
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have hb : torus (lengthTile K) N k ≤ activity N hk := by
    rw [lengthTile,torus_cut hk,activity]
    apply div_le_div_of_nonneg_right _ (size_pos ..).le
    refine sum_le_sum fun a _ => ?_
    unfold cut
    split <;> simp
  constructor
  · rw [lengthTile,torus_cut hk]
    refine div_nonneg (sum_nonneg fun a _ => ?_) (size_pos ..).le
    unfold cut
    split <;> simp
  have hr := rise_front (N := N) (k := k)
  obtain ⟨hl,hu,hv⟩ := front_range (N := N) (k := k)
  obtain ⟨hs,hd⟩ := gap_le hx.le hy.le hx'.le hy'.le hr.1 hr.2 hl hu hv
  have ht := rank_identity (N := N) hk
  obtain ⟨ha,hb'⟩ := move_nonneg (N := N) hk
  have hz : 0 ≤ activity N hk := div_nonneg (by positivity) (size_pos ..).le
  apply hb.trans
  rw [activity_eq,add_assoc]
  refine add_le_add hs ?_
  rw [le_div_iff₀ (lt_min hx hy),mul_comm]
  have hn := div_nonneg hz (sq_nonneg (N:ℝ))
  linarith only [ht,hd,hn,mul_le_mul_of_nonneg_right
    (min_le_left ((k.1:ℝ)/N) ((k.2:ℝ)/N)) ha,
    mul_le_mul_of_nonneg_right (min_le_right ((k.1:ℝ)/N) ((k.2:ℝ)/N)) hb']

theorem intensity_bounds {p : Plane} (hp : p ∈ openSquare) :
    0 ≤ intensity p ∧ intensity p ≤ scale p + scale p^2 / min p.1 p.2 := by
  obtain ⟨k,hk,ht,hl⟩ := local_sample_slope hp
  let f (q : Plane) := scale q + scale q^2 / min q.1 q.2
  have hc : ContinuousAt f p := by
    have : min p.1 p.2 ≠ 0 := (lt_min hp.1.1 hp.2.1).ne'
    unfold f scale
    fun_prop
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have h (K : ℕ) : level K (fun l _ => (l:ℝ)) p ∈ Set.Icc 0 (f p) := by
    have ha := (hl _ (lengthTile K))
    have he := (ht.eventually (ho.mem_nhds hp)).mono (fun n hn => by
      have := hk n
      exact cut_bound (N := n+1) (k := k n) K hn rfl)
    exact ⟨ge_of_tendsto ha (he.mono fun _ hh => hh.1),
      le_of_tendsto_of_tendsto ha (hc.tendsto.comp ht) (he.mono fun _ hh => hh.2)⟩
  exact isClosed_Icc.mem_of_tendsto (length_cost.limit hp) (Eventually.of_forall h)

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Two elementary bounds at the rim. The upper bound on a regular
angular arc is local. The displacement bound is uniform in the two
slopes and still applies if one of them has no limit at the contact. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial

local notation "a₀" => ASM.Paper.alpha

theorem filling_small {t : ℝ} (ht : |t| < 2*a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : Plane in 𝓝 (0,t), 0 < z.1 →
      filling z.1 z.2 ≤ C*z.1 := by
  let D := dB (fun p : Plane => filling p.1 p.2)
  let C := |D (0,t)| + 1
  have h : D (0,t) < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  have hd : ContinuousAt D (0,t) := (analyticAt_dB (analytic_filling (p := (0,t)) ht)).continuousAt
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (hd.eventually (gt_mem_nhds h))
  refine ⟨C,by unfold C; positivity,?_⟩
  have hv : ∀ᶠ z : Plane in 𝓝 (0,t), |z.2| < 2*a₀ :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds ht)
  filter_upwards [Metric.ball_mem_nhds (0,t) hr,hv] with z hz hv' hb
  obtain ⟨b,hb',e⟩ := exists_hasDerivAt_eq_slope (fun b => filling b z.2)
    (fun b => D (b,z.2)) hb
    (fun s _ => (filling_dB hv' s).continuousAt.continuousWithinAt)
    (fun s _ => (filling_dB hv' s).differentiableAt.hasDerivAt)
  rw [filling_zero,sub_zero,sub_zero] at e
  have hm : (b,z.2) ∈ Metric.ball (0,t) r := by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hz ⊢
    exact ⟨by rw [abs_of_pos hb'.1]; exact hb'.2.trans (by simpa [abs_of_pos hb] using hz.1),hz.2⟩
  exact (div_le_iff₀ hb).mp (e.symm.trans_le (le_of_lt (hh hm)))

theorem flat_small {p : Plane} {b C c : ℝ} (hp : p ∈ openSquare) (hb : 0 < b)
    (hc : 0 < c) (h : c*b ≤ depth p) (ht : Torus.scale p ≤ C*b) :
    Torus.intensity p ≤ (C + C^2/c)*b := by
  have hd : c*b ≤ min p.1 p.2 :=
    h.trans (min_le_min (min_le_left ..) (min_le_left ..))
  have hs : 0 ≤ Torus.scale p :=
    le_min (le_min (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le))
      (add_nonneg hp.1.1.le hp.2.1.le)
  apply (Torus.intensity_bounds hp).2.trans
  rw [add_mul]
  refine add_le_add ht ((div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hs ht 2)
    (mul_pos hc hb) hd).trans_eq ?_)
  field_simp

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Sparse flat slopes near (1,1). The rank identity controls both
the rise count and the total displacement, even before taking limits.
All truncations at length at least one retain enough singletons. -/

open ASM.Paper ASM.Paper.Surface Finset Set
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus
open Embed Moves

variable {N K : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)] {r : ℝ}

theorem torus_dy : torus dyTile N k = (k.2:ℝ)/N := by
  rw [torus,← Period.stationary (0-(1,1) : Lattice)]
  simp only [dyTile_sample,dy,zero_add,Period.zero,Int.cast_zero,sub_zero]
  rw [← Period.mean,Period.mean_eq]
  simp [dotZ,ey]

private theorem movement_bounds {x y b P a c : ℝ} (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-x ∈ Ioo r (2*r)) (hy : 1-y ∈ Ioo r (2*r))
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ≤ P) (hP : P ≤ 1-x)
    (he : (x+y-1)*P + (1-x)*(1-y) ≤ b-(x*a+y*c)) :
    r/4 ≤ b-(a+c) ∧ a+c ≤ 16*r^2 := by
  have h1 : 0 ≤ x+y-1 := by linarith [hx.2,hy.2]
  have h2 : 0 ≤ 2-x-y := by linarith [hx.1,hy.1]
  have h3 : 2-x-y ≤ 4*r := by linarith [hx.2,hy.2]
  have hm : (a+c)/2 + r^2 ≤ (2-x-y)*b := by
    linarith only [mul_le_mul_of_nonneg_left hb h1,
      mul_le_mul hx.1.le hy.1.le hr.le (hr.le.trans hx.1.le),he,
      mul_le_mul_of_nonneg_right (show 1/2 ≤ x by linarith [hx.2]) ha,
      mul_le_mul_of_nonneg_right (show 1/2 ≤ y by linarith [hy.2]) hc]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2-x-y by linarith [hx.1,hy.1])
    linarith only [hm,mul_le_mul_of_nonneg_right (show 2-x-y ≤ 1/2 by linarith) (add_nonneg ha hc),
      mul_le_mul_of_nonneg_right h3 hr.le]
  have hm' : (2-x-y)*b ≤ 4*r*(2*r) := by
    apply (mul_le_mul_of_nonneg_left (hb.trans (hP.trans hx.2.le)) h2).trans
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith only [hm,hm',sq_nonneg r]

private theorem sparse_rates (hk : Positive k) (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-(k.1:ℝ)/N ∈ Ioo r (2*r)) (hy : 1-(k.2:ℝ)/N ∈ Ioo r (2*r)) :
    r/4 ≤ riseRate N k - (totalMove N hk Prod.fst + totalMove N hk Prod.snd) ∧
    totalMove N hk Prod.fst + totalMove N hk Prod.snd ≤ 16*r^2 := by
  obtain ⟨ha,hb⟩ := move_nonneg (N := N) hk
  apply movement_bounds hr hs hx hy ha hb rise_front.1 front_range.2.1
  rw [← rank_identity hk]
  exact sub_le_self _ (div_nonneg (div_nonneg (by positivity) (size_pos ..).le) (sq_nonneg _))

private theorem retain (hk : Positive k) (hK : 1 ≤ K) :
    riseRate N k - (totalMove N hk Prod.fst + totalMove N hk Prod.snd) ≤
      torus (lengthTile K) N k := by
  rw [lengthTile,torus_cut hk,riseRate,totalMove,totalMove,← add_div,← sub_div]
  apply div_le_div_of_nonneg_right _ (size_pos ..).le
  rw [← sum_add_distrib]
  have he : (#(sources N k):ℝ) = ∑ _ ∈ sources N k, (1:ℝ) := by simp
  rw [he,← sum_sub_distrib]
  refine sum_le_sum fun a ha => ?_
  have hm := move_length hk a ha
  have hl : 1 ≤ (length hk a:ℝ) := by
    have hd := (tip_span hk (mem_sources.mp ha).2).le
    rw [hm]
    exact le_add_of_nonneg_right (by exact_mod_cast (show (0:ℤ) ≤ (tip hk a - a.2).2
      from sub_nonneg.mpr hd.2)) |>.trans' (le_add_of_nonneg_right (by exact_mod_cast
        (show (0:ℤ) ≤ (tip hk a - a.2).1 from sub_nonneg.mpr hd.1)))
  unfold cut
  split
  · linarith
  next h =>
    have : 2 ≤ (length hk a:ℝ) := by exact_mod_cast (show 2 ≤ length hk a by omega)
    linarith

private theorem move_difference (hk : Positive k) (K : ℕ) :
    |torus (moveTile K (fun _ d => (dotZ ex d : ℝ))) N k -
      torus (moveTile K (fun _ d => (dotZ ey d : ℝ))) N k| ≤
    totalMove N hk Prod.fst + totalMove N hk Prod.snd := by
  rw [torus_cut hk,torus_cut hk,totalMove,totalMove,← sub_div,← add_div,abs_div,
    abs_of_pos (size_pos ..),← sum_sub_distrib,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (size_pos ..).le
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  have hd := (tip_span hk (mem_sources.mp ha).2).le
  have hx : 0 ≤ ((tip hk a - a.2).1:ℝ) := by exact_mod_cast sub_nonneg.mpr hd.1
  have hy : 0 ≤ ((tip hk a - a.2).2:ℝ) := by exact_mod_cast sub_nonneg.mpr hd.2
  simp only [cut,dotZ,ex,ey,one_mul,zero_mul,zero_add,add_zero]
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem sparse_cut (hK : 1 ≤ K) (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-(k.1:ℝ)/N ∈ Ioo r (2*r)) (hy : 1-(k.2:ℝ)/N ∈ Ioo r (2*r)) :
    r/4 ≤ torus (lengthTile K) N k ∧
    |torus (moveTile K (fun _ d => (dotZ ex d : ℝ))) N k -
      torus (moveTile K (fun _ d => (dotZ ey d : ℝ))) N k| ≤ 16*r^2 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hx' : (0:ℝ) < (k.1:ℝ)/N := by linarith [hx.2]
  have hy' : (0:ℝ) < (k.2:ℝ)/N := by linarith [hy.2]
  rw [lt_div_iff₀ hn,zero_mul] at hx' hy'
  have hk : Positive k := ⟨by exact_mod_cast hx',by exact_mod_cast hy'⟩
  obtain ⟨ha,hb⟩ := sparse_rates hk hr hs hx hy
  exact ⟨ha.trans (retain hk hK),(move_difference hk K).trans hb⟩

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Bounds in the open box of sparse slopes, after taking both the
thermodynamic limit and the limit in the length cutoff. -/

open ASM.Paper ASM.Paper.Surface Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Torus
open Embed Moves

variable {p : Plane} {r : ℝ}

theorem sparse_open (_hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-p.1 ∈ Ioo r (2*r)) (hy : 1-p.2 ∈ Ioo r (2*r)) :
    p ∈ openSquare := by
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem sparse_upper (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-p.1 ∈ Ioo r (2*r)) (hy : 1-p.2 ∈ Ioo r (2*r)) :
    intensity p ≤ 3*r := by
  have hp := sparse_open hr hs hx hy
  have hd : 1/2 ≤ min p.1 p.2 := le_min (by linarith [hx.2]) (by linarith [hy.2])
  have h1 : 0 ≤ scale p := le_min
    (le_min (hr.le.trans hx.1.le) (hr.le.trans hy.1.le)) (add_nonneg hp.1.1.le hp.2.1.le)
  have h2 : scale p ≤ 2*r := (min_le_of_left_le (min_le_left _ _)).trans hx.2.le
  have h3 : scale p^2 / min p.1 p.2 ≤ r := by
    rw [div_le_iff₀ (by linarith : 0 < min p.1 p.2)]
    nlinarith [mul_le_mul_of_nonneg_left hd hr.le]
  linarith [(intensity_bounds hp).2]

private theorem local_dy (hp : p ∈ openSquare) : localLimit dyTile p.1 p.2 = p.2 := by
  obtain ⟨k,hk,ht,hl⟩ := local_sample_slope hp
  apply tendsto_nhds_unique (hl _ dyTile)
  exact (continuousAt_snd.tendsto.comp ht).congr (fun n => by have := hk n; exact (torus_dy (N := n+1) (k := k n)).symm)

private theorem sparse_level (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-p.1 ∈ Ioo r (2*r)) (hy : 1-p.2 ∈ Ioo r (2*r))
    {K : ℕ} (hK : 1 ≤ K) :
    r/4 ≤ level K (fun l _ => (l:ℝ)) p ∧
    |level K (fun _ d => (dotZ ex d : ℝ)) p - level K (fun _ d => (dotZ ey d : ℝ)) p| ≤
      16*r^2 := by
  obtain ⟨k,hk,ht,hl⟩ := local_sample_slope (sparse_open hr hs hx hy)
  have he := (((continuousAt_fst.tendsto.comp ht).const_sub 1).eventually (isOpen_Ioo.mem_nhds hx)).and
    (((continuousAt_snd.tendsto.comp ht).const_sub 1).eventually (isOpen_Ioo.mem_nhds hy))
  constructor
  · refine ge_of_tendsto (hl _ (lengthTile K)) ?_
    exact he.mono fun n hn => by
      have := hk n
      exact (sparse_cut (N := n+1) (k := k n) hK hr hs hn.1 hn.2).1
  refine le_of_tendsto (((hl _ (moveTile K (fun _ d => (dotZ ex d : ℝ)))).sub
    (hl _ (moveTile K (fun _ d => (dotZ ey d : ℝ))))).abs) ?_
  exact he.mono fun n hn => by
    have := hk n
    exact (sparse_cut (N := n+1) (k := k n) hK hr hs hn.1 hn.2).2

theorem sparse_bounds (hr : 0 < r) (hs : r ≤ 1/8)
    (hx : 1-p.1 ∈ Ioo r (2*r)) (hy : 1-p.2 ∈ Ioo r (2*r)) :
    r/4 ≤ intensity p ∧ intensity p ≤ 3*r ∧
    |(flux p).1 - (flux p).2 - (1-p.2)| ≤ 16*r^2 := by
  have hp := sparse_open hr hs hx hy
  refine ⟨ge_of_tendsto (length_cost.limit hp) ?_,sparse_upper hr hs hx hy,?_⟩
  · exact (eventually_ge_atTop 1).mono fun _ hK => (sparse_level hr hs hx hy hK).1
  have he := le_of_tendsto
    ((((dot_cost (v := ex) (.inl rfl)).limit hp).sub
      ((dot_cost (v := ey) (.inr (.inl rfl))).limit hp)).abs)
    ((eventually_ge_atTop 1).mono fun _ hK => (sparse_level hr hs hx hy hK).2)
  simp only [flux,component,local_dy hp,ex,ey,Int.cast_zero,Int.cast_one] at he ⊢
  rw [abs_le] at he ⊢
  constructor <;> linarith

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The current derivatives along the two axes and the main diagonal
determine the opposite diagonal. An exact rectangle identity keeps
all derivatives in the directions for which they are known. -/

open ASM.Paper ASM.Paper.Surface Filter Set Metric
open scoped Topology

namespace AlternatingHeight.Heat.Torus
open Moves

variable {f g : Plane → ℝ} {p v : Plane}

private theorem along (hd : ∀ q ∈ openSquare,
    HasDerivAt (fun t : ℝ => f (q+t • v)) (g q) 0) (p : Plane) {s : ℝ} (h : ℝ)
    (hs : p + (s*h) • v ∈ openSquare) :
    HasDerivAt (fun t => f (p+(t*h) • v)) (g (p+(s*h) • v) * h) s := by
  have hh : HasDerivAt (fun t => t*h - s*h) h s := by
    simpa using ((hasDerivAt_id' s).mul_const h).sub_const (s*h)
  have hx := hd _ hs
  rw [← sub_self (s*h)] at hx
  apply (hx.comp s hh).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  simp [Function.comp_apply,add_assoc,← add_smul]

private theorem shift_deriv (hp : p ∈ openSquare) (hg : ContinuousAt g p)
    (hd : ∀ q ∈ openSquare, HasDerivAt (fun t : ℝ => f (q+t • v)) (g q) 0)
    (a : Plane) :
    HasDerivAt (fun t : ℝ => f (p+t • a+t • v) - f (p+t • a)) (g p) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hp) (hg (ball_mem_nhds _ hε)))
  have hs : Tendsto (fun t : ℝ => |t| * ‖a‖ + |t| * ‖v‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.abs.mul_const ‖a‖).add (this.abs.mul_const ‖v‖)
  filter_upwards [hs.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin] with t ht hn
  have hm (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (p+t • a+(s*t) • v) ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ ht)
    rw [norm_smul,norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) hs.2) (norm_nonneg _))
  have hder (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    along hd (p+t • a) t (h (hm s hs)).1
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => f (p+t • a+(x*t) • v)) (fun x => g (p+t • a+(x*t) • v)*t) zero_lt_one
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  simp only [one_mul,zero_mul,zero_smul,add_zero,sub_zero,div_one] at he
  change t ≠ 0 at hn
  simp only [zero_add,zero_smul,add_zero,sub_self,sub_zero,smul_eq_mul]
  rw [← he, mul_left_comm, inv_mul_cancel₀ hn,mul_one]
  simpa only [one_mul] using mem_ball.mp (h (hm s (Ioo_subset_Icc_self hs))).2

local notation "H" => fderiv ℝ (fderiv ℝ tension)
local notation "X" => ((1,0) : Plane)
local notation "Y" => ((0,1) : Plane)

private theorem flux_shift (hp : p ∈ openSquare) {d : Lattice} (hd : Ramp.Dir d) (a : Plane) :
    HasDerivAt (fun t : ℝ => ((flux (p+t • a+t • SmoothGrid.vec d)).1 * d.1 +
      (flux (p+t • a+t • SmoothGrid.vec d)).2 * d.2) -
      ((flux (p+t • a)).1 * d.1 + (flux (p+t • a)).2 * d.2))
      (intensity p * H p (SmoothGrid.vec d) (SmoothGrid.vec d)) 0 := by
  have hi := intensity_continuous.continuousAt
    ((show IsOpen openSquare from isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  exact shift_deriv (f := fun q => (flux q).1 * d.1 + (flux q).2 * d.2)
    (g := fun q => intensity q * H q (SmoothGrid.vec d) (SmoothGrid.vec d)) (v := SmoothGrid.vec d) hp
    (hi.mul (((Tension.continuous_hessian hp).clm_apply continuousAt_const).clm_apply
      continuousAt_const)) (fun _ hq => flux_deriv hd hq) a

theorem flux_anti (hp : p ∈ openSquare) :
    HasDerivAt (fun t : ℝ => (flux (p+t • (X-Y))).1 - (flux (p+t • (X-Y))).2)
      (intensity p * H p (X-Y) (X-Y)) 0 := by
  have h1 := flux_shift hp (d := ex) (.inl rfl) 0
  have h2 := flux_shift hp (d := ex) (.inl rfl) (-Y)
  have h3 := flux_shift hp (d := ey) (.inr (.inl rfl)) (-Y)
  have h4 := flux_shift hp (d := ey) (.inr (.inl rfl)) (X-Y)
  have h5 := flux_shift hp (d := ex+ey) (.inr (.inr rfl)) (-Y)
  have he : SmoothGrid.vec (ex+ey) = X+Y := by simp [SmoothGrid.vec,ex,ey]
  have ex' : SmoothGrid.vec ex = X := by simp [SmoothGrid.vec,ex]
  have ey' : SmoothGrid.vec ey = Y := by simp [SmoothGrid.vec,ey]
  rw [he] at h5
  rw [ex'] at h1 h2
  rw [ey'] at h3 h4
  have h := (((h1.add h2).add h3).add h4).sub h5
  convert h.add_const ((flux p).1 - (flux p).2) using 1
  · funext t
    have e1 : p+t • (-Y)+t • X = p+t • (X-Y) := by rw [smul_neg,smul_sub]; abel
    have e2 : p+t • (-Y)+t • Y = p := by rw [smul_neg]; abel
    have e3 : p+t • (X-Y)+t • Y = p+t • X := by rw [smul_sub]; abel
    have e4 : p+t • (-Y)+t • (X+Y) = p+t • X := by rw [smul_neg,smul_add]; abel
    simp only [Pi.add_apply, Pi.sub_apply,smul_zero,add_zero,e1,e2,e3,e4,
      ex,ey,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_zero,Int.cast_one]
    ring
  simp only [map_sub,map_add,add_apply,sub_apply]
  ring

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The exact current derivative fixes the transverse normalization
at some slope in every small sparse box. -/

open ASM.Paper ASM.Paper.Surface Set

namespace AlternatingHeight.Heat.Torus

local notation "H" => fderiv ℝ (fderiv ℝ tension)
local notation "w" => ((1,-1) : Plane)

private theorem flux_along {p : Plane} {t : ℝ} (hp : p+t • w ∈ openSquare) :
    HasDerivAt (fun s : ℝ => (flux (p+s • w)).1 - (flux (p+s • w)).2)
      (intensity (p+t • w) * H (p+t • w) w w) t := by
  have hv : ((1,0) : Plane) - (0,1) = w := by ext <;> simp
  have hd := flux_anti hp
  rw [hv,← sub_self t] at hd
  have ht : HasDerivAt (fun s => s-t) 1 t := (hasDerivAt_id' t).sub_const _
  have h := hd.comp (h := fun s => s-t) t ht
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [Function.comp_apply,add_assoc,← add_smul, show t+(s-t)=s by ring]

theorem sparse_point {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/8) :
    ∃ p : Plane, 1-p.1 ∈ Ioo r (2*r) ∧ 1-p.2 ∈ Ioo r (2*r) ∧
      |intensity p * H p w w - 1| ≤ 64*r := by
  let p : Plane := (1-7*r/4,1-5*r/4)
  let q (t : ℝ) := p + t • w
  let F (t : ℝ) := (flux (q t)).1 - (flux (q t)).2
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) (r/2)) :
      1-(q t).1 ∈ Ioo r (2*r) ∧ 1-(q t).2 ∈ Ioo r (2*r) := by
    rcases ht with ⟨ht,ht'⟩
    simp only [q,p,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) (r/2)) :=
    flux_along (p := p) (t := t) (sparse_open hr hs (hq t ht).1 (hq t ht).2)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F
    (fun s => intensity (q s) * H (q s) w w) (half_pos hr)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  obtain ⟨hx,hy⟩ := hq _ (Ioo_subset_Icc_self ht)
  refine ⟨q t,hx,hy,?_⟩
  have hb (s : ℝ) (hs' : s ∈ Icc (0:ℝ) (r/2)) :
      |F s - (5*r/4+s)| ≤ 16*r^2 := by
    have h := (sparse_bounds hr hs (hq s hs').1 (hq s hs').2).2.2
    rw [show 1-(q s).2 = 5*r/4+s by simp [q,p]; ring] at h
    exact h
  have h0 := abs_le.mp (hb _ (left_mem_Icc.mpr (half_pos hr).le))
  have h1 := abs_le.mp (hb _ (right_mem_Icc.mpr (half_pos hr).le))
  rw [he,sub_zero,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (half_pos hr)]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ (half_pos hr)]
  linarith

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The two coordinates of the slope are translates of one angular
profile. On regular arcs this profile is bounded by a constant times
the radius parameter near zero. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

def wave (b t : ℝ) := (sigma (t+a₀,b)).1

theorem sigma_wave (t b : ℝ) : sigma (t,b) = (wave b (t-a₀),wave b (t+a₀)) := by
  have h : (t+a₀+a₀,b) = advance (t,b) := by ext <;> simp [advance,two_mul,add_assoc]
  unfold wave
  rw [sub_add_cancel,h,sigma_next]
  rfl

theorem wave_turn (b t : ℝ) : wave b (t+4*a₀) = 1-wave b t := by
  have h : (t+4*a₀+a₀,b) = advance (advance (t+a₀,b)) := by ext <;> simp [advance]; ring
  unfold wave
  rw [h,sigma_next,sigma_next]
  rfl

theorem wave_period (b t : ℝ) : wave b (t+8*a₀) = wave b t := by
  rw [show t+8*a₀=t+4*a₀+4*a₀ by ring,wave_turn,wave_turn,sub_sub_cancel]

variable {b t : ℝ}

theorem wave_fill (hb : 0 < b) (ht : |t| < 2*a₀) :
    wave b t = filling b t := by
  obtain ⟨ha,ha'⟩ := abs_lt.mp ht
  by_cases h : t < 0
  · have hh : (t+a₀,b) ∈ strip := ⟨hb,by change -a₀ < t+a₀; linarith,
      by change t+a₀ < a₀; linarith⟩
    rw [wave,sigma_strip hh]
    change filling b (t+a₀-a₀) = _
    rw [add_sub_cancel_right]
  rcases eq_or_lt_of_le (le_of_not_gt h) with rfl|hp
  · rw [wave,sigma_first (q := (0+a₀,b)) ⟨by simpa using pa.le,by
      change 0+a₀ < 2*a₀; linarith [pa]⟩]
    change filling b (0+a₀-a₀) = _
    rw [add_sub_cancel_right]
  have hh : (t-a₀,b) ∈ strip := ⟨hb,by change -a₀ < t-a₀; linarith,
    by change t-a₀ < a₀; linarith⟩
  have hg := congrArg Prod.snd ((sigma_wave (t-a₀) b).symm.trans (sigma_strip hh))
  rw [sub_add_cancel] at hg
  exact hg.trans (congrArg (filling b) (sub_add_cancel _ _))

theorem wave_regular (ht : |t| < 2*a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : Plane in 𝓝 (0,t), 0 < z.1 →
      wave z.1 z.2 ≤ C*z.1 := by
  obtain ⟨C,hc,hl⟩ := filling_small ht
  have hv : ∀ᶠ z : Plane in 𝓝 (0,t), |z.2| < 2*a₀ :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds ht)
  refine ⟨C,hc,?_⟩
  filter_upwards [hv,hl] with z hz he hb
  rw [wave_fill hb hz]
  exact he hb

theorem wave_zero (ht : |t| < 2*a₀) :
    Tendsto (fun b => wave b t) (𝓝[>] 0) (𝓝 0) := by
  have h := (filling_dB ht 0).continuousAt
  rw [ContinuousAt,filling_zero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (wave_fill hb ht).symm

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! A lower bound for the distance of the slope to any wall,
including both sides of the joining rays. -/

open ASM.Paper ASM.Paper.Bethe ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Resolvent
open Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

theorem sigma_depth {q : Plane} (hq : q ∈ cylinder) :
    filling q.2 0 ≤ depth (sigma q) := by
  refine sweep (P := fun p => filling p.2 0 ≤ depth (sigma p)) ?_ ?_ ?_ hq
  · intro p hp
    obtain ⟨v,hv,h⟩ := depth_filling (p := p.swap) hp
    rw [sigma_strip hp,h]
    have hm : -v ∈ Ico 0 (2*a₀) := ⟨by linarith [hv.2],by linarith [hv.1,pa]⟩
    simpa only [neg_zero,neg_neg,Prod.fst_swap] using fill_increasing hp.1.le
      (left_mem_Ico.mpr (mul_pos two_pos pa)) hm hm.1
  · intro p hp hs
    obtain ⟨_,hu⟩ := filling_interior (B := p.2) (v := 0) hp.2 (by rw [abs_zero]; exact pa.le)
    rw [sigma_seam hp hs]
    simp only [depth,fold,le_min_iff]
    exact ⟨⟨le_rfl,by linarith⟩,hu.le,by linarith⟩
  intro p _
  rw [sigma_next]
  simp [depth,fold,advance,spin,min_comm]

theorem depth_linear :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ t : ℝ, c*b ≤ depth (sigma (t,b)) := by
  let d := 2 * charge 0 * (rapidField 0 0 atOne).re
  have h : |(0:ℝ)| < 2*a₀ := by rw [abs_zero]; exact mul_pos two_pos pa
  have hd : 0 < d := by
    have hh := (real_compare (B := 0) le_rfl (left_mem_Ico.mpr (mul_pos two_pos pa))).1
    simp only [endpoint,neg_zero] at hh
    exact mul_pos (mul_pos two_pos (charge_pos le_rfl)) hh
  have ht : Tendsto (fun b => filling b 0 / b) (𝓝[>] 0) (𝓝 d) := by
    simpa [d,div_eq_inv_mul,filling_zero] using (filling_dB h 0).tendsto_slope_zero_right
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds (half_lt_self hd))] with b hb hh t
  exact ((le_div_iff₀ hb).mp hh.le).trans (sigma_depth (q := (t,b)) hb)

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! On one period the only possible singularities of the flat activity
are the two rays with angular coordinate ±α. -/

open ASM.Paper Filter Set
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

local notation "a₀" => ASM.Paper.alpha

def smallAt (t : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : Plane in 𝓝 (0,t), 0 < z.1 → u z.1 z.2 ≤ C*z.1

theorem smallAt.mono {t : ℝ} {u v : ℝ → ℝ → ℝ} (h : smallAt t u)
    (hv : ∀ b s, v b s ≤ u b s) : smallAt t v := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,h.mono fun z hz hb => (hv ..).trans (hz hb)⟩

theorem smallAt.add {t : ℝ} {u v : ℝ → ℝ → ℝ} (h : smallAt t u) (g : smallAt t v) :
    smallAt t (fun b s => u b s + v b s) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := g
  refine ⟨C+D,add_pos hc hd,?_⟩
  filter_upwards [h,g] with z hz gz hb
  rw [add_mul]
  exact add_le_add (hz hb) (gz hb)

variable {t x : ℝ}

theorem wave_small (h : |t-x| < 2*a₀) :
    smallAt t (fun b s => wave b (s-x)) := by
  obtain ⟨C,hc,hh⟩ := wave_regular h
  have ht : Tendsto (fun z : Plane => (z.1,z.2-x)) (𝓝 (0,t)) (𝓝 (0,t-x)) :=
    (show Continuous (fun z : Plane => (z.1,z.2-x)) by fun_prop).tendsto _
  exact ⟨C,hc,ht.eventually hh⟩

def angularScale (b t : ℝ) := Torus.scale (sigma (t,b))

theorem flat_arc (ht : -a₀ < t) (ht' : t < 7*a₀) (hne : t ≠ a₀) :
    smallAt t angularScale := by
  have hp := pa
  rcases lt_or_gt_of_ne hne with h|h
  · have hx : |t-a₀| < 2*a₀ := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hy : |t-(-a₀)| < 2*a₀ := abs_lt.mpr ⟨by linarith,by linarith⟩
    apply ((wave_small hx).add (wave_small hy)).mono
    intro b s
    rw [angularScale,sigma_wave,sub_neg_eq_add]
    exact min_le_right ..
  by_cases he : t < 5*a₀
  · have hy : |t-3*a₀| < 2*a₀ := abs_lt.mpr ⟨by linarith,by linarith⟩
    apply (wave_small hy).mono
    intro b s
    rw [angularScale,sigma_wave]
    apply (min_le_left ..).trans
    apply (min_le_right ..).trans
    change 1-wave b (s+a₀) ≤ _
    rw [show s+a₀ = s-3*a₀+4*a₀ by ring,wave_turn,sub_sub_cancel]
  have hx : |t-5*a₀| < 2*a₀ := abs_lt.mpr ⟨by linarith,by linarith⟩
  apply (wave_small hx).mono
  intro b s
  rw [angularScale,sigma_wave]
  apply (min_le_left ..).trans
  apply (min_le_left ..).trans
  change 1-wave b (s-a₀) ≤ _
  rw [show s-a₀ = s-5*a₀+4*a₀ by ring,wave_turn,sub_sub_cancel]

def flatField (z : Plane) := Torus.intensity (sigma z)

theorem flat_period (b t : ℝ) : flatField (t+8*a₀,b) = flatField (t,b) := by
  rw [flatField,flatField,← sigma_period (t,b)]
  simp

def decay (t : ℝ) : Prop :=
  Tendsto (fun z : Plane => flatField (z.2,z.1)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 t) (𝓝 0)

theorem flat_decay (ht : -a₀ < t) (ht' : t < 7*a₀) (hne : t ≠ a₀) :
    decay t := by
  obtain ⟨C,_,h⟩ := flat_arc ht ht' hne
  obtain ⟨c,hc,hl⟩ := depth_linear
  let F := 𝓝[>] (0:ℝ) ×ˢ 𝓝 t
  have h₁ : Tendsto Prod.fst F (𝓝[>] (0:ℝ)) := tendsto_fst
  have h₂ : Tendsto Prod.fst F (𝓝 (0:ℝ)) := h₁.mono_right nhdsWithin_le_nhds
  have h₃ : Tendsto id F (𝓝 (0,t)) := h₂.prodMk_nhds tendsto_snd
  have h₄ : ∀ᶠ z in F, 0 < z.1 := h₁.eventually self_mem_nhdsWithin
  have hu := h₂.const_mul (C+C^2/c)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact h₄.mono fun z hz => (Torus.intensity_bounds (sigma_maps (x := (z.2,z.1)) hz)).1
  filter_upwards [h₄,h₃.eventually h,h₁.eventually hl] with z hz hh hs
  exact flat_small (sigma_maps (x := (z.2,z.1)) hz) hz hc (hs _) (hh hz)

end AlternatingHeight.Heat.Radial
