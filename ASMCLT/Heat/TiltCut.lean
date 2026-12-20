module

public import ASMCLT.Heat.MassLawUniform
public import ASMCLT.Heat.JetQuarter
public import ASMCLT.Heat.TiltReadHits
public import ASMCLT.Heat.TiltAffineTail

@[expose] public section

noncomputable section
/-! Local bounds and convergence of the bulk activity. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.MassLaw
open Moves SmoothGrid Embed

variable {n k l : ℕ} {z y : Plane} {b D : ℝ} {K : Set Plane} (L : Rule)

theorem Rule.read_mean (hk : 0 < k) (W : ASM n) {p : Lattice}
    (hf : Fits n (2*k) (lowerCorner p k)) :
    (𝔼 x : Board (sites n) W, L.read k x p) =
      𝔼 M : ASM n, L.tile k (Embed.restrict (2*k) (lowerCorner p k) M) :=
  Fintype.expect_equiv (Board.full W) _ _ fun x => L.read_tile hk x hf

private theorem shift_center (hk : k ≤ l/3) (c : Lattice) (hc : c ∈ centers l)
    (p : Lattice) : ∃ i ∈ Moves.box l,
      lowerCorner (p+i) k = p + (c - Embed.corner l) := by
  refine ⟨c - Embed.corner l + ((k:ℤ),(k:ℤ)),?_,?_⟩
  · have h := centers_deep hk c hc
    simp only [Moves.in_box,Trace.Deep,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at *
    omega
  · ext <;> simp [lowerCorner] <;> omega

theorem Rule.level_bounds (hz : SmoothGrid.Regular z) :
    ∃ ρ b D : ℝ, 0 < ρ ∧ 0 < b ∧ ∀ y, SmoothGrid.Regular y → dist y z < ρ →
      ∀ k, 0 < k → L.level k y ∈ Set.Icc b D := by
  obtain ⟨ρ,b,D,hρ,hb,h⟩ := L.regular_bounds hz
  refine ⟨ρ/2,b,D,half_pos hρ,hb,?_⟩
  intro y hy hd k hk
  apply isClosed_Icc.mem_of_tendsto (spatial_tendsto (L.tile k) hy.1 hy.2.1 hy.2.2)
  filter_upwards [h k hk,eventually_gt_atTop 0,blockSide_large.eventually
      (eventually_ge_atTop (3*k)),blockSide_small.eventually_lt_const (half_pos hρ)]
      with n hn hn' hl hs
  have hb' (c : Lattice) (hc : c ∈ centers (blockSide n)) :
      (𝔼 M : ASM n, L.tile k (Embed.restrict (2*k)
        (locator n y + (c - Embed.corner (blockSide n))) M)) ∈ Set.Icc b D := by
    obtain ⟨i,hi,he⟩ := shift_center (show k ≤ blockSide n / 3 by omega) c hc (locator n y)
    have hd' := dist_locator hn' (show 0 < blockSide n by omega) hi y
    let W : ASM n := Classical.choice inferInstance
    obtain ⟨hf,ha⟩ := hn (locator n y + i)
      ((dist_triangle _ y _).trans_lt (by linarith only [hs,hd,hd'])) W
    rw [← he,← L.read_mean hk W hf]
    exact ha
  have hu : (centers (blockSide n)).Nonempty :=
    card_pos.mp (by exact_mod_cast centers_pos (blockSide n))
  unfold spatialAt spatialMean blockMean
  rw [expect_comm]
  exact ⟨le_expect hu (fun c hc => (hb' c hc).1),expect_le hu (fun c hc => (hb' c hc).2)⟩

theorem Rule.level_tendsto (hz : SmoothGrid.Regular z) :
    Tendsto (fun k => L.level k z) atTop (𝓝 (L.activity z)) := by
  obtain ⟨ρ,b,D,hρ,_,h⟩ := L.level_bounds hz
  have hm := L.level_mono hz.2.2
  apply tendsto_atTop_ciSup hm
  refine ⟨D,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (hm (Nat.le_succ k)).trans (h z hz (by simpa) (k+1) (Nat.succ_pos _)).2

def Rule.Uniform (K : Set Plane) : Prop :=
  ∃ b D : ℝ, 0 < b ∧ ∀ z ∈ K, ∀ k, 0 < k → L.level k z ∈ Set.Icc b D

theorem Rule.uniform (hk : IsCompact K) (hu : K ⊆ liquid) : L.Uniform K := by
  refine hk.induction_on ⟨1,1,one_pos,by simp⟩ ?_ ?_ ?_
  · intro U V h hv
    obtain ⟨b,D,hb,hh⟩ := hv
    exact ⟨b,D,hb,fun z hz => hh z (h hz)⟩
  · intro U V h h'
    obtain ⟨b,D,hb,hh⟩ := h
    obtain ⟨b',D',hb',hh'⟩ := h'
    refine ⟨min b b',max D D',lt_min hb hb',?_⟩
    rintro z (hz|hz) k hk
    · exact Set.Icc_subset_Icc (min_le_left ..) (le_max_left ..) (hh z hz k hk)
    exact Set.Icc_subset_Icc (min_le_right ..) (le_max_right ..) (hh' z hz k hk)
  intro z hz
  obtain ⟨ρ,b,D,hρ,hb,h⟩ := L.level_bounds (liquid_regular (hu hz))
  exact ⟨K ∩ ball z ρ,inter_mem_nhdsWithin _ (ball_mem_nhds z hρ),
    b,D,hb,fun y hy => h y (liquid_regular (hu hy.1)) (mem_ball.mp hy.2)⟩

theorem Rule.bounds (hk : IsCompact K) (hu : K ⊆ liquid) :
    ∃ b D : ℝ, 0 < b ∧ ∀ z ∈ K, L.activity z ∈ Set.Icc b D := by
  obtain ⟨b,D,hb,h⟩ := L.uniform hk hu
  refine ⟨b,D,hb,fun z hz => isClosed_Icc.mem_of_tendsto
    (L.level_tendsto (liquid_regular (hu hz))) ?_⟩
  exact (eventually_gt_atTop 0).mono fun k hk => h z hz k hk

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! Counting marks by their starts or by the sites they cover has
the same mean on the torus and hence the same slope-space limit. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus
open Embed Contour
open Moves (ex ey reach sites UpReady)

variable {N K : ℕ} {k x y z : Lattice} {u : Period N k}

open Filter
open scoped Topology

namespace Window

theorem covers_shift (hk : Positive k) (u : Period N k) (K : ℕ) (x a : Lattice) :
    covers hk (Period.shift (-a) u) K x a = covers hk u K (x-a) a := by
  rw [show x-a = -a+x by abel]
  unfold covers
  apply if_congr _ rfl rfl
  rw [rise_translate]
  refine and_congr_right fun h => ?_
  rw [length_translate hk _ _ _ h,tip_translate]
  simp [Prod.le_def]

theorem sum_covers (hk : Positive k) (u : Period N k) (K : ℕ) (x : Lattice) :
    ∑ a ∈ fund K, covers hk u K x a =
      if Rise u x ∧ length hk (u,x) ≤ K then (length hk (u,x):ℝ) else 0 := by
  split
  · rename_i h
    have hs : Span u x (tip hk (u,x)) := tip_span hk (a := (u,x)) h.1
    have hl : #(band N x (tip hk (u,x))) ≤ K := h.2
    rw [hs.length] at hl
    have he : #((fund K).filter fun a => x+a ≤ tip hk (u,x)) =
        #(Icc x (tip hk (u,x))) := by
      refine card_bij (fun a _ => x+a) ?_ ?_ ?_
      · intro a ha
        rw [mem_filter,mem_fund] at ha
        exact mem_Icc.mpr ⟨by simp only [Prod.le_def,Prod.fst_add,Prod.snd_add]; omega,ha.2⟩
      · exact fun _ _ _ _ he => add_left_cancel he
      · intro p hp
        refine ⟨p-x,mem_filter.mpr ⟨?_,by rw [add_sub_cancel]; exact (mem_Icc.mp hp).2⟩,
          add_sub_cancel _ _⟩
        simp only [mem_Icc,mem_fund,Prod.le_def,Prod.fst_sub,Prod.snd_sub] at hp ⊢
        omega
    simp only [covers,h.1,h.2,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,length,band_card hs.displacement]
  rename_i h
  refine sum_eq_zero fun a _ => ite_eq_right ?_
  exact fun ha => h ⟨ha.1,ha.2.1⟩

end Window

theorem torus_lengthTile [NeZero N] (hk : Positive k) (K : ℕ) :
    torus (lengthTile K) N k = torus ((Side.rule .id).tile K) N k := by
  simp only [torus,lengthTile,moveTile_origin hk,← Window.sum_covers hk,
    Window.tile_hits hk,expect_sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Period.stationary (-a) (fun u : Period N k => Window.covers hk u K (tileCenter K) a)]
  simp only [Window.covers_shift]

theorem localLimit_lengthTile {p : Plane} (hp : p ∈ openSquare) (K : ℕ) :
    localLimit (lengthTile K) p.1 p.2 = localLimit ((Side.rule .id).tile K) p.1 p.2 := by
  obtain ⟨σ,hs,ha,hb⟩ := interior_margin hp.1 hp.2
  by_contra he
  let ε := |localLimit (lengthTile K) p.1 p.2 -
    localLimit ((Side.rule .id).tile K) p.1 p.2|/3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
  obtain ⟨δ,hδ,i,hi⟩ := torus_localLimit (lengthTile K) hs hε
  obtain ⟨η,hη,j,hj⟩ := torus_localLimit ((Side.rule .id).tile K) hs hε
  have ht : Tendsto (fun n : ℕ => min σ (min δ η) * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (lt_min hs (lt_min hδ hη))
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (max i j)).and
    (ht.eventually (eventually_ge_atTop 2))).exists
  have hn₀ : 0 < n := by omega
  obtain ⟨v,hv,hv'⟩ := winding_exists hn₀ (Set.Ioo_subset_Icc_self hp.1)
    (Set.Ioo_subset_Icc_self hp.2)
  let : NeZero n := ⟨hn₀.ne'⟩
  have h : slopeError n v p.1 p.2 ≤ min σ (min δ η) :=
    le_of_mul_le_mul_right (hv'.trans hn') (by positivity : (0:ℝ)<n)
  have hg := margin_of_close ha hb (h.trans (min_le_left ..))
  have hk : Positive v := by
    have hx := hs.trans_le hg.1.1
    have hy := hs.trans_le hg.2.1
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<n),zero_mul] at hx hy
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have h' := h.trans (min_le_right ..)
  have h₁ := hi (N := n) (k := v) (by omega) ha hb (h'.trans (min_le_left ..))
  have h₂ := hj (N := n) (k := v) (by omega) ha hb (h'.trans (min_le_right ..))
  rw [torus_lengthTile hk] at h₁
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp h₁
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp h₂
  unfold ε at *
  rcases le_total (localLimit (lengthTile K) p.1 p.2)
      (localLimit ((Side.rule .id).tile K) p.1 p.2) with h₀|h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀)] at *
    linarith only [ha₂,hb₁,hε]
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at *
  linarith only [ha₁,hb₂,hε]

theorem lengthTile_tendsto {p z : Plane} (hz : SmoothGrid.Regular z)
    (hp : AlternatingHeight.grad candidate z = p) :
    Tendsto (fun K => localLimit (lengthTile K) p.1 p.2) atTop
      (𝓝 ((Side.rule .id).activity z)) := by
  subst p
  simp_rw [localLimit_lengthTile hz.2.2]
  exact (Side.rule .id).level_tendsto hz

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Uniform comparison of two finite length cutoffs at equilibrium. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed

variable {K M N : ℕ} {k : Lattice} {σ ε : ℝ}

def CostBound (F : ℕ → Lattice → ℝ) : Prop :=
  ∀ l : ℕ, ∀ d : Lattice, 0 ≤ d →
    (l:ℝ) = 1 + (d.1:ℝ) + d.2 → |F l d| ≤ l

section Finite
variable [NeZero N] [Nonempty (Period N k)] (hk : Positive k)

def cut (hk : Positive k) (K : ℕ) (F : ℕ → Lattice → ℝ) (a : Root N k) :=
  if length hk a ≤ K then F (length hk a) (tip hk a - a.2) else 0

theorem torus_cut (K : ℕ) (F : ℕ → Lattice → ℝ) :
    torus (moveTile K F) N k = (∑ a ∈ sources N k, cut hk K F a) / size N k := by
  have hn := NeZero.pos N
  have hh (x : Lattice) :
      torus (moveTile K F) N k =
        𝔼 u : Period N k, if Rise u x then cut hk K F (u,x) else 0 := by
    rw [torus,← Period.stationary (x-((K:ℤ),(K:ℤ)))]
    refine expect_congr rfl fun u _ => ?_
    rw [moveTile_sample hk]
    simp only [cut,ite_and]
  have he := sum_congr (s₁ := fund N) rfl (fun x _ => hh x)
  rw [sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow,← expect_sum_comm,
    Fintype.expect_eq_sum_div_card] at he
  rw [size,eq_div_iff (by positivity),sources,sum_filter,sum_product]
  linarith only [(eq_div_iff (by positivity)).mp he]

theorem cut_error {F : ℕ → Lattice → ℝ} (hF : CostBound F) (hl : K ≤ M) :
    |torus (moveTile M F) N k - torus (moveTile K F) N k| ≤ moveTail N hk 0 K := by
  have h (u : Period N k) : tilt 0 u = 1 := by simp [tilt,bias]
  rw [torus_cut hk,torus_cut hk,← sub_div,abs_div,abs_of_pos (size_pos ..),
    ← sum_sub_distrib,moveTail_eq]
  simp only [h,one_mul,tiltSize,sum_const,card_univ,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (size_pos ..).le
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => ?_)
  have hs := tip_span hk (mem_sources.mp ha).2
  have hb := hF _ _ (show 0 ≤ tip hk a - a.2 from
    ⟨sub_nonneg.mpr hs.le.1,sub_nonneg.mpr hs.le.2⟩) (move_length hk a ha)
  unfold cut tall
  split_ifs <;> first | omega | (simp; done) | (simp; exact hb)

end Finite

def level (K : ℕ) (F : ℕ → Lattice → ℝ) (p : Plane) :=
  localLimit (moveTile K F) p.1 p.2

variable {F : ℕ → Lattice → ℝ}

theorem CostBound.cauchy (hF : CostBound F) (hs : 0 < σ) (hs' : σ ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ M ≥ K, ∀ p : Plane, 2*σ ≤ depth p →
      |level M F p - level K F p| ≤ ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨K₀,_,ht⟩ := affine_tight hs hs' he'
  filter_upwards [eventually_ge_atTop K₀] with K hK
  intro M hm p hp
  simp only [depth,fold,le_min_iff] at hp
  have ha : p.1 ∈ Set.Icc (2*σ) (1-2*σ) := ⟨hp.1.1,by linarith [hp.1.2]⟩
  have hb : p.2 ∈ Set.Icc (2*σ) (1-2*σ) := ⟨hp.2.1,by linarith [hp.2.2]⟩
  obtain ⟨δ,hδ,i,hi⟩ := torus_localLimit (moveTile M F) hs he'
  obtain ⟨η,hη,j,hj⟩ := torus_localLimit (moveTile K F) hs he'
  have hv : Tendsto (fun n : ℕ => min σ (min δ η) * (n:ℝ)) large atTop :=
    (tendsto_natCast_atTop_atTop.mono_left large_le).const_mul_atTop
      (lt_min hs (lt_min hδ hη))
  obtain ⟨n,hn,hn',hn''⟩ := (ht.and (((eventually_gt_atTop (max i j)).filter_mono
    large_le).and (hv.eventually (eventually_ge_atTop 2)))).exists
  have hn₀ : 0 < n := by omega
  have h₁ : p.1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have h₂ : p.2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨v,hv',hw⟩ := winding_exists hn₀ h₁ h₂
  let : NeZero n := ⟨hn₀.ne'⟩
  have h : slopeError n v p.1 p.2 ≤ min σ (min δ η) :=
    le_of_mul_le_mul_right (hw.trans hn'') (by positivity : (0:ℝ) < n)
  simp only [le_min_iff] at h
  obtain ⟨h₃,h₄,h₅⟩ := h
  have hg := margin_of_close ha hb h₃
  have hu := (cut_error (margin_pos hs hg) hF hm).trans
    ((moveTail_mono _ _ hK).trans (hn hg))
  have hx := hi (N := n) (k := v) (by omega) ha hb h₄
  have hy := hj (N := n) (k := v) (by omega) ha hb h₅
  unfold level
  rw [abs_le] at hu hx hy ⊢
  constructor <;> linarith

end AlternatingHeight.Heat.Torus
