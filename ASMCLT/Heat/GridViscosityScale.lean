module

public import ASMCLT.Heat.GridContact
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

noncomputable section
/-! Telescope the square of a peak along a column. The unit vertical
increment bound reduces it to the sum of absolute heights on that column.
Charge each such height to the horizontal variation of its own row. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves

variable {s : ℕ} {F : Lattice → ℝ} {p : Lattice}

private theorem backward (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    (∑ i ∈ Ico a b, (f i - f (i+1))) = f a - f b := by
  rw [Int.Ico_eq_finset_map,sum_map]
  have ht := sum_range_sub' (fun i => f (a + i)) (b-a).toNat
  simpa [Int.toNat_of_nonneg (sub_nonneg.mpr h),← add_assoc] using ht

private theorem row_bound (hb : ∀ z ∈ latticeBoundary s s, F z = 0)
    {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ s) (hy : y ∈ Ico (0:ℤ) s) :
    |F (x,y)| ≤ ∑ i ∈ Ico (0:ℤ) s, ‖grad F (i,y)‖ := by
  have hr := backward (fun i => F (i,y)) hx'
  have h₀ : F (s,y) = 0 := hb (s,y)
    ⟨box_membership.mpr ⟨by positivity,le_rfl,(mem_Ico.mp hy).1,(mem_Ico.mp hy).2.le⟩,
      Or.inr (Or.inl rfl)⟩
  rw [h₀,sub_zero] at hr
  rw [← hr]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hx le_rfl) fun _ _ _ => norm_nonneg _))
  intro i _
  rw [abs_sub_comm,Prod.norm_def]
  apply le_max_of_le_left
  simp [grad,diff,ex]

private theorem step_sq {a b : ℝ} (h : |b-a| ≤ 1) : a^2 - b^2 ≤ 2*|a| := by
  have ha := le_abs_self (a*(a-b))
  rw [abs_mul,abs_sub_comm] at ha
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  linarith only [ha,hh,sq_nonneg (a-b)]

theorem peak_variation (hb : ∀ z ∈ latticeBoundary s s, F z = 0)
    (hd : ∀ z ∈ latticeBox s s, |diff F ey z| ≤ 1) (hp : p ∈ latticeBox s s) :
    |F p|^2 ≤ 2 * ∑ z ∈ cells s, ‖grad F z‖ := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hx',hy,hy'⟩ := box_membership.mp hp
  have ht := backward (fun j => F (x,j)^2) hy'
  have h₀ := hb (x,s)
    ⟨box_membership.mpr ⟨hx,hx',by positivity,le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  rw [h₀,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
  rw [sq_abs,← ht,cells,sum_product,sum_comm,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico hy le_rfl) fun _ _ _ => by positivity)
  intro j hj
  have hj' := mem_Ico.mp hj
  have hm : j ∈ Ico (0:ℤ) s := mem_Ico.mpr ⟨hy.trans hj'.1,hj'.2⟩
  have he := hd (x,j) (box_membership.mpr ⟨hx,hx',hy.trans hj'.1,hj'.2.le⟩)
  refine (step_sq ?_).trans (mul_le_mul_of_nonneg_left (row_bound hb hx hx' hm) (by norm_num))
  simpa [diff,ey] using he

theorem peak_sharp (hb : ∀ z ∈ latticeBoundary s s, F z = 0)
    (hd : ∀ z ∈ latticeBox s s, |diff F ey z| ≤ 1) (hp : p ∈ latticeBox s s) :
    |F p|^4 ≤ 4*(s:ℝ)^2 * ∑ z ∈ cells s, ‖grad F z‖^2 := by
  have ha := peak_variation hb hd hp
  have h := sq_sum_le_card_mul_sum_sq (s := cells s) (f := fun z => ‖grad F z‖)
  rw [cells_card,Nat.cast_pow] at h
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  ring

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! From the discrete divergence sign to a uniform comparison estimate. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour Embed

variable {s m : ℕ} {u v : Lattice → ℝ} {r t E c C : ℝ} {A : Lattice → Flux}

theorem cut_energy (hu : Valid Set.univ u) (hv : Valid Set.univ v) (hn : NearMax s u E)
    (hr : r = 1 ∨ r = -1) (hc : 0 < c) (hC : 0 ≤ C)
    (hs : ∀ p ∈ cells s, Tension.Support (grad v p) (A p) c C)
    (hd : ∀ p ∈ sites s, r * divFlux A p ≤ 0)
    (hb : ∀ p ∈ latticeBoundary s s, r*(u p-v p) ≤ t) :
    c * (∑ p ∈ cells s, ‖grad (u - cut u v r t) p‖^2) ≤
      E + (c+C) * (#{p ∈ cells s | |r*(u p - v p) - t| ≤ 1} : ℝ) := by
  let w := cut u v r t
  have he : Set.EqOn w u (latticeBoundary s s) := fun p hp => cut_eq hr (hb p hp)
  have hz (p) (hp : p ∈ latticeBoundary s s) : (u-w) p = 0 := sub_eq_zero.mpr (he hp).symm
  have ht : ∑ p ∈ sites s, divFlux A p * (u-w) p ≤ 0 := by
    refine sum_nonpos fun p hp => ?_
    have ha := mul_nonpos_of_nonpos_of_nonneg (hd p hp)
      (show 0 ≤ r*(u p - w p) by unfold w; rw [cut_excess hr]; exact le_max_left _ _)
    rw [Pi.sub_apply]
    rcases hr with rfl|rfl <;> linarith only [ha]
  have hm := hn w ((valid_cut hu hv r t).box s) he
  have h := sum_le_sum fun p hp => cell_cost hu hv hr hc hC (hs p hp) t
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,parts hz A,sum_sub_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul] at h
  unfold w at *
  linarith only [h,ht,hm]

theorem barrier (hu : Valid Set.univ u) (hv : Valid Set.univ v) (hn : NearMax s u E)
    (hr : r=1 ∨ r= -1) (hm : 0<m) (hc : 0<c) (hC : 0≤C)
    (hs : ∀ p ∈ cells s, Tension.Support (grad v p) (A p) c C)
    (hd : ∀ p ∈ sites s, r * divFlux A p ≤ 0)
    (hb : ∀ p ∈ latticeBoundary s s, r*(u p-v p) ≤ 0)
    {p : Lattice} (hp : p ∈ latticeBox s s) :
    (max 0 (r*(u p-v p) - 4*m))^4 ≤
      16*(s:ℝ)^2 * ((E + (c+C)*(2*(s:ℝ)^2/m))/c) := by
  let X (z) := r*(u z - v z)
  obtain ⟨t,h₀,ht,hnc⟩ := good_level (s := s) hm X X
  simp only [or_self,X] at hnc
  have hb' (z) (hz : z ∈ latticeBoundary s s) := (hb z hz).trans h₀
  let w := cut u v r t
  have hw : Valid Set.univ w := valid_cut hu hv r t
  have hz (z) (h : z ∈ latticeBoundary s s) : (u-w) z = 0 :=
    sub_eq_zero.mpr (cut_eq hr (hb' z h)).symm
  have hy (z) (_ : z ∈ latticeBox s s) : |diff (u-w) ey z| ≤ 1 := by
    have e : diff (u-w) ey z = diff u ey z - diff w ey z := congrArg Prod.snd (grad_sub u w z)
    rw [e]
    exact hu.difference hw (Or.inr rfl) z
  have he := cut_energy hu hv hn hr hc hC hs hd hb'
  have ha : max 0 (r*(u p-v p) - 4*m) ≤ |(u-w) p| := by
    refine (max_le_max le_rfl (sub_le_sub_left ht _)).trans ?_
    rw [← cut_excess hr,Pi.sub_apply]
    rcases hr with rfl|rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  refine (pow_le_pow_left₀ (le_max_left _ _) ha 4).trans ((peak_sharp hz hy hp).trans ?_)
  refine mul_le_mul (by gcongr; norm_num) ?_ (by positivity) (by positivity)
  rw [le_div_iff₀ hc,mul_comm _ c]
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnc (by positivity)))

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Oscillation of the error from a plane on all sufficiently small
interior squares, with explicit dependence on the original square size. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves

variable {s t m r k : ℕ} {u v : Lattice → ℝ} {p : Plane} {L : Flux}
  {z x y : Lattice} {b D E c C B σ : ℝ}

private theorem one_extreme (hu : Valid Set.univ u) (hv : Valid Set.univ v)
    (hn : NearMax s u E) (hm : 0 < m) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : Tension.Support p L c C) (hg : ∀ z, grad v z = p)
    (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ latticeBox s s) :
    ∃ w ∈ latticeBoundary s s, σ*(u x - v x) ≤ σ*(u w - v w) +
      (4*m + √(√(barrierCost s m E c C))) := by
  obtain ⟨w,hw,h⟩ := boundary_max (fun q => σ*(u q - v q)) s
  have hg' (z) : grad (fun q => v q + (u w - v w)) z = p := by
    rw [← hg z]
    simp only [grad,diff,add_sub_add_right_eq_sub]
  have hb := barrier (A := fun _ => L) hu (hv.offset (u w-v w)) hn hσ hm hc hC
    (fun z _ => by rw [hg']; exact ht)
    (fun z _ => by simp [divFlux])
    (fun z hz => by linarith only [h _ hz]) hx
  have hq : max 0 (σ*(u x - (v x + (u w - v w))) - 4*m) ≤
      √(√(barrierCost s m E c C)) := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hb
  exact ⟨w,hw,by linarith only [(le_max_right _ _).trans hq]⟩

theorem perimeter_comparison (hu : Valid Set.univ u) (hv : Valid Set.univ v)
    (hn : NearMax s u E) (hm : 0 < m) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : Tension.Support p L c C) (hg : ∀ z, grad v z = p)
    (ho : ∀ x ∈ latticeBoundary s s, ∀ y ∈ latticeBoundary s s,
      |(u x-v x) - (u y-v y)|^2 ≤ B)
    (hx : x ∈ latticeBox s s) (hy : y ∈ latticeBox s s) :
    |(u x-v x) - (u y-v y)| ≤ √B + 8*m + 2*√(√(barrierCost s m E c C)) := by
  have h {a b : Lattice} (ha : a ∈ latticeBox s s) (hb : b ∈ latticeBox s s) :
      (u a-v a) - (u b-v b) ≤ √B + 8*m + 2*√(√(barrierCost s m E c C)) := by
    obtain ⟨w,hw,hu'⟩ := one_extreme hu hv hn hm hc hC ht hg (Or.inl rfl) ha
    obtain ⟨z,hz,hl'⟩ := one_extreme hu hv hn hm hc hC ht hg (Or.inr rfl) hb
    have he := (abs_le.mp (Real.le_sqrt_of_sq_le (ho w hw z hz))).2
    linarith only [he,hu',hl']
  exact abs_sub_le_iff.mpr ⟨h hx hy,h hy hx⟩

theorem oscillation (hu : Valid Set.univ u) (hn : NearMax s u E) (hs : 8 ≤ s)
    (hm : 0 < m) (hD : 4*(m:ℝ) ≤ D) (hd : 16*D/s ≤ depth p)
    (hc : 0 < c) (hC : 0 ≤ C) (ht : Tension.Support p L c C)
    (he : ∀ z ∈ latticeBoundary s s, |u z - (planeAt p.1 p.2 z + b)| ≤ D)
    (hr : 0 < r) (hk : 0 < k) (hz : Sweep.square z (2^k*r) ⊆ inner s)
    (hx : x ∈ Sweep.square z r) (hy : y ∈ Sweep.square z r) :
    |(u x - (planeAt p.1 p.2 x + b)) - (u y - (planeAt p.1 p.2 y + b))| ≤
      √(64 * ((E + C*16^2*D^2 + 2*(s:ℝ)^2/m*C)/c)/k) +
        8*m + 2*√(√(barrierCost s m E c C)) := by
  obtain ⟨t,hl,hh,ho⟩ := inside_perimeter hu hn hs hm hD hd hc hC ht he hr hk hz
  have ha := subsquare_of_inner (Subset.trans (smaller_square hh.le) hz)
  have ht' : 2*t ≤ s := by
    have := subsquare_bounds ha
    omega
  have hD' : 0 ≤ D := le_trans (by positivity) hD
  have hv := valid_affine (le_trans (by positivity) hd) b
  have hh' := perimeter_comparison (hu.translated (lowerCorner z t))
    (hv.translated (lowerCorner z t)) (hn.subsquare hu ha) hm hc hC ht
    (fun q => (grad_translate (fun w => planeAt p.1 p.2 w + b) (lowerCorner z t) q).trans
      (grad_affine p b _)) ho (to_local hx hl) (to_local hy hl)
  rw [add_sub_cancel,add_sub_cancel] at hh'
  refine hh'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (barrierCost_mono ht' (hn.zero_le hu) hc hC))

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Explicit modulus on the central fourth of a scene. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {ι : Type*} {l : Filter ι} {X : ι → Scene} {p₀ : Plane} {c C : ℝ}
  {Y : Scene} {k r s : ℕ} {p q : Lattice}

def Scene.energyBound (Y : Scene) (c C : ℝ) :=
  ((Y.E + C*16^2*Y.D^2 + 2*(Y.s:ℝ)^2/Y.m*C)/c) / Y.D^2

def Scene.modulus (Y : Scene) (c C : ℝ) (k : ℕ) :=
  √(64*Y.energyBound c C/k) +
    2*((4*Y.m + √(√(barrierCost Y.s Y.m Y.E c C))) / Y.D)

private theorem scaled_energy (h : Y.Good) (hc : 0 < c) (C : ℝ) :
    Y.energyBound c C = ((Y.E / (Y.δ^4 * (Y.s:ℝ)^2) +
      2*C*(1/(Y.δ^4 * Y.m))) * Y.δ^2 + C*16^2)/c := by
  have hs := h.side
  have hm := h.levels
  have hd := h.pos
  unfold Scene.energyBound Scene.D
  field_simp
  ring

theorem Scale.modulus_limit (h : Scale l X p₀) (hc : 0 < c) (hC : 0 < C) (k : ℕ) :
    Tendsto (fun i => (X i).modulus c C k) l (𝓝 (√(64*(C*16^2/c)/k))) := by
  have he : Tendsto (fun i => (X i).energyBound c C) l (𝓝 (C*16^2/c)) := by
    have ht := ((((h.err.add (h.cut.const_mul (2*C))).mul (h.flat.pow 2)).add_const
      (C*16^2))).div_const c
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at ht
    exact ht.congr' (h.good.mono fun i hi => (scaled_energy hi hc C).symm)
  simpa only [Scene.modulus,mul_zero,add_zero] using
    (((he.const_mul 64).div_const (k:ℝ)).sqrt.add ((h.cost hc hC).const_mul 2))

theorem loc_inside (hs : 0 < s) (hp : loc s p ∈ closedBall 0 (1/8)) (hr : 16*r ≤ s) :
    Sweep.square p r ⊆ inner s := by
  intro q hq
  have := loc_bounds hs hp
  have ha := Sweep.mem_square.mp hq
  simp only [abs_le] at ha
  rw [mem_inner,mem_cells]
  omega

private theorem root_scale (a b d : ℝ) (hd : 0 < d) :
    √(64*(a/d^2)/b) = √(64*a/b)/d := by
  rw [show 64*(a/d^2)/b = (64*a/b)/d^2 by ring,
    Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hd.le]

theorem Scene.Good.modulus_bound (h : Y.Good) (hs : 8 ≤ Y.s) (hD : 4*Y.m ≤ Y.D)
    (hd : 16*Y.D/Y.s ≤ depth Y.p) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : Tension.Support Y.p (fderiv ℝ tension Y.p) c C)
    (hr : 0 < r) (hk : 0 < k) (hsize : 16*(2^k*r) ≤ Y.s)
    (hp : loc Y.s p ∈ closedBall 0 (1/8)) (hq : dist (loc Y.s p) (loc Y.s q) ≤ (r:ℝ)/Y.s) :
    |Y.F p - Y.F q| ≤ Y.modulus c C k := by
  have ho := oscillation (b := Y.b) h.valid h.near hs h.levels hD hd hc hC ht
    (fun z hz => h.flat z hz.1) hr hk (loc_inside h.side hp hsize)
    (show p ∈ Sweep.square p r by simp [Sweep.mem_square]) (loc_near h.side hq)
  rw [Scene.F,Scene.F,← sub_div,abs_div,abs_of_pos h.D_pos]
  refine (div_le_div_of_nonneg_right ho h.D_pos.le).trans_eq ?_
  rw [Scene.modulus,Scene.energyBound,root_scale _ _ _ h.D_pos]
  ring

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Equicontinuity of normalized deviations from an interior plane. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {ι : Type*} {l : Filter ι} {X : ι → Scene} {p₀ : Plane}

private theorem radius {d s : ℕ} (hd : 0 < d) (hs : d ≤ s) :
    ∃ r : ℕ, 0 < r ∧ d*r ≤ s ∧ 1/(2*(d:ℝ)) ≤ (r:ℝ)/s := by
  have hp := Nat.div_pos hs hd
  refine ⟨s/d,hp,Nat.mul_div_le s d,?_⟩
  have h := Nat.mod_add_div s d
  have hw := Nat.mod_lt s hd
  have hb := Nat.mul_le_mul_left d (show 1 ≤ s/d from hp)
  rw [Nat.mul_one] at hb
  have hs' := hd.trans_le hs
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2*(d:ℝ)),mul_assoc]
  exact_mod_cast (show s ≤ 2*(d*(s/d)) by omega)

private theorem Scale.level_bound (h : Scale l X p₀) :
    ∀ᶠ i in l, 4*(X i).m ≤ (X i).D := by
  filter_upwards [h.good,h.levels.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)]
    with i hi hm
  have := (div_lt_iff₀ hi.D_pos).mp hm
  linarith only [this]

private theorem Scale.depth_bound (h : Scale l X p₀) (hp : p₀ ∈ openSquare) :
    ∀ᶠ i in l, 16*(X i).D/(X i).s ≤ depth (X i).p := by
  have hd := Tension.depth_iff.mpr hp
  have hm : ∀ᶠ i in l, depth p₀ / 2 < depth (X i).p :=
    (Tension.continuous_depth.tendsto _ |>.comp h.slope).eventually
      (lt_mem_nhds (half_lt_self hd))
  filter_upwards [h.good,hm,h.flat.eventually_lt_const (show 0 < depth p₀ / 32 by positivity)]
    with i hi h₁ h₂
  rw [Scene.D,← mul_assoc,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hi.side.ne')]
  linarith only [h₁,h₂]

theorem Scale.equi (h : Scale l X p₀) (hp : p₀ ∈ openSquare) :
    EquiGrid l (fun i => (X i).s) (fun i => (X i).F) := by
  intro ε hε
  obtain ⟨a,c,C,ha,hc,hC,ht⟩ := Tension.full_local_bounds hp
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (64*(C*16^2/c))).sqrt
  rw [Real.sqrt_zero] at hlim
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hε)).exists
  let d := 16*2^k
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/(2*(d:ℝ)),by positivity,?_⟩
  have hnear := h.slope.eventually (ball_mem_nhds p₀ ha)
  filter_upwards [h.good,hnear,h.side.eventually (eventually_ge_atTop d),
    h.side.eventually (eventually_ge_atTop 8),h.level_bound,h.depth_bound hp,
    (h.modulus_limit hc hC k).eventually_lt_const hk'] with i hi hn hs hs' hl hm hu
  intro p hp q _ hq
  have hsup := (ht (X i).p (by rwa [← dist_eq_norm])).2.1
  obtain ⟨r,hr,hr',hδ⟩ := radius hd hs
  rw [show d = 16*2^k from rfl,mul_assoc] at hr'
  exact (hi.modulus_bound hs' hl hm hc hC.le hsup hr hk hr' hp (hq.trans hδ)).trans hu.le

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Approximation on the circle by real parts of holomorphic polynomials. -/

open Complex Metric Polynomial
open scoped ComplexConjugate

namespace AlternatingHeight.Heat.SmoothGrid

private theorem mono_product {n m : ℕ} (h : m ≤ n) (a b : ℂ) :
    ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 →
      (a * z^n).re * (b * z^m).re = (P.eval z).re := by
  refine ⟨monomial (n+m) (a*b/2) + monomial (n-m) (a*conj b/2), ?_⟩
  intro z hz
  have he : z^m * conj (z^m) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
  have h₁ : a*b/2 * z^(n+m) = (a*z^n) * (b*z^m) / 2 := by rw [pow_add]; ring
  have h₂ : a*conj b/2 * z^(n-m) = (a*z^n) * conj (b*z^m) / 2 := by
    rw [map_mul, show z^n = z^(n-m)*z^m by rw [← pow_add, Nat.sub_add_cancel h]]
    calc
      _ = a*conj b/2 * z^(n-m) * (z^m * conj (z^m)) := by rw [he, mul_one]
      _ = _ := by ring
  have pair (u v : ℂ) : u*v/2 + u*conj v/2 = u*(v.re : ℂ) := by
    rw [← add_div, ← mul_add, Complex.add_conj]
    push_cast
    ring
  rw [eval_add, eval_monomial, eval_monomial, h₁, h₂, pair, Complex.mul_re]
  simp

private theorem poly_product (P Q : ℂ[X]) :
    ∃ R : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 →
      (P.eval z).re * (Q.eval z).re = (R.eval z).re := by
  induction P using Polynomial.induction_on' with
  | add P P' hp hp' =>
    obtain ⟨R,hR⟩ := hp
    obtain ⟨R',hR'⟩ := hp'
    exact ⟨R+R', fun z hz => by simp only [eval_add, add_re, add_mul, hR z hz, hR' z hz]⟩
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add Q Q' hq hq' =>
      obtain ⟨R,hR⟩ := hq
      obtain ⟨R',hR'⟩ := hq'
      exact ⟨R+R', fun z hz => by simp only [eval_add, add_re, mul_add, hR z hz, hR' z hz]⟩
    | monomial m b =>
      simp only [eval_monomial]
      rcases le_total m n with h|h
      · exact mono_product h a b
      · obtain ⟨R,hR⟩ := mono_product h b a
        exact ⟨R, fun z hz => (mul_comm _ _).trans (hR z hz)⟩

private abbrev UnitCircle := ↥(sphere (0 : ℂ) 1)

private def realParts : Subalgebra ℝ C(UnitCircle, ℝ) where
  carrier := {f | ∃ P : ℂ[X], ∀ z : UnitCircle, f z = (P.eval z.val).re}
  algebraMap_mem' a := ⟨Polynomial.C (a:ℂ), fun z => by simp [_root_.algebraMap_apply]⟩
  add_mem' := by
    rintro f g ⟨P,hP⟩ ⟨Q,hQ⟩
    exact ⟨P+Q, fun z => by simp [hP,hQ]⟩
  mul_mem' := by
    rintro f g ⟨P,hP⟩ ⟨Q,hQ⟩
    obtain ⟨R,hR⟩ := poly_product P Q
    refine ⟨R, fun z => ?_⟩
    rw [ContinuousMap.mul_apply, hP, hQ]
    exact hR _ (by simp)

private theorem realParts_separates : realParts.SeparatesPoints := by
  intro x y h
  by_cases hr : x.val.re = y.val.re
  · refine ⟨_, ⟨⟨fun z => z.val.im, by fun_prop⟩, ?_, rfl⟩, ?_⟩
    · exact ⟨Polynomial.C (-I) * X, fun z => by simp⟩
    · exact fun hi => h (Subtype.ext (Complex.ext hr hi))
  · exact ⟨_, ⟨⟨fun z => z.val.re, by fun_prop⟩, ⟨X, fun z => by simp⟩, rfl⟩, hr⟩

theorem approx_circle {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1))
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 → |(P.eval z).re - f z| < ε := by
  let : CompactSpace UnitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    realParts realParts_separates _ (continuousOn_iff_continuous_domRestrict.mp hf) ε he
  obtain ⟨P,hP⟩ := g.property
  refine ⟨P, fun z hz => ?_⟩
  let u : UnitCircle := ⟨z, by simpa using hz⟩
  rw [← Real.norm_eq_abs, ← hP u]
  exact hg u

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Taylor estimates from the real boundary norm, by the Poisson formula. -/

open Complex InnerProductSpace Metric Polynomial
open scoped ComplexConjugate

namespace AlternatingHeight.Heat.SmoothGrid

private def part (P : ℂ[X]) (u : ℂ) : ℝ := (P.eval u).re

theorem harmonic_eval_re (P : ℂ[X]) (s : Set ℂ) :
    HarmonicOnNhd (fun z => (P.eval z).re) s :=
  fun x _ => ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) x (Set.mem_univ _)).harmonicAt_re

private theorem mean_part (P : ℂ[X]) :
    Real.circleAverage (part P) 0 1 = (P.eval 0).re :=
  (harmonic_eval_re P _).circleAverage_eq

private theorem cont_part (P : ℂ[X]) : ContinuousOn (part P) (sphere 0 |1|) :=
  (harmonic_eval_re P _).continuousOn

private theorem abs_mean {f : ℂ → ℝ} {b : ℝ} (hf : ContinuousOn f (sphere 0 |1|))
    (hb : ∀ u, ‖u‖ = 1 → |f u| ≤ b) :
    |Real.circleAverage f 0 1| ≤ b := by
  refine Real.abs_circleAverage_le_circleAverage_abs.trans
    (Real.circleAverage_mono_on_of_le_circle hf.abs.circleIntegrable' ?_)
  intro u hu
  exact hb u (by simpa using hu)

/-- The polynomial realizing the linear part of the real Poisson kernel. -/
private def linearPart (P : ℂ[X]) (z : ℂ) : ℂ[X] :=
  P.divX * C z + X * (C (conj (P.eval 0)) + P) * C (conj z)

private theorem linear_zero (P : ℂ[X]) (z : ℂ) :
    (linearPart P z).eval 0 = P.derivative.eval 0 * z := by
  simp [linearPart, ← coeff_zero_eq_eval_zero, coeff_divX, coeff_derivative]

private theorem linear_unit (P : ℂ[X]) (z u : ℂ) (hu : ‖u‖ = 1) :
    part (linearPart P z) u = (2*z/u).re * part P u := by
  have huc : u * conj u = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, hu]; simp
  have hx : P.divX.eval u = (P.eval u - P.eval 0) * conj u := by
    have e := congrArg (Polynomial.eval u) (divX_mul_X_add P)
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at e
    rw [← e, add_sub_cancel_right, mul_assoc, huc, mul_one]
  have he : 2*z/u = 2*z * conj u := by
    rw [div_eq_iff (norm_ne_zero_iff.mp (by rw [hu]; norm_num)), mul_assoc, mul_comm (conj u),
      huc, mul_one]
  simp only [part, linearPart, eval_add, eval_mul, eval_X, eval_C, hx, he]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Linear coefficient bound from the real boundary values. -/
theorem circle_derivative_le {P : ℂ[X]} (hP : ∀ u : ℂ, ‖u‖ = 1 → |(P.eval u).re| ≤ 2) :
    ‖P.derivative.eval 0‖ ≤ 5 := by
  have h (z : ℂ) : |(P.derivative.eval 0 * z).re| ≤ 4*‖z‖ := by
    rw [← linear_zero, ← mean_part]
    apply abs_mean (cont_part _)
    intro u hu
    rw [linear_unit P z u hu, abs_mul]
    refine (mul_le_mul (abs_re_le_norm _) (hP u hu) (abs_nonneg _) (norm_nonneg _)).trans ?_
    rw [norm_div, norm_mul, hu, div_one]
    norm_num
    linarith
  specialize h (conj (P.derivative.eval 0))
  rw [Complex.mul_conj, ofReal_re, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    Complex.norm_conj] at h
  nlinarith

private theorem kernel_bound {z u : ℂ} (hz : ‖z‖ ≤ 1/2) (hu : ‖u‖ = 1) :
    |((u+z)/(u-z)).re - 1 - (2*z/u).re| ≤ 4*‖z‖^2 := by
  have hd : 1/2 ≤ ‖u-z‖ := by linarith [norm_sub_norm_le u z]
  have h₁ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h₂ : u-z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have id : (u+z)/(u-z) - 1 - 2*z/u = 2*z^2 / (u*(u-z)) := by field_simp; ring
  rw [← Complex.one_re, ← sub_re, ← sub_re, id]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_pow, norm_mul, hu, one_mul,
    div_le_iff₀ (by linarith : 0 < ‖u-z‖)]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖z‖)]

/-- Uniform Taylor estimate using only the real part on the circle. -/
theorem circle_taylor_le {P : ℂ[X]} (hP : ∀ u : ℂ, ‖u‖ = 1 → |(P.eval u).re| ≤ 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    |(P.eval z).re - (P.eval 0).re - (P.derivative.eval 0 * z).re| ≤ 10 * ‖z‖^2 := by
  let F : ℂ → ℝ := fun u => ((u+z)/(u-z)).re * part P u
  have hF : Real.circleAverage F 0 1 = (P.eval z).re := by
    have h : z ∈ ball (0:ℂ) 1 := by simp; linarith
    simpa only [F, herglotzRieszKernel_fun_def, Pi.smul_def, Function.comp_def, sub_zero,
      smul_eq_mul, Pi.mul_def, part] using
      (harmonic_eval_re P (closedBall 0 1)).circleAverage_re_herglotzRieszKernel_smul h
  have hFc : ContinuousOn F (sphere 0 |1|) := by
    have hn : ∀ u ∈ sphere (0:ℂ) |1|, u-z ≠ 0 := by
      intro u hu he
      rw [sub_eq_zero.mp he] at hu
      simp at hu
      linarith
    exact (Complex.continuous_re.comp_continuousOn
      ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) hn)).mul
      (cont_part P)
  have hc := hFc.sub (cont_part P)
  rw [← hF, ← mean_part, ← linear_zero, ← mean_part,
    ← Real.circleAverage_sub hFc.circleIntegrable' (cont_part P).circleIntegrable',
    ← Real.circleAverage_sub hc.circleIntegrable' (cont_part _).circleIntegrable']
  apply abs_mean (hc.sub (cont_part _))
  intro u hu
  simp only [Pi.sub_apply, F, linear_unit P z u hu]
  rw [show ((u+z)/(u-z)).re * part P u - part P u - (2*z/u).re * part P u =
      (((u+z)/(u-z)).re - 1 - (2*z/u).re) * part P u by ring, abs_mul]
  refine (mul_le_mul (kernel_bound hz hu) (hP u hu) (abs_nonneg _) (by positivity)).trans ?_
  nlinarith [sq_nonneg ‖z‖]

/-- All the estimates needed for an affine approximation on a smaller disk. -/
theorem approx_circle_bounded {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1))
    (hb : ∀ u : ℂ, ‖u‖ = 1 → |f u| ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → |(P.eval z).re - f z| < ε) ∧
      ‖P.derivative.eval 0‖ ≤ 5 ∧ (∀ z : ℂ, ‖z‖ ≤ 1/2 →
        |(P.eval z).re - (P.eval 0).re - (P.derivative.eval 0 * z).re| ≤ 10 * ‖z‖^2) := by
  obtain ⟨P,hP⟩ := approx_circle hf (lt_min he zero_lt_one)
  have hp (u : ℂ) (hu : ‖u‖ = 1) : |(P.eval u).re| ≤ 2 := by
    have h := (lt_min_iff.mp (hP u hu)).2
    linarith [abs_sub_abs_le_abs_sub (P.eval u).re (f u), hb u hu]
  exact ⟨P, fun z hz => (lt_min_iff.mp (hP z hz)).1, circle_derivative_le hp,
    fun _ hz => circle_taylor_le hp hz⟩

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Comparison on the unit disk with quadratic perturbations of the real
parts of holomorphic polynomials. -/

open ASM.Paper ASM.Paper.Surface Metric Polynomial

namespace AlternatingHeight.Heat.SmoothGrid

def diskBarrier (P : ℂ[X]) (a b : ℝ) (u z : ℂ) : ℝ :=
  (P.eval z).re + a * (1 - ‖z‖^2) + b * ‖z - u‖^2

/-- Only this restricted family of tests is needed after the change of variables. -/
def DiskTests (f : ℂ → ℝ) : Prop :=
  ∀ (P : ℂ[X]) (a b : ℝ) (u : ℂ), ‖u‖ < 1 → ∀ r : ℝ, r = 1 ∨ r = -1 →
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ u →
      r * (f z - diskBarrier P a b u z) < r * (f u - diskBarrier P a b u u)) →
    0 ≤ r * (b - a)

variable {f : ℂ → ℝ} {P : ℂ[X]} {ε : ℝ}

private theorem compare_signed (hf : ContinuousOn f (closedBall 0 1)) (ht : DiskTests f)
    (he : 0 < ε) (hb : ∀ z : ℂ, ‖z‖ = 1 → |(P.eval z).re - f z| < ε)
    {r : ℝ} (hr : r = 1 ∨ r = -1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    r * (f z - (P.eval z).re) ≤ 2 * ε := by
  let g : ℂ → ℝ := fun w => r * (f w - (P.eval w).re) - ε * (1 - ‖w‖^2)
  have hg : ContinuousOn g (closedBall 0 1) := by
    have hc : Continuous (fun w => (P.eval w).re) :=
      continuousOn_univ.mp (harmonic_eval_re P Set.univ).continuousOn
    unfold g
    fun_prop
  obtain ⟨u,hu,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0, by simp⟩ hg
  have hle : ‖u‖ ≤ 1 := by simpa using hu
  have heq : ‖u‖ = 1 := by
    by_contra h
    have hlt := lt_of_le_of_ne hle h
    have htest := ht P (r*ε) (r*ε/2) u hlt r hr
    have ht' : 0 ≤ r * (r*ε/2 - r*ε) := by
      apply htest
      intro w hw hne
      have hm' : g w ≤ g u := hm (by simpa using hw)
      have hp : 0 < ε * ‖w-u‖^2 := by
        have := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        positivity
      simp only [g] at hm'
      simp only [diskBarrier, sub_self, norm_zero]
      rcases hr with rfl|rfl <;> linarith
    rcases hr with rfl|rfl <;> linarith
  have hmax : g z ≤ g u := hm (by simpa using hz)
  have hbu := abs_lt.mp (hb u heq)
  have hsq : 0 ≤ ε * ‖z‖^2 := by positivity
  simp only [g, heq, one_pow] at hmax
  rcases hr with rfl|rfl <;> linarith

theorem DiskTests.compare (ht : DiskTests f) (hf : ContinuousOn f (closedBall 0 1))
    (he : 0 < ε) (hb : ∀ z : ℂ, ‖z‖ = 1 → |(P.eval z).re - f z| < ε)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : |f z - (P.eval z).re| ≤ 2 * ε := by
  have h₁ := compare_signed hf ht he hb (Or.inl rfl) hz
  have h₂ := compare_signed hf ht he hb (Or.inr rfl) hz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem DiskTests.affine (ht : DiskTests f) (hf : ContinuousOn f (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → |f z| ≤ 1) (he : 0 < ε) :
    ∃ b : ℝ, ∃ D : ℂ, ‖D‖ ≤ 5 ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      |f z - (b + (D*z).re)| ≤ 2 * ε + 10 * ‖z‖^2 := by
  obtain ⟨Q,hQ,hD,hT⟩ := approx_circle_bounded (hf.mono sphere_subset_closedBall) hb he
  refine ⟨(Q.eval 0).re, Q.derivative.eval 0, hD, fun z hz => ?_⟩
  have h₁ := ht.compare hf he hQ (show ‖z‖ ≤ 1 by linarith)
  have h₂ := hT z hz
  rw [show f z - ((Q.eval 0).re + (Q.derivative.eval 0*z).re) =
    (f z - (Q.eval z).re) + ((Q.eval z).re - (Q.eval 0).re - (Q.derivative.eval 0*z).re) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Scaling the disk estimate to a fixed inner ball in the original coordinates. -/

open ASM.Paper ASM.Paper.Surface Metric

namespace AlternatingHeight.Heat.SmoothGrid

private def realLinear (K : Plane →L[ℝ] ℂ) (D : ℂ) : Flux :=
  Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ D).comp K)

private theorem realLinear_bound (K : Plane →L[ℝ] ℂ) {D : ℂ} (hD : ‖D‖ ≤ 5) :
    ‖realLinear K D‖ ≤ 5 * (‖K‖ + 1) := by
  refine (realLinear K D).opNorm_le_bound (by positivity) ?_
  intro x
  change ‖(D * K x).re‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hD ((K.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))) (norm_nonneg _) (by norm_num)

private theorem small_scale (K : Plane →L[ℝ] ℂ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧ ∀ x ∈ closedBall (0:Plane) θ,
      ‖K x‖ ≤ 1/2 ∧ 10 * ‖K x‖^2 ≤ θ/32 := by
  let M := ‖K‖ + 1
  have hM : 1 ≤ M := by simp [M]
  have hM' : 0 < M := by linarith
  let θ := 1 / (512 * M^2)
  have hθ : 0 < θ := by unfold θ; positivity
  have hid : 512 * M^2 * θ = 1 := by unfold θ; field_simp
  have hle : M * θ ≤ 1/512 := by
    have hm : M ≤ M^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm hθ.le]
  refine ⟨θ,hθ,by nlinarith,?_⟩
  intro x hx
  have hx' : ‖x‖ ≤ θ := by simpa using hx
  have h : ‖K x‖ ≤ M * θ := (K.le_opNorm_of_le hx').trans
    (mul_le_mul_of_nonneg_right (by unfold M; linarith) hθ.le)
  refine ⟨by linarith,?_⟩
  have hsq : ‖K x‖^2 ≤ (M * θ)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [congrArg (fun t : ℝ => t * θ) hid]

theorem disk_flatness (K : Plane →L[ℝ] ℂ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < C ∧ ∀ f : ℂ → ℝ,
      ContinuousOn f (closedBall 0 1) → (∀ z : ℂ, ‖z‖ = 1 → |f z| ≤ 1) → DiskTests f →
      ∃ b : ℝ, ∃ L : Flux, ‖L‖ ≤ C ∧
        ∀ x ∈ closedBall (0:Plane) θ, |f (K x) - (b + L x)| ≤ θ/16 := by
  obtain ⟨θ,hθ,hθ',hs⟩ := small_scale K
  refine ⟨θ,5 * (‖K‖ + 1),hθ,hθ',by positivity,?_⟩
  intro f hf hb ht
  obtain ⟨b,D,hD,hd⟩ := ht.affine hf hb (show 0 < θ/64 by positivity)
  refine ⟨b,realLinear K D,realLinear_bound K hD,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := hs x hx
  exact (hd (K x) h₁).trans (by linarith)

namespace DiskScale

variable (J : Plane ≃L[ℝ] ℂ) (ρ : ℝ)

def toDisk : Plane →L[ℝ] ℂ := ρ⁻¹ • J.toContinuousLinearMap

def fromDisk (z : ℂ) : Plane := J.symm (ρ • z)

theorem toDisk_apply (x : Plane) : toDisk J ρ x = J x / ρ := by
  simp [toDisk,Complex.real_smul,div_eq_mul_inv,mul_comm]

theorem continuous_fromDisk : Continuous (fromDisk J ρ) := by unfold fromDisk; fun_prop

theorem left_inv (hρ : 0 < ρ) (x : Plane) : fromDisk J ρ (toDisk J ρ x) = x := by
  change J.symm (ρ • (ρ⁻¹ • J x)) = x
  rw [smul_inv_smul₀ hρ.ne', J.symm_apply_apply]

theorem right_inv (hρ : 0 < ρ) (z : ℂ) : toDisk J ρ (fromDisk J ρ z) = z := by
  change ρ⁻¹ • J (J.symm (ρ • z)) = z
  rw [J.apply_symm_apply, inv_smul_smul₀ hρ.ne']

theorem exists_radius : ∃ ρ : ℝ, 0 < ρ ∧
    Set.MapsTo (fromDisk J ρ) (closedBall 0 1) (ball 0 (1/8)) := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (J.symm.continuousAt (x := 0))
    (1/8) (by norm_num)
  refine ⟨δ/2,by positivity,?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have hd : dist ((δ/2) • z) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith
  simpa [fromDisk,mem_ball] using h hd

end DiskScale
end AlternatingHeight.Heat.SmoothGrid
