module

public import ASMCLT.Heat.TiltUpper
public import ASMCLT.Heat.SpatialMeanLaw

@[expose] public section

noncomputable section
/-! Tilted site averages are positive linear averages. Invariance of the
site variable on the lifted torus does not require a constant bias. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus.TiltLocal

variable {N : ℕ} [NeZero N] {k : Lattice} {g : Lattice → ℝ}
    {F G : Period N k → Lattice → ℝ}

theorem pos (g : Lattice → ℝ) (u : Period N k) : 0 < tiltProb g u := by
  have : Nonempty (Period N k) := ⟨u⟩
  exact div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

theorem site_sub (g : Lattice → ℝ) (F G : Period N k → Lattice → ℝ) :
    siteAvg N g (fun u x => F u x - G u x) = siteAvg N g F - siteAvg N g G := by
  simp only [siteAvg_prob,expect_sub_distrib,mul_sub,sum_sub_distrib]

theorem site_add (g : Lattice → ℝ) (F G : Period N k → Lattice → ℝ) :
    siteAvg N g (fun u x => F u x + G u x) = siteAvg N g F + siteAvg N g G := by
  simp only [siteAvg_prob,expect_add_distrib,mul_add,sum_add_distrib]

theorem site_mul (g : Lattice → ℝ) (a : ℝ) (F : Period N k → Lattice → ℝ) :
    siteAvg N g (fun u x => a * F u x) = a * siteAvg N g F := by
  simp only [siteAvg_prob,← mul_expect,mul_sum,mul_left_comm a]

theorem site_abs (g : Lattice → ℝ) (F : Period N k → Lattice → ℝ) :
    |siteAvg N g F| ≤ siteAvg N g (fun u x => |F u x|) := by
  rw [siteAvg_prob,siteAvg_prob]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul,abs_of_pos (pos g u)]
  exact mul_le_mul_of_nonneg_left (abs_expect_le ..) (pos g u).le

theorem site_mono (g : Lattice → ℝ) (h : ∀ u x, F u x ≤ G u x) :
    siteAvg N g F ≤ siteAvg N g G := by
  rw [siteAvg_prob,siteAvg_prob]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => h u x)
    (pos g u).le

theorem site_sum {ι : Type*} (T : Finset ι) (g : Lattice → ℝ)
    (F : ι → Period N k → Lattice → ℝ) :
    siteAvg N g (fun u x => ∑ z ∈ T, F z u x) = ∑ z ∈ T, siteAvg N g (F z) := by
  simp only [siteAvg_prob,expect_sum_comm,mul_sum]
  rw [sum_comm]

theorem site_expect {ι : Type*} (T : Finset ι) (g : Lattice → ℝ)
    (F : ι → Period N k → Lattice → ℝ) :
    siteAvg N g (fun u x => 𝔼 z ∈ T, F z u x) = 𝔼 z ∈ T, siteAvg N g (F z) := by
  simp only [expect_eq_sum_div_card,div_eq_inv_mul]
  rw [site_mul,site_sum]

theorem site_shift (g : Lattice → ℝ) (d : Lattice) (h : ∀ u, Cycle N (F u)) :
    siteAvg N g (fun u x => F u (x+d)) = siteAvg N g F := by
  rw [siteAvg_prob,siteAvg_prob]
  exact sum_congr rfl fun u _ => congrArg (tiltProb g u * ·)
    ((h u).expect_shift (NeZero.pos N) d)

theorem exchange (g : Lattice → ℝ) (F : Period N k → Lattice → ℝ) :
    siteAvg N g F = 𝔼 x ∈ fund N, ∑ u, tiltProb g u * F u x := by
  simp only [siteAvg_prob,expect_sum_comm,← mul_expect]

variable [Nonempty (Period N k)]

theorem prob_one (g : Lattice → ℝ) : ∑ u : Period N k, tiltProb g u = 1 := by
  rw [show (∑ u : Period N k, tiltProb g u) = (∑ u : Period N k, tilt g u) /
    ∑ u : Period N k, tilt g u by simp only [tiltProb,← sum_div]]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

theorem site_free (g f : Lattice → ℝ) :
    siteAvg N (k := k) g (fun _ x => f x) = 𝔼 x ∈ fund N, f x := by
  rw [siteAvg_prob,← sum_mul,prob_one,one_mul]

theorem site_const (g : Lattice → ℝ) (a : ℝ) :
    siteAvg N (k := k) g (fun _ _ => a) = a := by
  rw [site_free,expect_const (fund_pos (NeZero.pos N))]

end AlternatingHeight.Heat.Torus.TiltLocal

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Torus.TiltLocal
open Moves Embed SmoothGrid

section
/-! Apply a path bound to the expectation of the absolute height error.
Every step then uses the same averaged gradient estimate, with no
maximum over the torus. -/

variable {N r m : ℕ} [NeZero N] {k z : Lattice} {g C : Lattice → ℝ}
    {t : Lattice → Plane →L[ℝ] ℝ} {a c L ε : ℝ}

def predicted (C : Lattice → ℝ) (x : Lattice) :=
  Embed.plane (SmoothGrid.grad C x).1 (SmoothGrid.grad C x).2

def discrepancy (C v : Lattice → ℝ) (x z : Lattice) :=
  v (x+z) - v x - predicted C x z

def coarse (r : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :=
  ‖SmoothGrid.grad (average (r^2) (height u)) x - SmoothGrid.grad C x‖

omit [NeZero N] in
private theorem cycle_coarse (hC : Trace N k C) (hr : 0 < r) (u : Period N k) :
    Cycle N (coarse r C u) := by
  have ht : Trace N k (average (r^2) (height u)) := by
    intro x i
    simp only [average,add_right_comm x (N • i),height_trace u _ i,
      expect_add_distrib,expect_const (cells_nonempty (pow_pos hr 2))]
  intro x i
  rw [coarse,coarse,ht.grad_cycle x i,hC.grad_cycle x i]

omit [NeZero N] in
private theorem step_error (h : Profile N k C t a c L) (hL : 0 ≤ L)
    (hz : z ∈ latticeBox m m) (x : Lattice) (v : Lattice → ℝ)
    {d : Lattice} (hd : d = ex ∨ d = ey) :
    |discrepancy C v x (z+d) - discrepancy C v x z| ≤
      ‖SmoothGrid.grad v (x+z) - SmoothGrid.grad C (x+z)‖ + 2*m*(L/N) := by
  have hc := lattice_lip (div_nonneg hL (Nat.cast_nonneg _)) h.change x hz
  have hs := norm_sub_le_norm_sub_add_norm_sub (SmoothGrid.grad v (x+z))
    (SmoothGrid.grad C (x+z)) (SmoothGrid.grad C x)
  have he := hs.trans (add_le_add_right hc _)
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at he
  rcases hd with rfl|rfl
  · refine le_trans (le_of_eq ?_) he.1
    congr 1
    simp [discrepancy,predicted,Embed.plane,SmoothGrid.grad,SmoothGrid.diff,ex,add_assoc]
    ring
  refine le_trans (le_of_eq ?_) he.2
  congr 1
  simp [discrepancy,predicted,Embed.plane,SmoothGrid.grad,SmoothGrid.diff,ey,add_assoc]
  ring

variable [Nonempty (Period N k)]

private theorem coarse_point (h : Profile N k C t a c L) (hL : 0 ≤ L) (hr : 0 < r)
    (he : 0 ≤ ε) (hc : siteAvg N g (coarse (k := k) r C) ≤ ε)
    (hz : z ∈ latticeBox m m) :
    siteAvg N (k := k) g (fun u x => |discrepancy C (average (r^2) (height u)) x z|) ≤
      2*m*(ε + 2*m*(L/N)) := by
  let D (z : Lattice) (u : Period N k) (x : Lattice) :=
    |discrepancy C (average (r^2) (height u)) x z|
  let F (z : Lattice) := siteAvg N g (D z)
  have hf (y) (hy : y ∈ latticeBox m m) (d) (hd : d = ex ∨ d = ey) :
      |F (y+d) - F y| ≤ ε + 2*m*(L/N) := by
    rw [show F (y+d) - F y = _ from (site_sub g (D (y+d)) (D y)).symm]
    apply (site_abs _ _).trans
    apply le_trans (b := siteAvg N (k := k) g
      (fun u x => coarse r C u (x+y) + 2*m*(L/N)))
    · exact site_mono g fun u x =>
        (abs_abs_sub_abs_le ..).trans (step_error h hL hy x _ hd)
    rw [site_add,site_const,site_shift g y (cycle_coarse h.trace hr)]
    exact add_le_add_left hc _
  have hz₀ : F 0 = 0 := by
    simp only [F,D,discrepancy,predicted,Embed.plane,add_zero,Prod.fst_zero,
      Prod.snd_zero,Int.cast_zero,mul_zero,sub_self,abs_zero,site_const]
  have hb := SmoothGrid.path_bound F (by positivity : 0 ≤ ε + 2*m*(L/N)) hf hz
  rw [hz₀,sub_zero] at hb
  exact (le_abs_self _).trans hb

theorem point (h : Profile N k C t a c L) (hL : 0 ≤ L) (hr : 0 < r)
    (he : 0 ≤ ε) (hc : siteAvg N g (coarse (k := k) r C) ≤ ε)
    (hz : z ∈ latticeBox m m) :
    siteAvg N (k := k) g (fun u x => |discrepancy C (height u) x z|) ≤
      2*m*(ε + 2*m*(L/N)) + 4*(r:ℝ)^2 := by
  refine (site_mono (G := fun u x => |discrepancy C (average (r^2) (height u)) x z| +
    4*(r:ℝ)^2) g ?_).trans ?_
  · intro u x
    have hx := (height_valid u).average_close (pow_pos hr 2) x
    have hy := (height_valid u).average_close (pow_pos hr 2) (x+z)
    rw [Nat.cast_pow,abs_le] at hx hy
    unfold discrepancy
    rw [abs_le]
    have ha := le_abs_self (average (r^2) (height u) (x+z) -
      average (r^2) (height u) x - predicted C x z)
    have hb := neg_le_abs (average (r^2) (height u) (x+z) -
      average (r^2) (height u) x - predicted C x z)
    constructor <;> linarith only [hx,hy,ha,hb]
  rw [site_add,site_const]
  exact add_le_add_left (coarse_point h hL hr he hc hz) _
end

section
/-! A finite net of offsets converts pointwise averaged control into
uniform trace control. The net size depends only on the tolerance. -/

variable {N r m j d : ℕ} {k z : Lattice} {g C : Lattice → ℝ}
    {t : Lattice → Plane →L[ℝ] ℝ} {a c L ε : ℝ}

private theorem grid (hj : 0 < j) (hz : z ∈ latticeBox (j*d) (j*d)) :
    ∃ y ∈ Moves.box d, ∃ v ∈ latticeBox j j, z = j • y + v := by
  obtain ⟨y,hy⟩ := lift_rep j z
  have hv := mem_fund.mp (rep_mem hj z)
  refine ⟨y,?_,rep j z,box_membership.mpr ⟨hv.1,hv.2.2.1.le,hv.2.1,hv.2.2.2.le⟩,
    hy.trans (add_comm _ _)⟩
  have hx := box_membership.mp hz
  have hl := congrArg Prod.fst hy
  have hr := congrArg Prod.snd hy
  simp only [Prod.fst_add,Prod.snd_add,nsmul_eq_mul,
    Nat.cast_mul] at hl hr hx
  have h (u v b : ℤ) (he : u = v + j*b) (hu : 0 ≤ u) (hu' : u ≤ j*d)
      (hv : 0 ≤ v) (hv' : v < j) : 0 ≤ b ∧ b ≤ d := by
    constructor
    · by_contra! hi
      have ht := mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) (Int.natCast_nonneg j)
      omega
    exact le_of_mul_le_mul_left (by omega : (j:ℤ)*b ≤ j*d) (by positivity)
  have h₁ := h _ _ _ hl hx.1 hx.2.1 hv.1 hv.2.2.1
  have h₂ := h _ _ _ hr hx.2.2.1 hx.2.2.2 hv.2.1 hv.2.2.2
  exact box_iff.mpr (box_membership.mpr ⟨h₁.1,h₁.2,h₂⟩)

private theorem anchor_mem {y : Lattice} (hy : y ∈ Moves.box d) :
    j • y ∈ latticeBox (j*d) (j*d) := by
  have h := box_membership.mp (box_iff.mp hy)
  apply box_membership.mpr
  simp only [Nat.cast_mul]
  exact ⟨mul_nonneg (Int.natCast_nonneg _) h.1,
    mul_le_mul_of_nonneg_left h.2.1 (Int.natCast_nonneg _),
    mul_nonneg (Int.natCast_nonneg _) h.2.2.1,
    mul_le_mul_of_nonneg_left h.2.2.2 (Int.natCast_nonneg _)⟩

private theorem oscillation (h : Profile N k C t a c L)
    (u : Period N k) (x b : Lattice) (hz : z ∈ latticeBox j j) :
    |discrepancy C (height u) x (b+z) - discrepancy C (height u) x b| ≤ 2*j := by
  let F (v : Lattice) := discrepancy C (height u) x (b+v)
  have hd (p) (_ : p ∈ latticeBox j j) (s) (hs : s = ex ∨ s = ey) :
      |F (p+s) - F p| ≤ 1 := by
    have he : F (p+s) - F p = SmoothGrid.diff (height u) s (x+(b+p)) -
        SmoothGrid.diff C s x := by
      rcases hs with rfl|rfl <;>
        simp [F,discrepancy,predicted,Embed.plane,SmoothGrid.grad,SmoothGrid.diff,
          ex,ey,add_assoc] <;> ring
    rw [he,abs_le]
    obtain ⟨h₁,h₂⟩ := (height_valid u).diff hs (x+(b+p))
    obtain ⟨h₃,h₄⟩ := h.valid.diff hs x
    constructor <;> linarith
  simpa only [F,add_zero,mul_one] using SmoothGrid.path_bound F zero_le_one hd hz

def deviation (m : ℕ) (C : Lattice → ℝ) (u : Period N k) (x : Lattice) :=
  Embed.error (predicted C x) (sample m (Period.shift x u))

private theorem net_bound (h : Profile N k C t a c L) (hj : 0 < j)
    (u : Period N k) (x : Lattice) :
    deviation (j*d) C u x ≤
      2*j + ∑ y ∈ Moves.box d, |discrepancy C (height u) x (j • y)| := by
  apply error_le_iff.mpr
  intro p hp
  rw [sample_read _ hp,Period.shift_H,Int.cast_sub]
  obtain ⟨y,hy,v,hv,hp'⟩ := grid hj (box_iff.mp hp)
  change |discrepancy C (height u) x p| ≤ _
  rw [hp']
  have hu := oscillation h u x (j • y) hv
  have ht := single_le_sum (f := fun y => |discrepancy C (height u) x (j • y)|)
    (fun _ _ => abs_nonneg _) hy
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans ((abs_abs_sub_abs_le ..).trans hu))).trans
    (add_le_add_right ht _)

variable [NeZero N] [Nonempty (Period N k)]

theorem deviation_bound (h : Profile N k C t a c L) (hL : 0 ≤ L) (hr : 0 < r)
    (he : 0 ≤ ε) (hc : siteAvg N g (coarse (k := k) r C) ≤ ε) (hj : 0 < j) :
    siteAvg N g (deviation (k := k) (j*d) C) ≤
      2*j + (#(Moves.box d):ℝ)*(2*((j*d:ℕ):ℝ)*(ε + 2*((j*d:ℕ):ℝ)*(L/N)) + 4*(r:ℝ)^2) := by
  apply (site_mono g (net_bound (d := d) h hj)).trans
  rw [site_add,site_const,site_sum]
  apply add_le_add_right
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => point h hL hr he hc (anchor_mem hy)
end

section
/-! Choose a single window, as large as desired, with a small
mean relative trace error in the limit over periods. -/

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]
    {k : ι → Lattice} [∀ i, Nonempty (Period (N i) (k i))]
    {g C : ι → Lattice → ℝ} {t : ι → Lattice → Plane →L[ℝ] ℝ} {a c L ε : ℝ}

theorem choose_scale (hN : Tendsto N l atTop) (hL : 0 ≤ L)
    (hp : ∀ i, Profile (N i) (k i) (C i) (t i) a c L)
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℕ in atTop, ∀ᶠ i in l,
      siteAvg (N i) (g i) (coarse (k := k i) r (C i)) ≤ η)
    (he : 0 < ε) (P : ℕ → Prop) (hP : ∀ᶠ m in atTop, P m) :
    ∃ m, 0 < m ∧ P m ∧ ∀ᶠ i in l,
      siteAvg (N i) (g i) (deviation (k := k i) m (C i)) ≤ ε*m := by
  obtain ⟨d,hd'⟩ := exists_nat_gt (4/ε)
  have hd₀ : 0 < d := Nat.cast_pos.mp (lt_trans (by positivity) hd')
  have h₁ : 4 < ε*d := (div_lt_iff₀' he).mp hd'
  let A : ℝ := #(Moves.box d)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  let κ := ε/(16*(A+1))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have h₂ : A*(8*κ) ≤ ε/2 := by
    have hx := div_mul_cancel₀ ε (show 16*(A+1) ≠ 0 by positivity)
    change κ * (16*(A+1)) = ε at hx
    linarith only [hx,hκ]
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop 0).and (hd κ hκ)).exists
  have hseq : Tendsto (fun j : ℕ => j*d) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hd₀) tendsto_id
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hseq
  obtain ⟨j,hj,hP',hj'⟩ := ((eventually_gt_atTop 0).and ((hseq.eventually hP).and
    (hlim.eventually (eventually_ge_atTop (4*(r:ℝ)^2/κ))))).exists
  let m := j*d
  have h₃ : 4*(r:ℝ)^2 ≤ (m:ℝ)*κ := (div_le_iff₀ hκ).mp hj'
  have h₄ : 2*(j:ℝ) ≤ ε*m/2 := by
    rw [show (m:ℝ) = (j:ℝ)*d by simp [m]]
    linarith only [mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α := ℝ) j)]
  refine ⟨m,mul_pos hj hd₀,hP',?_⟩
  have hx : Tendsto (fun i => 2*(m:ℝ)*(L/N i)) l (𝓝 0) := by
    have hn : Tendsto (fun i => L/(N i:ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    simpa only [mul_zero] using hn.const_mul (2*(m:ℝ))
  filter_upwards [hr',hx.eventually (gt_mem_nhds hκ)] with i hi hi'
  apply (deviation_bound (d := d) (hp i) hL hr hκ.le hi hj).trans
  have h₅ : κ + 2*(m:ℝ)*(L/N i) ≤ κ + κ := add_le_add_right (le_of_lt hi') _
  have h₆ : 2*(m:ℝ)*(κ + 2*(m:ℝ)*(L/N i)) + 4*(r:ℝ)^2 ≤ 8*κ*m := by
    linarith only [h₃,mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 2*(m:ℝ)),sq_nonneg (r:ℝ)]
  apply (add_le_add h₄ (mul_le_mul_of_nonneg_left h₆ hA)).trans
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) m)]
end

end AlternatingHeight.Heat.Torus.TiltLocal

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology
namespace AlternatingHeight.Heat.Torus.TiltLocal
open Moves Embed

section
/-! Compare the conditional mean on a mesoscopic square with the local
limit at the imposed slope. -/

variable {N m q : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
    {g w C : Lattice → ℝ} {a B D ε τ : ℝ} {F : Tile q → ℝ}

def target (F : Tile q → ℝ) (C : Lattice → ℝ) (x : Lattice) :=
  localLimit F (SmoothGrid.grad C x).1 (SmoothGrid.grad C x).2

def Accurate (F : Tile q → ℝ) (a ε τ : ℝ) (m : ℕ) :=
  ∀ {u v d : ℝ} {T : Tile m},
    u ∈ Set.Icc (2*(a/2)) (1-2*(a/2)) → v ∈ Set.Icc (2*(a/2)) (1-2*(a/2)) →
    NearTrace (Embed.plane u v) T d → d ≤ τ*m →
    |localMean F T - localLimit F u v| ≤ ε

omit [NeZero N] [Nonempty (Period N k)] in
private theorem estimate (ha : 0 < a) (he : 0 ≤ ε) (hτ : 0 < τ)
    (hm : 0 < m) (hD : 0 ≤ D) (hF : ∀ u, |F u| ≤ D)
    (hC : ∀ x, a ≤ AlternatingHeight.depth (SmoothGrid.grad C x))
    (h : Accurate F a ε τ m) (u : Period N k) (x : Lattice) :
    |localMean F (sample m (Period.shift x u)) - target F C x| ≤
      ε + ((D+D)/(τ*m)) * deviation m C u x := by
  have hx := hC x
  simp only [AlternatingHeight.depth,AlternatingHeight.fold,le_min_iff] at hx
  have h₁ : (SmoothGrid.grad C x).1 ∈ Set.Icc (2*(a/2)) (1-2*(a/2)) :=
    ⟨by linarith only [hx.1.1],by linarith only [hx.1.2]⟩
  have h₂ : (SmoothGrid.grad C x).2 ∈ Set.Icc (2*(a/2)) (1-2*(a/2)) :=
    ⟨by linarith only [hx.2.1],by linarith only [hx.2.2]⟩
  by_cases hd : deviation m C u x ≤ τ*m
  · have hp : 0 ≤ deviation m C u x := error_nonneg _ _
    exact (h h₁ h₂ (fun p hp => le_error _ _ (box_iff.mpr hp.1)) hd).trans
      (le_add_of_nonneg_right (by positivity))
  have hu : (SmoothGrid.grad C x).1 ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith only [hx.1.1,ha],by linarith only [hx.1.2,ha]⟩
  have hv : (SmoothGrid.grad C x).2 ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith only [hx.2.1,ha],by linarith only [hx.2.2,ha]⟩
  apply ((abs_sub _ _).trans (add_le_add (localMean_bound F hF _)
    (localLimit_bound F hF hu hv))).trans
  apply le_add_of_nonneg_of_le he
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_not_ge hd)
    (show 0 ≤ (D+D)/(τ*m) by positivity))
  exact (div_mul_cancel₀ _ (by positivity)).symm.le

theorem mean_cost (ha : 0 < a) (he : 0 < ε) (hτ : 0 < τ)
    (hm : 0 < m) (hB : 0 ≤ B) (hw : ∀ x, |w x| ≤ B)
    (hD : 0 < D) (hF : ∀ u, |F u| ≤ D)
    (hC : ∀ x, a ≤ AlternatingHeight.depth (SmoothGrid.grad C x))
    (h : Accurate F a ε τ m)
    (hd : siteAvg N g (deviation (k := k) m C) ≤ ε*τ/(D+D)*m) :
    |siteAvg N (k := k) g (fun u x => w x *
      (localMean F (sample m (Period.shift x u)) - target F C x))| ≤ B * (ε+ε) := by
  apply (site_abs _ _).trans
  apply le_trans (b := siteAvg N (k := k) g (fun u x => B *
    (ε + ((D+D)/(τ*m)) * deviation m C u x)))
  · apply site_mono
    intro u x
    rw [abs_mul]
    exact mul_le_mul (hw _) (estimate ha he.le hτ hm hD.le hF hC h _ _) (abs_nonneg _) hB
  rw [site_mul,site_add,site_const,site_mul]
  apply mul_le_mul_of_nonneg_left _ hB
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hd (show 0 ≤ (D+D)/(τ*m) by positivity)).trans_eq
    (by field_simp)
end

section
/-! Conditioning the tilted law on the exterior of a fixed square.
The log weight varies by at most the number of sites in the square
times the oscillation of a filling times the field bound. -/

variable {N m : ℕ} [NeZero N] {k : Lattice} {g : Lattice → ℝ}
    {B D : ℝ}

def price (B : ℝ) (m : ℕ) := (#(Moves.box m):ℝ) * (B * (2*m))

omit [NeZero N] in
private theorem support (x : Lattice) (u : Period N k) (v : Fiber m u) (p : Lattice)
    (hp : p ∈ fund N) (hne : v.val.H (x+p) ≠ u.H (x+p)) :
    p ∈ (Moves.box m).image (fun z => rep N (z-x)) ∧
    |(v.val.H (x+p):ℝ) - u.H (x+p)| ≤ 2*m := by
  have hx : ¬ ∀ i, x+p ∉ (window N m i).core := fun h => hne (v.property h)
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  let z := x+p-N • i
  have hz : z ∈ Moves.box m := box_iff.mpr ((window N m i).core_subset hi)
  have he : x+p = z+N • i := (sub_add_cancel _ _).symm
  refine ⟨mem_image.mpr ⟨z,hz,?_⟩,?_⟩
  · exact (same_rep.mpr ⟨-i,show z-x = p+N • (-i) by
      dsimp [z]; rw [smul_neg]; abel⟩).trans (rep_eq hp)
  have hv := tile_bounds (sample m v.val) hz
  have hu := tile_bounds (sample m u) hz
  rw [sample_read _ hz] at hv hu
  rw [he,v.val.wind,u.wind,Int.cast_add,Int.cast_add,add_sub_add_right_eq_sub,abs_le]
  constructor <;> linarith

omit [NeZero N] in
theorem bias_fiber (hg : ∑ p ∈ fund N, g p = 0) (hB : 0 ≤ B)
    (hb : ∀ p ∈ fund N, |g p| ≤ B) (x : Lattice) (u : Period N k) (v : Fiber m u) :
    |bias g (Period.shift x v.val) - bias g (Period.shift x u)| ≤ price B m / N := by
  let T := (fund N).filter fun p => v.val.H (x+p) ≠ u.H (x+p)
  have ht : T ⊆ (Moves.box m).image (fun z => rep N (z-x)) :=
    fun p hp => (support x u v p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
  have hc : (#T:ℝ) ≤ #(Moves.box m) := Nat.cast_le.mpr ((card_le_card ht).trans card_image_le)
  simp only [bias,Period.shift_H,Int.cast_sub,mul_sub,sum_sub_distrib,← sum_mul,
    hg,zero_mul,sub_zero]
  rw [← sub_div,← sum_sub_distrib,abs_div,Nat.abs_cast]
  simp_rw [← mul_sub]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ = ∑ p ∈ T, |g p * ((v.val.H (x+p):ℝ) - u.H (x+p))| := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro p hp h
      have he : v.val.H (x+p) = u.H (x+p) := by
        by_contra hne
        exact h (mem_filter.mpr ⟨hp,hne⟩)
      simp [he]
    _ ≤ ∑ _ ∈ T, B*(2*m) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hne⟩ := mem_filter.mp hp
      rw [abs_mul]
      exact mul_le_mul (hb p hp) (support x u v p hp hne).2 (abs_nonneg _) hB
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem exp_ratio {s d : ℝ} (h : |s| ≤ d) : |Real.exp s - 1| ≤ Real.exp d - 1 := by
  have hp := Real.exp_le_exp.mpr (abs_le.mp h).2
  have hq := Real.exp_le_exp.mpr (show -s ≤ d by linarith [(abs_le.mp h).1])
  rw [abs_le]
  constructor
  · linarith [Real.add_one_le_exp s,Real.add_one_le_exp (-s)]
  linarith

private theorem prob_fiber (hg : ∑ p ∈ fund N, g p = 0) (hB : 0 ≤ B)
    (hb : ∀ p ∈ fund N, |g p| ≤ B) (x : Lattice) (u : Period N k) (v : Fiber m u) :
    |tiltProb g (Period.shift x v.val) - tiltProb g (Period.shift x u)| ≤
      tiltProb g (Period.shift x u) * (Real.exp (price B m / N) - 1) := by
  have he : tiltProb g (Period.shift x v.val) =
      tiltProb g (Period.shift x u) *
      Real.exp (bias g (Period.shift x v.val) - bias g (Period.shift x u)) := by
    rw [tiltProb,tiltProb,tilt,tilt,div_mul_eq_mul_div,← Real.exp_add,add_sub_cancel]
  rw [he,← mul_sub_one,abs_mul,abs_of_pos (pos g _)]
  exact mul_le_mul_of_nonneg_left (exp_ratio (bias_fiber hg hB hb x u v)) (pos g _).le

variable [Nonempty (Period N k)]

private theorem resample_sum (m : ℕ) (F : Period N k → ℝ) :
    ∑ u, 𝔼 v : Fiber m u, F v.val = ∑ u, F u := by
  have h : Equivalence (fun v u : Period N k => Set.EqOn v.H u.H (exterior N m)) :=
    ⟨fun _ _ _ => rfl, fun h => h.symm, fun h g => h.trans g⟩
  have he := Embed.resample h F
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card] at he
  exact (div_left_inj' (by positivity : (Fintype.card (Period N k):ℝ) ≠ 0)).mp he

theorem resample_bound (hg : ∑ p ∈ fund N, g p = 0) (hB : 0 ≤ B)
    (hb : ∀ p ∈ fund N, |g p| ≤ B) (x : Lattice) (F : Period N k → ℝ)
    (hF : ∀ u, |F u| ≤ D) (m : ℕ) :
    |∑ u, tiltProb g u * (F (Period.shift x u) -
      𝔼 v : Fiber m (Period.shift x u), F v.val)| ≤
      (Real.exp (price B m / N) - 1) * D := by
  let p (u : Period N k) := tiltProb g (Period.shift (-x) u)
  let G (u : Period N k) := p u * (F u - 𝔼 v : Fiber m u, F v.val)
  have hs : ∑ u, p u = 1 := (Equiv.sum_comp (Period.translate (-x)) (tiltProb g)).trans (prob_one g)
  have he : (∑ u, tiltProb g u * (F (Period.shift x u) -
        𝔼 v : Fiber m (Period.shift x u), F v.val)) = ∑ u, G u := by
    rw [← Equiv.sum_comp (Period.translate x) G]
    exact sum_congr rfl fun u _ => by
      change _ = G (Period.shift x u)
      unfold G
      simp only [p,Period.unshift]
  rw [he]
  simp only [G,mul_sub,sum_sub_distrib]
  rw [← resample_sum m (fun u => p u * F u),← sum_sub_distrib]
  let b := (Real.exp (price B m / N) - 1) * D
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ u, p u * b) _ (by rw [← sum_mul,hs,one_mul])
  refine sum_le_sum fun u _ => ?_
  have : Nonempty (Fiber m u) := ⟨⟨u,fun _ _ => rfl⟩⟩
  rw [mul_expect,← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun v _ => ?_)
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul (prob_fiber hg hB hb (-x) u v) (hF v.val) (abs_nonneg _)
    ((abs_nonneg _).trans (prob_fiber hg hB hb (-x) u v))).trans_eq (mul_assoc ..)
end

section
/-! Replace the tile at a typical site by the conditional middle-third
average on a larger fixed square. The two errors come from translating
the spatial weight and from the log oscillation of the tilt. -/

variable {N m q : ℕ} {k : Lattice} {g w : Lattice → ℝ}
    {B D ε : ℝ} {F : Tile q → ℝ}

def windowMean (F : Tile q → ℝ) (m : ℕ) (u : Period N k) :=
  𝔼 c ∈ centers m, F (sample q (Period.shift (c-Embed.corner m) u))

theorem centers_nonempty (m : ℕ) : (centers m).Nonempty :=
  card_pos.mp (by exact_mod_cast centers_pos m)

theorem window_bound (hF : ∀ u, |F u| ≤ D) (m : ℕ) (u : Period N k) :
    |windowMean F m u| ≤ D :=
  (abs_expect_le ..).trans (expect_le (centers_nonempty m) fun _ _ => hF _)

variable [NeZero N]

theorem window_fiber (F : Tile q → ℝ) (hm : m ≤ N) (hq : q ≤ m/3) (u : Period N k) :
    (𝔼 v : Fiber m u, windowMean F m v.val) = localMean F (sample m u) := by
  let f (T : boundaryClass (sample m u)) := localSum F (centers m) (board T.val)
  have he := Embed.uniform (sample m u) f
  dsimp only [f] at he
  simp only [board_trace] at he
  rw [localMean,he,← periodic_uniform hm u f,expect_div]
  refine expect_congr rfl fun v _ => ?_
  rw [windowMean,expect_eq_sum_div_card]
  change _ = localSum F (centers m) (board (sample m v.val)) / _
  congr 1
  exact sum_congr rfl fun c hc => congrArg F (restrict_sample v.val (centers_deep hq c hc)).symm

variable [Nonempty (Period N k)]

theorem window_cost (hg : ∑ p ∈ fund N, g p = 0) (hB : 0 ≤ B)
    (hb : ∀ p ∈ fund N, |g p| ≤ B) (hw : ∀ x, |w x| ≤ B) (hF : ∀ u, |F u| ≤ D)
    (hm : m ≤ N) (hq : q ≤ m/3) :
    |siteAvg N (k := k) g (fun u x => w x *
      (windowMean F m (Period.shift x u) - localMean F (sample m (Period.shift x u))))| ≤
      B * ((Real.exp (price B m / N) - 1) * D) := by
  rw [exchange]
  refine (abs_expect_le ..).trans (expect_le (fund_pos (NeZero.pos N)) fun x _ => ?_)
  simp only [mul_left_comm (tiltProb g _) (w x),← mul_sum,abs_mul,← window_fiber F hm hq]
  exact mul_le_mul (hw _) (resample_bound hg hB hb x _ (window_bound hF m) m)
    (abs_nonneg _) hB

theorem translated (g : Lattice → ℝ) (hcy : Cycle N w) (hD : 0 ≤ D)
    (hF : ∀ u, |F u| ≤ D) (d : Lattice)
    (hd : 𝔼 x ∈ fund N, |w (x+d) - w x| ≤ ε) :
    |siteAvg N (k := k) g (fun u x => w x * (F (sample q (Period.shift x u)) -
      F (sample q (Period.shift d (Period.shift x u)))))| ≤ D * ε := by
  let G (u : Period N k) (x : Lattice) := w x * F (sample q (Period.shift x u))
  have hG (u : Period N k) : Cycle N (G u) := by
    intro x j
    simp only [G,hcy x j,shift_cycle u x j]
  simp only [shift_add,mul_sub]
  rw [site_sub,← site_shift g d hG,← site_sub]
  apply (site_abs _ _).trans
  apply le_trans (b := siteAvg N (k := k) g (fun _ x => D * |w (x+d) - w x|))
  · apply site_mono
    intro u x
    dsimp only [G]
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hF _) (abs_nonneg _)
  rw [site_mul,site_free]
  exact mul_le_mul_of_nonneg_left hd hD

theorem translate_cost (g : Lattice → ℝ) (hcy : Cycle N w)
    (hD : 0 ≤ D) (hF : ∀ u, |F u| ≤ D)
    (hd : ∀ c ∈ centers m, 𝔼 x ∈ fund N, |w (x+(c-Embed.corner m)) - w x| ≤ ε) :
    |siteAvg N (k := k) g (fun u x => w x *
      (F (sample q (Period.shift x u)) - windowMean F m (Period.shift x u)))| ≤ D * ε := by
  let J (c : Lattice) (u : Period N k) (x : Lattice) :=
    w x * (F (sample q (Period.shift x u)) -
      F (sample q (Period.shift (c-Embed.corner m) (Period.shift x u))))
  have he (u : Period N k) (x : Lattice) :
      𝔼 c ∈ centers m, J c u x = w x *
        (F (sample q (Period.shift x u)) - windowMean F m (Period.shift x u)) := by
    simp only [J,← mul_expect,expect_sub_distrib,expect_const (centers_nonempty m),windowMean]
  simp_rw [← he]
  rw [site_expect]
  exact (abs_expect_le ..).trans (expect_le (centers_nonempty m)
    fun c hc => translated g hcy hD hF _ (hd c hc))
end

end AlternatingHeight.Heat.Torus.TiltLocal

end

noncomputable section
/-! Local law in a tilted torus. The gradient estimate enters only after
averaging over sites. The spatial weight is allowed to jump across slabs,
provided each fixed translate is close in mean. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves Embed TiltLocal

private theorem split_error {N : ℕ} [NeZero N] {k : Lattice} (g w : Lattice → ℝ)
    (A B C D : Period N k → Lattice → ℝ) :
    |siteAvg N g (fun u x => w x * (A u x - D u x))| ≤
    |siteAvg N g (fun u x => w x * (A u x - B u x))| +
    |siteAvg N g (fun u x => w x * (B u x - C u x))| +
    |siteAvg N g (fun u x => w x * (C u x - D u x))| := by
  simp only [mul_sub,site_sub]
  exact (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)

theorem local_law {ι : Type*} {l : Filter ι} (N : ι → ℕ) [∀ i, NeZero (N i)]
    (k : ι → Lattice) [∀ i, Nonempty (Period (N i) (k i))]
    {C : ι → Lattice → ℝ} {t : ι → Lattice → Plane →L[ℝ] ℝ} {a c L : ℝ}
    (g w : ι → Lattice → ℝ) {B : ℝ} (hN : Tendsto N l atTop) (ha : 0 < a) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hp : ∀ i, Profile (N i) (k i) (C i) (t i) a c L)
    (hg : ∀ i, ∑ x ∈ fund (N i), g i x = 0)
    (hgb : ∀ i x, x ∈ fund (N i) → |g i x| ≤ B)
    (hw : ∀ i x, |w i x| ≤ B) (hcy : ∀ i, Cycle (N i) (w i))
    (hslow : ∀ d : Lattice, Tendsto (fun i => 𝔼 x ∈ fund (N i), |w i (x+d) - w i x|) l (𝓝 0))
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℕ in atTop, ∀ᶠ i in l,
      siteAvg (N i) (k := k i) (g i) (fun u x =>
        ‖SmoothGrid.grad (SmoothGrid.average (r^2) (height u)) x - SmoothGrid.grad (C i) x‖) ≤ η)
    {q : ℕ} (F : Tile q → ℝ) :
    Tendsto (fun i => siteAvg (N i) (k := k i) (g i) (fun u x =>
      w i x * (F (sample q (Period.shift x u)) -
        localLimit F (SmoothGrid.grad (C i) x).1 (SmoothGrid.grad (C i) x).2))) l (𝓝 0) := by
  obtain ⟨D,hD,hF⟩ := tile_bounded F
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε / (D + 2*B + 2)
  have hη : 0 < η := by dsimp only [η]; positivity
  have ht : D*η + η + B*(η+η) < ε := by
    have hh : η * (D + 2*B + 2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hη,hh]
  obtain ⟨τ,hτ,hacc⟩ := localMean_limit F (half_pos ha) hη
  have hP : ∀ᶠ m : ℕ in atTop, q ≤ m/3 ∧ Accurate F a η τ m := by
    filter_upwards [eventually_ge_atTop (3*q),hacc] with m hq hm
    exact ⟨by omega,hm⟩
  obtain ⟨m,hm,⟨hq,hlocal⟩,hs⟩ :=
    choose_scale (g := g) hN hL hp hd (by positivity : 0 < η*τ/(D+D)) _ hP
  have hmove : ∀ᶠ i in l, ∀ z ∈ centers m,
      𝔼 x ∈ fund (N i), |w i (x+(z-Embed.corner m)) - w i x| ≤ η :=
    (eventually_all_finset _).mpr fun z _ =>
      ((hslow (z-Embed.corner m)).eventually (gt_mem_nhds hη)).mono fun _ hi => le_of_lt hi
  have htilt : Tendsto
      (fun i => B * ((Real.exp (price B m / N i) - 1) * D)) l (𝓝 0) := by
    have h₁ : Tendsto (fun i => price B m / N i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    simpa only [Function.comp_def,Real.exp_zero,sub_self,zero_mul,mul_zero] using
      ((((Real.continuous_exp.tendsto 0).comp h₁).sub_const 1).mul_const D).const_mul B
  filter_upwards [hN.eventually (eventually_ge_atTop m),hmove,hs,
    htilt.eventually (gt_mem_nhds hη)] with i hi hiw his hit
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ ht
  exact (split_error (k := k i) (g i) (w i)
    (fun u x => F (sample q (Period.shift x u))) (fun u x => windowMean F m (Period.shift x u))
    (fun u x => localMean F (sample m (Period.shift x u))) (fun _ x => target F (C i) x)).trans
    (add_le_add (add_le_add (translate_cost (g i) (hcy i) hD.le hF hiw)
      ((window_cost (hg i) hB (hgb i) (hw i) hF hi hq).trans (le_of_lt hit)))
      (mean_cost ha hη hτ hm hB (hw i) hD hF (hp i).depth hlocal his))

end AlternatingHeight.Heat.Torus
