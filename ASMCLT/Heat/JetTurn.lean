module

public import ASMCLT.Heat.ExteriorResponse
public import ASMCLT.Heat.JetModel

@[expose] public section

noncomputable section
/-! The projected corner likelihood has first moment one and second
moment at most two. The count comparison is needed at the same size. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Cyclic
open Moves Contour

variable {n : ℕ} {M N : ASM n} {p : Lattice}

def ratio (n : ℕ) := (Fintype.card (ASM n):ℝ) / Fintype.card (Corner n)

def likelihood (M : ASM n) : ℝ := if EndOne M then ratio n else 0

def bridge (M : ASM n) := project likelihood M

theorem corner_pos (hn : 0 < n) : 0 < (Fintype.card (Corner n) : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Fintype.card_congr (append m)]
  positivity

theorem likelihood_late (hn : 2 ≤ n) : Late (likelihood (n := n)) := by
  intro X Y h
  have eq : EndOne X ↔ EndOne Y := by
    unfold EndOne
    rw [h _ (Moves.subset (se_site hn)) (by simp only [se]; omega)]
  by_cases hx : EndOne X
  · rw [likelihood,likelihood,ite_eq_left hx,ite_eq_left (eq.mp hx)]
  rw [likelihood,likelihood,ite_eq_right hx,ite_eq_right (mt eq.mpr hx)]

theorem bridge_diag (hn : 2 ≤ n) (h : TraceEq M N) : bridge M = bridge N :=
  project_diag (likelihood_late hn) h

theorem likelihood_pair (hn : 0 < n) (G : ASM n → ℝ) :
    (𝔼 X, likelihood X * G X) = 𝔼 X : Corner n, G X.val := by
  have h : (∑ X, if EndOne X then G X else 0) = ∑ Y : Corner n, G Y.val := by
    rw [← sum_filter]
    exact sum_subtype _ (by simp) _
  simp only [Fintype.expect_eq_sum_div_card,likelihood,ite_mul,zero_mul]
  simp_rw [← mul_ite_zero]
  rw [← mul_sum,h,ratio]
  have := corner_pos hn
  field_simp

theorem bridge_sq (hn : 2 ≤ n) : (𝔼 X : ASM n, bridge X ^ 2) ≤ 2 := by
  have h (X : ASM n) :
      likelihood X * likelihood (Reflection.anti.asm X) =
        if EndOne X ∧ StartOne X then ratio n ^ 2 else 0 := by
    simp only [likelihood,anti_end hn]
    split_ifs <;> simp_all [sq]
  have ht : (∑ X : ASM n, if EndOne X ∧ StartOne X then ratio n ^ 2 else 0) =
      ∑ _ : Both n, ratio n ^ 2 := by
    rw [← sum_filter]
    exact sum_subtype _ (by simp) _
  rw [show (𝔼 X : ASM n, bridge X ^ 2) = _ from project_sq (likelihood_late hn)]
  simp only [Fintype.expect_eq_sum_div_card,h]
  rw [ht,sum_const,card_univ,nsmul_eq_mul,ratio]
  have := corner_pos (show 0 < n by omega)
  field_simp
  rw [mul_comm,mul_comm _ (2:ℝ)]
  exact_mod_cast corner_bound hn

theorem early_pair (hp : p ∈ sites n) (hd : p.1+p.2 ≤ (n:ℤ)) :
    (𝔼 X : ASM n, bridge X * (table X p : ℝ)) =
      𝔼 X : Corner n, (table X.val p : ℝ) := by
  have hn : 0 < n := by have := Moves.interior.mp hp; omega
  refine (project_pair _ _ ?_).trans (likelihood_pair hn (fun X => (table X p : ℝ)))
  intro X Y h
  rw [h p (Moves.subset hp) (by simp [late,not_lt.mpr hd])]

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
/-! The difference between two reflected corner likelihoods reads a
vertical increment on a board of one smaller size. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Cyclic
open Moves Contour Edge

variable {n : ℕ} {p : Lattice} {l : Filter ℕ} {O : Set Plane}

def drive (M : ASM n) := bridge M - bridge (Reflection.col.asm M)

theorem drive_mean (n : ℕ) : (𝔼 M : ASM n, drive M) = 0 := by
  simp only [drive,expect_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.expect_equiv (Reflection.col.matrices n) _ bridge
    (fun _ => rfl)).symm

theorem drive_sq (hn : 2 ≤ n) : (𝔼 M : ASM n, drive M ^ 2) ≤ 8 := by
  have he : (𝔼 M : ASM n, bridge (Reflection.col.asm M) ^ 2) =
      𝔼 M : ASM n, bridge M ^ 2 :=
    Fintype.expect_equiv (Reflection.col.matrices n) _ _ (fun _ => rfl)
  calc
    _ ≤ 𝔼 M : ASM n, (2 * bridge M ^ 2 + 2 * bridge (Reflection.col.asm M) ^ 2) := by
      apply expect_le_expect
      intro M _
      rw [drive]
      nlinarith [sq_nonneg (bridge M + bridge (Reflection.col.asm M))]
    _ ≤ 8 := by
      rw [expect_add_distrib,← mul_expect,← mul_expect,he]
      linarith [bridge_sq hn]

theorem col_table (X : ASM n) (hp : p ∈ Moves.box n) :
    table (Reflection.col.asm X) p = p.1 - table X (Reflection.col.site n p) := by
  have h := Reflection.col.table_asm X (Reflection.col.site_box.mpr hp)
  rw [Reflection.site_site] at h
  exact h

theorem mirror_pair (hp : p ∈ sites (n+1)) (hd : p.1 ≤ p.2) :
    (𝔼 X : ASM (n+1), bridge (Reflection.col.asm X) * (table X p : ℝ)) =
      𝔼 X : ASM n, (table X (p-ey) : ℝ) := by
  let G (Y : ASM (n+1)) := (table (Reflection.col.asm Y) p : ℝ)
  calc
    _ = 𝔼 X : ASM (n+1), bridge X * G X := by
      refine Fintype.expect_equiv (Reflection.col.matrices _) _ _ fun X => ?_
      simp only [G,Reflection.matrices,Equiv.coe_fn_mk,Reflection.asm_asm]
    _ = 𝔼 X : Corner (n+1), G X.val := by
      refine (project_pair likelihood G ?_).trans (likelihood_pair (Nat.succ_pos n) G)
      intro X Y h
      have hp' := Moves.subset hp
      simp only [G,col_table _ hp',h _ (Reflection.col.site_box.mpr hp') (by
        simp [late,Reflection.site]; omega)]
    _ = _ := by
      symm
      refine Fintype.expect_equiv ((Reflection.col.matrices n).trans (append n)) _ _
        fun X => ?_
      exact congrArg (Int.cast (R := ℝ)) (shifted_table X hp).symm

theorem drive_form (hp : p ∈ sites (n+1)) (hd : p.1 ≤ p.2)
    (ht : p.1 + p.2 ≤ ((n+1:ℕ):ℤ)) :
    (𝔼 X : ASM (n+1), drive X * (table X p : ℝ)) =
      𝔼 X : ASM n, ((table X p : ℝ) - table X (p-ey)) := by
  simp only [drive,sub_mul,expect_sub_distrib,mirror_pair hp hd,early_pair hp ht]
  congr 1
  symm
  exact Fintype.expect_equiv (append n) _ _
    (fun X => congrArg (Int.cast (R := ℝ)) (append_table X (inner_box hp)).symm)

theorem mesh_cut (hn : 0 < n) (p : Lattice)
    (h : (meshPoint n p).1 < (meshPoint n p).2 ∧
      (meshPoint n p).1 + (meshPoint n p).2 < 1) :
    p.1 < p.2 ∧ p.1 + p.2 < (n : ℤ) := by
  have h' : (0:ℝ) < n := by positivity
  simp only [meshPoint,← add_div,div_lt_div_iff_of_pos_right h',div_lt_iff₀ h',one_mul] at h
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

variable (W : ∀ n, ASM n)

def field (n : ℕ) (x : Board (sites n) (W n)) := drive x.val

theorem field_bound (hl : l ≤ atTop) : ∃ B : ℝ, ∀ᶠ n in l, (𝔼 x, (field W n x)^2) ≤ B := by
  refine ⟨8,?_⟩
  filter_upwards [(eventually_ge_atTop 2).filter_mono hl] with n hn
  exact (Fintype.expect_equiv (Board.full (W n)) _ (fun M => drive M ^ 2)
    (fun _ => rfl)).le.trans (drive_sq hn)

set_option maxHeartbeats 500000 in
theorem field_exterior (hl : l ≤ atTop)
    (ho : ∀ z ∈ O, z.1 < z.2 ∧ z.1 + z.2 < 1) : Exterior l O (field W) := by
  intro K _ hk
  filter_upwards [(eventually_ge_atTop 2).filter_mono hl] with n hn
  intro e he
  have hc (p) (hp : p ∈ e.support) :=
    mesh_cut (by omega : 0 < n) p (ho _ (hk (he p hp)))
  have h : TraceEq e.hi.val e.lo.val := fun p hp hd =>
    e.outside hp (fun hm => (hc p hm).2.ne hd)
  have hr : TraceEq (Reflection.col.asm e.hi.val) (Reflection.col.asm e.lo.val) := by
    intro p hp hd
    have h' : Reflection.col.site n p ∉ e.support := by
      intro hm
      have := (hc _ hm).1
      simp only [Reflection.site] at this
      omega
    rw [col_table _ hp,col_table _ hp,e.outside (Reflection.col.site_box.mpr hp) h']
  exact congrArg₂ (· - ·) (bridge_diag hn h) (bridge_diag hn hr)

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
/-! The vertical tile measures the second component of the slope exactly.
This follows from the translation-invariant mean on finite tori. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Cyclic
open Moves Contour Embed

variable {n : ℕ} {a b : ℝ} {f : Plane → ℝ}

def vertical (T : Tile 1) := (T.valAt ey : ℝ)

theorem ey_box : ey ∈ Moves.box 1 := in_box.mpr (by norm_num [ey])

theorem torus_vertical (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] :
    torus vertical N k = (k.2:ℝ) / N := by
  simp only [torus,vertical,sample_read _ ey_box]
  simpa only [Period.mean,ey,Int.cast_zero,Int.cast_one,mul_one,mul_zero,zero_add]
    using Period.mean_plane N k ey

theorem local_vertical (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    localLimit vertical a b = b := by
  by_contra h
  let ε := |localLimit vertical a b - b| / 3
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨σ,hs,ha',hb'⟩ := interior_margin ha hb
  obtain ⟨δ,hd,l,hl⟩ := torus_localLimit vertical hs he
  have ht : Tendsto (fun n : ℕ => min δ ε * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (lt_min hd he)
  obtain ⟨N,hN,hN'⟩ := ((eventually_gt_atTop l).and
    (ht.eventually (eventually_ge_atTop 2))).exists
  have hp : 0 < N := by omega
  obtain ⟨k,hk,he'⟩ := winding_exists hp (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
  let : NeZero N := ⟨hp.ne'⟩
  have h₀ : slopeError N k a b ≤ min δ ε :=
    le_of_mul_le_mul_right (he'.trans hN') (by positivity : (0:ℝ)<N)
  have h₁ := hl (N := N) (k := k) hN.le ha' hb' (h₀.trans (min_le_left ..))
  have h₂ : |(k.2:ℝ) / N - b| ≤ ε :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (h₀.trans (min_le_right ..))
  rw [torus_vertical,abs_sub_comm] at h₁
  have h₃ := (abs_sub_le (localLimit vertical a b) ((k.2:ℝ)/N) b).trans (add_le_add h₁ h₂)
  unfold ε at h₃ he
  linarith only [h₃,he]

def stepMean (n : ℕ) (p : Lattice) :=
  𝔼 M : ASM n, ((table M p : ℝ) - table M (p-ey))

theorem stepMean_bound (n : ℕ) (p : Lattice) : |stepMean n p| ≤ 1 := by
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun X _ => ?_)
  have h := (steps X (p-ey)).2.2
  rw [sub_add_cancel] at h
  rw [abs_le]
  constructor
  · exact_mod_cast (by omega : -1 ≤ table X p - table X (p-ey))
  · exact_mod_cast (by omega : table X p - table X (p-ey) ≤ 1)

def verticalSum (f : Plane → ℝ) (n : ℕ) :=
  (∑ p ∈ sites n, f (meshPoint n p) * stepMean n p) / (n:ℝ)^2

theorem vertical_limit (hf : Continuous f) (hc : HasCompactSupport f) (hd : tsupport f ⊆ liquid) :
    Tendsto (verticalSum f) atTop (𝓝 (∫ z, f z * (AlternatingHeight.grad candidate z).2)) := by
  have hi : (∫ z, f z * spatialLimit vertical z) =
      ∫ z, f z * (AlternatingHeight.grad candidate z).2 := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport f
    · have h := (SmoothGrid.liquid_regular (hd hz)).2.2
      exact congrArg (f z * ·) (local_vertical h.1 h.2)
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
  rw [← hi]
  change Tendsto (fun n => verticalSum f n) atTop _
  simpa only [verticalSum,stepMean,weightedLocal,← expect_div,expect_sum_comm,← mul_expect,
    vertical,restrict_read _ _ ey_box,sub_add_cancel,Int.cast_sub]
    using weightedLocal_mean vertical ey hf hc hd

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
/-! Passing from a board of size n to the mesh of size n+1. The weights
vanish on the old boundary. Each interior point moves by at most 1/n. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Cyclic
open Moves Contour

variable {n : ℕ} {p : Lattice} {f : Plane → ℝ} {O : Set Plane} {C : ℝ}

def movedSum (f : Plane → ℝ) (n : ℕ) :=
  (∑ p ∈ sites (n+1), f (meshPoint (n+1) p) * stepMean n p) / ((n+1:ℕ):ℝ)^2

private theorem move_axis (hn : 0 < n) {a : ℤ} (ha : 0 ≤ a) (hb : a ≤ (n:ℤ)) :
    |(a:ℝ) / ((n+1:ℕ):ℝ) - (a:ℝ) / n| ≤ 1 / (n:ℝ) := by
  have hb' : (a:ℝ) ≤ n := by exact_mod_cast hb
  push_cast
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))]
  field_simp
  linarith

theorem move_point (hn : 0 < n) (hp : p ∈ sites (n+1)) :
    ‖meshPoint (n+1) p - meshPoint n p‖ ≤ 1 / (n:ℝ) := by
  have := Moves.interior.mp hp
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨move_axis hn (a := p.1) (by omega) (by omega),
    move_axis hn (a := p.2) (by omega) (by omega)⟩

theorem moved_error (hn : 0 < n) (hf : Effective.Regular f C) (hd : tsupport f ⊆ liquid) :
    |movedSum f n - ((n:ℝ) / ((n+1:ℕ):ℝ))^2 * verticalSum f n| ≤ C / n := by
  have hs : sites n ⊆ sites (n+1) := by
    intro p hp
    have := Moves.interior.mp hp
    rw [Moves.interior]
    omega
  have h := sum_subset (f := fun p => f (meshPoint n p) * stepMean n p) hs (by
    intro p _ hp
    have hu : meshPoint n p ∉ tsupport f := fun h => hp (mesh_open_site hn (hd h).1)
    rw [image_eq_zero_of_notMem_tsupport hu,zero_mul])
  have hr (x : ℝ) : ((n:ℝ) / ((n+1:ℕ):ℝ))^2 * (x / (n:ℝ)^2) =
      x / ((n+1:ℕ):ℝ)^2 := by field_simp
  rw [movedSum,verticalSum,hr,h,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg
    (sq_nonneg ((n+1:ℕ):ℝ)),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ sites (n+1), C / (n:ℝ) := by
      apply sum_le_sum
      intro p hp
      rw [← sub_mul,abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (stepMean_bound n p)).trans ?_
      exact (hf.lip _ _).trans ((mul_le_mul_of_nonneg_left (move_point hn hp)
        hf.pos).trans_eq (by ring))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Outer.card_sites_le (n+1))
        (div_nonneg hf.pos (by positivity))

theorem moved_limit (hu : O ⊆ liquid) (hf : Effective.Test O f) :
    Tendsto (movedSum f) atTop (𝓝 (∫ z, f z * (AlternatingHeight.grad candidate z).2)) := by
  obtain ⟨C,hC⟩ := hf.regular
  have hd := hf.2.2.trans hu
  have hr : Tendsto (fun n : ℕ => (n:ℝ) / ((n+1:ℕ):ℝ)) atTop (𝓝 1) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    refine h'.congr fun n => ?_
    push_cast
    field_simp
    ring
  have hm := (hr.pow 2).mul (vertical_limit hf.1.continuous hf.2.1 hd)
  rw [one_pow,one_mul] at hm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hm _ (half_pos he),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (half_pos he)] with n hn h h'
  rw [Real.dist_eq] at h ⊢
  exact (abs_sub_le ..).trans_lt ((add_lt_add ((moved_error hn hC hd).trans_lt h') h).trans_eq
    (add_halves ε))

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
/-! An exterior observable on the triangle above both diagonals. The
limiting reading is the vertical slope of the limit shape. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Cyclic
open Moves Edge

variable {n : ℕ} {O : Set Plane} {l : Filter ℕ} (W : ∀ n, ASM n)

theorem field_mesh (ho : ∀ z ∈ O, z.1 < z.2 ∧ z.1 + z.2 < 1)
    (f : Plane → ℝ) (hf : tsupport f ⊆ O) (n : ℕ) :
    (𝔼 x, field W (n+1) x * meshScore (W (n+1)) f x) = movedSum f n := by
  unfold field
  rw [Side.mesh_response _ _ _ (drive_mean _),movedSum]
  apply congrArg (· / ((n+1:ℕ):ℝ)^2)
  refine sum_congr rfl fun p hp => ?_
  by_cases h : meshPoint (n+1) p ∈ tsupport f
  · have ht := mesh_cut (Nat.succ_pos n) p (ho _ (hf h))
    exact congrArg (f (meshPoint (n+1) p) * ·) (drive_form hp ht.1.le ht.2.le)
  rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]

theorem field_read (hl : l ≤ atTop)
    (ho : ∀ z ∈ O, z.1 < z.2 ∧ z.1 + z.2 < 1) (hu : O ⊆ liquid)
    (f : Plane → ℝ) (hf : Effective.Test O f) :
    Tendsto (fun n => 𝔼 x, field W n x * meshScore (W n) f x) l
      (𝓝 (∫ z, f z * (AlternatingHeight.grad candidate z).2)) := by
  apply Tendsto.mono_left _ hl
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (moved_limit hu hf).congr (fun n => (field_mesh W ho f hf.2.2 n).symm)

end AlternatingHeight.Heat.Cyclic

end

noncomputable section
/-! Transport of continuum and discrete tests by the square symmetries
which preserve the sign of height differences. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary ASM.Paper.Calibration
open Finset Filter MeasureTheory Set
open scoped Classical ContDiff BigOperators Topology

namespace AlternatingHeight.Heat.Reflection
open Moves Contour Edge

variable (R : Reflection) {n : ℕ} {Ω : Set Plane} {g : Plane → ℝ}

theorem place_twice (z : Plane) : R.place (R.place z) = z := by
  cases R <;> simp [place,flipPoint]

theorem place_smooth : ContDiff ℝ ∞ R.place := by
  change ContDiff ℝ ∞ (fun z => R.place z)
  cases R <;> simp only [place,flipPoint,Prod.swap,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem place_liquid {z : Plane} (hz : z ∈ liquid) : R.place z ∈ liquid := by
  have he : arctic (fold z.swap) = arctic (fold z) := by simp [arctic,fold]; ring
  have h : z.swap ∈ liquid := ⟨⟨hz.1.2,hz.1.1⟩,he.trans_lt hz.2⟩
  cases R
  · exact hz
  · exact LiquidRegular.flip_liquid true hz
  · exact LiquidRegular.flip_liquid false hz
  · exact LiquidRegular.flip_liquid true (LiquidRegular.flip_liquid false hz)
  · exact h
  exact LiquidRegular.flip_liquid true (LiquidRegular.flip_liquid false h)

theorem place_volume : MeasurePreserving R.place volume volume := by
  rw [Measure.volume_eq_prod]
  have h := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hi := MeasurePreserving.id (volume : Measure ℝ)
  have hs : MeasurePreserving (@Prod.swap ℝ ℝ)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  cases R
  · exact MeasurePreserving.id _
  · exact hi.prod h
  · exact h.prod hi
  · exact h.prod h
  · exact hs
  exact (h.prod h).comp hs

theorem place_preserves (ho : IsOpen Ω) :
    MeasurePreserving R.place (volume.restrict Ω) (volume.restrict (R.place ⁻¹' Ω)) := by
  have hm := R.place_volume.measurable
  have he : R.place ⁻¹' (R.place ⁻¹' Ω) = Ω := by
    ext z
    simp [place_twice]
  refine ⟨hm,?_⟩
  have ht := Measure.restrict_map (μ := volume) hm (ho.measurableSet.preimage hm)
  rwa [he,R.place_volume.map_eq,eq_comm] at ht

theorem place_integral (f g : Plane → ℝ) :
    (∫ z, (g ∘ R.place) z * f z) = ∫ z, g z * (f ∘ R.place) z := by
  let e : Plane ≃ᵐ Plane :=
    ⟨⟨R.place,R.place,R.place_twice,R.place_twice⟩,R.place_volume.measurable,
      R.place_volume.measurable⟩
  rw [← R.place_volume.integral_comp (show MeasurableEmbedding R.place from
    e.measurableEmbedding) (fun z => g z * (f ∘ R.place) z)]
  simp [place_twice]

theorem place_test (hg : Effective.Test Ω g) :
    Effective.Test (R.place ⁻¹' Ω) (g ∘ R.place) := by
  have hc := hg.2.1.image R.place_smooth.continuous
  have hs : tsupport (g ∘ R.place) ⊆ R.place '' tsupport g := by
    apply closure_minimal _ hc.isClosed
    exact fun z hz => ⟨R.place z,subset_tsupport g hz,R.place_twice _⟩
  refine ⟨hg.1.comp R.place_smooth,hc.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hs hz
  exact show R.place (R.place x) ∈ Ω by rw [place_twice]; exact hg.2.2 hx

theorem place_mesh (hn : 0 < n) (p : Lattice) :
    meshPoint n (R.site n p) = R.place (meshPoint n p) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  cases R <;> simp [meshPoint,site,rev,place,flipPoint,sub_div,div_self h]

private theorem centered_score (V : ASM n) (x : Board (sites n) V) (f : Plane → ℝ) :
    meshScore V f x =
      (∑ p ∈ sites n, f (meshPoint n p) * Side.centeredHeight x.val p) / diffusive n := by
  apply congrArg (· / diffusive n)
  simp only [Board.linear,Side.centeredHeight,deltaAt,expect_sum_comm,mul_expect,
    Function.comp_apply,mul_sub,expect_sub_distrib,Fintype.expect_const]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_expect,← mul_expect]
  exact congrArg (fun a : ℝ => _ - f (meshPoint n p) * a)
    (Fintype.expect_equiv (Board.full V) _ (fun X => (table X p : ℝ)) (fun _ => rfl))

def reindex (V : ASM n) : Equiv.Perm (Board (sites n) V) :=
  (Board.full V).trans ((R.matrices n).trans (Board.full V).symm)

theorem place_score (hR : R.neg = false) (hn : 0 < n)
    (V : ASM n) (x : Board (sites n) V) (f : Plane → ℝ) :
    meshScore V (f ∘ R.place) (R.reindex V x) = meshScore V f x := by
  rw [centered_score,centered_score]
  symm
  apply congrArg (· / diffusive n)
  refine sum_bij (fun p _ => R.site n p) (fun _ hp => R.site_sites.mpr hp)
    (fun _ _ _ _ he => R.site_inj n he)
    (fun p hp => ⟨R.site n p,R.site_sites.mpr hp,R.site_site n _⟩) ?_
  intro p hp
  have hv : (R.reindex V x).val = R.asm x.val := rfl
  simp [hv,Side.height_asm R hp,hR,place_mesh R hn,place_twice]

end AlternatingHeight.Heat.Reflection

end

noncomputable section
/-! Pulling an exterior observable back by a sign-preserving square symmetry. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory Module
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Contour Effective

variable (W : ∀ n, ASM n) (R : Reflection) {U : Ultrafilter ℕ} {M : Rigid.Tensor}
    {Ω : Set Plane} {f F : Plane → ℝ} {Y : ∀ n, ASM n → ℝ}
local notation "ν" => volume.restrict AlternatingHeight.square
local notation "e₂" => Basis.finTwoProd ℝ
local notation "R₄" => fun n => Board.rank (sites n) (W n)
local notation "Λ" => R.place ⁻¹' Ω

theorem Exterior.rotate (hR : R.neg = false)
    (hY : Exterior atTop Λ (fun n (x : Board (sites n) (R.asm (W n))) => Y n x.val)) :
    Exterior atTop Ω (fun n (x : Board (sites n) (W n)) => Y n (R.asm x.val)) := by
  intro K hk hs
  have hs' : R.place '' K ⊆ Λ := by
    rintro _ ⟨z,hz,rfl⟩
    simpa only [Set.mem_preimage,Reflection.place_twice] using hs hz
  filter_upwards [eventually_gt_atTop 0,hY _ (hk.image R.place_smooth.continuous) hs']
    with n hn hy
  intro e he
  have ht : R.free n (sites n) = sites n := by
    ext p
    exact ⟨fun h => by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact R.site_sites.mpr hq,
      fun h => mem_image.mpr ⟨R.site n p,R.site_sites.mpr h,R.site_site n _⟩⟩
  have hh : ∀ a : Edge (Board (R.free n (sites n)) (R.asm (W n))),
      (∀ p ∈ a.support, meshPoint n p ∈ R.place '' K) → Y n a.hi.val = Y n a.lo.val := by
    rw [ht]
    exact hy
  have ha : ∀ p ∈ (R.edge _ _ e).support, meshPoint n p ∈ R.place '' K := by
    intro p hp
    obtain ⟨q,hq⟩ := (R.perm n).surjective p
    change R.site n q = p at hq
    subst p
    obtain ⟨hb,hq⟩ := mem_filter.mp hp
    have h := R.delta e.lo e.hi (R.site_box.mp hb)
    rw [Reflection.edge_hi,Reflection.edge_lo] at hq
    exact ⟨meshPoint n q,he q (mem_filter.mpr ⟨R.site_box.mp hb,by omega⟩),
      (R.place_mesh hn q).symm⟩
  simpa only [Reflection.edge_hi,Reflection.edge_lo,Reflection.upper,
    Reflection.lower,hR,Bool.false_eq_true,ite_false,Reflection.board_val] using hh _ ha

private theorem rotate_solution (hR : R.neg = false)
    (hl : (U : Filter ℕ) ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid)
    (hY : Exterior atTop Λ (fun n (x : Board (sites n) (R.asm (W n))) => Y n x.val))
    (hb : ∃ D : ℝ, ∀ᶠ n in atTop, (𝔼 x : Board (sites n) (W n), (Y n x.val)^2) ≤ D)
    (ha : AEStronglyMeasurable F (volume.restrict Λ))
    (hw : ∀ K : Set Plane, IsCompact K → K ⊆ Λ → ∃ B : ℝ, ∀ z ∈ K, |F z| ≤ B)
    (hr : ∀ g, Effective.Test Λ g →
      Tendsto (fun n => 𝔼 x : Board (sites n) (W n), Y n x.val * meshScore (W n) g x) atTop (𝓝 (∫ z, g z * F z)))
    (hf : AnalyticOnNhd ℝ f Ω)
    (he : (F ∘ R.place) / MassLaw.four.activity =ᵐ[volume.restrict Ω] f) :
    Rigid.Solution e₂ Ω M f := by
  let Z := fun n (x : Board (sites n) (W n)) => Y n (R.asm x.val)
  have hZ : Exterior atTop Ω Z := Exterior.rotate W R hR hY
  have hz : ∃ D : ℝ, ∀ᶠ n in (U : Filter ℕ), (𝔼 x, (Z n x)^2) ≤ D := by
    obtain ⟨D,hD⟩ := hb
    refine ⟨D,?_⟩
    filter_upwards [hD.filter_mono hl] with n hn
    exact (Fintype.expect_equiv (R.reindex (W n)) _ (fun x => Y n x.val ^ 2)
      (fun _ => rfl)).le.trans hn
  have hw' : ∀ K : Set Plane, IsCompact K → K ⊆ Ω →
      ∃ B : ℝ, ∀ z ∈ K, |(F ∘ R.place) z| ≤ B := by
    intro K hk hs
    obtain ⟨b,hb⟩ := hw _ (hk.image R.place_smooth.continuous) (by
      rintro _ ⟨z,hz,rfl⟩
      simpa only [Set.mem_preimage,Reflection.place_twice] using hs hz)
    exact ⟨b,fun z h => hb _ ⟨z,h,rfl⟩⟩

  have hr' (g) (hg : Effective.Test Ω g) :
      Tendsto (fun n => 𝔼 x, Z n x * meshScore (W n) g x) (U : Filter ℕ)
        (𝓝 (∫ z, g z * (F ∘ R.place) z)) := by
    rw [← R.place_integral F g]
    apply ((hr _ (R.place_test hg)).mono_left hl).congr'
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
    symm
    apply Fintype.expect_equiv (R.reindex (W n))
    intro x
    rw [R.place_score hR hn]
    rfl
  apply Rigid.solution_local ho
  intro D hD hk hs
  obtain ⟨V,hV,hH⟩ := (hZ.mono hl).harmonic (R := R₄) (m := MassLaw.four.activity)
    hl one_pos (Eventually.of_forall fun n => bulk_four (W n)) hM
    (fun _ h h' h'' => patch_four W hl h h' h''
      (approx_four (W := W) hl (subset_closure.trans h'')) hM)
    ho hu hz (ha.comp_measurePreserving (R.place_preserves ho)) hw' hr' hD hk hs
  exact Rigid.solution_patch hD hk hV (Rigid.smooth_patch e₂ ho hf hD hk hs)
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs) he) hH

private theorem place_data (hu : Ω ⊆ liquid)
    (hd : ∀ z ∈ Ω, (R.place z).1 < (R.place z).2 ∧ (R.place z).1+(R.place z).2 < 1) :
    Λ ⊆ liquid ∧ ∀ z ∈ Λ, z.1 < z.2 ∧ z.1 + z.2 < 1 := by
  constructor
  · intro z hz
    simpa only [Reflection.place_twice] using R.place_liquid (hu hz)
  intro z hz
  simpa only [Reflection.place_twice] using hd _ hz

theorem bottom_solution_rotate (hR : R.neg = false) (hl : (U : Filter ℕ) ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid)
    (hd : ∀ z ∈ Ω, (R.place z).1 < (R.place z).2 ∧ (R.place z).1+(R.place z).2 < 1)
    (hf : AnalyticOnNhd ℝ f Ω)
    (he : (Side.B ∘ R.place) / MassLaw.four.activity =ᵐ[volume.restrict Ω] f) :
    Rigid.Solution e₂ Ω M f := by
  obtain ⟨hu',hd'⟩ := place_data R hu hd
  exact rotate_solution W R (Y := fun _ => Side.projected) hR hl hM ho hu
    (Side.Y_exterior _ (fun _ h => (hd' _ h).2))
    (Side.Y_bounded W) (Side.B_ae (ho.preimage R.place_smooth.continuous) hu')
    (Side.B_bounded hu') (fun _ => Side.project_tendsto W hu' (fun _ h => (hd' _ h).2)) hf he

theorem slope_solution_rotate (hR : R.neg = false) (hl : (U : Filter ℕ) ≤ atTop)
    (hM : Represents e₂ ν liquid M (physicalForm U R₄))
    (ho : IsOpen Ω) (hu : Ω ⊆ liquid)
    (hd : ∀ z ∈ Ω, (R.place z).1 < (R.place z).2 ∧ (R.place z).1+(R.place z).2 < 1)
    (hf : AnalyticOnNhd ℝ f Ω)
    (he : ((fun z => (AlternatingHeight.grad candidate z).2) ∘ R.place) /
      MassLaw.four.activity =ᵐ[volume.restrict Ω] f) :
    Rigid.Solution e₂ Ω M f := by
  obtain ⟨hu',hd'⟩ := place_data R hu hd
  have hc : ContinuousOn (fun z => (AlternatingHeight.grad candidate z).2) Λ :=
    fun _ h => (SmoothGrid.liquid_grad_continuous (hu' h)).snd.continuousWithinAt
  refine rotate_solution W R (Y := fun _ => Cyclic.drive) hR hl hM ho hu
    (Cyclic.field_exterior _ le_rfl hd') (Cyclic.field_bound W le_rfl)
    (hc.aestronglyMeasurable (ho.preimage R.place_smooth.continuous).measurableSet)
    ?_ (Cyclic.field_read W le_rfl hd' hu') hf he
  intro K hk hs
  simpa only [Real.norm_eq_abs] using hk.exists_bound_of_continuousOn (hc.mono hs)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Action of the four order-preserving symmetries on the two
adjacent pair sums and on each single response. -/

open ASM.Paper ASM.Paper.Surface Set

namespace AlternatingHeight.Heat.Radial

def across (R : Reflection) : Bool :=
  match R with
  | .transpose | .half => true
  | _ => false

def across' (R : Reflection) : Bool :=
  match R with
  | .anti | .half => true
  | _ => false

def switch (b : Bool) (m x : ℝ) := if b then m-x else x

def selected (R : Reflection) :=
  match R with
  | .half => Side.D
  | .transpose => Side.C
  | .anti => Side.A
  | _ => Side.B

variable {z : Plane} (R : Reflection) (hr : R.neg = false)
include hr

theorem switch_pair (hz : z ∈ liquid) :
    firstPair (R.place z) = switch (across R) (full z) (firstPair z) ∧
    secondPair (R.place z) = switch (across' R) (full z) (secondPair z) := by
  have h := SmoothGrid.liquid_regular hz
  have he : full z - firstPair z = (Side.rule .col).activity z := by rw [full_eq hz]; ring
  have ht : full z - secondPair z = (Side.rule .id).activity z := by
    rw [full_eq hz,firstPair,secondPair,Side.balance hz]
    ring
  have hx := Torus.side_activity .row (R.regular_place h)
  have hy := Torus.side_activity .half (R.regular_place h)
  rw [R.grad_place h] at hx hy
  change firstPair (R.place z) = _ at hx
  change secondPair (R.place z) = _ at hy
  rw [hx,hy]
  have ha := Torus.intensity_swap (Reflection.row.slope_mem h.2.2)
  have hb := Torus.intensity_swap (Reflection.col.slope_mem h.2.2)
  have hc := Torus.intensity_swap (Reflection.half.slope_mem h.2.2)
  have hd := Torus.intensity_swap h.2.2
  cases R <;> simp [Reflection.neg] at hr
  all_goals
    simp only [across,across',switch,ite_true,Bool.false_eq_true,ite_false,he,ht]
    simp only [firstPair,secondPair,Torus.side_activity _ h]
    simp only [Reflection.slope,Prod.swap,sub_sub_cancel] at ha hb hc hd ⊢
    constructor <;> trivial

theorem full_invariant (hz : z ∈ liquid) : full (R.place z) = full z := by
  have h := SmoothGrid.liquid_regular hz
  have he : full z - firstPair z = (Side.rule .col).activity z := by rw [full_eq hz]; ring
  rw [full_eq (R.place_liquid hz),(switch_pair R hr hz).1,
    Torus.side_activity .col (R.regular_place h),R.grad_place h]
  have ha := Torus.intensity_swap (Reflection.row.slope_mem h.2.2)
  have hb := Torus.intensity_swap (Reflection.col.slope_mem h.2.2)
  have hi := Torus.side_activity .row h
  have hj := Torus.side_activity .col h
  rw [full_eq hz]
  cases R <;> simp [Reflection.neg] at hr
  all_goals
    simp only [switch,across,Bool.false_eq_true,ite_false,ite_true,firstPair,hi,hj,
      Reflection.slope,Prod.swap,sub_sub_cancel] at ha hb ⊢
  all_goals first | ring1 | (rw [ha]; ring1) | rw [hb]

theorem selected_value (hz : z ∈ liquid) : Side.B (R.place z) = selected R z := by
  have h (p : Plane) (hp : p ∈ liquid) :
      Side.B p = (secondPair p + p.1 * (firstPair p + secondPair p - full p)
        + p.2 * (firstPair p - secondPair p))/2 := by
    rw [Side.B,full_eq hp,firstPair,secondPair]
    rw [Side.balance hp]
    linear_combination -p.2/2 * Side.balance hp
  obtain ⟨ha,hb⟩ := switch_pair R hr hz
  rw [h _ (R.place_liquid hz),ha,hb,full_invariant R hr hz]
  have he : (Side.rule .id).activity z = full z - secondPair z := by
    rw [full_eq hz,firstPair,secondPair,Side.balance hz]
    ring
  cases R <;> simp [Reflection.neg] at hr
  all_goals
    simp only [selected,Side.A,Side.C,Side.D,h z hz,he,switch,across,across',Reflection.place,
      flipPoint,Bool.false_eq_true,ite_true,ite_false,Prod.fst_swap,Prod.snd_swap]
  all_goals unfold firstPair secondPair; ring

end AlternatingHeight.Heat.Radial
