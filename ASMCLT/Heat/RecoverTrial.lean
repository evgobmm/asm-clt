module

public import ASMCLT.Heat.RecoverTrialCut
public import ASMCLT.Heat.PhysicalEquationRestore

@[expose] public section

noncomputable section
/-! The local marked pairing with a nodal observable. Short marks read
the test near their sites by uniform continuity. Long marks cost the
first moment of the through lengths, divided by the cutoff. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Edge

variable {n k : ℕ} {W : ASM n} {L : Rule} {R : Rank (Board (sites n) W)}

theorem Rule.Realizes.local_sum (h : L.Realizes R) (q : Edge (Board (sites n) W) → ℝ)
    (g : Plane → ℝ) (x : Board (sites n) W) :
    Board.localPair R q (sampled R g) x =
      (∑ p ∈ sites n, g (meshPoint n p) * L.markRead q x p) / (n:ℝ)^2 := by
  unfold Board.localPair Rule.markRead
  simp only [through,sum_filter,mul_sum]
  conv_rhs => arg 1; rw [sum_comm]
  refine congrArg (· / (n:ℝ)^2) (sum_congr rfl fun e _ => ?_)
  by_cases hx : e.lo = x
  · simp only [hx,ite_true,true_or,true_and,mul_ite,mul_zero,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr e.support_site,← sum_mul]
    have hc : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
    rw [Network.mass,h.len,h.mult,h.sample]
    field_simp
  simp [hx]

private theorem short_read (f : Test) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ASM n) (e : Edge (Board (sites n) W)), #e.support ≤ k →
      ∀ p ∈ e.support,
        |Board.gradient (Board.rank (sites n) W) f e - extend f (meshPoint n p)| ≤ 1/(k:ℝ) := by
  have hk' : 0 < 1/(k:ℝ)/2 := by positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact_square.uniformContinuousOn_of_continuous (continuousOnExtend f)) _ hk'
  filter_upwards [eventually_gt_atTop 0, node_approx f hk',
    (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)).eventually_lt_const hδ]
    with n hn he hd
  intro W e hl p hp
  have ha (q) (hq : q ∈ e.support) :
      |node n f q - extend f (meshPoint n p)| ≤ 1/(k:ℝ) := by
    have hb := ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      (mesh_range hn (small_diam hq hp).mem)).trans
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans hd.le)
    have hh := h _ (node_location (e.support_site hq)) _ (node_location (e.support_site hp)) hb
    rw [Real.dist_eq] at hh
    exact (abs_sub_le _ _ _).trans ((add_le_add (he q (e.support_site hq)) hh).trans_eq
      (add_halves _))
  have hc : (0:ℝ) < #e.support := Nat.cast_pos.mpr e.support_pos
  obtain ⟨a,d,l,hs⟩ := e.chain.straight
  rw [Board.gradient,Network.d,(realizes_four (sites n) W).len]
  change |(Board.linear _ e.hi - Board.linear _ e.lo) / _ - _| ≤ _
  rw [hs.linear_sub,← support_eq hs,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  have hb := (abs_sum_le_sum_abs (fun q => node n f q - extend f (meshPoint n p))
    e.support).trans (sum_le_sum ha)
  simpa [sum_sub_distrib,mul_comm] using hb

theorem nodal_read (f : Test) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ASM n) (x : Board (sites n) W) (p : Lattice),
      |four.markRead (Board.gradient (Board.rank (sites n) W) f) x p -
        extend f (meshPoint n p) * four.read k x p| ≤
        four.top * (1+‖f‖) / (k:ℝ) * ∑ e ∈ through x p, (#e.support:ℝ)^1 := by
  filter_upwards [short_read f hk] with n hn
  intro W x p
  rw [Rule.markRead,Rule.read,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  have ht := four.top_pos
  rw [pow_one]
  by_cases hx : e.lo = x
  · simp only [hx,ite_true,true_and]
    rw [div_mul_eq_mul_div,div_eq_mul_inv,mul_right_comm, mul_assoc]
    by_cases hl : #e.support ≤ k
    · rw [ite_eq_left hl,mul_comm (extend f _),← mul_sub,abs_mul,abs_of_nonneg (four.nonneg e)]
      refine (mul_le_mul (four.le_top e) (hn W e hl p (mem_through.mp he).2)
        (abs_nonneg _) ht.le).trans ?_
      have hc : (1:ℝ) ≤ #e.support := by exact_mod_cast e.support_pos
      have hs : 1 ≤ (1 + ‖f‖) * (#e.support:ℝ) :=
        one_le_mul_of_one_le_of_one_le (by simp) hc
      field_simp
      nlinarith
    rw [ite_eq_right hl,mul_zero,sub_zero,abs_mul,abs_of_nonneg (four.nonneg e)]
    have hb := Board.d_bound (Board.rank (sites n) W) rfl (fun _ => node_bound f) e
    refine (mul_le_mul (four.le_top e) hb (abs_nonneg _) ht.le).trans ?_
    have hc : (k:ℝ) ≤ #e.support := Nat.cast_le.mpr (le_of_not_ge hl)
    field_simp
    exact mul_le_mul (by simp) hc (by positivity) (by positivity)
  simp only [hx,ite_false,false_and,mul_zero,sub_zero,abs_zero]
  positivity

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! The deterministic first-order term in the Stein trial. Convergence
is in mean absolute error over whole boards, for every continuous
score test on the closed square. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.MassLaw
open Moves Edge Embed SmoothGrid

variable {g : Plane → ℝ}

private theorem continuous_product (f : Test) (hg : Effective.Test liquid g) :
    Continuous (g * extend f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport g
  · exact hg.1.continuous.continuousAt.mul ((continuousOnExtend f).continuousAt
      (Filter.mem_of_superset (open_liquid.mem_nhds (hg.2.2 hz)) liquid_subset))
  have he : g * extend f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.eventually_mem hz] with y hy
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hy,zero_mul]
  exact continuousAt_const.congr he.symm

private theorem average_abs {n : ℕ} {W : ASM n} {B : ℝ} (hn : 0 < n) (hb : 0 ≤ B)
    (F : Board (sites n) W → Lattice → ℝ) (h : ∀ p ∈ sites n, (𝔼 x, |F x p|) ≤ B) :
    (𝔼 x, |(∑ p ∈ sites n, F x p) / (n:ℝ)^2|) ≤ B := by
  simp only [abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),← expect_div]
  rw [div_le_iff₀ (by positivity)]
  refine (expect_le_expect fun x _ => abs_sum_le_sum_abs (F x) (sites n)).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_right (Outer.card_sites_le _) hb

private theorem truncated (W : ∀ n, ASM n) (f : Test) (hg : Effective.Test liquid g) :
    ∃ D : ℝ, ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
      let R := Board.rank (sites n) (W n)
      (𝔼 x, |Board.localPair R (Board.gradient R f) (sampled R g) x -
        weightedLocal (four.tile k) ((k:ℤ),(k:ℤ)) (g * extend f) x.val|) ≤ D/k := by
  obtain ⟨B,hB,hg'⟩ := test_bound hg
  have hr := IsCompact_runs hg.2.1 (fun z hz => liquid_regular (hg.2.2 hz))
  obtain ⟨A,C,c,hA,hC,_,h⟩ := hr.interior hg.2.1 (fun _ hz => (hg.2.2 hz).1)
  let D := B * (four.top * (1+‖f‖)) * (8 * budgetCost A 3 C c)
  have hD : 0 ≤ D := by
    have := four.top_pos
    have := budgetCost_nonneg A 3 hC.le c
    unfold D
    positivity
  refine ⟨D, fun k hk => ?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (k*A),h,nodal_read f hk]
    with n hn hn' he ha
  dsimp only
  let R := Board.rank (sites n) (W n)
  let q := Board.gradient R f
  let F (x : Board (sites n) (W n)) (p : Lattice) :=
    g (meshPoint n p) * four.markRead q x p -
      (g * extend f) (meshPoint n p) *
        four.tile k (Embed.restrict (2*k) (lowerCorner p k) x.val)
  simp only [(realizes_four _ _).local_sum, weightedLocal, ← sub_div, ← sum_sub_distrib]
  apply average_abs hn (by positivity) F
  intro p _
  by_cases hp : meshPoint n p ∈ tsupport g
  · have hf : Fits n (2*k) (lowerCorner p k) := by
      intro i hi
      apply Moves.subset
      apply (he _ hp).1
      exact smaller_square ((Nat.le_div_iff_mul_le hA).mpr hn') (corner_box.mpr (box_iff.mp hi))
    have ht := four.top_pos
    have hm := moment_bound ((he _ hp).2 (W n)) 1
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ B * (four.top * (1+‖f‖) / (k:ℝ)))).trans_eq ?_)
    · rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      dsimp only [F]
      rw [Pi.mul_apply,← four.read_tile hk x hf,mul_assoc,← mul_sub,abs_mul,mul_assoc]
      exact mul_le_mul (hg' _) (ha (W n) x p) (abs_nonneg _) hB
    · unfold D
      norm_num
      ring
  simp only [F,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hp,zero_mul,sub_self,abs_zero,
    Fintype.expect_const]
  positivity

theorem local_score (W : ∀ n, ASM n) (f : Test) (hg : Effective.Test liquid g) :
    Tendsto (fun n =>
      let R := Board.rank (sites n) (W n)
      𝔼 x, |Board.localPair R (Board.gradient R f) (sampled R g) x -
        ∫ z, g z * four.activity z * extend f z|) atTop (𝓝 0) := by
  have hc := continuous_product f hg
  have hs : tsupport (g * extend f) ⊆ liquid := tsupport_mul_subset_left.trans hg.2.2
  have hi := four.integral_limit hc hg.2.1.mul_right hs
  obtain ⟨D,hD⟩ := truncated W f hg
  have hd := (tendsto_const_div_atTop_nhds_zero_nat D).comp (tendsto_add_atTop_nat 1)
  rw [show (fun z => g z * four.activity z * extend f z) =
      (fun z => (g * extend f) z * four.activity z) from funext fun z => by
        rw [Pi.mul_apply]; ring]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨k,hk,ha⟩ := ((hd.eventually_lt_const hp).and (Metric.tendsto_nhds.mp hi _ hp)).exists
  change D / ((k+1:ℕ):ℝ) < ε/3 at hk
  rw [Real.dist_eq] at ha
  let F := four.tile (k+1)
  let i := (((k+1:ℕ):ℤ),((k+1:ℕ):ℤ))
  let a := ∫ z, (g * extend f) z * spatialLimit F z
  let b := ∫ z, (g * extend f) z * four.activity z
  change |a-b| < ε/3 at ha
  have hw := weightedLocal_board F i hc hg.2.1.mul_right hs W
  filter_upwards [hD (k+1) (Nat.succ_pos _), hw.eventually_lt_const hp] with n hn hw'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg fun _ _ => abs_nonneg _)]
  let v := fun x : Board (sites n) (W n) => weightedLocal F i (g * extend f) x.val
  let R := Board.rank (sites n) (W n)
  let u := Board.localPair R (Board.gradient R f) (sampled R g)
  have hh : (𝔼 x, |u x - b|) ≤ 𝔼 x, (|u x - v x| + |v x - a| + |a-b|) := by
    apply expect_le_expect
    intro x _
    exact (abs_sub_le _ a _).trans (add_le_add (abs_sub_le _ (v x) _) le_rfl)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const] at hh
  exact hh.trans_lt ((add_lt_add (add_lt_add (hn.trans_lt hk) hw') ha).trans_eq (by ring))

end AlternatingHeight.Heat.MassLaw

end

noncomputable section
/-! Physical trials for the squared-error criterion. A continuum trial may
depend on the ultrafilter. Its marked resolvent supplies the finite trial,
and the nodal local law controls the first-order term. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat
open Moves Edge

variable {g : Plane → ℝ} {U : Ultrafilter ℕ}

theorem Edge.resolvent_limit (W : ∀ n, ASM n)
    {R : ∀ n, Rank (Board (sites n) (W n))} {δ : ℝ}
    (hl : (U : Filter ℕ) ≤ atTop) (h : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) δ)
    (hg : Effective.Test liquid g) :
    Tendsto (fun p : ℝ × ℕ =>
      let v := sampled (R p.2) g
      let K := operator (R p.2)
      (R p.2).graph.nu (diffusive p.2) (K (res K p.1 v)) v)
      (shortTime (U : Filter ℕ)) (𝓝 (physicalForm U R g g)) := by
  obtain ⟨B,hB⟩ := score_bound hl h (fun _ hx => SmoothGrid.liquid_regular hx) hg
  apply (Network.effective_limit (diffusion_pos hl) (scale_pos W) hB hB).congr'
  filter_upwards [shortTime.pos,shortTime.size.eventually h,
    shortTime.size.eventually (diffusion_pos hl)] with p ht hr hn
  obtain ⟨X,hX⟩ := labels_D R g p.2 hn
  change sampled (R p.2) g = _ at hX
  dsimp only [labels_apply,Network.meanTerm,smoothed,Network.boardOp,Network.source,Network.nu]
  rw [hX,pair_comm,operator,(R p.2).graph.pair_K_res_D _ _ _ hn (R p.2).curl
    (R p.2).M_nonpos hr.kill ht.le, mul_div_mul_left _ _ hn.ne']
  simp only [pair,Network.boardWeight,scale,normalizer,div_eq_inv_mul,one_mul,mul_sum]

private theorem lower_trial {a E d ε y z : ℝ}
    (h : d ≤ 2*a-E+ε/2) (hy : |y-a| ≤ ε/8) (hz : z ≤ E+ε/4) :
    d ≤ 2*y-z+ε := by
  linarith only [h,(abs_le.mp hy).1,hz]

private theorem fixed_trial {n : ℕ} (W : ASM n) (f : Test) {ε t r a E B : ℝ}
    (hn : 0 < n) (he : 0 < ε) (ht : 0 ≤ t) (htr : t ≤ r^2) (hf : ‖f‖ / n ≤ r)
    (hB : ∀ z, |g z| ≤ B) (hu : dirichlet f ≤ 2*a-E+ε/2)
    (hd : let R := Board.rank (sites n) W
          (𝔼 x, |Board.localPair R (Board.gradient R f) (sampled R g) x - a|) ≤ min r (ε/8))
    (h₂ : let R := Board.rank (sites n) W
          let K := operator R
          let v := sampled R g
          R.graph.nu (diffusive n) (K (res K t v)) v ≤ E + ε/4) :
    MarkTrial n f ε (2 * max (‖f‖^2 * 4) (B^2 * 4) + ε) r := by
  let R := Board.rank (sites n) W
  let v := sampled R g
  let K := operator R
  have hb : 0 < (n:ℝ)^2 := by positivity
  have hm := Board.totalMass_le W
  have hr := bulk_four W
  have h₃ : (𝔼 x, |Board.localPair R (Board.gradient R f) v x - a|) ≤ min r (ε/8) := hd
  have hK : Reversible R.graph.mass K :=
    R.graph.K_reversible R.z R.coeff _ hb R.M_nonpos hr.kill
  have hdiv : ∀ w, (n:ℝ)^2 * ∑ x, R.graph.div w x ^ 2 ≤ pair R.graph.mass w (K w) :=
    R.graph.div_bound R.z R.coeff _ hb (fun i => (R.coeff_pos i).le)
  have hv : R.graph.nu ((n:ℝ)^2) v v ≤ B^2 * 4 :=
    (R.graph.nu_le_mass hb.le (hr.toLocalRule.sample_abs hB)).trans
      (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  refine Board.markTrial R rfl hn f K v a he.le ht htr hf hK hdiv
    ((mul_le_mul_of_nonneg_left hm (sq_nonneg ‖f‖)).trans (le_max_left ..))
    (hv.trans (le_max_right ..)) ?_ ?_
  · apply lower_trial hu _ h₂
    have h₄ := (abs_expect_le ..).trans (h₃.trans (min_le_right _ _))
    rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
      Board.mean_pair R hn] at h₄
    exact h₄
  · rw [Fintype.expect_eq_sum_div_card] at h₃
    exact h₃.trans (min_le_left _ _)

private theorem time_bound {l : Filter ℕ} {F : ℝ × ℕ → ℝ} {E r η : ℝ}
    (hv : Tendsto F (shortTime l) (𝓝 E)) (hr : 0 < r) (he : 0 < η) :
    ∀ᶠ n in l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ r^2 ∧ F (t,n) ≤ E + η := by
  have h : ∀ᶠ p in shortTime l, 0 < p.1 ∧ p.1 < r^2 ∧ F p < E + η :=
    shortTime.pos.and ((shortTime.zero.eventually_lt_const (by positivity)).and
      (hv.eventually_lt_const (lt_add_of_pos_right _ he)))
  obtain ⟨t,ht⟩ := (eventually_curry_iff.mp h).exists
  exact ht.mono fun n hn => ⟨t,hn.1.le,hn.2.1.le,hn.2.2.le⟩

private theorem physical_trial (W : ∀ n, ASM n) (f : Test) (hl : (U : Filter ℕ) ≤ atTop)
    (hg : Effective.Test liquid g) {ε : ℝ} (he : 0 < ε)
    (hu : dirichlet f ≤ 2 * (∫ z, g z * MassLaw.four.activity z * extend f z) -
      physicalForm U (fun n => Board.rank (sites n) (W n)) g g + ε/2) :
    ∃ C, ∀ r > 0, ∀ᶠ n in (U : Filter ℕ), MarkTrial n f ε C r := by
  let R := fun n => Board.rank (sites n) (W n)
  let a := ∫ z, g z * MassLaw.four.activity z * extend f z
  let E := physicalForm U R g g
  have hb : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) 1 :=
    Eventually.of_forall fun n => bulk_four (W n)
  have hv := resolvent_limit W hl hb hg
  have hd := (MassLaw.local_score W f hg).mono_left hl
  obtain ⟨B,_,hB⟩ := test_bound hg
  let C := max (‖f‖^2 * 4) (B^2 * 4)
  refine ⟨2*C+ε,fun r hr => ?_⟩
  have ht := time_bound hv hr (by positivity : 0 < ε/4)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl,
    ((tendsto_const_div_atTop_nhds_zero_nat ‖f‖).eventually_lt_const hr).filter_mono hl,
    hd.eventually_lt_const (by positivity : 0 < min r (ε/8)), ht] with n hn hf h₁ hp
  obtain ⟨t,ht₀,htr,h₂⟩ := hp
  exact fixed_trial (W n) f (t := t) (g := g) (r := r) (a := a) (E := E)
    hn he ht₀ htr hf.le hB hu h₁.le h₂

theorem oneSquare_of_physical (W : ∀ n, ASM n) (f : Test)
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ ε : ℝ, 0 < ε →
      ∃ g : Plane → ℝ, Effective.Test liquid g ∧
        dirichlet f ≤ 2 * (∫ z, g z * MassLaw.four.activity z * extend f z) -
          physicalForm U (fun n => Board.rank (sites n) (W n)) g g + ε) :
    OneSquare f := by
  intro s ε hε
  apply mem_iff_ultrafilter.mpr
  intro U hl
  obtain ⟨g,hg,hu⟩ := h U hl _ (half_pos (half_pos hε))
  obtain ⟨C,hC⟩ := physical_trial W f hl hg (half_pos hε) hu
  have h₁ : Tendsto (fun r : ℝ => 2 * (r*C)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (a := (0:ℝ)) tendsto_id).mul_const C).const_mul 2
  let err (r : ℝ) := s^2/2 * r * C + 2 * |s| * (r * C + r)
  have h₂ : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [err] using (show Continuous err by unfold err; fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  obtain ⟨r, ha, hb, hr⟩ := ((h₁.eventually (gt_mem_nhds (half_pos hε))).and
    ((h₂.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin)).exists
  refine (hC r hr).mono fun n hn => ?_
  obtain ⟨Y,hY,hs⟩ := hn.bounds (le_of_lt hr) s
  exact ⟨Y,hY.trans (by linarith),hs.trans (le_of_lt hb)⟩

end AlternatingHeight.Heat

end

noncomputable section
/-! Recovery of the continuum variational value by marked trials. -/

open ASM.Paper ASM.Paper.Surface
open Set Filter MeasureTheory

namespace AlternatingHeight.Heat
open Moves Edge Effective.Rigid Radial

theorem Recover.load (f : Test) {Ω : Set Plane} {m g u : Scalar} (hΩ : Ω ⊆ liquid)
    (ha : MassLaw.four.activity =ᵐ[volume.restrict Ω] m)
    (hu : Effective.Test Ω u) (hg : Effective.Test Ω g) (he : u = m*g) :
    (∫ z, g z * MassLaw.four.activity z * extend f z) = force f u := by
  have h₀ : force f u = ∫ z, extend f z * u z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [(hu.mono hΩ).out hz]
  rw [h₀,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun z => extend f z * u z) (fun z hz => by simp [hu.out hz]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun z => g z * MassLaw.four.activity z * extend f z)
      (fun z hz => by simp [hg.out hz])]
  apply integral_congr_ae
  filter_upwards [ha] with z hz
  rw [hz,he,Pi.mul_apply]
  ring

local notation "O" => ((1/2,1/2) : Plane)
local notation "Ω" => liquid \ {O}
local notation "A" => matrix Radial.stiffness

theorem oneSquare_of_matrix (W : ∀ n, ASM n) (f : Test) {m : Scalar}
    (hm : Effective.Rigid.Field axes Ω A m)
    (hp : ∀ z ∈ Ω, 0 < m z)
    (ha : MassLaw.four.activity =ᵐ[volume.restrict Ω] m)
    (hM : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      ∃ M : Tensor, Effective.Represents axes (volume.restrict square) liquid M
        (physicalForm U (fun n => Board.rank (sites n) (W n))) ∧
        M =ᵐ[volume.restrict Ω] weighted m A) :
    OneSquare f := by
  refine oneSquare_of_physical W f ?_
  intro U hl ε hε
  have ho : IsOpen Ω := open_liquid.sdiff isClosed_singleton
  have hs : Ω ⊆ liquid := sdiff_subset
  obtain ⟨M,hM,hA⟩ := hM U hl
  obtain ⟨u,hu,hv⟩ := Recover.near_value f O hε
  obtain ⟨g,hg,he⟩ := Recover.ratio hm.analytic hp hu
  refine ⟨g,hg.mono hs,?_⟩
  rw [Recover.load f hs ha hu hg he,eval_on hM ho hs hg hg]
  have hi : Effective.integralForm (volume.restrict Ω) M
      (Effective.grad axes g) (Effective.grad axes g) = energy u := by
    rw [← Recover.isometry ho hs hm hu hg he]
    apply integral_congr_ae
    filter_upwards [hA] with z hz
    rw [hz]
  change dirichlet f ≤ 2 * force f u - Effective.integralForm (volume.restrict Ω) M
    (Effective.grad axes g) (Effective.grad axes g) + ε
  rw [hi]
  exact hv

end AlternatingHeight.Heat
