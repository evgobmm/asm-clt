module

public import ASMCLT.Heat.TiltLocalLaw

@[expose] public section

noncomputable section
/-! Glue independently chosen interiors into a periodic board.
Keeping just the heights at the frame origins is sufficient
for the lower bound on the weight of the resulting boards. -/

open ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves Embed Entropy Mosaic

variable {N r d : ℕ} {k : Lattice} {ι : Type} {R : ι → Frame}

private theorem assemble (u : Period N k) (h : Layout N R) :
    ∃ f : ((i : ι) → boundaryClass (piece u.square (R i))) → Period N k,
      Function.Injective f ∧ ∀ A i, (f A).H (R i).o = u.H (R i).o := by
  let X := (i : ι) → boundaryClass (piece u.square (R i))
  choose T ht using frames_realize u.square h.sep h.fits
  let E := periodicEquiv (le_refl N) u
  let f (A : X) : Period N k := (E.symm (T A)).val
  have he (A : X) : sample N (f A) = (T A).val :=
    congrArg Subtype.val (E.apply_symm_apply (T A))
  refine ⟨f,?_,?_⟩
  · intro A B hab
    have ht' := (he A).symm.trans ((congrArg (sample N) hab).trans (he B))
    funext i
    apply Subtype.ext
    apply ASM.Paper.Surface.Patch.ext_val
    intro p hp
    have ha := ht A i _ ((R i).shift_mem hp)
    have hb := ht B i _ ((R i).shift_mem hp)
    rw [ht',hb,add_sub_cancel_left] at ha
    exact (add_left_cancel ha).symm
  · intro A i
    have hp := (R i).origin_mem
    rw [← sample_read (r := N) (f A) (box_iff.mpr (h.fits i hp)),he,ht A i _ hp,
      sub_self,show (A i).val.valAt 0 = 0 from (A i).val.origin,add_zero,(globalPatch_valid u.square).2 (h.fits i hp)]
    exact u.square_read _ (h.fits i hp)

theorem glued_weight [NeZero N] [Fintype ι] (u : Period N k) (h : Layout N R)
    (F : Period N k → ℝ) {b : ℝ}
    (hb : ∀ v : Period N k, (∀ i, v.H (R i).o = u.H (R i).o) → b ≤ F v) :
    exp ((∑ i, log (classCount (piece u.square (R i)))) + b) ≤ ∑ v, exp (F v) := by
  obtain ⟨f,hf,ho⟩ := assemble u h
  let X := (i : ι) → boundaryClass (piece u.square (R i))
  have hc : exp (∑ i, log (classCount (piece u.square (R i)))) = Fintype.card X := by
    rw [Real.exp_sum,Fintype.card_pi,Nat.cast_prod]
    exact prod_congr rfl fun i _ => exp_log (Nat.cast_pos.mpr (classCount_pos _))
  rw [exp_add,hc,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum_of_injOn f hf.injOn (subset_univ _) (fun A _ => exp_le_exp.mpr (hb _ (ho A)))
    (fun v _ _ => (exp_pos _).le)

theorem in_aligned {p : Lattice} (hr : 0 < r) (hp : p ∈ fund (r*d)) :
    ∃ i : Fin d × Fin d, ∃ q ∈ latticeBox r r, p = aligned r d i + q := by
  have h (z : ℤ) (hz : 0 ≤ z) (hz' : z < ((r*d:ℕ):ℤ)) :
      ∃ i : Fin d, z = (r:ℤ) * i.val + z % r := by
    have hl : z / (r:ℤ) < d := by
      rw [Int.ediv_lt_iff_lt_mul (by positivity),mul_comm]
      exact_mod_cast hz'
    have hx := Int.ediv_nonneg hz (Int.natCast_nonneg r)
    refine ⟨⟨(z/(r:ℤ)).toNat,by omega⟩,?_⟩
    rw [Int.toNat_of_nonneg hx,add_comm,Int.emod_add_mul_ediv]
  obtain ⟨hx,hy,hx',hy'⟩ := mem_fund.mp hp
  obtain ⟨i,hi⟩ := h p.1 hx hx'
  obtain ⟨j,hj⟩ := h p.2 hy hy'
  refine ⟨(i,j),rep r p,?_,?_⟩
  · obtain ⟨ha,hb,hc,hd⟩ := mem_fund.mp (rep_mem hr p)
    exact box_membership.mpr ⟨ha,hc.le,hb,hd.le⟩
  exact Prod.ext (by simpa [aligned,index,rep] using hi) (by simpa [aligned,index,rep] using hj)

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Rounding the imposed profile and controlling the traces of its
aligned squares, using the gradient at each cell of each square. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves (ex ey)
open Embed Entropy Mosaic SmoothGrid

variable {N r d : ℕ} {k : Lattice} {C : Lattice → ℝ}
  {t : Lattice → Plane →L[ℝ] ℝ} {a c L : ℝ}

def Profile.rounded (h : Profile N k C t a c L) : Period N k where
  H p := ⌊C p⌋ - ⌊C 0⌋
  zero := sub_self _
  valid p hp q hq := by
    have hi := Int.floor_mono (h.valid p hp q hq)
    rw [Int.floor_add_intCast] at hi
    dsimp only
    omega
  wind p q := by rw [h.trace,Int.floor_add_intCast]; ring

theorem Profile.rounded_error (h : Profile N k C t a c L) (p q : Lattice) :
    |height h.rounded p - height h.rounded q - (C p - C q)| ≤ 1 := by
  simp only [height,rounded,Int.cast_sub,abs_le]
  constructor <;> linarith only [Int.floor_le (C p),Int.floor_le (C q),
    Int.lt_floor_add_one (C p),Int.lt_floor_add_one (C q)]

private theorem increment {u : Lattice → ℝ} (hu : Valid Set.univ u)
    (x : Lattice) {p : Lattice} (hp : p ∈ latticeBox r r) :
    |u (x+p) - u x| ≤ 2*r := by
  have hh := path_bound (fun z => u (x+z)) zero_le_one (k := r) (by
    intro z _ d hd
    rw [← add_assoc]
    have h := hu.diff hd (x+z)
    exact (abs_of_nonneg h.1).trans_le h.2) hp
  simpa using hh

theorem Profile.aligned_error (h : Profile (r*d) k C t a c L)
    (hr : 0 < r) (v : Period (r*d) k)
    (hv : ∀ i, v.H (aligned r d i) = h.rounded.H (aligned r d i))
    (p : Lattice) (hp : p ∈ fund (r*d)) :
    |height v p - C p + C 0| ≤ 4*r+1 := by
  obtain ⟨i,q,hq,rfl⟩ := in_aligned hr hp
  let x := aligned r d i
  have hu := increment (height_valid v) x hq
  have hw := increment h.valid x hq
  have ha : height v x = height h.rounded x := congrArg Int.cast (hv i)
  have hb : height h.rounded 0 = 0 := by rw [height,Period.zero,Int.cast_zero]
  have hh := h.rounded_error x 0
  rw [← ha,hb] at hh
  change |height v (x+q) - C (x+q) + C 0| ≤ _
  rw [abs_le] at hu hw hh ⊢
  constructor <;> linarith

private theorem affine_error (h : Profile N k C t a c L) (hL : 0 < L)
    (hn : 8*(r:ℝ)^2*L ≤ N) (hN : 0 < N) (x : Lattice) {p z : Lattice}
    (hp : p ∈ latticeBox r r) (hz : z ∈ latticeBox r r) :
    let P := SmoothGrid.grad C (x+p)
    |C (x+z) - C x - planeAt P.1 P.2 z| ≤ 1 := by
  intro P
  let F (y : Lattice) := C (x+y) - C x - planeAt P.1 P.2 y
  have hf (y) (hy : y ∈ latticeBox r r) (d) (hd : d = ex ∨ d = ey) :
      |F (y+d) - F y| ≤ 4*r*(L/N) := by
    have he : F (y+d) - F y = diff C d (x+y) - diff C d (x+p) := by
      rcases hd with rfl|rfl <;>
        simp [F,P,planeAt,SmoothGrid.grad,diff,ex,ey,add_assoc] <;> ring
    rw [he]
    have hdiff : |diff C d (x+y) - diff C d (x+p)| ≤
        ‖SmoothGrid.grad C (x+y) - SmoothGrid.grad C (x+p)‖ := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      rcases hd with rfl|rfl
      · exact le_max_left ..
      · exact le_max_right ..
    have hh (q) (hq : q ∈ latticeBox r r) :=
      lattice_lip (by positivity : 0 ≤ L / N) h.change x hq
    exact hdiff.trans ((norm_sub_le_norm_sub_add_norm_sub _ (SmoothGrid.grad C x) _).trans
      ((add_le_add (hh y hy) ((norm_sub_rev ..).trans_le (hh p hp))).trans_eq (by ring)))
  have ht := path_bound F (by positivity) hf hz
  have h₀ : F 0 = 0 := by simp [F,planeAt]
  rw [h₀,sub_zero] at ht
  refine ht.trans ?_
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hn]

private theorem tile_entropy (h : Profile N k C t a c L) (hL : 0 < L) (hr : 0 < r)
    (hn : 8*(r:ℝ)^2*L ≤ N) (hN : 0 < N) (x : Lattice)
    (hb : (Frame.mk x r r).carrier ⊆ latticeBox N N) :
    ∑ p ∈ cells r, entropy (SmoothGrid.grad C (x+p)) ≤
      logCount (piece h.rounded.square ⟨x,r,r⟩) + (price r * 3 + 4*r) := by
  let B : Frame := ⟨x,r,r⟩
  let u := h.rounded
  have hh (p) (hp : p ∈ cells r) :
      (r:ℝ)^2 * entropy (SmoothGrid.grad C (x+p)) ≤
        logCount (piece u.square B) + price r * (1+2) + 4*r := by
    have hg := h.valid.grad (x+p)
    refine affine_lower (piece u.square B) hr ⟨hg.1.1,hg.2.1⟩ ⟨hg.1.2,hg.2.2⟩ ?_
    intro z hz
    have hm := B.shift_mem hz.1
    have he := piece_read u.square B hm
    rw [add_sub_cancel_left,(globalPatch_valid u.square).2 (hb hm),
      (globalPatch_valid u.square).2 (hb B.origin_mem),
      u.square_read _ (hb hm),u.square_read _ (hb B.origin_mem)] at he
    rw [he,Int.cast_sub]
    have := mem_cells.mp hp
    have h₁ := h.rounded_error (x+z) x
    have h₂ := affine_error h hL hn hN x (p := p) (box_membership.mpr (by omega)) hz.1
    exact (abs_sub_le _ (C (x+z) - C x) _).trans ((add_le_add h₁ h₂).trans (by norm_num))
  have hs := sum_le_sum hh
  rw [← mul_sum,sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow] at hs
  rw [← add_assoc,show (3:ℝ) = 1+2 by norm_num]
  exact le_of_mul_le_mul_left hs (by positivity)

theorem Profile.entropy_bound (h : Profile (r*d) k C t a c L)
    (hL : 0 < L) (hr : 0 < r) (hn : 8*(r:ℝ)^2*L ≤ ((r*d:ℕ):ℝ)) (hN : 0 < r*d) :
    ∑ p ∈ fund (r*d), entropy (SmoothGrid.grad C p) ≤
      (∑ i, Real.log (classCount (piece h.rounded.square (squares r (aligned r d) i)))) +
        (d:ℝ)^2 * (price r * 3 + 4*r) + 2*((r*d:ℕ):ℝ)*r := by
  have he : fund (r*d) = cells (r*d) := by
    ext p
    rw [mem_fund,mem_cells]
    tauto
  rw [he]
  refine (aligned_sum h.valid hr (le_refl (r*d)) (Nat.le_add_right _ _)).trans (add_le_add ?_ le_rfl)
  have hs := sum_le_sum (s := univ) fun i _ => tile_entropy h hL hr hn hN
    (aligned r d i) ((aligned_layout r d).fits i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,← sq] at hs
  exact hs

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The perimeter and strip losses per unit area vanish in order,
first at fixed tile size and then as the tile size goes to infinity. -/

open Filter
open scoped Topology

namespace AlternatingHeight.Heat.Torus
open Entropy

theorem price_small : Tendsto (fun r : ℕ => price r / (r:ℝ)^2) atTop (𝓝 0) := by
  have hr : Tendsto (fun r : ℕ => (r:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun r : ℕ => Real.log (r+2) / (r:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hr
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
  have h := (hb.mul hl).const_mul 8
  rw [mul_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [price]
  field_simp

theorem tile_price_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, price r * 3 + 4*r ≤ ε*(r:ℝ)^2 := by
  have h := (price_small.mul_const 3).add (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
  rw [zero_mul,add_zero] at h
  filter_upwards [eventually_gt_atTop 0,h.eventually_lt_const he] with r hr hh
  rw [← div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hh.le
  field_simp

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Pressure lower bound. Use the frame origins of the rounded
profile, the entropy of the independently glued interiors and
the uniform action estimate for every resulting periodic board. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Entropy Mosaic

variable {N r d : ℕ} {k : Lattice} {C : Lattice → ℝ}
  {t : Lattice → Plane →L[ℝ] ℝ} {a c L ε : ℝ}

private theorem sum_value [NeZero N] (t : Lattice → Plane →L[ℝ] ℝ) (C : Lattice → ℝ) :
    (N:ℝ)^2 * value N t C =
      (∑ p ∈ fund N, entropy (SmoothGrid.grad C p)) + action N t C := by
  have hN : 0 < N := NeZero.pos _
  rw [value,expect_eq_sum_div_card,card_fund,Nat.cast_pow,
    mul_div_cancel₀ _ (by positivity),sum_add_distrib]
  rfl

private theorem strip_cost {n r L ε : ℝ} (hn : 0 < n)
    (h : (2*r + 2*L*(4*r+1))/n ≤ ε/2) :
    2*n*r + n^2 * (2*L/n * (4*r+1)) ≤ n^2 * (ε/2) := by
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg n)
  refine le_trans (le_of_eq ?_) hh
  field_simp

private theorem partition_tile [NeZero (r*d)] (h : Profile (r*d) k C t a c L)
    (hr : 0 < r) (hL : 0 < L) (hd : 8*(r:ℝ)^2*L ≤ ((r*d:ℕ):ℝ))
    (hp : price r * 3 + 4*r ≤ ε/2*(r:ℝ)^2)
    (hs : (2*(r:ℝ) + 2*L*(4*(r:ℝ)+1))/((r*d:ℕ):ℝ) ≤ ε/2) :
    exp (((r*d:ℕ):ℝ)^2*(value (r*d) t C - ε)) ≤
      ∑ u : Period (r*d) k, exp (action (r*d) t (height u)) := by
  have hN : 0 < r*d := NeZero.pos _
  let n : ℝ := ((r*d:ℕ):ℝ)
  let b := action (r*d) t C - n^2 * (2*L/n * (4*r+1))
  have hb (v : Period (r*d) k)
      (hv : ∀ i, v.H (aligned r d i) = h.rounded.H (aligned r d i)) :
      b ≤ action (r*d) t (height v) := by
    have ht := action_bound h (height_trace v) (h.aligned_error hr v hv)
    unfold b n
    linarith only [(abs_le.mp ht).1]
  refine le_trans (exp_le_exp.mpr ?_) (glued_weight h.rounded (aligned_layout r d)
    (fun v => action (r*d) t (height v)) (b := b) hb)
  have ht : (d:ℝ)^2 * (price r * 3 + 4*r) ≤ n^2 * (ε/2) := by
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg (d:ℝ))).trans_eq ?_
    unfold n
    rw [Nat.cast_mul]
    ring
  have hh := h.entropy_bound hL hr hd hN
  have hc := strip_cost (by positivity) hs
  rw [mul_sub,sum_value]
  unfold b n
  unfold n at ht
  linarith only [hh,ht,hc]

theorem partition_lower (_ha : 0 < a) (_hc : 0 < c) (hL : 0 < L) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {k C t}, r ∣ N →
      Profile N k C t a c L → exp ((N:ℝ)^2*(value N t C - ε)) ≤
        ∑ u : Period N k, exp (action N t (height u)) := by
  filter_upwards [eventually_gt_atTop 0,tile_price_small (half_pos he)] with r hr hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*(r:ℝ)^2*L)),
    (tendsto_const_div_atTop_nhds_zero_nat (2*(r:ℝ) + 2*L*(4*(r:ℝ)+1))).eventually_lt_const
      (half_pos he)] with N hd hs
  intro hN k C t hdiv h
  obtain ⟨d,rfl⟩ := hdiv
  exact partition_tile h hr hL hd hp hs.le

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Exponential smallness of a fixed defect under the tilted law. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open SmoothGrid Embed Entropy

variable {N r : ℕ} {k : Lattice} {a c L ε δ : ℝ} {C : Lattice → ℝ}
    {t : Lattice → Plane →L[ℝ] ℝ}

theorem tail_bound [NeZero N] (h : Profile N k C t a c L) (hr : 0 < r)
    (hd : r ∣ N) (hc : 0 < c)
    (hs : price r * 8 / (r:ℝ)^2 + 2*L/N * (2*(r:ℝ)^2) + 4/(r:ℝ) ≤ c*ε/2)
    (hl : exp ((N:ℝ)^2 * (value N t C - c*ε/4)) ≤
      ∑ u : Period N k, exp (action N t (height u))) :
    (∑ u : Period N k, if ε ≤ defect r C u then prob t u else 0) ≤
      exp (-((N:ℝ)^2 * (c*ε/4))) := by
  let E := (N:ℝ)^2 * (c*ε/4)
  let F := 4*(N:ℝ)^2/r
  have hi (u : Period N k) (_ : u ∈ univ) :
      (if ε ≤ defect r C u then prob t u else 0) ≤
      exp (-E-F) * exp (-(((N:ℝ)/r)^2 * logTiles r u)) := by
    split
    · next he =>
      refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hl).trans ?_
      rw [← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
      have hd' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc.le)
        (sq_nonneg (N:ℝ))
      have ha := mul_le_mul_of_nonneg_left hs (sq_nonneg (N:ℝ))
      rw [mul_add,← mul_div_assoc,mul_comm ((N:ℝ)^2) 4] at ha
      unfold E F
      linarith only [ha,hd',exp_cost h hr u]
    positivity
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (exp_logTiles hr hd k) (exp_pos _).le).trans_eq
  rw [← exp_add,show -E-F+4*(N:ℝ)^2/r = -E from sub_add_cancel _ _]

theorem defect_tail (ha : 0 < a) (hc : 0 < c) (hL : 0 < L) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ N : ℕ in large, ∀ [NeZero N] {k C t},
      Profile N k C t a c L →
      (∑ u : Period N k, if ε ≤ defect r C u then prob t u else 0) ≤
        exp (-((N:ℝ)^2 * (c*ε/4))) := by
  have hp : 0 < c*ε/4 := by positivity
  have ht := (price_small.mul_const 8).add (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
  rw [zero_mul,zero_add] at ht
  filter_upwards [partition_lower ha hc hL hp,ht.eventually_lt_const hp,
    eventually_gt_atTop 0] with r hl hr' hr
  have hs := (tendsto_const_div_atTop_nhds_zero_nat (2*L)).mul_const (2*(r:ℝ)^2)
  rw [zero_mul] at hs
  filter_upwards [hl.filter_mono large_le,large_dvd hr,
    (hs.eventually_lt_const hp).filter_mono large_le] with N hN hd hn
  intro _ k C t h
  refine tail_bound h hr hd hc ?_ (hN hd h)
  rw [div_mul_eq_mul_div] at hr'
  linarith only [hr',hn]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! A deterministic relation between a large height deviation and a
large error in the averaged slopes. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Metric
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves Embed SmoothGrid

variable {N r : ℕ} {k q : Lattice} {C w : Lattice → ℝ} {ε : ℝ}

def slopeErrorAt (w C : Lattice → ℝ) (p : Lattice) :=
  ‖SmoothGrid.grad w p - SmoothGrid.grad C p‖

private theorem by_path (hn : 0 < N) (hw : Trace N k w) (hc : Trace N k C)
    (hq : q ∈ fund N) :
    (𝔼 p ∈ fund N, |(w (p+q) - C (p+q)) - (w p - C p)|) ≤
      2*N*(𝔼 p ∈ fund N, slopeErrorAt w C p) := by
  let f := w - C
  let F (x : Lattice) := 𝔼 p ∈ fund N, |f (p+x) - f p|
  have h₀ : F 0 = 0 := by simp [F]
  have hz : q ∈ latticeBox N N := by
    have := mem_fund.mp hq
    exact box_iff.mp (in_box.mpr (by omega))
  have he : Cycle N (slopeErrorAt w C) := by
    intro x i
    rw [slopeErrorAt,slopeErrorAt,hw.grad_cycle x i,hc.grad_cycle x i]
  have hd (x) (_ : x ∈ latticeBox N N) (d) (h : d = ex ∨ d = ey) :
      |F (x+d) - F x| ≤ 𝔼 p ∈ fund N, slopeErrorAt w C p := by
    unfold F
    rw [← expect_sub_distrib,← he.expect_shift hn x]
    refine (abs_expect_le ..).trans (expect_le_expect fun p _ => ?_)
    refine (abs_abs_sub_abs_le ..).trans ?_
    rw [sub_sub_sub_cancel_right,← add_assoc]
    have hb : |SmoothGrid.diff w d (p+x) - SmoothGrid.diff C d (p+x)| ≤
        slopeErrorAt w C (p+x) := by
      rw [slopeErrorAt,Prod.norm_def]
      rcases h with rfl|rfl
      · exact (Real.norm_eq_abs _).symm.trans_le (le_max_left ..)
      · exact (Real.norm_eq_abs _).symm.trans_le (le_max_right ..)
    simp only [f,Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact hb
  have hh := path_bound F (expect_nonneg (fun _ _ => norm_nonneg _)) hd hz
  rw [h₀,sub_zero] at hh
  exact (le_abs_self _).trans hh

theorem slope_mean (hn : 0 < N) {b : ℝ} (hb : 0 < b) (u : Period N k)
    (he : defect r C u ≤ b^2) :
    (𝔼 p ∈ fund N, slopeErrorAt (average (r^2) (height u)) C p) ≤ 2*b := by
  have ha (x : ℝ) : x ≤ b + x^2/b := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hb]
    nlinarith [sq_nonneg (b-x)]
  refine (expect_le_expect fun p _ => ha (slopeErrorAt (average (r^2) (height u)) C p)).trans ?_
  rw [expect_add_distrib,expect_const (fund_pos hn),← expect_div]
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right he hb.le)).trans_eq
    (by field_simp; ring)

private theorem near_corner {m : ℕ} (h : SmoothGrid.Valid Set.univ w)
    (p : Lattice) (hp : p ∈ fund m) (x : Lattice) :
    |w (p+x) - w x| ≤ 2*m := by
  have hm := mem_fund.mp hp
  have hu := h (p+x) (Set.mem_univ _) x (Set.mem_univ _)
  have hl := h x (Set.mem_univ _) (p+x) (Set.mem_univ _)
  have ha : distanceCost (p+x) x ≤ (2:ℤ)*m := by
    simp only [distanceCost,Prod.fst_add,Prod.snd_add]; omega
  have hb : distanceCost x (p+x) ≤ (2:ℤ)*m := by
    simp only [distanceCost,Prod.fst_add,Prod.snd_add]; omega
  have h₁ : (distanceCost (p+x) x:ℝ) ≤ 2*m := by exact_mod_cast ha
  have h₂ : (distanceCost x (p+x):ℝ) ≤ 2*m := by exact_mod_cast hb
  rw [abs_le]; constructor <;> linarith

private theorem large_shape {m : ℕ} (hn : 0 < N) (hr : 0 < r) (hm : m ≤ N)
    (ht : 8*m + 4*(r:ℝ)^2 ≤ ε*N/2)
    (hc : Trace N k C) (hv : SmoothGrid.Valid Set.univ C)
    (u : Period N k) (h : badShape C ε u) :
    (m:ℝ)^2 * (ε*N/2) ≤ (N:ℝ)^2 *
      (2*N*(𝔼 p ∈ fund N, slopeErrorAt (average (r^2) (height u)) C p)) := by
  obtain ⟨q,hq,he⟩ := h
  let w := average (r^2) (height u)
  let D (p : Lattice) := |(w (p+q) - C (p+q)) - (w p - C p)|
  have hs : fund m ⊆ fund N := fun z hz => by
    have := mem_fund.mp hz
    exact mem_fund.mpr (by omega)
  have hw := height_valid u
  have hw' := hw.average (pow_pos hr 2)
  have hy (p) (hp : p ∈ fund m) : ε*N/2 ≤ D p := by
    have h₁ := near_corner hw' p hp q
    have h₂ := near_corner hv p hp q
    have h₃ := near_corner hw' p hp 0
    have h₄ := near_corner hv p hp 0
    rw [add_zero] at h₃ h₄
    change |w (p+q) - w q| ≤ 2*m at h₁
    change |w p - w 0| ≤ 2*m at h₃
    have ha : |w q - height u q| ≤ 2*(r:ℝ)^2 := by
      simpa using hw.average_close (pow_pos hr 2) q
    have hb : |w 0 - height u 0| ≤ 2*(r:ℝ)^2 := by
      simpa using hw.average_close (pow_pos hr 2) 0
    change ε*N < |(height u q - C q) - (height u 0 - C 0)| at he
    unfold D
    rcases lt_abs.mp he with he|he
    · refine le_trans ?_ (le_abs_self _)
      linarith only [ht,he,(abs_le.mp h₁).1,(abs_le.mp h₂).2,
        (abs_le.mp h₃).2,(abs_le.mp h₄).1,(abs_le.mp ha).1,(abs_le.mp hb).2]
    · refine le_trans ?_ (neg_le_abs _)
      linarith only [ht,he,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
        (abs_le.mp h₃).1,(abs_le.mp h₄).2,(abs_le.mp ha).2,(abs_le.mp hb).1]
  have hh := (sum_le_sum hy).trans
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _)
  rw [sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow] at hh
  have ha := by_path hn ((height_trace u).average (pow_pos hr 2)) hc hq
  rw [expect_eq_sum_div_card,card_fund,Nat.cast_pow,div_le_iff₀ (by positivity),mul_comm] at ha
  exact hh.trans ha

theorem shape_threshold (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℕ, 0 < r → ∀ᶠ N : ℕ in atTop,
      ∀ {k : Lattice} {C : Lattice → ℝ}, Trace N k C → SmoothGrid.Valid Set.univ C →
      ∀ u : Period N k, badShape C ε u → b ≤ defect r C u := by
  let d := min 1 (ε/32)
  have hd : 0 < d := by unfold d; positivity
  let a := d^2*ε/64
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2,by positivity,?_⟩
  intro r hr
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (2/d)),
    ht.eventually (eventually_ge_atTop (16*(r:ℝ)^2/ε))] with N hn hd' hr'
  intro k C hc hv u hb
  by_contra! hu
  let m := ⌊d*N⌋₊
  have h₁ : (m:ℝ) ≤ d*N := Nat.floor_le (by positivity)
  have hm : m ≤ N :=
    Nat.cast_le.mp (h₁.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left ..)))
  have h₂ : d*N/2 ≤ (m:ℝ) := by
    have h : 2 ≤ d*N := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hd'
    linarith only [Nat.lt_floor_add_one (d*N),h]
  have h₃ : 8*m + 4*(r:ℝ)^2 ≤ ε*N/2 := by
    have h := h₁.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
    linarith only [h,(div_le_iff₀ he).mp hr']
  have h₄ := large_shape hn hr hm h₃ hc hv u hb
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (slope_mean hn ha u hu.le) (by positivity)) (sq_nonneg _))
  have h₆ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity : 0 ≤ ε*N/2)).trans h₅
  unfold a at h₆
  linarith only [h₆,show 0 < d^2*ε*(N:ℝ)^3 by positivity]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The slope approximation and the uniform height concentration
for tilted periodic fields. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open SmoothGrid

variable {a c L ε b : ℝ} {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} [∀ i, NeZero (N i)] {k : ι → Lattice}
    {C g : ι → Lattice → ℝ} {t : ι → Lattice → Plane →L[ℝ] ℝ}

private theorem exp_small (hb : 0 < b) :
    Tendsto (fun n : ℕ => n * exp (-((n:ℝ)^2*b))) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (tendsto_const_div_atTop_nhds_zero_nat (1/b))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [exp_neg,← div_eq_mul_inv]
  have h := Real.add_one_le_exp ((n:ℝ)^2*b)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (show (n:ℝ)^2*b ≤ exp ((n:ℝ)^2*b) by linarith)).trans_eq
  field_simp

variable (hN : Tendsto N l large) (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (hp : ∀ i, Profile (N i) (k i) (C i) (t i) a c L)
    (hg : ∀ i x, g i x = (N i:ℝ) * field (t i) x)
include hN ha hc hL hp hg

theorem profile_rare (he : 0 < ε) :
    Tendsto (fun i => rare (k := k i) (N i) (g i) (C i) ε) l (𝓝 0) := by
  obtain ⟨b,hb,hs⟩ := shape_threshold he
  obtain ⟨r,hr,ht⟩ := ((eventually_gt_atTop 0).and (defect_tail ha hc hL hb)).exists
  apply squeeze_zero' _ _ ((exp_small (by positivity : 0 < c*b/4)).comp (hN.mono_right large_le))
  · refine Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg ?_)
    intro u _
    split
    · rw [tiltProb_eq (hp i).cycle (hg i)]
      exact (prob_pos ..).le
    exact le_rfl
  filter_upwards [hN.eventually ht,(hN.mono_right large_le).eventually (hs r hr)] with i hi hs
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun u _ => ?_) (hi (hp i))
  rw [tiltProb_eq (hp i).cycle (hg i)]
  by_cases hu : badShape (C i) ε u
  · rw [ite_eq_left hu,ite_eq_left (hs (hp i).trace (hp i).valid u hu)]
  rw [ite_eq_right hu]
  split
  · exact (prob_pos ..).le
  exact le_rfl

variable [∀ i, Nonempty (Period (N i) (k i))]

theorem profile_slope (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ i in l,
      siteAvg (N i) (k := k i) (g i) (fun u p =>
        ‖SmoothGrid.grad (average (r^2) (height u)) p - SmoothGrid.grad (C i) p‖) ≤ ε := by
  let b := ε/4
  have hb : 0 < b := by unfold b; positivity
  have hu := exp_small (by positivity : 0 < c*b^2/4)
  filter_upwards [defect_tail ha hc hL (pow_pos hb 2),eventually_gt_atTop 0] with r ht hr
  filter_upwards [hN.eventually ht,(hN.mono_right large_le).eventually
    (hu.eventually_lt_const (half_pos he))] with i hi hd
  rw [siteAvg_eq (hp i).cycle (hg i)]
  have hn := NeZero.pos (N i)
  have hz : exp (-((N i:ℝ)^2 * (c*b^2/4))) ≤ ε/2 :=
    (le_mul_of_one_le_left (exp_pos _).le (by exact_mod_cast hn : (1:ℝ) ≤ N i)).trans hd.le
  have hh (u : Period (N i) (k i)) (_ : u ∈ univ) :
      prob (t i) u * (𝔼 p ∈ fund (N i), slopeErrorAt (average (r^2) (height u)) (C i) p) ≤
        prob (t i) u * (2*b) + if b^2 ≤ defect r (C i) u then prob (t i) u else 0 := by
    have h₁ := prob_pos (t i) u
    split
    · refine (mul_le_of_le_one_right h₁.le ?_).trans (le_add_of_nonneg_left (by positivity))
      apply expect_le (fund_pos hn)
      intro p _
      have hw := (height_valid u).average (pow_pos hr 2)
      have hv := (hp i).valid
      have h (d) (hd : d = Moves.ex ∨ d = Moves.ey) :
          |diff (average (r^2) (height u)) d p - diff (C i) d p| ≤ 1 := by
        have hx := hw.diff hd p
        have hy := hv.diff hd p
        rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
      rw [slopeErrorAt,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨h _ (.inl rfl),h _ (.inr rfl)⟩
    · next hf =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (slope_mean hn hb u (le_of_not_ge hf)) h₁.le
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← sum_mul,prob_sum,one_mul]
  have h₂ := (hi (hp i)).trans hz
  exact (add_le_add le_rfl h₂).trans_eq (by unfold b; ring)

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Uniform control of the tail of the interval length for an arbitrary
family of slowly varying tilts. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Embed

structure Ensemble (a c L : ℝ) where
  n : ℕ
  k : Lattice
  nz : NeZero n
  exists_board : Nonempty (Period n k)
  pos : Positive k
  C : Lattice → ℝ
  t : Lattice → Plane →L[ℝ] ℝ
  profile : Profile n k C t a c L
  small : ∀ x ∈ fund n, |(n:ℝ) * field t x| ≤ a/128

namespace Ensemble

attribute [instance] nz exists_board

variable {a c L ε : ℝ} {r : ℕ}

def g (X : Ensemble a c L) (x : Lattice) := (X.n:ℝ) * field X.t x

theorem zero (X : Ensemble a c L) : ∑ x ∈ fund X.n, X.g x = 0 := by
  unfold g
  rw [← mul_sum,field_sum X.profile.cycle (Classical.arbitrary (Period X.n X.k)),mul_zero]

def law : Filter (Ensemble a c L) := comap n large

theorem size : Tendsto (n (a := a) (c := c) (L := L)) law large :=
  tendsto_comap

theorem bound (X : Ensemble a c L) (ha : 0 < a) (ha' : a ≤ 1) :
    moveTail X.n X.pos X.g 0 ≤ 64/a :=
  moveTail_bound X.pos X.zero X.profile ha ha' X.small

theorem tight (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c) (hL : 0 < L) (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ X : Ensemble a c L in law, moveTail X.n X.pos X.g K ≤ ε := by
  let hN := size (a := a) (c := c) (L := L)
  have hg (X : Ensemble a c L) (x) : X.g x = X.n * field X.t x := rfl
  refine length_tight pos ha ha' (hN.mono_right large_le) (Eventually.of_forall profile)
    (Eventually.of_forall zero) (Eventually.of_forall small) ?_ ?_ he
  · exact fun _ hx => profile_rare hN ha hc hL profile hg hx
  · exact fun _ hx => profile_slope hN ha hc hL profile hg hx

end Ensemble
end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Uniform tightness at constant interior slopes. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves

variable {a c L ε : ℝ} {N : ℕ} [NeZero N] {k : Lattice}

theorem margin_pos (ha : 0 < a) (h : Period.Margin N k a) : Positive k := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx := (le_div_iff₀ hn).mp h.1.1
  have hy := (le_div_iff₀ hn).mp h.2.1
  exact ⟨by exact_mod_cast (mul_pos ha hn).trans_le hx,
    by exact_mod_cast (mul_pos ha hn).trans_le hy⟩

private theorem plane_valid (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] :
    SmoothGrid.Valid Set.univ (plane N k) := by
  intro p hp q hq
  have hh := expect_le_expect (s := univ) fun u : Period N k => fun _ =>
    height_valid u p hp q hq
  rw [expect_add_distrib,Fintype.expect_const] at hh
  change Period.mean N k p ≤ Period.mean N k q + _ at hh
  rw [Period.mean_plane,Period.mean_plane] at hh
  exact hh

variable [Nonempty (Period N k)]

omit [NeZero N] [Nonempty (Period N k)] in
private theorem plane_grad (p : Lattice) :
    SmoothGrid.grad (plane N k) p = ((k.1:ℝ)/N,(k.2:ℝ)/N) := by
  ext <;> simp [SmoothGrid.grad,SmoothGrid.diff,plane,ex,ey] <;> ring

private theorem affine_ensemble (ha : 0 < a) (h : Period.Margin N k a)
    (hc : 0 < c) (hl : 0 < L)
    (hs : ∀ p : Plane, a ≤ depth p →
      DifferentiableAt ℝ tension p ∧ Tension.Support p (fderiv ℝ tension p) c L) :
    ∃ X : Ensemble a c (max L (2/a)), X.n = N ∧ X.k = k ∧ X.g = 0 := by
  let p : Plane := ((k.1:ℝ)/N,(k.2:ℝ)/N)
  have hd : a ≤ depth p := by
    simp only [depth,fold,p,le_min_iff]
    exact ⟨⟨h.1.1,by linarith [h.1.2]⟩,⟨h.2.1,by linarith [h.2.2]⟩⟩
  let t : Lattice → Plane →L[ℝ] ℝ := fun _ => fderiv ℝ tension p
  have hg := (hs p hd).2
  have hf (x) : field t x = 0 := by simp [field,t]
  have hp : Profile N k (plane N k) t a c (max L (2/a)) := by
    refine ⟨plane_wind (NeZero.pos N) k,plane_valid N k,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
    · intro x; rw [plane_grad]; exact hd
    · intro x; rw [plane_grad]
      intro q hq
      exact ⟨(hg q hq).1,(hg q hq).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩
    · intro x
      apply le_trans _ (le_max_right _ _)
      refine Tension.slope_bound ha hd fun q hq => ?_
      exact sub_nonneg.mp ((mul_nonneg hc.le (sq_nonneg _)).trans (hg q hq).1)
    · intro x d _
      rw [plane_grad,plane_grad,sub_self,norm_zero]
      positivity
    intro x d _
    simp only [t,sub_self,norm_zero]; positivity
  let X : Ensemble a c (max L (2/a)) :=
    ⟨N,k,inferInstance,inferInstance,margin_pos ha h,_,_,hp,
      fun x _ => by rw [hf,mul_zero,abs_zero]; positivity⟩
  exact ⟨X,rfl,rfl,funext fun x => by change (N:ℝ) * field t x = 0; rw [hf,mul_zero]⟩

theorem affine_tight (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ n : ℕ in large, ∀ [NeZero n] {j : Lattice}
      [Nonempty (Period n j)], ∀ (h : Period.Margin n j a),
        moveTail n (margin_pos ha h) 0 K ≤ ε := by
  obtain ⟨c,L,hc,hL,hs⟩ := Tension.interior_support ha
  obtain ⟨K,hK,h⟩ := Ensemble.tight ha ha' hc (lt_max_of_lt_left hL : 0 < max L (2/a)) he
  obtain ⟨s,hsl,ht⟩ := Filter.mem_comap.mp h
  refine ⟨K,hK,?_⟩
  filter_upwards [hsl] with n hn
  intro nz j he hj
  obtain ⟨X,rfl,rfl,hg⟩ := affine_ensemble ha hj hc hL hs
  have hx : moveTail X.n X.pos X.g K ≤ ε := ht (show X.n ∈ s from hn)
  rw [hg] at hx
  exact hx

end AlternatingHeight.Heat.Torus
