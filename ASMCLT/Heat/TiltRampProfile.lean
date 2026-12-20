module

public import ASMCLT.Heat.TiltSymGradient

@[expose] public section

noncomputable section
/-! Two local observables for the ramp test. -/

open ASM.Paper ASM.Paper.Surface
open scoped Classical

namespace AlternatingHeight.Heat.Torus.Ramp

variable {N : ℕ} {k : Lattice}

def current (K : ℕ) (v : Lattice) (u : Period N k) (x : Lattice) :=
  cell v u x - moveTile K (fun _ d => (dotZ v d : ℝ))
    (Embed.sample (2*K) (Period.shift (x-((K:ℤ),(K:ℤ))) u))

def mass (K : ℕ) (u : Period N k) (x : Lattice) :=
  lengthTile K (Embed.sample (2*K) (Period.shift (x-((K:ℤ),(K:ℤ))) u))

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! The finite-truncation current is read on the two plateaus. The mass
on the rising quarter takes slopes within twice the ramp amplitude. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Embed TiltLocal

variable {ι : Type*} {l : Filter ι} {a c L h η R δ : ℝ} {K : ℕ} {v : Lattice} {p : Plane}
    {X : ι → Ensemble a c L}

private theorem expand_current {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
    (g : Lattice → ℝ) (hv : Dir v) (hd : 4 ∣ N) (K : ℕ) :
    siteAvg N (k := k) g (fun u x => sign N v x * current K v u x) =
    v.1 * (0 - siteAvg N (k := k) g (fun u x => sign N v x * dy u x)) -
    ((v.1:ℝ) + v.2) * siteAvg N (k := k) g (fun u x => sign N v x * B u x) -
    siteAvg N (k := k) g (fun u x => sign N v x * moveTile K (fun _ d => (dotZ v d : ℝ))
      (sample (2*K) (Period.shift (x-((K:ℤ),(K:ℤ))) u))) := by
  have hz : siteAvg N (k := k) g (fun _ x => sign N v x) = 0 := by
    rw [site_free]
    simp only [sign,expect_sub_distrib,quarter_mean hv (NeZero.pos N) hd 0 (by decide),
      quarter_mean hv (NeZero.pos N) hd 2 (by decide),sub_self]
  rw [← hz,← site_sub,← site_mul,← site_mul,← site_sub,← site_sub]
  congr 1
  funext u x
  rw [current,cell]
  ring

theorem current_limit (hX : Tendsto X l Ensemble.law) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 < L) (hv : Dir v) (hp : p ∈ openSquare) (hq : p+h • SmoothGrid.vec v ∈ openSquare)
    (hh : ∀ i, (X i).C = C (X i).n p h v) (K : ℕ) :
    Tendsto (fun i => siteAvg (X i).n (k := (X i).k) (X i).g
      (fun u x => sign (X i).n v x * current K v u x))
      l (𝓝 ((J K v p - J K v (p+h • SmoothGrid.vec v)) / 4)) := by
  have h₁ := sign_local hX ha hc hL hv hp hq hh (1,1) dyTile
  have h₂ := sign_local hX ha hc hL hv hp hq hh (1,1) frontTile
  have h₃ := sign_local hX ha hc hL hv hp hq hh ((K:ℤ),(K:ℤ))
    (moveTile K (fun _ d => (dotZ v d : ℝ)))
  simp only [dyTile_sample] at h₁
  simp only [frontTile_sample] at h₂
  have ht := (((h₁.const_sub 0).const_mul (v.1:ℝ)).sub
    (h₂.const_mul ((v.1:ℝ)+v.2))).sub h₃
  have hn : Tendsto (fun i => (X i).n) l large := Ensemble.size.comp hX
  have he := hn.eventually (large_dvd (by decide : 0 < 4))
  refine (ht.congr' (f₂ := fun i => siteAvg (X i).n (k := (X i).k) (X i).g
    (fun u x => sign (X i).n v x * current K v u x)) ?_).mono_right ?_
  · filter_upwards [he] with i hi
    exact (expand_current (X i).g hv hi K).symm
  apply le_of_eq
  congr 1
  unfold J
  ring

theorem mass_limit (hX : Tendsto X l Ensemble.law) (ha : 0 < a) (hc : 0 < c)
    (hL : 0 < L) (hv : Dir v) (hh : ∀ i, (X i).C = C (X i).n p h v) (hh' : 0 < |h|)
    (hR : ∀ s : Plane, ‖s-p‖ ≤ 2*|h| → |localLimit (lengthTile K) s.1 s.2 - R| ≤ η)
    (hδ : 0 < δ) :
    ∀ᶠ i in l, |siteAvg (X i).n (k := (X i).k) (X i).g
      (fun u x => quarter (X i).n v 1 x * mass K u x) - R/4| ≤ η + δ := by
  have hn : Tendsto (fun i => (X i).n) l large := Ensemble.size.comp hX
  have hx := quarter_local hX ha hc hL hv 1 (by decide) ((K:ℤ),(K:ℤ)) (lengthTile K)
  have hi := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (hn.mono_right large_le)
  filter_upwards [hn.eventually (large_dvd (by decide : 0 < 4)),
    hi.eventually_lt_const hh',Metric.tendsto_nhds.mp hx _ hδ] with i hd he ht
  rw [Real.dist_eq,sub_zero] at ht
  rw [add_comm η]
  refine (abs_sub_le _ _ _).trans (add_le_add ht.le ?_)
  have hz : R/4 = 𝔼 x ∈ fund (X i).n, quarter (X i).n v 1 x * R := by
    rw [← expect_mul,quarter_mean hv (NeZero.pos _) hd 1 (by decide)]
    ring
  rw [hz,← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le (fund_pos (NeZero.pos _)) fun x _ => ?_)
  rw [← mul_sub,abs_mul]
  have hbound : |quarter (X i).n v 1 x| ≤ 1 := by
    rcases quarter_bit (X i).n v 1 x with hq|hq <;> simp [hq]
  apply (mul_le_of_le_one_left (abs_nonneg _) hbound).trans
  unfold target
  rw [hh]
  exact hR _ ((grad_near hv (NeZero.pos _) p h x).trans
    ((add_le_add_left he.le _).trans_eq (two_mul _).symm))

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Rescaled increments of the ramp test. The error for a fixed short
move is bounded by sign changes among finitely many shifts. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open SmoothGrid (path_bound)

variable {N K : ℕ} {k x y v : Lattice} {u : Period N k}

theorem cell_error (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N)
    (u : Period N k) (x : Lattice) :
    |(N:ℝ) * cellWork (test N v) u x - 4 * sign N v x * cell v u x| ≤
      4 * |sign N v (x+ey) - sign N v x| := by
  have h₁ := diff_test hv hn hd x ey (Or.inr rfl)
  have h₂ := diff_test hv hn hd (x+ey) ex (Or.inl rfl)
  simp [dotZ,ex,ey] at h₁ h₂
  have h₃ : |1-dy u x-B u x| ≤ 1 := by
    have h₄ : dy u x = 0 ∨ dy u x = 1 := by
      have := (steps u x).2.2
      unfold dy
      exact_mod_cast (show u.H (x+ey) - u.H x = 0 ∨ u.H (x+ey) - u.H x = 1 by omega)
    rcases h₄ with h|h <;> rw [h,B] <;> split <;> norm_num
  have h₄ : |(v.1:ℝ)| ≤ 1 := by
    rcases hv with rfl|rfl|rfl <;> norm_num [ex,ey]
  have he : (N:ℝ) * cellWork (test N v) u x - 4 * sign N v x * cell v u x =
      4 * (sign N v (x+ey) - sign N v x) * (1-dy u x-B u x) * v.1 := by
    rw [cellWork,cell,add_right_comm x ex ey]
    simp only [ex,ey] at *
    linear_combination -(B u x)*h₁ + (1-dy u x-B u x)*h₂
  rw [he,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_of_le_one_right (by positivity) h₄).trans
    (mul_le_of_le_one_right (by positivity) h₃)

theorem span_box (h : Span u x y) (hl : #(band N x y) ≤ K) :
    y-x ∈ latticeBox K K := by
  have := h.le
  rw [h.length] at hl
  rw [box_membership]
  simp only [Prod.le_def,Prod.fst_sub,Prod.snd_sub] at this ⊢
  omega

theorem test_size (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (h : Span u x y)
    (hl : #(band N x y) ≤ K) :
    |(N:ℝ) * (test N v y - test N v x)| ≤ 8*K := by
  let F (p : Lattice) := (N:ℝ) * test N v (x+p)
  have hs (p : Lattice) (_ : p ∈ latticeBox K K) (d) (h' : d = ex ∨ d = ey) :
      |F (p+d) - F p| ≤ 4 := by
    unfold F
    rw [← mul_sub,← add_assoc,diff_test hv hn hd _ _ h']
    rcases hv.dot_step h' with hz|hz
    · norm_num [hz]
    rw [hz,Int.cast_one,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_of_le_one_right (by norm_num) (sign_abs ..)
  have ht := path_bound F (by norm_num) hs (span_box h hl)
  unfold F at ht
  rw [add_sub_cancel,add_zero,← mul_sub] at ht
  exact ht.trans_eq (by ring)

theorem test_error (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (h : Span u x y)
    (hl : #(band N x y) ≤ K) :
    |(N:ℝ) * (test N v y - test N v x) - 4 * sign N v x * dotZ v (y-x)| ≤
      8*K * osc N K v x := by
  let F (p : Lattice) := (N:ℝ) * test N v (x+p) - 4 * sign N v x * dotZ v p
  have hs (p) (hp : p ∈ latticeBox K K) (d) (h' : d = ex ∨ d = ey) :
      |F (p+d) - F p| ≤ 4 * osc N K v x := by
    have he : F (p+d) - F p = 4 * (sign N v (x+p)-sign N v x) * dotZ v d := by
      unfold F
      rw [dot_add,Int.cast_add,← add_assoc]
      linear_combination diff_test hv hn hd (x+p) d h'
    rw [he]
    rcases hv.dot_step h' with hz|hz
    · rw [hz,Int.cast_zero,mul_zero,abs_zero]
      exact mul_nonneg (by norm_num) (osc_nonneg ..)
    rw [hz,Int.cast_one,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (osc_le hp N v x)) (by norm_num)
  have ht := path_bound F (mul_nonneg (by norm_num) (osc_nonneg ..)) hs (span_box h hl)
  have hz : dotZ v 0 = 0 := by simp [dotZ]
  unfold F at ht
  rw [add_sub_cancel,add_zero,hz,Int.cast_zero,mul_zero,sub_zero,sub_right_comm,← mul_sub] at ht
  exact ht.trans_eq (by ring)

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Torus.Ramp

section
/-! Taylor error for the exponential tilt on one lifted interval. -/

variable {N K : ℕ} {k x y v : Lattice} {u : Period N k} {w : Lattice → ℝ}
    {b β : ℝ} {a : Root N k}

theorem test_abs (hn : 0 < N) (v x : Lattice) : |test N v x| ≤ 1 := by
  have h := test_unit hn v x
  exact (abs_of_nonneg h.1).trans_le h.2

theorem gain_one (hn : 0 < N) (hk : Positive k) (hr : Rise a.1 a.2)
    (hw : ∀ p, |w p| ≤ 1) : |gain hk w a| ≤ 1 := by
  let : NeZero N := ⟨hn.ne'⟩
  have hh := gain_bound hk (N := N) (fun p _ => hw p) a
  rw [one_mul] at hh
  refine hh.trans (div_le_one_of_le₀ ?_ (by positivity))
  exact_mod_cast (tip_span hk hr).short.le

theorem taylor (hn : 0 < N) (hk : Positive k) (hr : Rise a.1 a.2)
    (hw : ∀ p, |w p| ≤ 1) (hl : length hk a ≤ K) :
    |(N:ℝ) * (Real.exp (gain hk w a)-1-gain hk w a) * test N v (tip hk a)| ≤
      (K:ℝ)^2 / N := by
  let : NeZero N := ⟨hn.ne'⟩
  have hh := gain_bound hk (N := N) (fun p _ => hw p) a
  rw [one_mul] at hh
  have hm := hh.trans (div_le_div_of_nonneg_right
    (show (length hk a:ℝ) ≤ K from by exact_mod_cast hl) (Nat.cast_nonneg N))
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg N)]
  refine (mul_le_of_le_one_right (by positivity) (test_abs hn ..)).trans ?_
  have hq := Real.abs_exp_sub_one_sub_id_le (gain_one hn hk hr hw)
  have hr' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hr'
  exact (mul_le_mul_of_nonneg_left (hq.trans hr') (Nat.cast_nonneg N)).trans_eq (by field_simp)

theorem charge_long (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (hk : Positive k)
    (hr : Rise a.1 a.2) (hw : ∀ p, |w p| ≤ 1) :
    |charge hk w v a| ≤ 10 * length hk a := by
  have hs := tip_span hk hr
  have ht := test_size hv hn hd hs le_rfl
  have hg := gain_one hn hk hr hw
  let : NeZero N := ⟨hn.ne'⟩
  have hh := gain_bound hk (N := N) (fun p _ => hw p) a
  rw [one_mul] at hh
  have he : |Real.exp (gain hk w a)-1| ≤ 2 * |gain hk w a| := by
    have hq := Real.abs_exp_sub_one_sub_id_le hg
    have hq' : gain hk w a ^ 2 ≤ |gain hk w a| := by
      simpa only [← sq,sq_abs,mul_one] using mul_le_mul_of_nonneg_left hg (abs_nonneg (gain hk w a))
    have hh' := abs_sub_le (Real.exp (gain hk w a)-1) (gain hk w a) 0
    rw [sub_zero,sub_zero] at hh'
    linarith only [hh',hq,hq']
  refine (abs_add_le ..).trans ((add_le_add ht ?_).trans_eq
    (show 8 * (length hk a:ℝ) + 2 * length hk a = 10 * length hk a by ring))
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg N)]
  refine (mul_le_of_le_one_right (by positivity) (test_abs hn ..)).trans ?_
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
    (Nat.cast_nonneg N)).trans_eq (by field_simp)

theorem ramp_shift (h : Span u x y) (hl : #(band N x y) ≤ K)
    {p : Lattice} (hp : p ∈ band N x y) (v : Lattice) :
    |rampSign N v (p-axis v) - rampSign N v x| ≤ osc N K v x := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have ht : q-x ∈ latticeBox K K := by
    have := box_membership.mp (span_box h hl)
    rw [box_membership]
    simp only [mem_Icc,Prod.le_def,Prod.fst_sub,Prod.snd_sub] at hq this ⊢
    omega
  have hc : rampSign N v (rep N q-axis v) = rampSign N v (q-axis v) := by
    obtain ⟨i,hi⟩ := lift_rep N q
    conv_rhs => rw [hi,add_sub_right_comm,rampSign,quarter_cycle N v 1 _ i,
      quarter_cycle N v 3 _ i]
    rfl
  rw [hc]
  have hh := osc_le ht N v x
  rw [← add_sub_assoc x (q-x) (axis v),add_sub_cancel] at hh
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans hh
end

section
/-! First order expansion on a band with length at most the cutoff.
The uniform slope error is paid against its actual length. -/

variable {N K : ℕ} {k x y v : Lattice} {u : Period N k} {w : Lattice → ℝ}
    {b β : ℝ} {a : Root N k}

theorem point_error (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N)
    (hs : Span u x y) (hl : #(band N x y) ≤ K)
    (hw : ∀ p, |w p| ≤ 1) (hb : |b| ≤ 1)
    (ha : ∀ p, |w p + 4 * b * rampSign N v (p-axis v)| ≤ β)
    (p : Lattice) (hp : p ∈ band N x y) :
    |w p * test N v y + 4 * b * quarter N v 1 x| ≤
      β + (4 * osc N K v x + 8*K/N) := by
  have hx := test_size hv hn hd hs hl
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg N),mul_comm] at hx
  have h₁ : |w p * (test N v y - test N v x)| ≤ 8*K/N := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw p)).trans
      ((le_div_iff₀ (by positivity)).mpr hx)
  have h₂ : |(w p + 4 * b * rampSign N v (p-axis v)) * test N v x| ≤ β := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (test_abs hn ..)).trans (ha p)
  have h₃ : |4 * b * (rampSign N v (p-axis v) - rampSign N v x) * test N v x| ≤
      4 * osc N K v x := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (mul_le_of_le_one_right (by positivity) (test_abs hn ..)).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hb) (ramp_shift hs hl hp v)
      (abs_nonneg _) (by norm_num)
  rw [← test_mul hn,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem gain_short (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (hk : Positive k)
    (hr : Rise a.1 a.2) (hl : length hk a ≤ K)
    (hw : ∀ p, |w p| ≤ 1) (hb : |b| ≤ 1)
    (ha : ∀ p, |w p + 4 * b * rampSign N v (p-axis v)| ≤ β) :
    |(N:ℝ) * gain hk w a * test N v (tip hk a) + 4 * b * quarter N v 1 a.2 * length hk a| ≤
      β * length hk a + (K:ℝ) * (4 * osc N K v a.2 + 8*K/N) := by
  let D := 4 * osc N K v a.2 + 8*K/N
  have ht : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num) (osc_nonneg ..)) (by positivity)
  have h := (abs_sum_le_sum_abs ..).trans (sum_le_sum
    (point_error hv hn hd (tip_span hk hr) hl hw hb ha))
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at h
  rw [gain,mul_div_cancel₀ _ (by positivity),length,mul_comm (4 * b * _)]
  apply h.trans
  rw [mul_add,mul_comm _ β]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (length hk a:ℝ) ≤ K from by exact_mod_cast hl) ht)

theorem charge_short (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (hk : Positive k)
    (hr : Rise a.1 a.2) (hl : length hk a ≤ K)
    (hw : ∀ p, |w p| ≤ 1) (hb : |b| ≤ 1)
    (ha : ∀ p, |w p + 4 * b * rampSign N v (p-axis v)| ≤ β) :
    |charge hk w v a - 4 * sign N v a.2 * dotZ v (tip hk a-a.2) +
      4 * b * quarter N v 1 a.2 * length hk a| ≤
      β * length hk a + (12*K * osc N K v a.2 + 33*(K:ℝ)^2/N) := by
  have ht := abs_le.mp (test_error hv hn hd (tip_span hk hr) hl)
  have hg := abs_le.mp (gain_short hv hn hd hk hr hl hw hb ha)
  have he := abs_le.mp (taylor (v := v) hn hk hr hw hl)
  rw [charge,abs_le]
  have hp : 0 ≤ (K:ℝ)^2/N := by positivity
  simp only [div_eq_mul_inv] at hg he hp ⊢
  constructor <;> linarith only [ht,hg,he,hp]
end

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Pointwise comparison of the exact identity and the truncated
observables, followed by averaging under the tilted measure. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ey)
open TiltLocal

variable {N : ℕ} {k v : Lattice} {w : Lattice → ℝ} {b β : ℝ}

def fee (hk : Positive k) (K : ℕ) (β : ℝ) (a : Root N k) :=
  β * length hk a + 10 * tall hk K a

set_option maxHeartbeats 500000 in
theorem point_test (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (hk : Positive k)
    (hw : ∀ p, |w p| ≤ 1) (hb : |b| ≤ 1) (hβ : 0 ≤ β)
    (ha : ∀ p, |w p + 4 * b * rampSign N v (p-axis v)| ≤ β)
    (K : ℕ) (u : Period N k) (x : Lattice) :
    |output hk w v u x - 4 * (sign N v x * current K v u x +
      b * (quarter N v 1 x * mass K u x))| ≤
      cost N K v x + if Rise u x then fee hk K β (u,x) else 0 := by
  have hc := abs_le.mp (cell_error hv hn hd u x)
  have hp : 0 ≤ 12*K * osc N K v x + 33*(K:ℝ)^2/N := by
    have := osc_nonneg N K v x
    positivity
  rw [current,mass,moveTile_sample hk,lengthTile_sample hk,output,cost]
  by_cases hr : Rise u x
  · rw [ite_eq_left hr,ite_eq_left hr,fee,tall]
    by_cases hl : length hk (u,x) ≤ K
    · have hs := abs_le.mp (charge_short (a := (u,x)) hv hn hd hk hr hl hw hb ha)
      rw [ite_eq_left (And.intro hr hl),ite_eq_left (And.intro hr hl),
        ite_eq_right (not_lt.mpr hl),abs_le]
      simp only at hs
      constructor <;> linarith only [hc,hs]
    have hs := abs_le.mp (charge_long (a := (u,x)) hv hn hd hk hr hw)
    have hg : 0 ≤ β * length hk (u,x) := by positivity
    rw [ite_eq_left (lt_of_not_ge hl)]
    simp only [hl,and_false,ite_false,abs_le]
    constructor <;> linarith only [hc,hs,hp,hg]
  simp only [hr,false_and,ite_false,abs_le]
  constructor <;> linarith only [hc,hp]

variable [NeZero N]

theorem move_fee (hk : Positive k) (w : Lattice → ℝ) (K : ℕ) (β : ℝ) :
    moveAvg N hk w (fee hk K β) =
    β * moveTail N hk w 0 + 10 * moveTail N hk w K := by
  rw [moveTail_zero,moveTail_eq,moveAvg,← mul_div_assoc,← mul_div_assoc,← add_div]
  congr 1
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun a _ => by unfold fee; ring

theorem averaged_test [Nonempty (Period N k)] (hv : Dir v) (hd : 4 ∣ N) (hk : Positive k)
    (hz : ∑ p ∈ fund N, w p = 0) (hw : ∀ p, |w p| ≤ 1) (hb : |b| ≤ 1) (hβ : 0 ≤ β)
    (ha : ∀ p, |w p + 4 * b * rampSign N v (p-axis v)| ≤ β) (K : ℕ) :
    4 * |siteAvg N w (k := k) (fun u x => sign N v x * current K v u x) +
      b * siteAvg N w (k := k) (fun u x => quarter N v 1 x * mass K u x)| ≤
      (𝔼 x ∈ fund N, cost N K v x) + (β * moveTail N hk w 0 + 10 * moveTail N hk w K) := by
  have hh := (site_abs w _).trans
    (site_mono w (point_test hv (NeZero.pos N) hd hk hw hb hβ ha K))
  rw [site_sub,output_zero hk hz,zero_sub,abs_neg,site_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4),site_add,site_mul,site_add,site_free,site_rise hk,
    move_fee] at hh
  exact hh

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! At fixed cutoff the mean cost of crossing a ramp breakpoint tends
to zero. The remaining error depends on the first moment and its tail. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ey)

variable {v : Lattice} {ε : ℝ}

theorem osc_limit (hv : Dir v) (K : ℕ) :
    Tendsto (fun N => 𝔼 x ∈ fund N, osc N K v x) large (𝓝 0) := by
  simpa only [osc,expect_sum_comm,expect_add_distrib,add_zero,sum_const_zero] using
    tendsto_finsetSum (fund (K+1)) (fun d _ =>
      (sign_slow hv d).add (rampSign_slow hv (d-axis v)))

theorem cost_limit (hv : Dir v) (K : ℕ) :
    Tendsto (fun N => 𝔼 x ∈ fund N, cost N K v x) large (𝓝 0) := by
  have h := ((sign_slow hv ey).const_mul 4).add (((osc_limit hv K).const_mul (12*(K:ℝ))).add
    ((tendsto_const_div_atTop_nhds_zero_nat (33*(K:ℝ)^2)).mono_left large_le))
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono large_le] with N hn
  simp only [cost,expect_add_distrib,← mul_expect,expect_const (fund_pos hn)]

theorem test_approx (hv : Dir v) (K : ℕ) (hε : 0 < ε) :
    ∀ᶠ N in large, ∀ [NeZero N] {k : Lattice} [Nonempty (Period N k)] (hk : Positive k)
      {w : Lattice → ℝ} {b β : ℝ}, (∑ p ∈ fund N, w p = 0) →
      (∀ p, |w p| ≤ 1) → |b| ≤ 1 → 0 ≤ β →
      (∀ p, |w p + 4 * b * rampSign N v (p-axis v)| ≤ β) →
      |siteAvg N w (k := k) (fun u x => sign N v x * current K v u x) +
        b * siteAvg N w (k := k) (fun u x => quarter N v 1 x * mass K u x)| ≤
        β * moveTail N hk w 0 + 8 * moveTail N hk w K + ε := by
  filter_upwards [large_dvd (by decide : 0 < 4),(cost_limit hv K).eventually_le_const hε]
    with N hd he _ k _ hk w b β hz hw hb hβ ha
  have h := averaged_test hv hd hk hz hw hb hβ ha K
  linarith only [h,he,hε,mul_nonneg hβ (moveTail_nonneg (N := N) hk w 0),moveTail_nonneg (N := N) hk w K]

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! At fixed nonzero increment the length tail is controlled uniformly
before choosing the cutoff. Only the two endpoint current limits and a
local bound on the mass are needed. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Embed

variable {ι : Type*} {l : Filter ι} {a c L h η b β jp jq m : ℝ} {v : Lattice} {p : Plane}
    {X : ι → Ensemble a c L}

private theorem remove_mass {t M τ : ℝ} (h : |t + b * M| ≤ τ)
    (hb : |b| ≤ 1) {δ : ℝ} (hd : 0 ≤ δ) (hm : |M-m/4| ≤ η + δ) :
    |t + b * (m/4)| ≤ τ + |b| * η + δ := by
  apply (abs_sub_le (t+b*(m/4)) (t+b*M) 0 |>.trans ?_) |>.trans_eq' (by rw [sub_zero])
  rw [sub_zero,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_sub_comm]
  have h' := mul_le_mul_of_nonneg_left hm (abs_nonneg b)
  rw [mul_add] at h'
  linarith only [h,h',mul_le_of_le_one_left hd hb]

set_option maxHeartbeats 650000 in
theorem passage [l.NeBot] (hX : Tendsto X l Ensemble.law)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c) (hL : 0 < L)
    (hv : Dir v) (hp : p ∈ openSquare) (hq : p+h • SmoothGrid.vec v ∈ openSquare)
    (hh : ∀ i, (X i).C = C (X i).n p h v) (hh' : 0 < |h|)
    (hb : |b| ≤ 1) (hβ : 0 ≤ β)
    (hw : ∀ i x, |(X i).g x| ≤ 1)
    (hg : ∀ i x, |(X i).g x + 4 * b * rampSign (X i).n v (x-axis v)| ≤ β)
    (hjp : Tendsto (fun K => J K v p) atTop (𝓝 jp))
    (hjq : Tendsto (fun K => J K v (p+h • SmoothGrid.vec v)) atTop (𝓝 jq))
    (hm : ∀ᶠ K in atTop, ∀ s : Plane, ‖s-p‖ ≤ 2*|h| →
      |localLimit (lengthTile K) s.1 s.2 - m| ≤ η) :
    |jq-jp-b*m| ≤ 4 * (β * (64/a) + |b| * η) := by
  have hn : Tendsto (fun i => (X i).n) l large := Ensemble.size.comp hX
  suffices ht : |(jp-jq)/4 + b*(m/4)| ≤ β * (64/a) + |b| * η by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht]
  apply le_of_forall_pos_le_add
  intro ε he
  have hd := show 0 < ε/10 from by positivity
  obtain ⟨K,_,hK⟩ := Ensemble.tight ha ha' hc hL hd
  apply le_of_tendsto ((((hjp.sub hjq).div_const 4).add_const (b*(m/4))).abs)
  filter_upwards [eventually_ge_atTop K,hm] with M hM hm'
  have ht := current_limit hX ha hc hL hv hp hq hh M
  apply le_of_tendsto ((ht.add_const (b*(m/4))).abs)
  filter_upwards [hX.eventually hK,hn.eventually (test_approx hv M hd),
    mass_limit hX ha hc hL hv hh hh' hm' hd] with i hi hf hi'
  have ht' := hf (X i).pos (X i).zero (hw i) hb hβ (hg i)
  have hu := (moveTail_mono (N := (X i).n) (X i).pos (X i).g hM).trans hi
  have hx := mul_le_mul_of_nonneg_left ((X i).bound ha ha') hβ
  have hh'' := remove_mass ht' hb hd.le hi'
  linarith only [hh'',hu,hx]

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! A family indexed by the admissible sizes. Their image is frequent
in the factorial filter, so the induced filter is nontrivial. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Embed

variable {a c L h η b β jp jq m : ℝ} {v : Lattice} {p : Plane}

def Admissible (a c L : ℝ) (p : Plane) (h : ℝ) (v : Lattice) (b β : ℝ) (N : ℕ) :=
  0 < N ∧ Profile N (wind N p h v) (C N p h v) (t N p h v) a c L ∧
  Positive (wind N p h v) ∧ Nonempty (Period N (wind N p h v)) ∧
  ∀ x, |g N p h v x| ≤ a/128 ∧ |g N p h v x + 4 * b * rampSign N v (x-axis v)| ≤ β

def realization (i : {N // Admissible a c L p h v b β N}) : Ensemble a c L where
  n := i.val
  k := wind i.val p h v
  nz := ⟨i.property.1.ne'⟩
  exists_board := i.property.2.2.2.1
  pos := i.property.2.2.1
  C := C i.val p h v
  t := t i.val p h v
  profile := i.property.2.1
  small := fun x _ => (i.property.2.2.2.2 x).1

theorem difference (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c) (hL : 0 < L)
    (hv : Dir v) (hp : p ∈ openSquare) (hq : p+h • SmoothGrid.vec v ∈ openSquare)
    (hh : 0 < |h|) (hb : |b| ≤ 1) (hβ : 0 ≤ β)
    (he : ∀ᶠ N in large, Admissible a c L p h v b β N)
    (hjp : Tendsto (fun K => J K v p) atTop (𝓝 jp))
    (hjq : Tendsto (fun K => J K v (p+h • SmoothGrid.vec v)) atTop (𝓝 jq))
    (hm : ∀ᶠ K in atTop, ∀ s : Plane, ‖s-p‖ ≤ 2*|h| →
      |localLimit (lengthTile K) s.1 s.2 - m| ≤ η) :
    |jq-jp-b*m| ≤ 4 * (β * (64/a) + |b| * η) := by
  let I := {N // Admissible a c L p h v b β N}
  let l := comap (fun i : I => i.val) large
  have : l.NeBot := by
    refine comap_neBot fun S hS => ?_
    obtain ⟨N,hN,h⟩ := (he.and (eventually_mem_set.mpr hS)).exists
    exact ⟨⟨N,hN⟩,h⟩
  have ht : Tendsto (fun i : I => realization i) l Ensemble.law :=
    tendsto_comap_iff.mpr (tendsto_comap (f := fun i : I => i.val))
  refine passage ht ha ha' hc hL hv hp hq (fun i => rfl) hh hb hβ ?_ ?_ hjp hjq hm
  · intro i x
    exact (i.property.2.2.2.2 x).1.trans (by linarith only [ha'])
  exact fun i x => (i.property.2.2.2.2 x).2

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! On the ramp the two terms of the discrete field reduce to a
single directional difference of the stress along the phase. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open SmoothGrid (vec)

variable {v : Lattice} {N : ℕ} {p : Plane} {h : ℝ}

theorem Dir.axis_step (hv : Dir v) : axis v = ex ∨ axis v = ey := by
  rcases hv with rfl|rfl|rfl <;> decide

theorem slope_step (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N)
    (x d : Lattice) (he : d = ex ∨ d = ey) :
    (N:ℝ) • (SmoothGrid.grad (C N p h v) (x+d) - SmoothGrid.grad (C N p h v) x) =
      (4*h*rampSign N v x * dotZ v d) • vec v := by
  rw [grad_C hv hn,grad_C hv hn,add_sub_add_left_eq_sub,← sub_smul,smul_smul]
  apply congrArg (· • vec v)
  linear_combination h * diff_level hv hn hd x d he

theorem slope_step_bound (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N)
    (x d : Lattice) (he : d = ex ∨ d = ey) :
    ‖SmoothGrid.grad (C N p h v) (x+d) - SmoothGrid.grad (C N p h v) x‖ ≤
      4*|h|/(N:ℝ) := by
  rw [le_div_iff₀ (by positivity),mul_comm,← show ‖(N:ℝ)‖ = (N:ℝ) by simp,← norm_smul,
    slope_step hv hn hd x d he,norm_smul,hv.norm,mul_one,Real.norm_eq_abs]
  rcases hv.dot_step he with h₀|h₁
  · rw [h₀,Int.cast_zero,mul_zero,abs_zero]
    positivity
  rw [h₁,Int.cast_one,mul_one,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_of_le_one_right (by positivity) (rampSign_abs N v x)

theorem axis_step (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N) (x : Lattice) :
    (N:ℝ) • (SmoothGrid.grad (C N p h v) x - SmoothGrid.grad (C N p h v) (x-axis v)) =
      (4*h*rampSign N v (x-axis v)) • vec v := by
  simpa only [sub_add_cancel,hv.dot_axis,Int.cast_one,mul_one] using
    slope_step (p := p) (h := h) hv hn hd (x-axis v) (axis v) hv.axis_step

private theorem same_t (hv : Dir v) (hn : 0 < N) {x y : Lattice} (he : dotZ v x = dotZ v y) :
    t N p h v x = t N p h v y := by
  simp only [t,grad_C hv hn,level,phase,he]

theorem g_field (hv : Dir v) (hn : 0 < N) (x : Lattice) :
    g N p h v x = -(N:ℝ) * (t N p h v x - t N p h v (x-axis v)) (vec v) := by
  unfold g field
  rcases hv with he|he|he <;> subst v
  · have he := same_t (N := N) (p := p) (h := h) (v := ex) (Or.inl rfl) hn
      (x := x-ey) (y := x) (by simp [dotZ,ex,ey])
    rw [he,sub_self]
    simp [axis,ex,ey,vec,sub_apply]
    ring
  · have he := same_t (N := N) (p := p) (h := h) (v := ey) (Or.inr (Or.inl rfl)) hn
      (x := x-ex) (y := x) (by simp [dotZ,ex,ey])
    rw [he,sub_self]
    simp [axis,ey,vec,sub_apply]
    ring
  · have he := same_t (N := N) (p := p) (h := h) (v := ex+ey) (Or.inr (Or.inr rfl)) hn
      (x := x-ey) (y := x-ex) (by simp [dotZ,ex,ey]; ring)
    rw [he,← map_add,show ((1,0):Plane) + (0,1) = vec (ex+ey) by ext <;> simp [vec,ex,ey],
      show axis (ex+ey) = ex by decide,← neg_sub (t _ _ _ _ x),neg_apply]
    ring

theorem near_pair (hv : Dir v) (p : Plane) {P : Plane × Plane → Prop}
    (he : ∀ᶠ z in 𝓝 (p,p), P z) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ᶠ N in large, ∀ x y,
      P (SmoothGrid.grad (C N p h v) x,SmoothGrid.grad (C N p h v) y) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hδ)] with h hh'
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh'
  filter_upwards [(eventually_gt_atTop 0).filter_mono large_le,
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const
      (half_pos hδ)).filter_mono large_le] with N hn hd
  intro x y
  apply hh
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  have hu (z) := (grad_near hv hn p h z).trans_lt ((add_lt_add hd hh').trans_eq (add_halves _))
  exact max_lt (hu x) (hu y)

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! A winding profile with interior gradients is globally admissible
and has strictly positive windings on both axes. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)

variable {v : Lattice} {N : ℕ} {p : Plane} {h a c L : ℝ}

theorem valid_real {u : Lattice → ℝ} (hu : ∀ x, SmoothGrid.grad u x ∈ openSquare) :
    SmoothGrid.Valid Set.univ u := by
  intro x _ y _
  let b : Lattice := (min x.1 y.1,min x.2 y.2)
  let r := (x.1-y.1).natAbs + (x.2-y.2).natAbs
  have hx : x-b ∈ latticeBox r r := by
    apply box_membership.mpr
    simp only [b,r]
    omega
  have hy : y-b ∈ latticeBox r r := by
    apply box_membership.mpr
    simp only [b,r]
    omega
  have hv : SmoothGrid.Valid (latticeBox r r) (fun z => u (b+z)) := by
    refine SmoothGrid.valid_of_grad fun z _ => ?_
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := Tension.mem_square (hu (b+z))
    have h : SmoothGrid.grad u (b+z) ∈ ASM.Paper.square := ⟨⟨h₁,h₃⟩,h₂,h₄⟩
    simpa only [SmoothGrid.grad,SmoothGrid.diff,add_assoc] using h
  have hh := hv _ hx _ hy
  simpa only [add_sub_cancel,cost_sub_offset] using hh

theorem positive_real {k : Lattice} {u : Lattice → ℝ} (hn : 0 < N)
    (ht : Trace N k u) (hu : ∀ x, SmoothGrid.grad u x ∈ openSquare) :
    Positive k := by
  have h (d : Lattice) (hd : d = ex ∨ d = ey) : 0 < dotZ k d := by
    have he (x) : u x < u (x+d) := by
      apply sub_pos.mp
      rcases hd with rfl|rfl
      · exact (hu x).1.1
      · exact (hu x).2.1
    have hi (m : ℕ) : u 0 ≤ u (m • d) := by
      induction m with
      | zero => simp
      | succ m ih => rw [succ_nsmul]; exact ih.trans (he _).le
    have hl := (hi (N-1)).trans_lt (he _)
    rw [← succ_nsmul,Nat.sub_add_cancel hn,← zero_add (N • d),ht,
      lt_add_iff_pos_right] at hl
    exact_mod_cast hl
  exact ⟨by simpa [dotZ,ex] using h ex (Or.inl rfl),by simpa [dotZ,ey] using h ey (Or.inr rfl)⟩

theorem ramp_depth (hp : p ∈ openSquare) (hv : Dir v) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ᶠ N in large, ∀ x,
      depth p / 2 ≤ depth (SmoothGrid.grad (C N p h v) x) := by
  have hd := Tension.depth_iff.mpr hp
  have ht := ((Tension.continuous_depth.comp continuous_fst).tendsto (p,p)).eventually
    (lt_mem_nhds (half_lt_self hd))
  filter_upwards [near_pair hv p ht] with h hh
  exact hh.mono fun N hN x => (hN x x).le

end AlternatingHeight.Heat.Torus.Ramp

end

noncomputable section
/-! Interior support estimates turn the slowly varying slope into
an admissible, uniformly small tilt, with integer positive windings. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus.Ramp
open Moves (ex ey)
open SmoothGrid (vec)

variable {v : Lattice} {N : ℕ} {p : Plane} {h a c M D : ℝ}

private theorem stress_bound (hv : Dir v) (hn : 0 < N)
    (ht : ∀ x d, d = ex ∨ d = ey → ‖t N p h v (x+d) - t N p h v x‖ ≤ D*|h|/N)
    (x : Lattice) : |g N p h v x| ≤ D*|h| := by
  have he := ht (x-axis v) (axis v) hv.axis_step
  rw [sub_add_cancel] at he
  rw [g_field hv hn,abs_mul,abs_neg,Nat.abs_cast,mul_comm,← le_div_iff₀ (by positivity)]
  rw [← Real.norm_eq_abs]
  exact ((t N p h v x - t N p h v (x-axis v)).le_opNorm (vec v)).trans
    (by rw [hv.norm,mul_one]; exact he)

private theorem make_profile (hv : Dir v) (hn : 0 < N) (hd : 4 ∣ N)
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < M) (hD : 0 < D)
    (hD' : max (2*M) (8/a^2)*4 = D)
    (hs : ∀ z : Plane, a ≤ depth z → Tension.Support z (fderiv ℝ tension z) c M)
    (he : ∀ x, a ≤ depth (SmoothGrid.grad (C N p h v) x)) (hh : |h| ≤ 1) :
    let L := max M (max (2/a) (max 4 D))
    Profile N (wind N p h v) (C N p h v) (t N p h v) a c L ∧
    Positive (wind N p h v) ∧ ∀ x, |g N p h v x| ≤ D*|h| := by
  intro L
  have hz (x) := Tension.depth_iff.mp (ha.trans_le (he x))
  have h₀ := trace_C hn p h v
  have ht (x d) (hx : d = ex ∨ d = ey) :
      ‖t N p h v (x+d) - t N p h v x‖ ≤ D*|h|/N := by
    refine ((hs _ (he x)).lipschitz (hs _ (he (x+d))) hc hm ha (he x) (he (x+d))).trans ?_
    exact (mul_le_mul_of_nonneg_left (slope_step_bound hv hn hd x d hx)
      (by positivity : 0 ≤ max (2*M) (8/a^2))).trans_eq
        (by rw [← hD']; ring)
  refine ⟨⟨h₀,valid_real hz,?_,he,?_,?_,?_,?_⟩,positive_real hn h₀ hz,stress_bound hv hn ht⟩
  · intro x i
    rw [t,h₀.grad_cycle x i]
    rfl
  · intro x q hq
    have := hs _ (he x) q hq
    exact ⟨this.1,this.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))⟩
  · exact fun x => (Tension.slope_bound ha (he x) ((hs _ (he x)).slope hc.le)).trans
      (le_max_of_le_right (le_max_left ..))
  · intro x d hx
    exact (slope_step_bound hv hn hd x d hx).trans (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 4) hh).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))) (by positivity))
  · intro x d hx
    exact (ht x d hx).trans (div_le_div_of_nonneg_right ((mul_le_of_le_one_right hD.le hh).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))) (by positivity))

theorem profile (hp : p ∈ openSquare) (hv : Dir v) :
    ∃ a c L D : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < c ∧ 0 < L ∧ 0 < D ∧
      ∀ᶠ h : ℝ in 𝓝 0, ∀ᶠ N in large,
        Profile N (wind N p h v) (C N p h v) (t N p h v) a c L ∧
        Positive (wind N p h v) ∧ Nonempty (Period N (wind N p h v)) ∧
        ∀ x, |g N p h v x| ≤ D*|h| ∧ |g N p h v x| ≤ a/128 := by
  let a := min (depth p/2) 1
  have ha : 0 < a := lt_min (half_pos (Tension.depth_iff.mpr hp)) one_pos
  obtain ⟨c,M,hc,hm,hs⟩ := Tension.interior_support ha
  let D := max (2*M) (8/a^2)*4
  have hD : 0 < D := by unfold D; positivity
  let L := max M (max (2/a) (max 4 D))
  refine ⟨a,c,L,D,ha,min_le_right ..,hc,hm.trans_le (le_max_left ..),hD,?_⟩
  filter_upwards [ramp_depth hp hv,Metric.ball_mem_nhds (0:ℝ)
    (by positivity : 0 < min 1 (a/128/D))] with h hh hb
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_min_iff,lt_div_iff₀ hD,mul_comm] at hb
  filter_upwards [hh,(eventually_gt_atTop 0).filter_mono large_le,
    large_dvd (by decide : 0 < 4)] with N he hn hd
  obtain ⟨hr,hw,hg⟩ := make_profile (p := p) (h := h) hv hn hd ha hc hm hD rfl
    (fun z hz => (hs z hz).2) (fun x => (min_le_left ..).trans (he x)) hb.1.le
  exact ⟨hr,hw,⟨hr.rounded⟩,fun x => ⟨hg x,(hg x).trans hb.2.le⟩⟩

end AlternatingHeight.Heat.Torus.Ramp
