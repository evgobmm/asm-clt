module

public import ASMCLT.Heat.TiltLengthSums

@[expose] public section

noncomputable section
/-! Raising an interval affects a square average by at most the ratio
of the interval length to the area of the square. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open SmoothGrid

variable {N R K M : ℕ} {k x y : Lattice} {u : Period N k} {C g : Lattice → ℝ}
  {t : Lattice → Plane →L[ℝ] ℝ} {a c L ε : ℝ}

variable [NeZero N] (hk : Positive k) {p : Root N k}

def tall (hk : Positive k) (K : ℕ) (p : Root N k) :=
  if K < length hk p then (length hk p:ℝ) else 0

theorem length_pos (hp : p ∈ sources N k) : 0 < length hk p := by
  have h := tip_span hk (mem_sources.mp hp).2
  have ht := h.le
  rw [length,h.length]
  simp only [Prod.le_def] at ht
  omega

theorem jump_blur (hp : p ∈ sources N k) (hs : Profile N k C t a c L)
    (ha : 0 < a) (hR : 0 < R) (hN : R ≤ N) (hK : 1 ≤ K) (hM : K ≤ M)
    {α β : ℝ}
    (he : ∀ l : ℕ, min 1 ((l:ℝ)/R^2) + (if M < l then 4*(R:ℝ) else 0) ≤ α*l + β) :
    blur R C (upper hk p) (tip hk p) - blur R C p.1 p.2 +
        (1+a/2)*tall hk M p ≤
      tall hk K p + nearError K R C p.1 p.2 + α*length hk p + β := by
  have hr := (mem_sources.mp hp).2
  have ht := tip_span hk hr
  have hj := ht.blur_shift hR hN C
  have hb : blur R C (upper hk p) (tip hk p) - blur R C p.1 (tip hk p) ≤
      min 1 ((length hk p:ℝ)/R^2) := by
    rw [upper,dite_eq_left hr]
    exact le_min ((le_abs_self _).trans hj.1) hj.2
  have hi := he (length hk p)
  have hf := nearError_nonneg K R C p.1 p.2
  have hl : C (tip hk p) - C p.2 ≥ a * ((length hk p:ℝ)-1) := by
    rw [move_length hk p hp]
    simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
    convert hs.slope ht.le using 2
    ring
  by_cases hm : M < length hk p
  · rw [tall,tall,ite_eq_left hm,ite_eq_left (hM.trans_lt hm)]
    rw [ite_eq_left hm] at hi
    have hz : (2:ℝ) ≤ length hk p := by exact_mod_cast (show 2 ≤ length hk p by omega)
    have ht' : height p.1 (tip hk p) = height p.1 p.2 := congrArg (Int.cast (R := ℝ)) ht.flat
    have h₁ := (abs_le.mp ((height_valid p.1).average_close hR (tip hk p))).2
    have h₂ := (abs_le.mp ((height_valid p.1).average_close hR p.2)).1
    unfold blur at *
    linarith only [hi,hf,hb,hl,ht',h₁,h₂,mul_le_mul_of_nonneg_left hz ha.le]
  rw [ite_eq_right hm] at hi
  rw [tall,tall,ite_eq_right hm]
  by_cases hk' : K < length hk p
  · rw [ite_eq_left hk']
    have hu := (height_valid p.1).average hR (tip hk p) (Set.mem_univ _) p.2 (Set.mem_univ _)
    have hd : (distanceCost (tip hk p) p.2 : ℝ) = length hk p - 1 := by
      have ht₁ := ht.le.1
      have ht₂ := ht.le.2
      rw [move_length hk p hp]
      simp only [distanceCost,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_add,
        max_eq_left (sub_nonneg.mpr ht₁),max_eq_left (sub_nonneg.mpr ht₂)]
      ring
    have hl' : 0 ≤ C (tip hk p) - C p.2 := (mul_nonneg ha.le (sub_nonneg.mpr
      (by exact_mod_cast length_pos hk hp : (1:ℝ) ≤ length hk p))).trans hl
    unfold blur at *
    linarith only [hi,hf,hb,hu,hd,hl']
  rw [ite_eq_right hk']
  have hh := blur_short ht (le_of_not_gt hk') C R
  linarith only [hh,hb,hi]

theorem gain_error (hp : p ∈ sources N k)
    (hs : Profile N k C t a c L) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 0 < R) (hN : R ≤ N) (hg : ∀ x ∈ fund N, |g x| ≤ a/128) (he : 0 ≤ ε) :
    (Real.exp (gain hk g p)-1) * blur R C (upper hk p) (tip hk p) ≤
      a/64 * (ε + 3*R/(N:ℝ)) * length hk p + (if badShape C ε p.1 then 10*(N:ℝ) else 0) := by
  have hr := (mem_sources.mp hp).2
  have ht := tip_span hk hr
  have hn := hR.trans_le hN
  have hn' : (0:ℝ) < N := by positivity
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hℓ : (length hk p:ℝ) ≤ N := by exact_mod_cast ht.short.le
  have hd := gain_bound hk hg p
  have hw : |gain hk g p| ≤ 1 := hd.trans ((div_le_iff₀ hn').mpr
    (by nlinarith only [ha',hℓ,show 0 ≤ (length hk p:ℝ) from Nat.cast_nonneg _]))
  have hm : |Real.exp (gain hk g p)-1| ≤ a/64 * length hk p / N := by
    have hb := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hw)
    have hb' : gain hk g p ^ 2 ≤ |gain hk g p| := by
      simpa only [← sq,sq_abs,mul_one] using mul_le_mul_of_nonneg_left hw (abs_nonneg (gain hk g p))
    have hf := abs_le.mp (le_refl |gain hk g p|)
    rw [show a/64 * length hk p / N = 2*(a/128 * length hk p / N) by ring,abs_le]
    constructor <;> linarith only [hb,hb',hd,hf]
  have hx : ∀ η : ℝ, (∀ z ∈ fund N, |err C p.1 z - err C p.1 0| ≤ η*N) →
      |blur R C (upper hk p) (tip hk p)| ≤ η*N + 3*R := by
    intro η hη
    have hu := (ht.blur_shift hR hN C).1
    rw [upper,dite_eq_left hr]
    have hu' := blur_err hs.trace hR _ (tip hk p) hη hn
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp hu',hR']
  apply (le_abs_self _).trans
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans ?_
  by_cases hb : badShape C ε p.1
  · rw [ite_eq_left hb]
    apply le_add_of_nonneg_of_le (by positivity)
    have hl : a/64 * length hk p / N ≤ 1 :=
      (div_le_iff₀ hn').mpr (by nlinarith only [ha',hℓ,show 0 ≤ (length hk p:ℝ) from Nat.cast_nonneg _])
    apply (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans
    rw [one_mul]
    have ht' := hx 2 (fun _ hz => err_bound hs.valid _ hz)
    have hn'' : (R:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [ht',hn'',hn']
  rw [ite_eq_right hb,add_zero]
  have hf : ∀ z ∈ fund N, |err C p.1 z - err C p.1 0| ≤ ε*N :=
    fun z hz => le_of_not_gt fun hh => hb ⟨z,hz,hh⟩
  apply (mul_le_mul_of_nonneg_left (hx ε hf) (by positivity)).trans_eq
  field_simp

end AlternatingHeight.Heat.Torus

end

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat.Torus

section
/-! The finite comparison estimate for the mass beyond a cutoff. -/

variable {N R K M : ℕ} [NeZero N] {k : Lattice} {C g : Lattice → ℝ}
    {t : Lattice → Plane →L[ℝ] ℝ} {a c L ε α β : ℝ}

theorem compare_sums (hk : Positive k) (hg : ∑ x ∈ fund N, g x = 0)
    (hs : Profile N k C t a c L) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 0 < R) (hN : R ≤ N) (hK : 1 ≤ K) (hM : K ≤ M)
    (hβ : 0 ≤ β) (hd : ∀ x ∈ fund N, |g x| ≤ a/128) (hε : 0 ≤ ε)
    (he : ∀ l : ℕ, min 1 ((l:ℝ)/R^2) + (if M < l then 4*(R:ℝ) else 0) ≤ α*l + β) :
    (1+a/2)*(∑ p ∈ sources N k, tilt g p.1 * tall hk M p) -
      (∑ p ∈ sources N k, tilt g p.1 * tall hk K p) -
      (α + a/64*(ε+3*R/(N:ℝ))) * (∑ p ∈ sources N k, tilt g p.1 * (length hk p:ℝ)) ≤
      (3+2*(K:ℝ)*(K+1)^2) * (∑ u : Period N k, tilt g u * ∑ x ∈ fund N, gradientError R C u x) +
      β * tiltSize N k g +
      ∑ u : Period N k, tilt g u * ((if badShape C ε u then 10*(N:ℝ) else 0) * (N:ℝ)^2) := by
  let F (u : Period N k) (x : Lattice) := nearError K R C u x + β +
    (if badShape C ε u then 10*(N:ℝ) else 0)
  have hf (u : Period N k) (x) : 0 ≤ F u x :=
    add_nonneg (add_nonneg (nearError_nonneg ..) hβ) (by split <;> positivity)
  have hc := weighted_pair hk (tilt g) (blur R C) (blur_cycle hs.trace hR)
  apply le_of_add_le_add_left (a := ∑ u : Period N k, tilt g u * ∑ x ∈ fund N,
    cellWork (blur R C u) u x)
  apply le_trans (b := ∑ p ∈ sources N k, tilt g p.1 * F p.1 p.2)
  · rw [hc,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hu := jump_blur hk hp hs ha hR hN hK hM he
    have hv := gain_error hk hp hs ha ha' hR hN hd hε
    have hh := mul_le_mul_of_nonneg_left (add_le_add hu hv) (Real.exp_pos (bias g p.1)).le
    rw [upper_tilt hk hg p hp]
    unfold F tilt
    linarith only [hh]
  apply (rise_sum_le g F hf).trans
  rw [tiltSize,sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hh := mul_le_mul_of_nonneg_left (blur_sum_le hs.trace hR K u β ε)
    (show 0 ≤ tilt g u from (Real.exp_pos _).le)
  unfold F
  linarith only [hh]

theorem moveTail_eq (hk : Positive k) (g : Lattice → ℝ) (K : ℕ) :
    moveTail N hk g K =
      (∑ p ∈ sources N k, tilt g p.1 * tall hk K p) / tiltSize N k g := rfl

theorem moveTail_zero (hk : Positive k) (g : Lattice → ℝ) :
    moveTail N hk g 0 =
      (∑ p ∈ sources N k, tilt g p.1 * (length hk p:ℝ)) / tiltSize N k g := by
  rw [moveTail_eq]
  congr 1
  exact sum_congr rfl fun p hp => by rw [tall,ite_eq_left (length_pos hk hp)]

variable [Nonempty (Period N k)]

theorem moveTail_nonneg (hk : Positive k) (g : Lattice → ℝ) (K : ℕ) :
    0 ≤ moveTail N hk g K := by
  rw [moveTail_eq]
  refine div_nonneg (sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le ?_)
    (tiltSize_pos g).le
  unfold tall
  split <;> positivity

theorem moveTail_first (hk : Positive k) (g : Lattice → ℝ) :
    moveTail N hk g 0 ≤ moveTail N hk g 1 + 1 := by
  rw [moveTail_zero,moveTail_eq,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (tiltSize_pos g),
    one_mul,← sum_sub_distrib]
  have hu := rise_sum_le g (fun (_ : Period N k) _ => 1) (fun _ _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_fund,Nat.cast_pow,← sum_mul] at hu
  apply le_trans _ hu
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sub]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  unfold tall
  split
  · simp
  next hn => simpa using (show (length hk p:ℝ) ≤ 1 by exact_mod_cast le_of_not_gt hn)

theorem compare_tail (hk : Positive k) (hg : ∑ x ∈ fund N, g x = 0)
    (hs : Profile N k C t a c L) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 0 < R) (hN : R ≤ N) (hK : 1 ≤ K) (hM : K ≤ M)
    (hβ : 0 ≤ β) (hd : ∀ x ∈ fund N, |g x| ≤ a/128) (hε : 0 ≤ ε)
    (he : ∀ l : ℕ, min 1 ((l:ℝ)/R^2) + (if M < l then 4*(R:ℝ) else 0) ≤ α*l + β) :
    (1+a/2)*moveTail N hk g M ≤ moveTail N hk g K +
      (α + a/64*(ε+3*R/(N:ℝ))) * moveTail N hk g 0 +
      (3+2*(K:ℝ)*(K+1)^2)*siteAvg N (k := k) g (gradientError R C) +
      β + 10*rare (k := k) N g C ε := by
  have ht := div_le_div_of_nonneg_right
    (compare_sums hk hg hs ha ha' hR hN hK hM hβ hd hε he) (tiltSize_pos (N := N) (k := k) g).le
  rw [sub_div,sub_div,mul_div_assoc,mul_div_assoc _ (∑ p ∈ sources N k, _ * (length hk p:ℝ)),
    add_div,add_div,mul_div_assoc _ (∑ _ : Period N k, _),mul_div_cancel_right₀ _ (tiltSize_pos (N := N) (k := k) g).ne',
    rare_eq] at ht
  rw [moveTail_zero,moveTail_eq,moveTail_eq,siteAvg]
  linarith only [ht]
end

section
/-! A first use of the comparison at radius one bounds the mean
length. A second use at a general radius controls the tail. -/

variable {N R K M : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
    {C g : Lattice → ℝ} {t : Lattice → Plane →L[ℝ] ℝ} {a c L ε : ℝ}

theorem moveTail_mono (hk : Positive k) (g : Lattice → ℝ) (h : K ≤ M) :
    moveTail N hk g M ≤ moveTail N hk g K := by
  rw [moveTail,moveTail,moveAvg,moveAvg]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (tiltSize_pos g).le
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  split_ifs <;> first | exact le_rfl | omega | positivity

theorem moveTail_bound (hk : Positive k) (hg : ∑ x ∈ fund N, g x = 0)
    (hs : Profile N k C t a c L) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : ∀ x ∈ fund N, |g x| ≤ a/128) : moveTail N hk g 0 ≤ 64/a := by
  have hn : 1 ≤ N := NeZero.pos N
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have he : ∀ l : ℕ, min 1 ((l:ℝ)/(1:ℝ)^2) + (if 1 < l then 4*(1:ℝ) else 0) ≤
      0*l + 5 := by
    intro l
    split <;> linarith only [min_le_left 1 ((l:ℝ)/(1:ℝ)^2)]
  have hr : rare (k := k) N g C 2 = 0 := by
    have hh (u : Period N k) : ¬ badShape C 2 u := by
      rintro ⟨x,hx,hu⟩
      exact hu.not_ge (err_bound hs.valid u hx)
    simp [rare,hh]
  have ht := compare_tail (α := 0) hk hg hs ha ha' one_pos hn le_rfl le_rfl
    (by norm_num : (0:ℝ) ≤ 5) hd (by norm_num : (0:ℝ) ≤ 2) (by simpa using he)
  rw [hr] at ht
  norm_num at ht
  have hh : 3/(N:ℝ) ≤ 3 := (div_le_iff₀ (by linarith : (0:ℝ)<N)).mpr (by linarith)
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hh (2:ℝ)) (show 0 ≤ a/64 by positivity))
    (moveTail_nonneg (N := N) hk g 0)
  have hv := mul_le_mul_of_nonneg_left (moveTail_first (N := N) hk g) ha.le
  rw [le_div_iff₀ ha]
  linarith only [hv,ht,hh',gradient_avg_le (k := k) (N := N) g hs.valid one_pos,ha']

def priceGrad (K : ℕ) := 3+2*(K:ℝ)*(K+1)^2

theorem length_step (hk : Positive k) (hg : ∑ x ∈ fund N, g x = 0)
    (hs : Profile N k C t a c L) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 0 < R) (hN : R ≤ N) (hK : 1 ≤ K) (hM : K ≤ M)
    (hd : ∀ x ∈ fund N, |g x| ≤ a/128) (hε : 0 ≤ ε) :
    (1+a/2)*moveTail N hk g M ≤ moveTail N hk g K +
      ((1/(R:ℝ)^2 + 4*(R:ℝ)/M)*(64/a) + ε + 3*R/(N:ℝ) +
        priceGrad K * siteAvg N (k := k) g (gradientError R C) + 10*rare (k := k) N g C ε) := by
  have hm : (0:ℝ) < M := by exact_mod_cast (hK.trans hM)
  have he (l : ℕ) : min 1 ((l:ℝ)/R^2) + (if M < l then 4*(R:ℝ) else 0) ≤
      (1/(R:ℝ)^2 + 4*(R:ℝ)/M)*l + 0 := by
    rw [add_zero,add_mul,div_mul_eq_mul_div,one_mul]
    refine add_le_add (min_le_right ..) ?_
    split
    · next h =>
      exact (by rw [div_mul_cancel₀ _ hm.ne'] : 4*(R:ℝ) ≤ 4*R/(M:ℝ)*M).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) (by positivity))
    positivity
  have ht := compare_tail hk hg hs ha ha' hR hN hK hM le_rfl hd hε he
  have hh : (1/(R:ℝ)^2 + 4*(R:ℝ)/M + a/64*(ε+3*R/(N:ℝ))) * moveTail N hk g 0 ≤
      (1/(R:ℝ)^2 + 4*(R:ℝ)/M)*(64/a) + ε + 3*R/(N:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (moveTail_bound hk hg hs ha ha' hd) (by positivity)).trans_eq
    rw [add_mul,mul_right_comm (a/64),show a/64 * (64/a) = 1 by field_simp,one_mul,add_assoc]
  unfold priceGrad
  linarith only [hh,ht]
end

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! A finite iteration eliminates escape of interval mass. -/

open Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus

variable {ι : Type*} {l : Filter ι} {b B : ℝ}
    {F : ℕ → ι → ℝ}

theorem tail_iteration (hb : 0 < b) (hf : ∀ᶠ i in l, F 1 i ≤ B)
    (h : ∀ K : ℕ, 1 ≤ K → ∀ η : ℝ, 0 < η → ∃ M : ℕ, 1 ≤ M ∧
      ∀ᶠ i in l, (1+b)*F M i ≤ F K i + η)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ i in l, F K i ≤ ε := by
  let η := b*ε/2
  have hη : 0 < η := by unfold η; positivity
  have hi (j : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ i in l, F K i ≤ max ε (B - j*η) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero]
      exact ⟨1,le_rfl,hf.mono fun _ hu => hu.trans (le_max_right ..)⟩
    | succ j ih =>
      obtain ⟨K,hK,hk⟩ := ih
      obtain ⟨M,hM,hm⟩ := h K hK η hη
      refine ⟨M,hM,?_⟩
      filter_upwards [hk,hm] with i hi hj
      by_cases ht : F M i ≤ ε
      · exact ht.trans (le_max_left ..)
      have hv := mul_lt_mul_of_pos_left (lt_of_not_ge ht) hb
      have hl : F M i + η ≤ F K i := by unfold η at *; linarith only [hv,hj]
      apply le_max_of_le_right
      push_cast
      rcases le_max_iff.mp hi with he'|he' <;> linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (B/η)
  obtain ⟨K,hK,hk⟩ := hi j
  have hh := (div_lt_iff₀ hη).mp hj
  rw [max_eq_left (show B - j*η ≤ ε by linarith)] at hk
  exact ⟨K,hK,hk⟩

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Summation by parts on a period. An additive constant in the
height difference is free, accommodating the anchor at the origin. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Torus
open Moves (ex ey)
open SmoothGrid

variable {N : ℕ} {k : Lattice} {u v C : Lattice → ℝ}
  {t : Lattice → Plane →L[ℝ] ℝ} {a c L : ℝ}

def field (t : Lattice → Plane →L[ℝ] ℝ) (p : Lattice) :=
  (t (p-ex) - t p) (1,0) + (t (p-ey) - t p) (0,1)

theorem field_bound (h : Profile N k C t a c L) (p : Lattice) :
    |field t p| ≤ 2*L/N := by
  have hd (d) (hd : d = ex ∨ d = ey) (v : Plane) (hv : ‖v‖ = 1) :
      |(t (p-d) - t p) v| ≤ L/N := by
    rw [← Real.norm_eq_abs]
    apply ((t (p-d) - t p).le_opNorm v).trans
    rw [hv,mul_one,norm_sub_rev]
    simpa using h.diff (p-d) d hd
  refine (abs_add_le ..).trans ?_
  rw [two_mul,add_div]
  exact add_le_add (hd _ (Or.inl rfl) _ (by simp [Prod.norm_def]))
    (hd _ (Or.inr rfl) _ (by simp [Prod.norm_def]))

variable [NeZero N]

private theorem parts_dir (ht : Cycle N t) (hu : Cycle N u) (v : Plane) (d : Lattice) :
    (∑ p ∈ fund N, diff u d p * t p v) =
      ∑ p ∈ fund N, (t (p-d) - t p) v * u p := by
  have h : Cycle N (fun p => t (p-d) v * u p) := by
    intro x i
    simp only [add_sub_right_comm x (N • i),ht _ _,hu _ _]
  have hh := h.sum_shift (NeZero.pos _) d
  simp only [add_sub_cancel_right] at hh
  simp only [diff,sub_mul,sum_sub_distrib,sub_apply,
    mul_comm (u _),hh]

theorem action_sub (ht : Cycle N t) (hu : Trace N k u) (hv : Trace N k v) (b : ℝ) :
    action N t u - action N t v = ∑ p ∈ fund N, field t p * (u p - v p + b) := by
  let w := fun p => u p - v p + b
  have hw : Cycle N w := fun x i => by
    unfold w
    rw [hu x i,hv x i,add_sub_add_right_eq_sub]
  have eq (p : Lattice) : work t u p - work t v p =
      diff w ex p * t p (1,0) + diff w ey p * t p (0,1) := by
    have h : SmoothGrid.grad u p - SmoothGrid.grad v p =
        diff w ex p • ((1,0) : Plane) + diff w ey p • ((0,1) : Plane) := by
      ext <;> simp [SmoothGrid.grad,diff,w] <;> ring
    rw [work,work,← map_sub,h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [action,action,← sum_sub_distrib]
  simp only [eq,sum_add_distrib,parts_dir ht hw,field,add_mul]
  rfl

theorem action_bound (h : Profile N k C t a c L) (hu : Trace N k u)
    {b D : ℝ} (hd : ∀ p ∈ fund N, |u p - C p + b| ≤ D) :
    |action N t u - action N t C| ≤ (N:ℝ)^2 * (2*L/N * D) := by
  rw [action_sub h.cycle hu h.trace b]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh (p) (hp : p ∈ fund N) :
      |field t p * (u p - C p + b)| ≤ 2*L/N * D := by
    rw [abs_mul]
    exact mul_le_mul (field_bound h p) (hd p hp) (abs_nonneg _)
      ((abs_nonneg _).trans (field_bound h p))
  simpa only [sum_const,nsmul_eq_mul,card_fund,Nat.cast_pow] using sum_le_sum hh

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The normalized periodic law and the coarse slope error. -/

open ASM.Paper ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus

def large : Filter ℕ := Filter.map Nat.factorial atTop

instance large_neBot : large.NeBot := by unfold large; infer_instance

theorem large_le : large ≤ atTop :=
  tendsto_atTop_mono Nat.self_le_factorial tendsto_id

theorem large_dvd {r : ℕ} (hr : 0 < r) : ∀ᶠ N in large, r ∣ N :=
  eventually_map.mpr ((eventually_ge_atTop r).mono fun _ hn => Nat.dvd_factorial hr hn)

variable {N : ℕ} {k : Lattice}

def defect (r : ℕ) (C : Lattice → ℝ) (u : Period N k) :=
  𝔼 p ∈ fund N, ‖SmoothGrid.grad (SmoothGrid.average (r^2) (height u)) p -
    SmoothGrid.grad C p‖^2

variable [NeZero N] (t : Lattice → Plane →L[ℝ] ℝ)

def prob (u : Period N k) :=
  exp (action N t (height u)) / ∑ v : Period N k, exp (action N t (height v))

theorem prob_pos (u : Period N k) : 0 < prob t u := by
  have : Nonempty (Period N k) := ⟨u⟩
  unfold prob
  exact div_pos (exp_pos _) (sum_pos (fun _ _ => exp_pos _) univ_nonempty)

theorem prob_sum [Nonempty (Period N k)] : ∑ u : Period N k, prob t u = 1 := by
  unfold prob
  rw [← sum_div,div_self (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne']

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Conversion from normalized bias to normalized gradient action. -/

open ASM.Paper.Surface Finset Filter Real
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus

variable {N : ℕ} [NeZero N] {k : Lattice} {g : Lattice → ℝ}
  {t : Lattice → Plane →L[ℝ] ℝ}

theorem field_sum (ht : Cycle N t) (u : Period N k) :
    ∑ x ∈ fund N, field t x = 0 := by
  simpa using (action_sub ht (height_trace u) (height_trace u) 1).symm

theorem tiltProb_eq (ht : Cycle N t) (hg : ∀ x, g x = N * field t x) (u : Period N k) :
    tiltProb g u = prob t u := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have h (v : Period N k) : bias g u - bias g v =
      action N t (height u) - action N t (height v) := by
    rw [action_sub ht (height_trace u) (height_trace v) 0]
    simp only [bias,hg,← sum_sub_distrib,sum_div,height,add_zero,
      ← mul_sub,mul_assoc,mul_div_cancel_left₀ _ hn]
  have he (v : Period N k) :
      tilt g u * exp (action N t (height v)) = exp (action N t (height u)) * tilt g v := by
    rw [tilt,tilt,← exp_add,← exp_add]
    exact congrArg exp (by linarith only [h v])
  have : Nonempty (Period N k) := ⟨u⟩
  have hp : 0 < ∑ v : Period N k, tilt g v := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have hq : 0 < ∑ v : Period N k, exp (action N t (height v)) :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rw [tiltProb,prob,div_eq_div_iff hp.ne' hq.ne',mul_sum,mul_sum]
  exact sum_congr rfl fun v _ => he v

theorem siteAvg_eq (ht : Cycle N t) (hg : ∀ x, g x = N * field t x)
    (F : Period N k → Lattice → ℝ) :
    siteAvg N g F = ∑ u, prob t u * (𝔼 x ∈ fund N, F u x) := by
  simp only [siteAvg_prob,tiltProb_eq ht hg]

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Tightness of the tilted mean total length. The cutoffs are
chosen deterministically, allowing nonconvergent winding slopes. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Torus

variable {ι : Type*} {l : Filter ι} {a c L ε : ℝ}
  {N : ι → ℕ} [∀ i, NeZero (N i)] {k : ι → Lattice} [∀ i, Nonempty (Period (N i) (k i))]
  {C g : ι → Lattice → ℝ} {t : ι → Lattice → Plane →L[ℝ] ℝ}

theorem length_tight (hk : ∀ i, Positive (k i)) (ha : 0 < a) (ha' : a ≤ 1)
    (hn : Tendsto N l atTop)
    (hp : ∀ᶠ i in l, Profile (N i) (k i) (C i) (t i) a c L)
    (hg : ∀ᶠ i in l, ∑ x ∈ fund (N i), g i x = 0)
    (hd : ∀ᶠ i in l, ∀ x ∈ fund (N i), |g i x| ≤ a/128)
    (hr : ∀ η : ℝ, 0 < η → Tendsto (fun i => rare (k := k i) (N i) (g i) (C i) η) l (𝓝 0))
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ r : ℕ in atTop, ∀ᶠ i in l,
      siteAvg (k := k i) (N i) (g i) (gradientError (r^2) (C i)) ≤ η)
    (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ i in l, moveTail (N i) (hk i) (g i) K ≤ ε := by
  apply tail_iteration (F := fun K i => moveTail (N i) (hk i) (g i) K)
    (B := 64/a) (half_pos ha) _ _ he
  · filter_upwards [hp,hg,hd] with i hi hg' hd'
    exact (moveTail_mono (hk i) _ (Nat.zero_le _)).trans (moveTail_bound (hk i) hg' hi ha ha' hd')
  intro K hK η hη
  have hc' : 0 < priceGrad K := by unfold priceGrad; positivity
  have hv : 0 < η/6 := by positivity
  have hz : Tendsto (fun r : ℕ => ((1:ℝ)/((r^2:ℕ):ℝ)^2)*(64/a)) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℕ => (r^2)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
    simpa [Function.comp_def] using
      ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp ht).mul_const (64/a)
  obtain ⟨r,hr',hv',hr₀⟩ := ((hc (η/6/priceGrad K) (by positivity)).and
    ((hz.eventually_lt_const hv).and (eventually_gt_atTop 0))).exists
  let R := r^2
  have hR : 0 < R := pow_pos hr₀ 2
  have hm := (tendsto_const_div_atTop_nhds_zero_nat (4*(R:ℝ))).mul_const (64/a)
  rw [zero_mul] at hm
  obtain ⟨M,hM,hm'⟩ := ((eventually_ge_atTop K).and (hm.eventually_lt_const hv)).exists
  refine ⟨M,hK.trans hM,?_⟩
  have ht := (hr (η/6) hv).const_mul 10
  rw [mul_zero] at ht
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (3*(R:ℝ))).comp hn
  filter_upwards [hp,hg,hd,hr',hn.eventually (eventually_ge_atTop R),
    ht.eventually_lt_const hv,hu.eventually_lt_const hv] with i hi hg' hd' hx hN ht' hu'
  have hs := length_step (hk i) hg' hi ha ha' hR hN hK hM hd' hv.le
  have h₁ := (le_div_iff₀' hc').mp hx
  change 3*(R:ℝ)/N i < η/6 at hu'
  change (1/(R:ℝ)^2)*(64/a) < η/6 at hv'
  exact hs.trans (add_le_add le_rfl (by linarith only [ht',hu',h₁,hm',hv',hv]))

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! Smoothing the exact heights within one periodic board gives
an affine upper bound for the local entropy at each origin. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open Moves Embed SmoothGrid

variable {N r : ℕ} {k q : Lattice} {L : ℝ}

theorem lattice_lip {V : Type*} [NormedAddCommGroup V] {f : Lattice → V} (hl : 0 ≤ L)
    (hf : ∀ x d, d = ex ∨ d = ey → ‖f (x+d) - f x‖ ≤ L) (p : Lattice)
    (hq : q ∈ latticeBox r r) : ‖f (p+q) - f p‖ ≤ 2*r*L := by
  let F := fun z => ‖f (p+z) - f p‖
  have h (z) (_ : z ∈ latticeBox r r) (d) (hd : d = ex ∨ d = ey) :
      |F (z+d) - F z| ≤ L := by
    apply (abs_norm_sub_norm_le ..).trans
    rw [sub_sub_sub_cancel_right,← add_assoc]
    exact hf _ _ hd
  simpa [F] using path_bound F hl h hq

theorem smooth_change {w : Lattice → ℝ} (hw : SmoothGrid.Valid Set.univ w) (hr : 0 < r)
    (p d : Lattice) (he : d = ex ∨ d = ey) :
    ‖SmoothGrid.grad (average r w) (p+d) - SmoothGrid.grad (average r w) p‖ ≤
      1/(r:ℝ) := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [SmoothGrid.grad,diff_average,Prod.fst_sub,Prod.snd_sub]
  exact ⟨average_step (hw.diff (Or.inl rfl)) hr he p,
    average_step (hw.diff (Or.inr rfl)) hr he p⟩

theorem smooth_plane {w : Lattice → ℝ} (hw : SmoothGrid.Valid Set.univ w) (hr : 0 < r)
    (p : Lattice) (hq : q ∈ latticeBox r r) :
    let v := average (r^2) w
    |v (p+q) - v p - planeAt (SmoothGrid.grad v p).1 (SmoothGrid.grad v p).2 q| ≤ 4 := by
  intro v
  let s := SmoothGrid.grad v p
  let F (x : Lattice) := v (p+x) - v p - planeAt s.1 s.2 x
  have h (x) (hx : x ∈ latticeBox r r) (d) (hd : d = ex ∨ d = ey) :
      |F (x+d) - F x| ≤ 2*r*(1/((r^2:ℕ):ℝ)) := by
    have ht := lattice_lip (by positivity) (smooth_change hw (pow_pos hr 2)) p hx
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at ht
    have he : F (x+d) - F x = SmoothGrid.diff v d (p+x) - SmoothGrid.diff v d p := by
      rcases hd with rfl|rfl <;>
        simp [F,s,planeAt,SmoothGrid.grad,SmoothGrid.diff,ex,ey,add_assoc] <;> ring
    rw [he]
    rcases hd with rfl|rfl
    · exact ht.1
    · exact ht.2
  have ht := path_bound F (by positivity) h hq
  have h₀ : F 0 = 0 := by simp [F,planeAt]
  rw [h₀,sub_zero,Nat.cast_pow] at ht
  exact ht.trans_eq (by field_simp; ring)

theorem local_logTiles (hr : 0 < r) (u : Period N k) (p : Lattice) :
    (𝔼 y ∈ SmoothGrid.cells (r^2), Entropy.logCount (sample r (Period.shift (p+y) u))) ≤
      (r:ℝ)^2 * entropy (SmoothGrid.grad (average (r^2) (height u)) p) +
        Entropy.price r * 8 := by
  let X (y : ↥(SmoothGrid.cells (r^2))) := sample r (Period.shift (p+y.val) u)
  have h₀ : Nonempty ↥(SmoothGrid.cells (r^2)) := (cells_nonempty (pow_pos hr 2)).to_subtype
  let v := average (r^2) (height u)
  have hg : SmoothGrid.grad v p ∈ ASM.Paper.square :=
    ((height_valid u).average (pow_pos hr 2)).grad p
  have hx : (SmoothGrid.grad v p).1 ∈ Set.Icc (0:ℝ) 1 := ⟨hg.1.1,hg.2.1⟩
  have hy : (SmoothGrid.grad v p).2 ∈ Set.Icc (0:ℝ) 1 := ⟨hg.1.2,hg.2.2⟩
  have he (F : Lattice → ℝ) : (𝔼 y : ↥(SmoothGrid.cells (r^2)), F y) = 𝔼 y ∈ SmoothGrid.cells (r^2), F y := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,Fintype.card_coe,
      ← sum_attach (SmoothGrid.cells (r^2)) F,attach_eq_univ]
  rw [← he (fun y => Entropy.logCount (sample r (Period.shift (p+y) u))),show (8:ℝ) = 4+4 by norm_num]
  refine Entropy.affine_average_upper X hr hx hy ?_
  intro z hz
  unfold X
  rw [he (fun y => ((sample r (Period.shift (p+y) u)).valAt z:ℝ))]
  have ha : (𝔼 y ∈ SmoothGrid.cells (r^2), ((sample r (Period.shift (p+y) u)).valAt z:ℝ)) =
      v (p+z) - v p := by
    unfold v average
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun y _ => by
      rw [sample_read _ (box_iff.mpr hz.1),Period.shift_H,Int.cast_sub,add_right_comm p y z]
      rfl
  rw [ha]
  exact smooth_plane (height_valid u) hr p hz.1

end AlternatingHeight.Heat.Torus

end

noncomputable section
/-! The quadratic cost of the gradient error after smoothing on the
lattice. The cost controls every prescribed periodic board. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Torus
open SmoothGrid Embed Entropy

variable {N r : ℕ} {k : Lattice} {a c L : ℝ} {C w : Lattice → ℝ}
    {t : Lattice → Plane →L[ℝ] ℝ}

theorem Trace.average (h : Trace N k w) (hr : 0 < r) :
    Trace N k (SmoothGrid.average r w) := by
  intro z i
  unfold SmoothGrid.average
  unfold Trace at h
  simp only [add_right_comm z (N • i),h,expect_add_distrib,expect_const (cells_nonempty hr)]

theorem action_smooth [NeZero N] (h : Profile N k C t a c L) (hr : 0 < r)
    (u : Period N k) :
    action N t (height u) ≤ action N t (average (r^2) (height u)) +
      (N:ℝ)^2 * (2*L/N * (2*(r:ℝ)^2)) := by
  have hi := pow_pos hr 2
  rw [← sub_le_iff_le_add',action_sub h.cycle (height_trace u)
    ((height_trace u).average hi) 0]
  refine (sum_le_card_nsmul _ _ (2*L/N * (2*(r:ℝ)^2)) ?_).trans_eq ?_
  · intro p _
    have hh := (height_valid u).average_close hi p
    rw [Nat.cast_pow,abs_sub_comm] at hh
    rw [add_zero]
    exact (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul (field_bound h p)
      hh (abs_nonneg _) ((abs_nonneg _).trans (field_bound h p))))
  rw [card_fund,nsmul_eq_mul,Nat.cast_pow]

theorem logTiles_le (hn : 0 < N) (hr : 0 < r) (u : Period N k) :
    logTiles r u ≤
      (r:ℝ)^2 * (𝔼 p ∈ fund N, entropy (SmoothGrid.grad (average (r^2) (height u)) p))
        + price r * 8 := by
  have hi : Cycle N (fun p => logCount (sample r (Period.shift p u))) :=
    fun p i => congrArg (fun v => logCount (sample r v)) (shift_cycle u p i)
  have hh := expect_le_expect (s := fund N) (fun p _ => local_logTiles hr u p)
  rw [expect_comm,expect_add_distrib,expect_const (fund_pos hn),← mul_expect] at hh
  simp only [hi.expect_shift hn,expect_const (cells_nonempty (pow_pos hr 2))] at hh
  exact hh

theorem affine_gap (h : Profile N k C t a c L)
    (hw : SmoothGrid.Valid Set.univ w) :
    (𝔼 p ∈ fund N, entropy (SmoothGrid.grad w p)) +
      (𝔼 p ∈ fund N, work t w p) +
      c * (𝔼 p ∈ fund N, ‖SmoothGrid.grad w p - SmoothGrid.grad C p‖^2) ≤
      value N t C := by
  rw [mul_expect,← expect_add_distrib,← expect_add_distrib]
  apply expect_le_expect
  intro p _
  have hh := (h.gap p (SmoothGrid.grad w p)
    ⟨hw.diff (Or.inl rfl) p,hw.diff (Or.inr rfl) p⟩).1
  rw [map_sub] at hh
  simp only [work]
  simp only [tension,Pi.neg_apply] at hh
  linarith only [hh]

theorem exp_cost [NeZero N] (h : Profile N k C t a c L) (hr : 0 < r)
    (u : Period N k) :
    action N t (height u) + ((N:ℝ)/r)^2 * logTiles r u ≤
      (N:ℝ)^2 * (value N t C - c * defect r C u + price r * 8 / (r:ℝ)^2 +
        2*L/N * (2*(r:ℝ)^2)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  let v := average (r^2) (height u)
  have hv := affine_gap h ((height_valid u).average (pow_pos hr 2))
  have hw : action N t v = (N:ℝ)^2 * (𝔼 p ∈ fund N, work t v p) := by
    rw [action,expect_eq_sum_div_card,card_fund,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
  refine (add_le_add (action_smooth h hr u)
    (mul_le_mul_of_nonneg_left (logTiles_le hn hr u) (sq_nonneg _))).trans ?_
  rw [hw]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (sub_le_sub hv le_rfl) le_rfl) le_rfl) (sq_nonneg _))
  unfold defect
  apply le_of_eq
  field_simp
  ring

end AlternatingHeight.Heat.Torus
