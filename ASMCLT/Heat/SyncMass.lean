module

public import ASMCLT.Heat.LengthGeometry

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Triangle
open Sweep

section
/-! Centered triangular averages and their dyadic differences. -/

variable {R : ℕ} {p c : Lattice}

def tent (R : ℕ) (x : ℤ) : ℤ := max (R-|x|) 0

def a (R : ℕ) (p : Lattice) : ℝ :=
  (tent R p.1:ℝ) * tent R p.2 / (R:ℝ)^4

def w (R : ℕ) (p : Lattice) := a R p - a (2*R) p

theorem tent_bounds (R : ℕ) (x : ℤ) :
    (tent R x:ℝ) ∈ Set.Icc 0 (R:ℝ) := by
  constructor
  · exact_mod_cast (show 0 ≤ tent R x from le_max_right _ _)
  exact_mod_cast (show tent R x ≤ R by unfold tent; have := abs_nonneg x; omega)

theorem a_nonneg (R : ℕ) (p : Lattice) : 0 ≤ a R p :=
  div_nonneg (mul_nonneg (tent_bounds R _).1 (tent_bounds R _).1) (by positivity)

theorem a_le (hr : 0 < R) (p : Lattice) : a R p ≤ 1 / (R:ℝ)^2 := by
  apply (div_le_div_of_nonneg_right (mul_le_mul (tent_bounds R p.1).2
    (tent_bounds R p.2).2 (tent_bounds R _).1 (by positivity))
    (by positivity : 0 ≤ (R:ℝ)^4)).trans
  field_simp
  exact le_rfl

theorem a_support (R : ℕ) (p : Lattice) (hp : p ∉ Sweep.square 0 R) : a R p = 0 := by
  simp only [mem_square,Prod.fst_zero,Prod.snd_zero,sub_zero] at hp
  rcases not_and_or.mp hp with h|h
  · simp [a, show tent R p.1 = 0 by unfold tent; omega]
  · simp [a, show tent R p.2 = 0 by unfold tent; omega]

theorem support (R : ℕ) (p : Lattice) (hp : p ∉ Sweep.square 0 (2*R)) : w R p = 0 := by
  rw [w,a_support _ _ hp,a_support R _ (mt (fun h => sub_square (show R ≤ 2*R by omega) h) hp),
    sub_zero]

theorem bound (hr : 0 < R) (p : Lattice) : |w R p| ≤ 1 / (R:ℝ)^2 := by
  have h : a (2*R) p ≤ 1 / (R:ℝ)^2 := by
    apply (a_le (by omega : 0 < 2*R) p).trans
    gcongr
    omega
  rw [w,abs_le]
  constructor <;> linarith [a_nonneg R p,a_nonneg (2*R) p,a_le hr p]

private theorem tent_lip (R : ℕ) (x y : ℤ) :
    |(tent R x:ℝ) - tent R y| ≤ |(x:ℝ) - y| := by
  exact_mod_cast (show |tent R x - tent R y| ≤ |x-y| by
    simp only [tent,abs_eq_max_neg]
    omega)

theorem a_lip (hr : 0 < R) (p q : Lattice) :
    |a R p - a R q| ≤ 1 / (R:ℝ)^3 * tax p q := by
  have h (x y z : ℤ) :
      |((tent R x:ℝ) - tent R y) * tent R z| ≤ |(x:ℝ)-y| * R := by
    rw [abs_mul,abs_of_nonneg (tent_bounds R z).1]
    exact mul_le_mul (tent_lip R x y) (tent_bounds R z).2 (tent_bounds R z).1 (abs_nonneg _)
  rw [a,a,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)^4),tax]
  push_cast
  rw [div_le_iff₀ (by positivity : 0 < (R:ℝ)^4)]
  calc
    _ = |((tent R p.1:ℝ) - tent R q.1) * tent R p.2 +
        ((tent R p.2:ℝ) - tent R q.2) * tent R q.1| := by congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      apply (add_le_add (h p.1 q.1 p.2) (h p.2 q.2 q.1)).trans
      field_simp
      exact le_of_eq (by ring)

theorem lipschitz (hr : 0 < R) (p q : Lattice) :
    |w R p - w R q| ≤ 2 / (R:ℝ)^3 * tax p q := by
  have h : 0 ≤ (tax p q:ℝ) := by unfold tax; positivity
  have h' : 1 / ((2*R:ℕ):ℝ)^3 ≤ 1 / (R:ℝ)^3 := by gcongr; omega
  rw [w,w,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have h₂ := (a_lip (by omega : 0 < 2*R) p q).trans (mul_le_mul_of_nonneg_right h' h)
  apply (add_le_add (a_lip hr p q) h₂).trans
  exact le_of_eq (by ring)

theorem card_square (c : Lattice) (R : ℕ) :
    #(Sweep.square c R) = (2*R+1)^2 := by
  simp only [Sweep.square,card_Icc_prod,Int.card_Icc,sq]
  exact congrArg₂ Nat.mul (by omega) (by omega)

private theorem mass_tent (R : ℕ) :
    ∑ x ∈ Icc (-(R:ℤ)) (R:ℤ), (tent R x:ℝ) = (R:ℝ)^2 := by
  induction R with
  | zero => simp [tent]
  | succ R ih =>
    have h (x : ℤ) (hx : x ∈ Icc (-(R:ℤ)) (R:ℤ)) :
        (tent (R+1) x:ℝ) = tent R x + (1:ℝ) := by
      rw [mem_Icc] at hx
      exact_mod_cast (show tent (R+1) x = tent R x + 1 by
        simp only [tent,abs_eq_max_neg]; omega)
    have he : #(Icc (-(R:ℤ)) (R:ℤ)) = 2*R+1 := by rw [Int.card_Icc]; omega
    rw [← sum_subset (s₁ := Icc (-(R:ℤ)) (R:ℤ)) (Icc_subset_Icc (by omega) (by omega))
        (by intro x hx hn; rw [mem_Icc] at hn
            simp [show tent (R+1) x = 0 by simp only [tent,abs_eq_max_neg]; omega]),
      sum_congr rfl h,sum_add_distrib,ih,sum_const,nsmul_eq_mul,he]
    push_cast
    ring

theorem mass (hr : 0 < R) : ∑ p ∈ Sweep.square 0 R, a R p = 1 := by
  have h : Sweep.square 0 R = Icc (-(R:ℤ)) (R:ℤ) ×ˢ Icc (-(R:ℤ)) (R:ℤ) := by
    simp only [Sweep.square,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
    rfl
  simp only [a,h,← sum_div,sum_product,← mul_sum,← sum_mul,mass_tent]
  field_simp

private theorem inner (hr : 0 < R) (hp : p ∈ Sweep.square 0 (R/4)) :
    1 / (4*(R:ℝ)^2) ≤ w R p := by
  have h (x : ℤ) (hx : |x| ≤ (↑(R/4:ℕ):ℤ)) : (3:ℝ)*R/4 ≤ tent R x := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    exact_mod_cast (show 3*(R:ℤ) ≤ tent R x * 4 by unfold tent; omega)
  simp only [mem_square,Prod.fst_zero,Prod.snd_zero,sub_zero] at hp
  have ha : (3*(R:ℝ)/4)^2 / (R:ℝ)^4 ≤ a R p := by
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul (h _ hp.1) (h _ hp.2)
      (by positivity) (tent_bounds ..).1) (by positivity)
  apply le_trans _ (sub_le_sub ha (a_le (by omega : 0 < 2*R) p))
  push_cast
  field_simp
  norm_num

theorem lower (hr : 0 < R) :
    1 / (256*(R:ℝ)^2) ≤ ∑ p ∈ Sweep.square 0 (2*R), w R p ^ 2 := by
  have h : (R:ℝ) / 4 ≤ 2*↑(R/4:ℕ) + (1:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    exact_mod_cast (show R ≤ (2*(R/4)+1)*4 by omega)
  calc
    _ = ((R:ℝ)/4)^2 * (1 / (4*(R:ℝ)^2))^2 := by field_simp; ring
    _ ≤ ∑ _p ∈ Sweep.square 0 (R/4), (1 / (4*(R:ℝ)^2))^2 := by
      rw [sum_const,nsmul_eq_mul,card_square]
      push_cast
      gcongr
    _ ≤ ∑ p ∈ Sweep.square 0 (R/4), w R p ^ 2 := by
      exact sum_le_sum fun _ hp => pow_le_pow_left₀ (by positivity) (inner hr hp) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sub_square (by omega)) (fun _ _ _ => sq_nonneg _)
end

section
/-! The tent at twice the radius is an average of sixteen translates.
One of these translates is the original tent. -/

variable {R t : ℕ} {c d : Lattice}

abbrev Choice := (Bool × Bool) × (Bool × Bool)

def step (R : ℕ) (b : Bool × Bool) : ℤ :=
  (if b.1 then (R:ℤ) else 0) - (if b.2 then (R:ℤ) else 0)

def shift (R : ℕ) (b : Choice) : Lattice := (step R b.1, step R b.2)

theorem choices : Fintype.card Choice = 16 := by simp [Choice]

theorem shift_mem (R : ℕ) (b : Choice) : shift R b ∈ Sweep.square 0 R := by
  have h (v : Bool × Bool) : |step R v| ≤ (R:ℤ) := by
    simp only [step,abs_le]
    split_ifs <;> omega
  simpa [mem_square,shift] using And.intro (h b.1) (h b.2)

private theorem stretch (R : ℕ) (x : ℤ) :
    (∑ b : Bool × Bool, (tent R (x - step R b):ℝ)) = tent (2*R) x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,step,ite_true,ite_false,
    Bool.false_eq_true,sub_self,sub_zero,zero_sub,sub_neg_eq_add]
  norm_cast
  simp only [tent,abs_eq_max_neg]
  omega

theorem double (hr : 0 < R) (p : Lattice) :
    a (2*R) p = (∑ b : Choice, a R (p - shift R b)) / 16 := by
  rw [Fintype.sum_prod_type]
  simp only [a,shift,Prod.fst_sub,Prod.snd_sub,← sum_div,← mul_sum,← sum_mul,stretch]
  push_cast
  field_simp
  ring

theorem translate_mem (hd : d ∈ Sweep.square 0 R) {p : Lattice}
    (hp : p ∈ Sweep.square c t) : d+p ∈ Sweep.square c (t+R) := by
  simp only [mem_square,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,abs_le] at *
  omega

def avg (R : ℕ) (f : Lattice → ℝ) (c : Lattice) :=
  ∑ p ∈ Sweep.square 0 R, a R p * f (c+p)

def F (R : ℕ) (f : Lattice → ℝ) (c : Lattice) :=
  ∑ p ∈ Sweep.square 0 (2*R), w R p * f (c+p)

theorem F_eq (R : ℕ) (f : Lattice → ℝ) (c : Lattice) :
    F R f c = avg R f c - avg (2*R) f c := by
  simp only [F,avg,w,sub_mul,sum_sub_distrib]
  rw [sum_subset (show Sweep.square 0 R ⊆ Sweep.square 0 (2*R) from sub_square (by omega))
    (f := fun p => a R p * f (c+p)) (fun p _ hp => by rw [a_support R p hp,zero_mul])]

private theorem translate_avg (f : Lattice → ℝ) (c : Lattice) (hd : d ∈ Sweep.square 0 R) :
    (∑ p ∈ Sweep.square 0 (2*R), a R (p-d) * f (c+p)) = avg R f (c+d) := by
  have hs : (Sweep.square 0 R).image (d + ·) ⊆ Sweep.square 0 (2*R) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [two_mul]
    exact translate_mem hd hq
  rw [← sum_subset hs (by
    intro p _ hp
    have hn : p-d ∉ Sweep.square 0 R := fun h => hp (mem_image.mpr ⟨p-d,h,add_sub_cancel ..⟩)
    rw [a_support _ _ hn,zero_mul]),sum_image (add_right_injective d).injOn]
  simp only [avg,add_sub_cancel_left,← add_assoc]

theorem avg_double (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) :
    avg (2*R) f c = (∑ b : Choice, avg R f (c+shift R b)) / 16 := by
  unfold avg
  simp only [double hr,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  exact congrArg (· / 16) (sum_congr rfl fun b _ => translate_avg f c (shift_mem R b))
end

section
/-! The dyadic square-function bound is deterministic. Summing the local
variance over expanding sets of centers absorbs all translation errors. -/

variable {R t : ℕ} {c d : Lattice}

def variance (R : ℕ) (f : Lattice → ℝ) (c : Lattice) :=
  avg R (fun p => f p ^ 2) c - (avg R f c)^2

theorem var_identity (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) (z : ℝ) :
    variance R f c + (avg R f c - z)^2 =
      ∑ p ∈ Sweep.square 0 R, a R p * (f (c+p) - z)^2 := by
  have h (p : Lattice) : a R p * (f (c+p) - z)^2 =
      a R p * f (c+p)^2 - a R p * f (c+p) * (2*z) + a R p * z^2 := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← sum_mul,mass hr,variance,avg]
  ring

theorem var_nonneg (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) : 0 ≤ variance R f c := by
  have h := var_identity hr f c (avg R f c)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  rw [h]
  exact sum_nonneg fun p _ => mul_nonneg (a_nonneg R p) (sq_nonneg _)

theorem var_le (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) {B : ℝ}
    (hf : ∀ p ∈ Sweep.square c R, |f p - f c| ≤ B) : variance R f c ≤ B^2 := by
  calc
    _ ≤ variance R f c + (avg R f c - f c)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := var_identity hr f c _
    _ ≤ ∑ p ∈ Sweep.square 0 R, a R p * B^2 := by
      apply sum_le_sum
      intro p hp
      have hc : c+p ∈ Sweep.square c R := by simpa [mem_square] using hp
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hf _ hc).trans (le_abs_self _)))
        (a_nonneg R p)
    _ = _ := by rw [← sum_mul,mass hr,one_mul]

private theorem identity (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) (z : ℝ) :
    ∑ b : Choice, (variance R f (c+shift R b) + (avg R f (c+shift R b) - z)^2) =
      16*(variance (2*R) f c + (avg (2*R) f c - z)^2) := by
  have h (r : ℕ) (p : Lattice) : variance r f p + (avg r f p - z)^2 =
      avg r (fun p => f p ^ 2) p - avg r f p * (2*z) + z^2 := by
    unfold variance
    ring
  simp only [h]
  simp only [avg_double hr,sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,
    card_univ,choices,nsmul_eq_mul]
  push_cast
  ring

theorem drop (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) :
    (∑ b : Choice, variance R f (c+shift R b)) + F R f c ^ 2 ≤
      16 * variance (2*R) f c := by
  have h := identity hr f c (avg (2*R) f c)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sum_add_distrib] at h
  rw [← h,F_eq]
  refine add_le_add le_rfl ?_
  have e := single_le_sum (f := fun b : Choice =>
    (avg R f (c+shift R b) - avg (2*R) f c)^2)
    (fun _ _ => sq_nonneg _) (mem_univ ((false,false),(false,false)))
  simpa only [shift,step,ite_false,Bool.false_eq_true,sub_self,
    show ((0,0):Lattice) = 0 from rfl,add_zero] using e

private theorem translated_lower (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice)
    (t : ℕ) (hd : d ∈ Sweep.square 0 R) :
    (∑ x ∈ Sweep.square c (t+R), variance R f x) ≤
      ∑ x ∈ Sweep.square c (t+2*R), variance R f (x+d) := by
  apply sum_le_sum_of_injOn (· - d)
  · exact fun _ _ _ _ e => sub_left_inj.mp e
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simp only [mem_square,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,
      abs_le] at hd hx ⊢
    omega
  · intro x _
    rw [sub_add_cancel]
  exact fun _ _ _ => var_nonneg hr _ _

theorem spatial_drop (hr : 0 < R) (f : Lattice → ℝ) (c : Lattice) (t : ℕ) :
    16 * (∑ x ∈ Sweep.square c (t+R), variance R f x) +
      (∑ x ∈ Sweep.square c t, F R f x ^ 2) ≤
      16 * ∑ x ∈ Sweep.square c (t+2*R), variance (2*R) f x := by
  rw [mul_sum (s := Sweep.square c (t+2*R))]
  apply le_trans _ (sum_le_sum fun x _ => drop hr f x)
  rw [sum_add_distrib,sum_comm]
  refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg (sub_square (by omega))
    (fun _ _ _ => sq_nonneg _))
  have h := sum_le_sum (s := (univ : Finset Choice))
    (fun b _ => translated_lower hr f c t (shift_mem R b))
  simpa only [sum_const,card_univ,choices,nsmul_eq_mul,Nat.cast_ofNat] using h

theorem dyadic_sum (f : Lattice → ℝ) (c : Lattice) (t m : ℕ) :
    (∑ i ∈ range m, ∑ x ∈ Sweep.square c t, F (2^i) f x ^ 2) ≤
      16 * ∑ x ∈ Sweep.square c (t+2^m), variance (2^m) f x := by
  induction m with
  | zero =>
    rw [range_zero,sum_empty]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => var_nonneg (by positivity) _ _)
  | succ m ih =>
    rw [sum_range_succ,pow_succ']
    exact (add_le_add ih le_rfl).trans (spatial_drop (by positivity) f c t)
end

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! On a pair of boards, the terminal variance is at most one outside
the oscillation event. We keep the boundary enlargement explicit. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Moves Contour Sweep

variable {n R m t L : ℕ} {S U T : Finset Lattice} {W V : ASM n} {c : Lattice}

theorem support_at (R : ℕ) (c p : Lattice) (hp : p ∉ Sweep.square c (2*R)) :
    w R (p-c) = 0 := support R _ (by simpa [mem_square] using hp)

theorem lipschitz_at (hr : 0 < R) (c p q : Lattice) :
    |w R (p-c) - w R (q-c)| ≤ 2 / (R:ℝ)^3 * tax p q := by
  simpa [tax] using Triangle.lipschitz hr (p-c) (q-c)

theorem shifted_eq (f : Lattice → ℝ) (hs : Sweep.square c (2*R) ⊆ T) :
    F R f c = ∑ p ∈ T, w R (p-c) * f p := by
  have hi : (Sweep.square 0 (2*R)).image (c + ·) = Sweep.square c (2*R) := by
    ext p
    rw [mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [mem_square] using hq
    · exact fun hp => ⟨p-c,by simpa [mem_square] using hp,add_sub_cancel ..⟩
  rw [← sum_subset hs (fun p _ hp => by rw [support_at _ _ _ hp,zero_mul]),← hi,
    sum_image (add_right_injective c).injOn]
  simp only [F,add_sub_cancel_left]

def signal (R : ℕ) (c : Lattice) (x : Pair S W V) :=
  F R (deltaAt x.2.val x.1.val) c

def power (T : Finset Lattice) (R : ℕ) (x : Pair S W V) :=
  ∑ c ∈ T, signal R c x ^ 2

theorem signal_eq (hs : Sweep.square c (2*R) ⊆ T) (x : Pair S W V) :
    signal R c x = ∑ p ∈ T, w R (p-c) * deltaAt x.2.val x.1.val p := shifted_eq _ hs

theorem signal_tested (hs : Sweep.square c (2*R) ⊆ T) (x : Pair S W V) :
    signal R c x = tested T (fun p => w R (p-c)) x.1.val -
      tested T (fun p => w R (p-c)) x.2.val := by
  simp only [signal_eq hs,tested,deltaAt,mul_sub,sum_sub_distrib]

theorem delta_bound (M N : ASM n) (c : Lattice) {p : Lattice}
    (hp : p ∈ Sweep.square c R) :
    |deltaAt N M p - deltaAt N M c| ≤ 2*(R:ℝ) := by
  have h₁ := Sweep.lipschitz M p c
  have h₂ := Sweep.lipschitz M c p
  have h₃ := Sweep.lipschitz N p c
  have h₄ := Sweep.lipschitz N c p
  rw [tax_comm c p] at h₂ h₄
  have h := tax_center hp
  unfold signed at *
  unfold deltaAt
  exact_mod_cast (show |(table M p - table N p) - (table M c - table N c)| ≤ 2*(R:ℤ) by
    rw [abs_le]; omega)

theorem var_sum_le (hr : 0 < R) {E : Pair S W V → Lattice → Prop}
    (x : Pair S W V) (h : ∀ y ∈ U, ¬ E x y → ∀ p ∈ Sweep.square y R,
      |(table x.1.val p - table x.2.val p) - (table x.1.val y - table x.2.val y)| ≤ 1) :
    (∑ y ∈ U, variance R (deltaAt x.2.val x.1.val) y) ≤
      #U + (2*(R:ℝ))^2 * countAt U E x := by
  calc
    _ ≤ ∑ y ∈ U, ((1:ℝ) + (2*(R:ℝ))^2 * (if E x y then 1 else 0)) := by
      apply sum_le_sum
      intro y hy
      by_cases he : E x y
      · rw [ite_eq_left he,mul_one]
        exact (var_le hr _ _ (fun _ => delta_bound _ _ _)).trans
          (le_add_of_nonneg_left zero_le_one)
      rw [ite_eq_right he,mul_zero,add_zero]
      apply le_trans (var_le hr _ _ (B := 1) ?_) (by norm_num)
      intro p hp
      unfold deltaAt
      exact_mod_cast h y hy he p hp
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
        countAt,event,sum_boole]

theorem power_sum_le (x : Pair S W V) (ht : T ⊆ Sweep.square c t)
    (hu : Sweep.square c (t+2^m) ⊆ U) {E : Pair S W V → Lattice → Prop}
    (h : ∀ y ∈ U, ¬ E x y → ∀ p ∈ Sweep.square y (2^m),
      |(table x.1.val p - table x.2.val p) - (table x.1.val y - table x.2.val y)| ≤ 1) :
    (∑ i ∈ range m, power T (2^i) x) ≤
      16 * (#U + (2*((2^m:ℕ):ℝ))^2 * countAt U E x) := by
  apply le_trans _ ((dyadic_sum (deltaAt x.2.val x.1.val) c t m).trans ?_)
  · apply sum_le_sum
    exact fun _ _ => sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => var_nonneg (by positivity) _ _)).trans
    (var_sum_le (by positivity) x h)

theorem power_sum (π : Paired S L W V) (ht : T ⊆ Sweep.square c t)
    (hu : Sweep.square c (t+2^m) ⊆ U) {E : Pair S W V → Lattice → Prop}
    (h : ∀ x y, y ∈ U → ¬ E x y → ∀ p ∈ Sweep.square y (2^m),
      |(table x.1.val p - table x.2.val p) - (table x.1.val y - table x.2.val y)| ≤ 1) :
    (∑ i ∈ range m, π.avg (power T (2^i))) ≤
      16 * (#U + (2*((2^m:ℕ):ℝ))^2 * Mass π U E) := by
  let b : Pair S W V → ℝ := fun _ => #U
  have he : π.avg b = #U := π.const _
  have hb : (∑ i ∈ range m, power T (2^i) (S := S) (W := W) (V := V)) ≤
      (16:ℝ) • (b + (2*((2^m:ℕ):ℝ))^2 • countAt U E) := by
    intro x
    rw [Finset.sum_apply]
    exact power_sum_le x ht hu (h x)
  simpa only [map_sum,map_smul,smul_eq_mul,map_add,he,Mass] using π.mono hb

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! Singleton rise clocks alone detect disagreement of strict minima.
Sum over the centers around every discrepant site before taking expectation. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Moves Contour Sweep Law

variable {n R L : ℕ} {S T U : Finset Lattice} {W V : ASM n} {c p : Lattice}

def mismatch (x : Pair S W V) (p : Lattice) :=
  ¬ (p ∈ pits x.1.val ↔ p ∈ pits x.2.val)

theorem lower_centers (hr : 0 < R) (ht : Sweep.square p (2*R) ⊆ T) :
    1 / (256*(R:ℝ)^2) ≤ ∑ c ∈ T, w R (p-c) ^ 2 := by
  apply (lower hr).trans
  apply sum_le_sum_of_injOn (p - ·)
  · exact fun _ _ _ _ h => sub_right_inj.mp h
  · intro c hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
    apply ht
    simpa [mem_square] using hq
  · intro q _
    rw [sub_sub_cancel]
  exact fun _ _ _ => sq_nonneg _

theorem jump (x : Pair S W V) (hi : S ⊆ sites n) (hp : p ∈ S)
    (hs : Sweep.square c (2*R) ⊆ S) (hm : mismatch x p) :
    (signal R c (raisePair p x) - signal R c x)^2 = w R (p-c)^2 := by
  rw [signal_eq hs,signal_eq hs,← sum_sub_distrib,sum_eq_single p]
  · unfold mismatch at hm
    simp only [raisePair,deltaAt,Prod.map_fst,Prod.map_snd,Board.upClock_val,
      upClock_one _ _ _ (Moves.subset (hi hp)),hp,Int.cast_add]
    by_cases h : p ∈ pits x.1.val
    · have g : p ∉ pits x.2.val := fun g => hm (iff_of_true h g)
      simp [h,g]
      ring
    have g : p ∈ pits x.2.val := of_not_not fun g => hm (iff_of_false h g)
    simp [h,g]
    ring
  · intro q hq hne
    simp [raisePair,deltaAt,upClock_one _ _ _ (Moves.subset (hi hq)),hne]
  · exact fun h => (h hp).elim

def bracket (T : Finset Lattice) (R L : ℕ) (x : Pair S W V) :=
  ∑ i : Bell S L, weight i *
    ∑ c ∈ T, (signal R c (simultaneous i x) - signal R c x)^2

theorem count_le (hr : 0 < R) (hl : 2 ≤ L) (hi : S ⊆ sites n) (hu : U ⊆ S)
    (ht : ∀ p ∈ U, Sweep.square p (2*R) ⊆ T)
    (hs : ∀ c ∈ T, Sweep.square c (2*R) ⊆ S) (x : Pair S W V) :
    countAt U mismatch x ≤ 512 * (R:ℝ)^2 * bracket T R L x := by
  let E := event U mismatch x
  have he (p : ↥E) : p.val ∈ U ∧ mismatch x p.val := mem_filter.mp p.property
  let b (p : ↥E) : Bell S L := singleBell hl ⟨p.val, hu (he p).1⟩
  have hc : countAt U mismatch x = ∑ _p : ↥E, (1:ℝ) := by
    simp [countAt,E]
  rw [hc,bracket,mul_sum]
  apply sum_le_sum_of_injOn b
  · intro p _ q _ h
    exact Subtype.ext (congrArg (fun i : Bell S L => i.2.1.val) h)
  · exact subset_univ _
  · intro p _
    unfold b
    rw [singleBell_weight]
    change (1:ℝ) ≤ _ * (_ * ∑ c ∈ T, (signal R c (raisePair p.val x) - signal R c x)^2)
    rw [sum_congr rfl (fun c hc => jump x hi (hu (he p).1) (hs c hc) (he p).2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lower_centers hr (ht p (he p).1)) (by norm_num)) (by positivity))
    field_simp
    norm_num
  · intro i _ _
    exact mul_nonneg (by positivity) (mul_nonneg (weight_nonneg i)
      (sum_nonneg fun _ _ => sq_nonneg _))

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! Average the dyadic bound over the periodic reference and choose
one scale for the whole mixture. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Embed Sweep

variable {n m t L N : ℕ} {k c : Lattice} {U T : Finset Lattice} {A : Tile n}
    [NeZero N] [Nonempty (Period N k)] (π : ∀ u : Period N k, Coupling A L u)

theorem expected_sum (ht : T ⊆ Sweep.square c t) (hu : Sweep.square c (t+2^m) ⊆ U) :
    (∑ i ∈ range m, 𝔼 u, (π u).avg (power T (2^i))) ≤
      16 * (#U + (2*((2^m:ℕ):ℝ))^2 * 𝔼 u, Mass (π u) U (rough (2^m))) := by
  rw [← expect_sum_comm]
  have h (u) := power_sum (π u) ht hu (E := rough (2^m))
    (fun x y _ hy p hp => le_of_not_gt fun e =>
      hy ⟨p,hp,y,by simp [mem_square],e⟩)
  apply (expect_le_expect (s := univ) (fun u _ => h u)).trans
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const,le_refl]

/-- A single dyadic scale works simultaneously for all the spatial centers
in the average and all reference exteriors in the mixture. -/
theorem exists_power (hm : 0 < m) (ht : T ⊆ Sweep.square c t)
    (hu : Sweep.square c (t+2^m) ⊆ U) {b : ℝ}
    (hb : 16 * (#U + (2*((2^m:ℕ):ℝ))^2 * 𝔼 u, Mass (π u) U (rough (2^m))) ≤ m*b) :
    ∃ i < m, (𝔼 u, (π u).avg (power T (2^i))) ≤ b := by
  have h := (expected_sum π ht hu).trans hb
  have hh : (∑ _i ∈ range m, b) = (m:ℝ) * b := by rw [sum_const,nsmul_eq_mul,card_range]
  obtain ⟨i,hi,he⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') (h.trans_eq hh.symm)
  exact ⟨i,mem_range.mp hi,he⟩

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! Equal strict minimum indicators along the prefixes of a fixed word
force equal height increments. Pin the center twice in the cone sweep. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sync
open Moves Contour Sweep Triangle

variable {n R r : ℕ} {S U : Finset Lattice} {W V : ASM n}
    {p c : Lattice} {x : Pair S W V} {v : List Lattice}

/-- The two configurations disagree about a strict minimum when the
corresponding clock is due to ring. -/
def broken : List Lattice → Pair S W V → Lattice → Prop
  | [], _, _ => False
  | d :: v, x, c => mismatch x (c+d) ∨ pre d (broken v) x c

theorem preserved (hp : p ∈ Moves.box n) (h : ¬ broken v x c) :
    table (run (act S) (v.map (c+·)) x.1.val) p -
      table (run (act S) (v.map (c+·)) x.2.val) p =
    table x.1.val p - table x.2.val p := by
  induction v generalizing x with
  | nil => rfl
  | cons d v ih =>
    have he : c+d ∈ pits x.1.val ↔ c+d ∈ pits x.2.val :=
      of_not_not (fun hn => h (.inl hn))
    have ht : ¬ broken v (raisePair (c+d) x) c := fun hv => h (.inr hv)
    refine (ih ht).trans ?_
    simp only [raisePair,Prod.map_fst,Prod.map_snd,Board.upClock_val,upClock_one _ _ _ hp,he]
    omega

theorem pinned (M J : ASM n) (hs : S ⊆ sites n)
    (hb : Sweep.square c R ⊆ Moves.box n) (hi : ∀ q, Inside c R q → q ∈ S)
    (hr : r ≤ R) (hl : ¬ Low J c R r)
    (hm : ∀ q ∈ Sweep.square c R, signed J q - signed J c ≤ signed M q - signed M c + 2)
    (hp : p ∈ Sweep.square c r) :
    signed (sweep S c R c c M) p = signed M c + tax p c := by
  have hc : c ∈ Sweep.square c R := by simp [mem_square]
  have hf := sweep_fixed (c := c) (R := R) (a := c) (b := c)
    S M (hb hc) (fun h => h.2.1 rfl)
  by_cases he : p = c
  · subst p
    simp [hf,tax]
  have hr' : 0 < r := by
    by_contra! h
    apply he
    simp only [mem_square,abs_le] at hp
    exact Prod.ext (by omega) (by omega)
  have hf' (q) (hq : Free c R c c q) : q ∈ sites n ∧ q ∈ S :=
    ⟨hs (hi q hq.1),hi q hq.1⟩
  obtain ⟨q,hq,hn,hval⟩ := sweep_cone M hb hf' hc (sub_square hr hp)
  by_cases hqc : q = c
  · simpa only [hqc] using hval
  exfalso
  apply hl
  refine ⟨q,hq,fun h => hn ⟨h,hqc,hqc⟩,?_⟩
  have hu := Sweep.lipschitz (sweep S c R c c M) p c
  rw [hf] at hu
  have ht := tax_triangle q p c
  rw [tax_comm q p] at ht
  have := hm q hq
  have := tax_center hp
  omega

def disagree (r : ℕ) (x : Pair S W V) (c : Lattice) :=
  ∃ p ∈ Sweep.square c r, table x.1.val p - table x.1.val c ≠
    table x.2.val p - table x.2.val c

theorem agree (hs : S ⊆ sites n) (hu : Room U S n R) (hc : c ∈ U) (hr : r ≤ R)
    (hl : ¬ lowAt R r x c) (hf : ¬ rough R x c) (hw : ¬ broken (word 0 R 0 0) x c)
    (hp : p ∈ Sweep.square c r) :
    table x.1.val p - table x.1.val c = table x.2.val p - table x.2.val c := by
  have hb : Sweep.square c R ⊆ Moves.box n := by
    intro q hq
    simpa using hu.1 c hc (q-c) ((translate_square _ _ _).mp hq)
  have hi (q : Lattice) (hq : Inside c R q) : q ∈ S := by
    have h' : Inside 0 R (q-c) := by simpa [Inside] using hq
    simpa using hu.2 c hc _ h'
  have hm (q) (hq : q ∈ Sweep.square c R) :
      signed x.2.val q - signed x.2.val c ≤ signed x.1.val q - signed x.1.val c + 2 := by
    have h : |(table x.1.val c - table x.2.val c) - (table x.1.val q - table x.2.val q)| ≤ 1 :=
      le_of_not_gt fun e => hf ⟨c,by simp [mem_square],q,hq,e⟩
    rw [abs_le] at h
    unfold signed
    omega
  have a := pinned x.1.val x.2.val hs hb hi hr hl hm hp
  have b := pinned x.2.val x.2.val hs hb hi hr hl (fun _ _ => by omega) hp
  have ht := preserved (hb (sub_square hr hp)) hw
  have e := word_translate c R 0 0
  rw [add_zero] at e
  rw [← e] at ht
  unfold signed sweep at a b
  omega

theorem cases (hs : S ⊆ sites n) (hu : Room U S n R) (hc : c ∈ U) (hr : r ≤ R)
    (h : disagree r x c) :
    rough R x c ∨ lowAt R r x c ∨ broken (word 0 R 0 0) x c := by
  by_contra! he
  obtain ⟨p,hp,hn⟩ := h
  exact hn (agree hs hu hc hr he.2.1 he.1 he.2.2 hp)

end AlternatingHeight.Heat.Sync

end

noncomputable section
/-! The expected number of failures along a fixed word is controlled by
the expected number of strict minimum mismatches on a larger set. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Sync
open Moves Contour Sweep Triangle

variable {n L R r : ℕ} {S U T : Finset Lattice} {W V : ASM n} {a : Lattice}

theorem broken_local (hu : Room U S n R) {v : List Lattice}
    (hv : ∀ d ∈ v, Inside 0 R d) :
    LocalOn U (Sweep.square 0 R) (broken v : Pair S W V → _) := by
  induction v with
  | nil => intro _ _ _ _ _ _; exact id
  | cons a v ih =>
    have ha := hv a (by simp)
    have ht := (ih (fun d hd => hv d (List.mem_cons_of_mem _ hd))).pre hu ha
    intro x y c hc h₁ h₂ e
    rcases e with h|h
    · left
      unfold mismatch at h ⊢
      rwa [← Agree.pits_eq h₁ ha,← Agree.pits_eq h₂ ha]
    · exact Or.inr (ht x y c hc h₁ h₂ h)

theorem site_le (π : Paired S L W V) (ha : ∀ c ∈ U, c+a ∈ T) :
    Mass π U (fun x c => mismatch x (c+a)) ≤ Mass π T mismatch := by
  apply π.mono
  intro x
  have hs : shifted (event U (fun y c => mismatch y (c+a)) x) a ⊆ event T mismatch x := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨ha c hc,he⟩
  have he := card_le_card hs
  rw [shifted_card] at he
  exact Nat.cast_le.mpr he

theorem broken_mass (R : ℕ) (v : List Lattice) (hv : ∀ d ∈ v, Inside 0 R d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n L : ℕ} {U S T : Finset Lattice} {W V : ASM n}
      (π : Paired S L W V), 2 ≤ L → Room U S n R →
      (∀ c ∈ U, ∀ d, Inside 0 R d → c+d ∈ T) →
      Mass π U (broken v) ≤ C * Mass π T mismatch + ε * #S := by
  induction v generalizing ε with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro n L U S T W V π _ _ _
    have e : countAt U (broken [] : Pair S W V → _) = fun _ => 0 := by
      ext x
      have hz : event U (broken []) x = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => (mem_filter.mp h).2
      rw [countAt,hz,card_empty,Nat.cast_zero]
    rw [Mass,e,π.const,zero_mul,zero_add]
    positivity
  | cons a v ih =>
    have ha := hv a (by simp)
    have hv' : ∀ d ∈ v, Inside 0 R d := fun d h => hv d (List.mem_cons_of_mem _ h)
    let m : ℝ := #(Sweep.square 0 R)
    let δ := ε / (2*(8*m+1))
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hd : 0 < δ := by unfold δ; positivity
    let B := 1 + 80*m/δ
    have hB : 0 < B := by unfold B; positivity
    obtain ⟨C,hC,h⟩ := ih hv' (ε/(2*B)) (by positivity)
    refine ⟨1+B*C,by positivity,?_⟩
    intro n L U S T W V π hl hu ht
    let f := broken (S := S) (W := W) (V := V) v
    have hs : 8*m*δ ≤ ε/2 := by
      have he : 2*(8*m+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
      linarith
    have h₁ : Mass π U (pre a f) ≤ B * Mass π U f + 8*m*δ*#S :=
      π.pre_le (broken_local hu hv') hu.1 hl (fun c hc => hu.2 c hc a ha) hd
    have h₂ := h π hl hu ht
    have h₃ := site_le π (fun c hc => ht c hc a ha)
    have h₄ := Mass.union π U (fun x c => mismatch x (c+a)) (pre a f)
    refine h₄.trans ((add_le_add h₃ h₁).trans ?_)
    have he : B * (ε/(2*B)) = ε/2 := by field_simp
    have hb := mul_le_mul_of_nonneg_left h₂ hB.le
    rw [mul_add,← mul_assoc B (ε/(2*B)),he] at hb
    unfold f
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) #S)]

theorem mass_le (r R : ℕ) (hr : r ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n L : ℕ} {U S T : Finset Lattice} {W V : ASM n}
      (π : Paired S L W V), 2 ≤ L → S ⊆ sites n → Room U S n R →
      (∀ c ∈ U, ∀ d, Inside 0 R d → c+d ∈ T) →
      Mass π U (disagree r) ≤ Mass π U (rough R) + Mass π U (lowAt R r) +
        C * Mass π T mismatch + ε * #S := by
  obtain ⟨C,hC,h⟩ := broken_mass R (word 0 R 0 0) (fun _ h => (mem_word h).1) ε hε
  refine ⟨C,hC,?_⟩
  intro n L U S T W V π hl hs hu ht
  have ha := Mass.mono π U (fun x _ hc => cases (x := x) hs hu hc hr)
  have hb := h π hl hu ht
  rw [add_assoc,add_assoc]
  exact ha.trans ((Mass.union π U _ _).trans (add_le_add le_rfl
    ((Mass.union π U _ _).trans (add_le_add le_rfl hb))))

end AlternatingHeight.Heat.Sync
