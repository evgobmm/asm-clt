module

public import ASMCLT.TangentLine

@[expose] public section

noncomputable section
/-! One-hit probabilities bound all exponential moments below the
corresponding rate, by comparing with a second board shifted up one. -/

open Real Finset Filter
open scoped Classical FinsetFamily

namespace AlternatingHeight.Stack

open Ordered

variable {n i j : ℕ} {s : ℝ}

def moment (n i j : ℕ) (s : ℝ) := ∑ M : ASM n, exp (s * Contour.H M i j)

theorem weighted_hit (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) (hs : 0 ≤ s) :
    (∑ M ∈ enters n i j, exp (s * Contour.H M i j)) ≤
      probability n i j * (exp s * moment n i j s) := by
  let p : Grid n := (⟨i,by omega⟩,⟨j,by omega⟩)
  let f := anchor (n := n) 0
  let g (M : ASM n) (q : Grid n) := f M q + 1
  have he (M : ASM n) : f M p = Contour.H M i j := by
    rw [Contour.read M hi hj,Ordered.read_node M p]
    simp [f,anchor,node_zero]
  have hf : Function.Injective f := anchor_inj hn (0 : Grid n)
  have hg : Function.Injective g := by
    intro M N h
    exact hf (funext fun q => add_right_cancel (congrFun h q : f M q+1 = f N q+1))
  let U := univ.image g
  let V := (enters n i j).image f
  have hm : U ⊼ V ⊆ V := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_infs.mp hz
    obtain ⟨M,_,rfl⟩ := mem_image.mp hx
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hy
    obtain ⟨B,hB⟩ := closed hn 0 (fun a b => min (a+1) b)
      (by intros; omega) (by intros; omega) (by decide) M N
    change f B = g M ⊓ f N at hB
    refine mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,?_⟩,hB⟩
    have h := congrFun hB p
    simp only [Pi.inf_apply,g,he] at h
    have := (mem_filter.mp hN).2
    have := (Contour.bounds M hi hj).1
    omega
  have hu : U ⊻ V ⊆ U := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sups.mp hz
    obtain ⟨M,_,rfl⟩ := mem_image.mp hx
    obtain ⟨N,_,rfl⟩ := mem_image.mp hy
    obtain ⟨B,hB⟩ := closed hn 0 (fun a b => max a (b-1))
      (by intros; omega) (by intros; omega) (by decide) M N
    refine mem_image.mpr ⟨B,mem_univ _,?_⟩
    funext q
    have h : f B q = max (f M q) (f N q - 1) := congrFun hB q
    simp only [Pi.sup_apply,g,h]
    omega
  let W (x : Grid n → ℤ) := exp (s * x p)
  have hw : 0 ≤ W := fun _ => (exp_pos _).le
  have h := four_functions_theorem 1 W 1 W zero_le_one hw zero_le_one hw (by
    intro x y
    simp only [Pi.one_apply,one_mul,W,Pi.sup_apply]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (le_sup_right)) hs)) U V
  have hh := h.trans (mul_le_mul (sum_le_sum_of_subset_of_nonneg hm (by simp))
    (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => hw x))
    (sum_nonneg fun x _ => hw x) (by simp))
  have hh' : ∑ x ∈ U, W x = exp s * moment n i j s := by
    unfold U
    rw [sum_image hg.injOn,moment,mul_sum]
    apply sum_congr rfl
    intro M _
    simp only [W,g,he,Int.cast_add,Int.cast_one,←exp_add]
    congr 1
    ring
  have hv : ∑ x ∈ V, W x = ∑ M ∈ enters n i j, exp (s * Contour.H M i j) := by
    exact (sum_image hf.injOn).trans (by simp [W,he])
  rw [hh',hv] at hh
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,U,V,
    card_image_of_injective _ hg,card_image_of_injective _ hf,card_univ] at hh
  rw [probability,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),mul_comm]
  exact hh

end AlternatingHeight.Stack

end

noncomputable section
/-! Exponential moments up to a positive multiple of the side length. -/

open Real Finset Filter
open scoped Classical

namespace AlternatingHeight.Stack

variable {n i j : ℕ} {x y : ℝ}

def size (n : ℕ) : ℝ := Fintype.card (ASM n)

theorem small_probability (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n)
    {s : ℝ} (hs : 0 ≤ s) (hp : probability n i j * exp s ≤ 1/2) :
    moment n i j s ≤ 2*size n := by
  have h := weighted_hit hn hi hj hs
  rw [←mul_assoc] at h
  have hu := h.trans (mul_le_mul_of_nonneg_right hp
    (show 0 ≤ moment n i j s from sum_nonneg fun _ _ => (exp_pos _).le))
  have he := sum_le_sum (s := univ) (fun M _ =>
    show exp (s * (Contour.H M i j : ℝ)) ≤
      1 + if M ∈ enters n i j then exp (s * Contour.H M i j) else 0 from by
        have := (Contour.bounds M hi hj).1
        simp only [enters,mem_filter,mem_univ,true_and]
        split
        · linarith
        · rw [show Contour.H M i j = 0 by omega]
          simp)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at he
  change moment n i j s ≤ size n + _ at he
  linarith only [hu,he]

theorem exponential (hx : x ∈ Set.Ioo (0:ℝ) (1/2)) (hy : y ∈ Set.Ioo (0:ℝ) (1/2))
    (h : 0 < arctic (x,y)) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      moment n (⌊x*n⌋₊+1) (⌊y*n⌋₊+1) (c*n) ≤ 2*size n := by
  obtain ⟨d,hd,he⟩ := frozen hx hy h
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/d))] with n hn hn' hn''
  have bound (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) (1/2)) : ⌊a*n⌋₊+1 ≤ n :=
    Nat.succ_le_of_lt (Nat.floor_lt (by have := ha.1; positivity) |>.mpr
      (by nlinarith [ha.2,Nat.cast_pos (α := ℝ) |>.mpr hn']))
  apply small_probability hn' (bound x hx) (bound y hy) (by positivity)
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_
  rw [←exp_add,show -d*(n:ℝ)+d/2*n = -(d*n/2) by ring,exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith [(div_le_iff₀ hd).mp hn'']) (add_one_le_exp _)

end AlternatingHeight.Stack
