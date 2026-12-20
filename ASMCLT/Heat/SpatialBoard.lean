module

public import ASMCLT.Heat.TraceLocalCost
public import ASMCLT.Heat.PhysicalRead

@[expose] public section

noncomputable section
/-! A comparison cost charged to a singleton and its lower board.
Only one singleton is charged by a parallel swap. A turn at a
neighbor uses both singletons and a common length-two edge. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Descend
open Moves MarkComponent

variable {n : ℕ} {W : ASM n} {S : Finset Lattice}
    {a b c d : Board S W} {p q r : Lattice}

variable (R : Rank (Board S W)) (f : Edge (Board S W) → ℝ)

def charge (p : Lattice) (x : Board S W) : ℝ :=
  ∑ e : Edge (Board S W), if e.lo = x ∧ Single e.lo e.hi p then
    (∑ g : Edge (Board S W), R.graph.link R.z R.coeff e g * (f e - f g)^2) else 0

theorem charge_nonneg (p : Lattice) (x : (Board S W)) : 0 ≤ charge R f p x := by
  refine sum_nonneg fun e _ => ?_
  split
  · exact sum_nonneg fun g _ => mul_nonneg (R.link_nonneg e g) (sq_nonneg _)
  · exact le_rfl

def ticket {a b : (Board S W)} {p : Lattice} (h : Single a b p) : Edge (Board S W) := Edge.mk (chain h.covBy)

theorem charge_le (h : Single a b p) (g : Edge (Board S W))
    (hg : 1 ≤ R.graph.link R.z R.coeff (ticket h) g) :
    |f (ticket h) - f g| ≤ √(charge R f p a) := by
  let t (e : Edge (Board S W)) := ∑ k : Edge (Board S W), R.graph.link R.z R.coeff e k * (f e - f k)^2
  have ht (e : Edge (Board S W)) : 0 ≤ t e :=
    sum_nonneg fun k _ => mul_nonneg (R.link_nonneg e k) (sq_nonneg _)
  rw [Real.le_sqrt (abs_nonneg _) (charge_nonneg R f p a),sq_abs]
  refine le_trans (b := t (ticket h)) ?_ ?_
  · exact (le_mul_of_one_le_left (sq_nonneg _) hg).trans
      (single_le_sum (f := fun k => R.graph.link R.z R.coeff (ticket h) k *
        (f (ticket h) - f k)^2) (fun k _ => mul_nonneg (R.link_nonneg _ _) (sq_nonneg _))
          (mem_univ g))
  · have hh := single_le_sum (s := univ)
      (f := fun e : Edge (Board S W) => if e.lo = a ∧ Single e.lo e.hi p then t e else 0)
      (fun e _ => by split; exact ht e; exact le_rfl) (mem_univ (ticket h))
    rwa [ite_eq_left (show (ticket h).lo = a ∧ Single (ticket h).lo (ticket h).hi p from ⟨rfl,h⟩)]
      at hh

private theorem chain_turn (h : Single a b q) (k : Single b c p)
    (hd : UnitDir (q-p)) : ChainBetween a c := by
  by_contra hn
  obtain ⟨d,_,_,_,hi,hs⟩ := other h.covBy k.covBy hn
  have he : q ≠ p := by
    rintro rfl
    have := signed_step a.val q hd
    simp at this
  have hp := Moves.subset k.site
  have hq := Moves.subset h.site
  have e₁ := Board.table_inf b d hq
  have e₂ := Board.table_sup b d hp
  rw [hi] at e₁
  rw [hs] at e₂
  have u := signed_step b.val p hd
  have v := signed_step d.val p hd
  rw [add_comm p,sub_add_cancel] at u v
  have ha := h.change p hp
  rw [ite_eq_right he.symm] at ha
  have hb := h.at_site
  have hc := k.at_site
  simp only [signed,abs_eq_max_neg] at u v
  omega

variable [Contact.Rates R]

theorem turn (h : Single a b q) (k : Single b c p) (hd : UnitDir (q-p)) :
    |f (ticket h) - f (ticket k)| ≤ √(charge R f q a) + √(charge R f p b) := by
  have g := chain_turn h k hd
  refine (abs_sub_le _ (f (Edge.mk g)) _).trans (add_le_add (charge_le R f h _ ?_) ?_)
  · simpa [ticket] using split_left R (chain h.covBy) (chain k.covBy) g
      (show R.dist b c ≤ 1 from (R.step k.covBy).le)
  · rw [abs_sub_comm]
    exact charge_le R f k _ (by
      simpa [ticket] using split_right R (chain h.covBy)
        (chain k.covBy) g (show R.dist a b ≤ 1 from (R.step h.covBy).le))

theorem parallel (h : Single a b q) (k : Single d c q) (j : Single a d r)
    (l : Single b c r) (hne : r ≠ q) :
    |f (ticket h) - f (ticket k)| ≤ √(charge R f q a) := by
  have hb : b ≠ d := by
    rintro rfl
    have hh := j.change q (Moves.subset h.site)
    rw [ite_eq_right (Ne.symm hne)] at hh
    have := h.at_site
    omega
  exact charge_le R f h _ (by
    simpa [ticket] using MarkComponent.swap R (le_refl (1:ℝ)) h.covBy l.covBy j.covBy k.covBy hb)

end AlternatingHeight.Heat.Descend

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Descend
open Sweep Moves

section
/-! Neighbor comparison by raising extra descendants in a fixed order. -/

variable {n : ℕ} {W : ASM n} {S T : Finset Lattice} {x y : Board S W} {p q a : Lattice}

def shifted (f : Board S W → ℝ) (x : Board S W) (T : Finset Lattice) :=
  if h : ∃ y, Added x y T then f h.choose else 0

theorem Added.shift (h : Added x y T) (f : Board S W → ℝ) : shifted f x T = f y := by
  have he : ∃ z, Added x z T := ⟨y,h⟩
  rw [shifted,dite_eq_left he,he.choose_spec.unique h]

theorem Layer.boards (h : Layer x.val p q T) (hp : Good x p)
    (hq : q ∈ strict x.val p) (ht : tax p q = 1) :
    ∃ a b, Added x a (strict x.val q ∪ T) ∧ Added x b (insert q (strict x.val q ∪ T)) ∧
      Single a b q := by
  have hi := (strict_subset _ _) hq
  have hb := subset_box _ _ hi
  have hu := (h.subset hq).trans (strict_subset _ _)
  have hv := (subset_insert q _).trans hu
  have hc := h.closed ht
  have hd : Closed x.val (insert q (strict x.val q ∪ T)) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rw [← strict_insert _ hb]
      exact insert_subset_insert _ subset_union_left
    · exact (hc a ha).trans (subset_insert ..)
  obtain ⟨a,ha⟩ := add_exists hc (hv.trans hp.2.1) (hv.trans hp.2.2)
  obtain ⟨b,hb'⟩ := add_exists hd (hu.trans hp.2.1) (hu.trans hp.2.2)
  exact ⟨a,b,ha,hb',ha.single hb' (hp.2.2 hi) (h.avoid hb)⟩

variable (R : Rank (Board S W)) [Contact.Rates R] (f : Edge (Board S W) → ℝ)

def value (f : Edge (Board S W) → ℝ) (x : Board S W) (q : Lattice) (T : Finset Lattice) :=
  shifted (fun y => label f y q) x (strict x.val q ∪ T)

theorem value_eq {b : Board S W} (ha : Added x y (strict x.val q ∪ T))
    (h : Single y b q) : value f x q T = f (ticket h) := by
  unfold value
  rw [ha.shift]
  exact (mark_singleton (e := ticket h) h).label_eq f

theorem step (hp : Good x p) (hq : q ∈ strict x.val p) (ht : tax p q = 1)
    (ha : a ∈ extra x.val p q) :
    let T := earlier p (extra x.val p q) a
    |value f x q T - value f x q (insert a T)| ≤
      √(shifted (charge R f q) x (strict x.val q ∪ T)) := by
  intro T
  obtain ⟨u,v,hu,hv,i⟩ := (earlier_layer x.val p q a).boards hp hq ht
  obtain ⟨w,z,hw,hz,j⟩ := (next_layer ha).boards hp hq ht
  rw [value_eq f hu i,value_eq f hw j,hu.shift]
  have hs := hp.2.2 (strict_subset _ _ (mem_sdiff.mp ha).1)
  have hn : a ≠ q := by
    rintro rfl
    exact (mem_sdiff.mp ha).2 (self_mem _ (Moves.subset hs))
  have hn' : a ∉ strict x.val q ∪ T := by
    simp only [mem_union,T,earlier,mem_filter,lt_self_iff_false,and_false,or_false]
    exact fun h => (mem_sdiff.mp ha).2 (strict_subset _ _ h)
  rw [union_insert] at hw hz
  rw [insert_comm] at hz
  exact parallel R f i j (hu.single hw hs hn')
    (hv.single hz hs (by rw [mem_insert]; exact not_or.mpr ⟨hn,hn'⟩)) hn

theorem finish (hp : Good x p) (hq : q ∈ strict x.val p) (ht : tax p q = 1)
    (hd : UnitDir (q-p)) :
    |value f x q (extra x.val p q) - label f x p| ≤
      √(shifted (charge R f q) x ((strict x.val p).erase q)) +
      √(shifted (charge R f p) x (strict x.val p)) := by
  have hl : Layer x.val p q (extra x.val p q) := ⟨Subset.rfl,fun _ _ _ h _ => h⟩
  obtain ⟨a,b,ha,hb,i⟩ := hl.boards hp hq ht
  obtain ⟨e,he⟩ := hp.exists_mark
  rw [value_eq f ha i,he.label_eq]
  have hu : strict x.val q ∪ extra x.val p q = (strict x.val p).erase q := by
    ext z
    simp only [mem_union,extra,mem_sdiff,mem_erase,mem_strict (p := q)]
    have h₁ : z ∈ all x.val q → z ∈ strict x.val p := fun h => sub_strict hq h
    have h₂ : z = q → z ∈ all x.val q := by
      rintro rfl
      exact self_mem _ (subset_box _ _ (strict_subset _ _ hq))
    tauto
  rw [hu] at ha hb
  rw [insert_erase hq] at hb
  have heq := hb.unique he.1
  subst b
  rw [ha.shift,he.1.shift]
  exact turn R f i he.single hd

theorem walk (hp : Good x p) (hq : q ∈ strict x.val p) (ht : tax p q = 1)
    (hd : UnitDir (q-p)) :
    |label f x q - label f x p| ≤
      (∑ a ∈ extra x.val p q, √(shifted (charge R f q) x
        (strict x.val q ∪ earlier p (extra x.val p q) a))) +
      (√(shifted (charge R f q) x ((strict x.val p).erase q)) +
        √(shifted (charge R f p) x (strict x.val p))) := by
  have hu := (sub_strict hq).trans (strict_subset _ _)
  have hg : Good x q := ⟨subset_box _ _ (strict_subset _ _ hq),hu.trans hp.2.1,
    hu.trans hp.2.2⟩
  obtain ⟨e,he⟩ := hg.exists_mark
  have h₀ : value f x q ∅ = label f x q := by
    rw [value,union_empty,he.1.shift,he.label_eq]
    exact (mark_singleton he.single).label_eq _
  refine (abs_sub_le _ (value f x q (extra x.val p q)) _).trans
    (add_le_add ?_ (finish R f hp hq ht hd))
  rw [← h₀]
  exact telescope p _ (value f x q) _ (fun _ ha => step R f hp hq ht ha)
end

section
/-! Each partial rise is an injection once the two descendant sets
are specified. Sum the charges over initial boards before the path. -/

variable {n r : ℕ} {W : ASM n} {S T : Finset Lattice} {p q : Lattice}
    {s : Finset (Board S W)} {f : Board S W → ℝ}

theorem shifted_nonneg (hf : ∀ x, 0 ≤ f x) (x : Board S W) (T : Finset Lattice) :
    0 ≤ shifted f x T := by
  unfold shifted
  split
  · apply hf
  · exact le_rfl

theorem sum_shifted (hf : ∀ x, 0 ≤ f x) (s : Finset (Board S W)) (T : Finset Lattice) :
    ∑ x ∈ s, shifted f x T ≤ ∑ y, f y := by
  let t := s.filter fun x => ∃ y, Added x y T
  let φ (x : Board S W) : Board S W :=
    if h : ∃ y, Added x y T then h.choose else x
  have hφ (x) (hx : x ∈ t) : Added x (φ x) T := by
    have h := (mem_filter.mp hx).2
    rw [show φ x = h.choose by simp [φ,h]]
    exact h.choose_spec
  have h : ∑ x ∈ s, shifted f x T = ∑ x ∈ t, f (φ x) := by
    rw [← sum_subset (filter_subset _ _ : t ⊆ s) ?_]
    · exact sum_congr rfl fun x hx => (hφ x hx).shift f
    · intro x hx hn
      have he : ¬∃ y, Added x y T := fun hd => hn (mem_filter.mpr ⟨hx,hd⟩)
      simp [shifted,he]
  have hi : Set.InjOn φ t := by
    intro x hx y hy he
    exact (hφ x hx).inj (he.symm ▸ hφ y hy)
  rw [h,← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _

theorem sum_by_pair (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (hs : ∀ x ∈ s, all x.val p ⊆ Sweep.square p r ∧ all x.val q ⊆ Sweep.square q r)
    (hf : ∀ x, 0 ≤ f x) (φ : Finset Lattice → Finset Lattice → Finset Lattice) :
    ∑ x ∈ s, shifted f x (φ (all x.val p) (all x.val q)) ≤
      (2:ℝ)^(16*(r+1)) * ∑ y, f y := by
  let P (x : Board S W) := all x.val p
  let Q (x : Board S W) := all x.val q
  let D := s.image P ×ˢ s.image Q
  have hm : Set.MapsTo (fun x => (P x,Q x)) s D :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem P hx,mem_image_of_mem Q hx⟩
  have hD : #D ≤ 2^(16*(r+1)) := by
    rw [show 16*(r+1) = 8*(r+1) + 8*(r+1) by omega,pow_add,card_product]
    exact Nat.mul_le_mul (count hp s fun x hx => (hs x hx).1)
      (count hq s fun x hx => (hs x hx).2)
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b := ∑ _ ∈ D, ∑ y, f y)
  · refine sum_le_sum fun d _ => le_trans ?_
      (sum_shifted hf (s.filter (fun x => (P x,Q x) = d)) (φ d.1 d.2))
    refine sum_le_sum fun x hx => ?_
    rw [← (mem_filter.mp hx).2]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (sum_nonneg fun _ _ => hf _)

private theorem path_sum {X Y : Type} (s : Finset X) (u : Finset Y)
    (g : X → ℝ) (F : Y → X → ℝ) (A B : X → ℝ) {K : ℝ}
    (hg : ∀ x ∈ s, |g x| ≤ (∑ a ∈ u, √(F a x)) + (√(A x) + √(B x)))
    (hf : ∀ a x, 0 ≤ F a x) (ha : ∀ x, 0 ≤ A x) (hb : ∀ x, 0 ≤ B x)
    (hF : ∀ a ∈ u, ∑ x ∈ s, F a x ≤ K)
    (hA : ∑ x ∈ s, A x + ∑ x ∈ s, B x ≤ K) :
    ∑ x ∈ s, (g x)^2 ≤ (2*(#u:ℝ)^2+4)*K := by
  have he (x : X) (hx : x ∈ s) :
      (g x)^2 ≤ (2*(#u:ℝ)) * (∑ a ∈ u, F a x) + 4*(A x + B x) := by
    let M := ∑ a ∈ u, √(F a x)
    have hs : M^2 ≤ (#u:ℝ) * ∑ a ∈ u, F a x := by
      simpa only [M, one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
        Real.sq_sqrt (hf _ _)] using sum_mul_sq_le_sq_mul_sq u (fun _ => (1:ℝ))
          (fun a => √(F a x))
    have hm : (g x)^2 ≤ (M + (√(A x) + √(B x)))^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg x hx) 2
    linarith only [hm,hs,Real.sq_sqrt (ha x),Real.sq_sqrt (hb x),
      sq_nonneg (M-(√(A x) + √(B x))),sq_nonneg (√(A x)-√(B x))]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_comm]
  have h := sum_le_sum hF
  rw [sum_const,nsmul_eq_mul] at h
  exact (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left hA (by norm_num))).trans_eq (by ring)

variable (R : Rank (Board S W)) [Contact.Rates R] (u : Edge (Board S W) → ℝ)

def baseCharge (R : Rank (Board S W)) (u : Edge (Board S W) → ℝ) (p : Lattice) :=
  ∑ x, charge R u p x

def pathCost (r : ℕ) : ℝ := (2*((2*(r:ℝ)+1)^2)^2+4)*2^(16*(r+1))

set_option maxHeartbeats 300000 in
theorem walk_sum (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (ht : tax p q = 1) (hd : UnitDir (q-p))
    (hs : ∀ x ∈ s, all x.val p ⊆ Sweep.square p r ∧ all x.val q ⊆ Sweep.square q r)
    (hh : ∀ x ∈ s, Good x p ∧ q ∈ strict x.val p) :
    ∑ x ∈ s, (label u x q - label u x p)^2 ≤
      pathCost r * (baseCharge R u q + baseCharge R u p) := by
  let F (a : Lattice) (P Q : Finset Lattice) :=
    Q.erase q ∪ earlier p (P.erase p \ Q) a
  let load (z : Lattice) (φ : Finset Lattice → Finset Lattice → Finset Lattice)
      (x : Board S W) := shifted (charge R u z) x (φ (all x.val p) (all x.val q))
  have hload (z φ x) : 0 ≤ load z φ x := shifted_nonneg (charge_nonneg R u z) x _
  have hsum (z φ) : ∑ x ∈ s, load z φ x ≤ (2:ℝ)^(16*(r+1)) * baseCharge R u z :=
    sum_by_pair hp hq hs (charge_nonneg R u z) φ
  have hcard : (#(Sweep.square p r):ℝ) = (2*(r:ℝ)+1)^2 := by
    rw [Triangle.card_square]; push_cast; rfl
  have heq : pathCost r = (2*(#(Sweep.square p r):ℝ)^2+4)*2^(16*(r+1)) := by
    rw [hcard]; rfl
  rw [heq,mul_assoc]
  refine path_sum (K := (2:ℝ)^(16*(r+1)) * (baseCharge R u q + baseCharge R u p))
    s (Sweep.square p r) (fun x => label u x q - label u x p)
    (fun a => load q (F a)) (load q fun P _ => (P.erase p).erase q)
    (load p fun P _ => P.erase p) ?_ (fun a => hload q (F a)) (hload q (fun P _ => (P.erase p).erase q))
    (hload p (fun P _ => P.erase p)) ?_ ?_
  · intro x hx
    have he : extra x.val p q ⊆ Sweep.square p r :=
      Finset.sdiff_subset.trans ((strict_subset _ _).trans (hs x hx).1)
    have hw : |label u x q - label u x p| ≤
        (∑ a ∈ extra x.val p q, √(load q (F a) x)) +
          (√(load q (fun P _ => (P.erase p).erase q) x) +
            √(load p (fun P _ => P.erase p) x)) :=
      walk R u (hh x hx).1 (hh x hx).2 ht hd
    exact hw.trans
      (add_le_add (sum_le_sum_of_subset_of_nonneg (f := fun a => √(load q (F a) x)) he (fun _ _ _ => Real.sqrt_nonneg _)) le_rfl)
  · intro a _
    exact (hsum q (F a)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => charge_nonneg R u p _)) (by positivity))
  · rw [mul_add]
    exact add_le_add (hsum q (fun P _ => (P.erase p).erase q)) (hsum p (fun P _ => P.erase p))
end

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Total singleton charges and the cost on each scale. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Descend
open Moves Sweep

variable {n r : ℕ} {W : ASM n} {S : Finset Lattice} {p q : Lattice}
    {s : Finset (Board S W)} (R : Rank (Board S W)) (u : Edge (Board S W) → ℝ)

theorem base_nonneg (p : Lattice) : 0 ≤ baseCharge R u p :=
  sum_nonneg fun _ _ => charge_nonneg R u p _

theorem total_charge (hk : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e) (T : Finset Lattice) :
    ∑ p ∈ T, baseCharge R u p ≤ 2 * R.graph.form R.z R.coeff u := by
  let c (e : Edge (Board S W)) := ∑ g, R.graph.link R.z R.coeff e g * (u e-u g)^2
  have hc (e) : 0 ≤ c e :=
    sum_nonneg fun g _ => mul_nonneg (R.link_nonneg e g) (sq_nonneg _)
  have h (e : Edge (Board S W)) :
      (∑ p ∈ T, if Single e.lo e.hi p then c e else 0) ≤ c e := by
    by_cases hh : ∃ p ∈ T, Single e.lo e.hi p
    · obtain ⟨p,hp,h⟩ := hh
      rw [sum_eq_single_of_mem p hp,ite_eq_left h]
      intro q _ hq
      refine ite_eq_right fun h' => ?_
      have he := h'.change p (Moves.subset h.site)
      rw [ite_eq_right hq.symm] at he
      have := h.at_site
      omega
    · rw [sum_eq_zero (fun p hp => ite_eq_right (fun h => hh ⟨p,hp,h⟩))]
      exact hc e
  have hs (p : Lattice) :
      baseCharge R u p = ∑ e, if Single e.lo e.hi p then c e else 0 := by
    unfold baseCharge charge
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_eq_single e.lo]
    · simp [c]
    · intro x _ hx
      rw [ite_eq_right (fun h => hx h.1.symm)]
    · simp
  simp_rw [hs]
  rw [sum_comm, R.graph.form_dirichlet]
  have hk' : 0 ≤ ∑ e, R.graph.kappa R.z R.coeff e * u e ^ 2 :=
    sum_nonneg fun e _ => mul_nonneg (hk e) (sq_nonneg _)
  exact (sum_le_sum (fun e _ => h e)).trans
    (show ∑ e, c e ≤ 2 * ((∑ e, c e) / 2 + ∑ e, R.graph.kappa R.z R.coeff e * u e ^ 2)
      by linarith only [hk'])

variable [Contact.Rates R]

theorem neighbors_sum (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n) (hd : UnitDir (q-p))
    (hs : ∀ x ∈ s, all x.val p ⊆ Sweep.square p r ∧ all x.val q ⊆ Sweep.square q r)
    (hh : ∀ x ∈ s, Good x p ∧ Good x q) :
    ∑ x ∈ s, (label u x q - label u x p)^2 ≤
      2 * pathCost r * (baseCharge R u q + baseCharge R u p) := by
  have ht : tax p q = 1 := by
    simp only [tax,abs_eq_max_neg]
    rcases hd with hd|hd|hd|hd <;> simp only [ex,ey,Prod.ext_iff,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at hd <;> omega
  let P (x : Board S W) := q ∈ strict x.val p
  rw [← sum_filter_add_sum_filter_not s P,two_mul,add_mul]
  refine add_le_add (walk_sum R u hp hq ht hd (fun x hx => hs x (mem_filter.mp hx).1)
    (fun x hx => ⟨(hh x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)) ?_
  have ht' : tax q p = 1 := by simpa only [tax,abs_sub_comm q.1,abs_sub_comm q.2] using ht
  have hd' : UnitDir (p-q) := by simpa using hd.neg
  simp_rw [sub_sq_comm (label u _ q)]
  rw [add_comm (baseCharge _ _ q)]
  exact walk_sum R u hq hp ht' hd' (fun x hx => (hs x (mem_filter.mp hx).1).symm)
    (fun x hx => ⟨(hh x (mem_filter.mp hx).1).2,
      (adjacent x.val hp hq ht).resolve_left (mem_filter.mp hx).2⟩)

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Summing the path estimates with a local weight depending only on saturated runs. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Descend
open Moves Sweep

variable {n r D : ℕ} {W : ASM n} {S : Finset Lattice} {p q : Lattice} {M : ASM n}

def penalty (r : ℕ) : ℝ := (2:ℝ)^(24*r)

theorem penalty_pos (r : ℕ) : 0 < penalty r := by unfold penalty; positivity

theorem cost_decay (r : ℕ) :
    2 * pathCost r ≤ (2^24 * (1/2)^r) * penalty r := by
  have hs : 2*(r:ℝ)+1 ≤ 2*2^r := by
    have : r < (2:ℕ)^r := Nat.lt_two_pow_self
    have ht : (r:ℝ)+1 ≤ (2:ℝ)^r := by exact_mod_cast this
    linarith
  have hy : ((2*(r:ℝ)+1)^2)^2 ≤ ((2*2^r)^2)^2 := by gcongr
  have h₁ : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hh : 1 ≤ ((2:ℝ)^r)^4 := one_le_pow₀ h₁
  have h : 2*(2*((2*(r:ℝ)+1)^2)^2+4) ≤ 128*((2:ℝ)^r)^4 := by
    linarith only [hy,hh]
  rw [pathCost,← mul_assoc,penalty,one_div,inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (show (0:ℝ) ≤ 2^(16*(r+1)) by positivity)) (by positivity : (0:ℝ) ≤ 2^r)).trans
  rw [← pow_mul,show (128:ℝ) = 2^7 by norm_num,← pow_add,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def weight (D : ℕ) (M : ASM n) (p : Lattice) :=
  1 + ∑ i ∈ range D, if Edge.RawRun M p (i+1) then penalty (i+1) else 0

def costWeight (D : ℕ) (M : ASM n) (p q : Lattice) :=
  weight D M p + weight D M q

def FitsAt (M : ASM n) (p q : Lattice) (r : ℕ) : Prop :=
  all M p ⊆ Sweep.square p r ∧ all M q ⊆ Sweep.square q r

theorem weight_one (D : ℕ) (M : ASM n) (p : Lattice) : 1 ≤ weight D M p := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun i _ => by split; exact (penalty_pos _).le; exact le_rfl

theorem weight_pos (D : ℕ) (M : ASM n) (p q : Lattice) : 0 < costWeight D M p q :=
  add_pos (one_pos.trans_le (weight_one ..)) (one_pos.trans_le (weight_one ..))

theorem penalty_le (hp : p ∈ Moves.box n) (hr : r < D)
    (h : ¬ all M p ⊆ Sweep.square p r) : penalty (r+1) ≤ weight D M p := by
  let f (i : ℕ) := if Edge.RawRun M p (i+1) then penalty (i+1) else 0
  have hf (i : ℕ) (_ : i ∈ range D) : 0 ≤ f i := by
    unfold f
    split
    · exact (penalty_pos _).le
    · exact le_rfl
  have hh := single_le_sum hf (mem_range.mpr hr)
  have he : f r = penalty (r+1) := ite_eq_left (raw_run hp h (by omega) (by omega))
  exact he.ge.trans (hh.trans (le_add_of_nonneg_left zero_le_one))

theorem costWeight_le (hp : p ∈ Moves.box n) (hq : q ∈ Moves.box n)
    (hr : r ≤ D) (h : r = 0 ∨ ¬ FitsAt M p q (r-1)) :
    penalty r ≤ costWeight D M p q := by
  have ha := weight_one D M p
  have hb := weight_one D M q
  unfold costWeight
  rcases r with _|r
  · simp only [penalty,Nat.mul_zero,pow_zero]
    linarith
  have hi := not_and_or.mp (show ¬ FitsAt M p q r from h.resolve_left (by omega))
  rcases hi with h|h
  · exact (penalty_le hp hr h).trans (le_add_of_nonneg_right (by linarith))
  · exact (penalty_le hq hr h).trans (le_add_of_nonneg_left (by linarith))

variable (R : Rank (Board S W)) [Contact.Rates R] (u : Edge (Board S W) → ℝ)

def expense (u : Edge (Board S W) → ℝ) (p q : Lattice) (D : ℕ) (x : Board S W) : ℝ :=
  (label u x q - label u x p)^2 / costWeight D x.val p q

theorem expense_nonneg (p q : Lattice) (D : ℕ) (x : Board S W) :
    0 ≤ expense u p q D x := div_nonneg (sq_nonneg _) (weight_pos ..).le

variable (hp : Sweep.square p r ⊆ S) (hP : Sweep.square p r ⊆ sites n)
    (hq : Sweep.square q r ⊆ S) (hQ : Sweep.square q r ⊆ sites n)
    (hd : UnitDir (q-p))

include hp hP hq hQ hd

theorem shell {s : Finset (Board S W)}
    (hs : ∀ x ∈ s, FitsAt x.val p q r)
    (hh : ∀ x ∈ s, r = 0 ∨ ¬ FitsAt x.val p q (r-1)) (hr : r ≤ D) :
    ∑ x ∈ s, expense u p q D x ≤
      2^24 * (1/2)^r * (baseCharge R u q + baseCharge R u p) := by
  have ha := Moves.subset (hP (by simp [Sweep.mem_square] : p ∈ Sweep.square p r))
  have hb := Moves.subset (hQ (by simp [Sweep.mem_square] : q ∈ Sweep.square q r))
  apply le_of_mul_le_mul_left _ (penalty_pos r)
  rw [mul_sum]
  have hh' (x) (hx : x ∈ s) :
      penalty r * expense u p q D x ≤ (label u x q - label u x p)^2 := by
    rw [expense,← mul_div_assoc,div_le_iff₀ (weight_pos ..),mul_comm (penalty r)]
    exact mul_le_mul_of_nonneg_left (costWeight_le ha hb hr (hh x hx)) (sq_nonneg _)
  apply (sum_le_sum hh').trans
  apply (neighbors_sum R u ha hb hd hs (fun x hx =>
    ⟨⟨ha,(hs x hx).1.trans hp,(hs x hx).1.trans hP⟩,
      ⟨hb,(hs x hx).2.trans hq,(hs x hx).2.trans hQ⟩⟩)).trans
  exact (mul_le_mul_of_nonneg_right (cost_decay r)
    (add_nonneg (base_nonneg R u q) (base_nonneg R u p))).trans_eq (by ring)

theorem expense_sum {s : Finset (Board S W)} (hs : ∀ x ∈ s, FitsAt x.val p q r)
    (hr : r ≤ D) :
    ∑ x ∈ s, expense u p q D x ≤
      2^24 * (2 - (1/2)^r) * (baseCharge R u q + baseCharge R u p) := by
  induction r generalizing s with
  | zero =>
    simpa [show (2:ℝ)-1 = 1 by norm_num] using shell R u hp hP hq hQ hd hs (fun _ _ => Or.inl rfl) hr
  | succ r ih =>
    have sub (a : Lattice) : Sweep.square a r ⊆ Sweep.square a (r+1) := by
      intro z hz
      rw [Sweep.mem_square] at hz ⊢
      omega
    let P (x : Board S W) := FitsAt x.val p q r
    rw [← sum_filter_add_sum_filter_not s P]
    have hh := ih ((sub _).trans hp) ((sub _).trans hP) ((sub _).trans hq)
      ((sub _).trans hQ) (s := s.filter P) (fun x hx => (mem_filter.mp hx).2) (by omega)
    have hg := shell R u hp hP hq hQ hd (s := s.filter fun x => ¬ P x)
      (fun x hx => hs x (mem_filter.mp hx).1)
      (fun x hx => Or.inr (mem_filter.mp hx).2) hr
    exact (add_le_add hh hg).trans_eq (by rw [pow_succ]; ring)

theorem expense_total {B : ℝ} (hB : 0 ≤ B) (hb : ∀ e, |u e| ≤ B) :
    ∑ x, expense u p q (r+1) x ≤
      2^25 * (baseCharge R u q + baseCharge R u p) +
        Fintype.card (Board S W) * (4*B^2 / penalty (r+1)) := by
  let P (x : Board S W) := FitsAt x.val p q r
  rw [← sum_filter_add_sum_filter_not univ P]
  refine add_le_add ?_ ?_
  · apply (expense_sum R u hp hP hq hQ hd (fun x hx => (mem_filter.mp hx).2)
      (Nat.le_succ r)).trans
    exact mul_le_mul_of_nonneg_right (by linarith [(show 0 ≤ (1/2:ℝ)^r by positivity)])
      (add_nonneg (base_nonneg R u q) (base_nonneg R u p))
  have he (x : Board S W) (p : Lattice) : |label u x p| ≤ B := by
    unfold label
    split
    · exact hb _
    · exact (abs_zero.le.trans hB)
  have ha := Moves.subset (hP (by simp [Sweep.mem_square] : p ∈ Sweep.square p r))
  have hc := Moves.subset (hQ (by simp [Sweep.mem_square] : q ∈ Sweep.square q r))
  have hpay (x : Board S W) (h : ¬P x) : expense u p q (r+1) x ≤ 4*B^2 / penalty (r+1) := by
    unfold expense
    refine div_le_div₀ (by positivity) ?_ (penalty_pos _)
      (costWeight_le (r := r+1) (M := x.val) ha hc le_rfl (Or.inr h))
    have h₁ := (abs_sub _ _).trans (add_le_add (he x q) (he x p))
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    exact h₂.trans_eq (by ring)
  apply (sum_le_sum (fun x hx => hpay x (mem_filter.mp hx).2)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (div_nonneg (by positivity) (penalty_pos _).le)

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! Every fixed truncation of the descent weight is a local observable
on a normalized square tile. -/

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Descend
open Moves Embed SmoothGrid

variable {n k r : ℕ} {p q d : Lattice}

def center (r : ℕ) : Lattice := (r,r)

def rawHeight (T : Tile (2*r)) (a : Lattice) := 2*T.valAt a - a.1 - a.2

def runTile (T : Tile (2*r)) (k : ℕ) : Prop :=
  ∃ q d, UnitDir d ∧ center r ∈ segment q d k ∧
    ∀ i < k, rawHeight T (q + i • d) = rawHeight T q + i

private theorem in_tile (hd : UnitDir d) (hp : center r ∈ segment q d k) (hk : k ≤ r)
    {i : ℕ} (hi : i < k) : q + i • d ∈ Moves.box (2*r) := by
  obtain ⟨j,hj,hq⟩ := mem_segment.mp hp
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp [center,ex,ey,Prod.ext_iff,Moves.in_box] at hq ⊢ <;> omega

private theorem runs_iff (a : Lattice) (M : ASM n) (hk : k ≤ r) :
    Edge.RawRun M (a+center r) k ↔ runTile (Embed.restrict (2*r) a M) k := by
  let T := Embed.restrict (2*r) a M
  have ht (q) (hq : q ∈ Moves.box (2*r)) :
      signed M (a+q) = rawHeight T q + signed M a := by
    simp only [T,signed,rawHeight,restrict_read _ _ hq,Prod.fst_add,Prod.snd_add]
    ring
  have h (q d : Lattice) (hd : UnitDir d) (hp : center r ∈ segment q d k) (i) (hi : i < k) :
      signed M (a+q+i • d) = signed M (a+q) + i ↔
        rawHeight T (q+i • d) = rawHeight T q + i := by
    have hq : q ∈ Moves.box (2*r) := by simpa using in_tile hd hp hk (show 0 < k by omega)
    rw [add_assoc,ht _ (in_tile hd hp hk hi),ht q hq]
    omega
  have he (q d : Lattice) : a+center r ∈ segment (a+q) d k ↔ center r ∈ segment q d k := by
    simp only [mem_segment,add_assoc,add_right_inj]
  constructor
  · rintro ⟨q,d,hd,hp,hs⟩
    obtain ⟨q,rfl⟩ := (Equiv.addLeft a).surjective q
    change a+center r ∈ segment (a+q) d k at hp
    exact ⟨q,d,hd,(he q d).mp hp,fun i hi => (h q d hd ((he q d).mp hp) i hi).mp (hs i hi)⟩
  rintro ⟨q,d,hd,hp,hs⟩
  exact ⟨a+q,d,hd,(he q d).mpr hp,fun i hi => (h q d hd hp i hi).mpr (hs i hi)⟩

def weightTile (r : ℕ) (T : Tile (2*r)) :=
  1 + ∑ i ∈ range r, if runTile T (i+1) then penalty (i+1) else 0

def weightAverage (r : ℕ) (d : Lattice) (g : Plane → ℝ) (M : ASM n) :=
  (∑ p ∈ sites n, g (meshPoint n p) * weight r M (p+d))/(n:ℝ)^2

theorem weight_read (r : ℕ) (M : ASM n) (p d : Lattice) :
    weight r M (p+d) = weightTile r (Embed.restrict (2*r) (p-(center r-d)) M) := by
  unfold weight weightTile
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := runs_iff (p-(center r-d)) M (show i+1 ≤ r from mem_range.mp hi)
  rw [show p-(center r-d)+center r = p+d by abel] at h
  simp only [h]

def weightLimit (g : Plane → ℝ) (r : ℕ) := ∫ z, g z * spatialLimit (weightTile r) z

theorem weight_fixed {g : Plane → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hd : tsupport g ⊆ liquid) (r : ℕ) (d : Lattice) (W : ∀ n, ASM n) :
    Tendsto (fun n => 𝔼 x : Board (sites n) (W n),
      |weightAverage r d g x.val - weightLimit g r|) atTop (𝓝 0) := by
  simpa only [weightAverage,weight_read,weightedLocal,weightLimit] using
    weightedLocal_board (weightTile r) (center r-d) hg hc hd W

end AlternatingHeight.Heat.Descend

end

noncomputable section
/-! A normalized local average of enabled singleton labels. The lower
threshold in the denominator makes the average stable on sparse cells. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend
variable {n A : ℕ} {W : ASM n} {S T : Finset Lattice} {p : Lattice}
  {x y : Board S W} {e : Edge (Board S W)} {q : Edge (Board S W) → ℝ}
  {B a : ℝ} {t : Lattice → ℝ}
  {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ} {w m : ι → ℝ} {α D : ℝ}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)
local notation "R" => Board.rank S W

def seed (t : Lattice → ℝ) (x : Board S W) (p : Lattice) : ℝ :=
  if p ∈ pits x.val then t p else 0

def hits (T : Finset Lattice) (t : Lattice → ℝ) (x : Board S W) : ℝ :=
  ∑ p ∈ T, seed t x p

def mean (T : Finset Lattice) (t : Lattice → ℝ) (a : ℝ)
    (q : Edge (Board S W) → ℝ) (x : Board S W) : ℝ :=
  (∑ p ∈ T, seed t x p * label q x p) / max a (hits T t x)

def J (I : Finset ι) (T : Finset Lattice) (θ : ι → Lattice → ℝ) (m : ι → ℝ)
    (α : ℝ) (q : Edge (Board S W) → ℝ) (w : ι → ℝ) (x : Board S W) : ℝ :=
  ∑ i ∈ I, w i * m i * mean T (θ i) (α*(n:ℝ)^2*m i) q x

theorem seed_nonneg (ht : 0 ≤ t p) (x : V) : 0 ≤ seed t x p := by
  unfold seed
  split <;> simp [ht]

theorem seed_le (ht : 0 ≤ t p) (x : V) : seed t x p ≤ t p := by
  unfold seed
  split <;> simp [ht]

theorem label_bound (hq : ∀ e, |q e| ≤ B) (hB : 0 ≤ B) (x : V) (p : Lattice) :
    |label q x p| ≤ B := by
  unfold label
  split
  · apply hq
  · simpa using hB

theorem mean_eq (ha : 0 < a) (q : E → ℝ) (x : V) :
    max a (hits T t x) * mean T t a q x = ∑ p ∈ T, seed t x p * label q x p := by
  unfold mean
  exact mul_div_cancel₀ _ (ne_of_gt (ha.trans_le (le_max_left _ _)))

theorem mean_bound (hq : ∀ e, |q e| ≤ B) (hB : 0 ≤ B)
    (ht : ∀ p ∈ T, 0 ≤ t p) (ha : 0 < a) (x : V) :
    |mean T t a q x| ≤ B := by
  have h : 0 < max a (hits T t x) := ha.trans_le (le_max_left _ _)
  rw [mean, abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm B]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))
  unfold hits
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [abs_mul, abs_of_nonneg (seed_nonneg (ht p hp) x)]
  exact mul_le_mul_of_nonneg_left (label_bound hq hB x p) (seed_nonneg (ht p hp) x)

def bad (T : Finset Lattice) (t : Lattice → ℝ) (a B : ℝ) (x : V) : ℝ :=
  if hits T t x < a then B else 0

def err (T : Finset Lattice) (t : Lattice → ℝ) (a : ℝ) (q : E → ℝ)
    (B : ℝ) (x : V) (p : Lattice) : ℝ :=
  |label q x p - mean T t a q x| + bad T t a B x

def errSq (T : Finset Lattice) (t : Lattice → ℝ) (a : ℝ) (q : E → ℝ)
    (B : ℝ) (x : V) (p : Lattice) : ℝ :=
  (label q x p - mean T t a q x)^2 + if hits T t x < a then B^2 else 0

theorem bad_nonneg (hB : 0 ≤ B) (x : V) : 0 ≤ bad T t a B x := by
  unfold bad
  split <;> simp [hB]

theorem errSq_nonneg (x : V) (p : Lattice) : 0 ≤ errSq T t a q B x p := by
  unfold errSq
  split <;> positivity

theorem err_sq (x : V) (p : Lattice) : err T t a q B x p ^ 2 ≤ 2 * errSq T t a q B x p := by
  unfold err errSq bad
  split
  · nlinarith only [sq_abs (label q x p - mean T t a q x),
      sq_nonneg (|label q x p - mean T t a q x| - B)]
  · simp only [add_zero, sq_abs]
    linarith [sq_nonneg (label q x p - mean T t a q x)]

end AlternatingHeight.Heat.SpatialBoard
