module

public import ASMCLT.Heat.ConcentratePath

@[expose] public section

noncomputable section
/-! A crossing forces a local defect in the commutation of maximum and the
singleton rise clock, unless the reference perimeter supplies a low cone. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sweep

open Moves Contour

variable {m n R r : ℕ} {c a b p q d : Lattice} {S T : Finset Lattice} {k : ℤ}

theorem tax_comm (p q : Lattice) : tax p q = tax q p := by
  unfold tax
  rw [abs_sub_comm p.1,abs_sub_comm p.2]

theorem tax_triangle (p q z : Lattice) : tax p z ≤ tax p q + tax q z := by
  unfold tax
  linarith only [abs_sub_le p.1 q.1 z.1,abs_sub_le p.2 q.2 z.2]

theorem tax_center (hp : p ∈ square c r) : tax p c ≤ 2*r := by
  rw [mem_square] at hp
  unfold tax
  omega

theorem sub_square (hr : r ≤ R) : square c r ⊆ square c R := by
  intro p hp
  rw [mem_square] at hp ⊢
  omega

private def travel (x y t : ℤ) := if x ≤ y then x+t else x-t

private theorem travel_spec {x y t z : ℤ} (ht : 0 ≤ t) (hu : t ≤ |x-y|)
    (hx : |x-z| ≤ r) (hy : |y-z| ≤ r) :
    |travel x y t-x| = t ∧ |travel x y t-y| = |x-y|-t ∧ |travel x y t-z| ≤ r := by
  simp only [travel, abs_eq_max_neg] at *
  split <;> omega

theorem geodesic (ha : a ∈ square c r) (hb : b ∈ square c r)
    {t : ℤ} (ht : 0 ≤ t) (hu : t ≤ tax a b) :
    ∃ z ∈ square c r, tax z a = t ∧ tax z b = tax a b - t := by
  let i := min t |a.1-b.1|
  have hi : 0 ≤ i := le_min ht (abs_nonneg _)
  rw [mem_square] at ha hb
  obtain ⟨h₁,h₂,h₃⟩ := travel_spec hi (min_le_right _ _) ha.1 hb.1
  have hj : t-i ≤ |a.2-b.2| := by unfold i; unfold tax at hu; have := abs_nonneg (a.2-b.2); omega
  obtain ⟨h₄,h₅,h₆⟩ := travel_spec (t := t-i) (sub_nonneg.mpr (min_le_left ..)) hj ha.2 hb.2
  refine ⟨(travel a.1 b.1 i, travel a.2 b.2 (t-i)), mem_square.mpr ⟨h₃,h₆⟩, ?_, ?_⟩ <;>
    simp only [tax] <;> omega

theorem meeting (H : ASM m) (J : ASM n) (ha : a ∈ square c r) (hb : b ∈ square c r)
    (hx : table H a < table J a + k) (hy : table J b + k < table H b) :
    ∃ z ∈ square c r, signed H a + tax z a = signed J b + 2*k + tax z b := by
  let t := (tax a b + signed J b + 2*k - signed H a) / 2
  have h₁ := lipschitz J a b
  have h₂ := lipschitz H b a
  rw [tax_comm b] at h₂
  have ht : 0 ≤ t ∧ t ≤ tax a b := by
    unfold t
    unfold signed at *
    omega
  obtain ⟨z,hz,hza,hzb⟩ := geodesic ha hb ht.1 ht.2
  refine ⟨z,hz,?_⟩
  rw [hza,hzb]
  simp only [t,tax,signed,abs_eq_max_neg]
  omega

def both (S T : Finset Lattice) (p : Lattice) (x : ASM m × ASM n) :=
  (act S p x.1,act T p x.2)

def top (k : ℤ) (x : ASM m × ASM n) (p : Lattice) :=
  max (signed x.1 p) (signed x.2 p + 2*k)

/-- At a tie, the maximum has a pit but neither constituent does. -/
def Bad (k : ℤ) (x : ASM m × ASM n) (p : Lattice) : Prop :=
  table x.1 p = table x.2 p + k ∧ p ∉ pits x.1 ∧ p ∉ pits x.2 ∧
  ∀ d, UnitDir d → top k x p < top k x (p+d)

theorem top_lipschitz (k : ℤ) (x : ASM m × ASM n) (p q : Lattice) :
    top k x p ≤ top k x q + tax p q := by
  have := lipschitz x.1 p q
  have := lipschitz x.2 p q
  unfold top
  omega

theorem top_mono (k : ℤ) (S T : Finset Lattice) (p : Lattice) (x : ASM m × ASM n)
    (h : q ∈ Moves.box m) (g : q ∈ Moves.box n) :
    top k x q ≤ top k (both S T p x) q :=
  max_le_max (act_mono S p x.1 h) (add_le_add_left (act_mono T p x.2 g) _)

theorem top_fixed (k : ℤ) (S T : Finset Lattice) (p : Lattice) (x : ASM m × ASM n)
    (h : q ∈ Moves.box m) (g : q ∈ Moves.box n) (he : q ≠ p) :
    top k (both S T p x) q = top k x q := by
  simp only [top, both, act_fixed _ _ _ h he, act_fixed _ _ _ g he]

theorem top_origin (x : ASM m × ASM n) (hp : p ∈ sites m) (hq : p ∈ sites n)
    (hs : p ∈ S) (ht : p ∈ T) (hn : ¬Bad k x p) :
    ∃ d, UnitDir d ∧ top k x (p+d) + 1 ≤ top k (both S T p x) p := by
  by_contra! he
  have hm := top_mono k S T p x (Moves.subset hp) (Moves.subset hq)
  obtain ⟨u,hu,hu'⟩ := act_origin x.1 hp hs
  obtain ⟨v,hv,hv'⟩ := act_origin x.2 hq ht
  have hu₀ := he u hu
  have hv₀ := he v hv
  have hur := (abs_le.mp (signed_step x.2 p hu).le).2
  have hvr := (abs_le.mp (signed_step x.1 p hv).le).2
  simp only [top,both] at hu₀ hv₀ hm
  have htie : table x.1 p = table x.2 p + k := by
    unfold signed at hu₀ hv₀ hur hvr hm hu' hv'
    omega
  have ht' : signed x.1 p = signed x.2 p + 2*k := by unfold signed; omega
  apply hn
  refine ⟨htie,fun h => ?_,fun h => ?_,fun d hd => ?_⟩
  · have := act_pit x.1 hs h
    omega
  · have := act_pit x.2 ht h
    omega
  · have h := he d hd
    have ha := abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp (signed_step x.1 p hd)
    have hb := abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp (signed_step x.2 p hd)
    simp only [top,both] at h ⊢
    omega

theorem Inside.site (h : Inside c R p) (hb : square c R ⊆ Moves.box n) : p ∈ sites n := by
  have h₁ := in_box.mp (hb (h.step (d := ex) (.inl rfl)))
  have h₂ := in_box.mp (hb (h.step (d := ey) (.inr (.inl rfl))))
  have h₃ := in_box.mp (hb (h.step (d := -ex) (.inr (.inr (.inl rfl)))))
  have h₄ := in_box.mp (hb (h.step (d := -ey) (.inr (.inr (.inr rfl)))))
  simp only [ex,ey,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at h₁ h₂ h₃ h₄
  exact interior.mpr (by omega)

theorem run_both (S T : Finset Lattice) (w : List Lattice) (H : ASM m) (J : ASM n) :
    run (both S T) w (H,J) = (run (act S) w H, run (act T) w J) := by
  induction w generalizing H J with
  | nil => rfl
  | cons p w ih => exact ih _ _

/-- A defect witnesses a strict failure of commutation for any local realization
of the maximum, even after an arbitrary change of the height origin. -/
theorem Bad.noncommute {H : ASM m} {J : ASM n} (h : Bad k (H,J) p)
    {l : ℕ} {A : ASM l} {U : Finset Lattice} {s : ℤ} (hp : p ∈ sites l) (hu : p ∈ U)
    (ha : table A p + s = max (table H p) (table J p + k))
    (hh : ∀ d, UnitDir d → table A (p+d) + s = max (table H (p+d)) (table J (p+d) + k))
    (S T : Finset Lattice) :
    max (table (act S p H) p) (table (act T p J) p + k) <
      table (act U p A) p + s := by
  obtain ⟨_,hm,hn,hx⟩ := h
  change p ∉ pits H at hm
  change p ∉ pits J at hn
  have hp' : p ∈ pits A := by
    apply pit_of_low A hp
    intro d hd
    have ht := hh d hd
    have hv := hx d hd
    simp only [top,signed] at hv ⊢
    omega
  have h₁ : act S p H = H := by
    rw [act, upClock_eq_self]
    exact fun h => hm (upReady_one.mp h).2
  have h₂ : act T p J = J := by
    rw [act, upClock_eq_self]
    exact fun h => hn (upReady_one.mp h).2
  rw [h₁,h₂]
  have ht := act_pit A hu hp'
  unfold signed at ht
  omega

/-- Only the reference surface enters the exceptional event. -/
def Low (J : ASM n) (c : Lattice) (R r : ℕ) : Prop :=
  ∃ q ∈ square c R, ¬Inside c R q ∧ signed J q + tax q c ≤ signed J c + 8*r

def Defect (S T : Finset Lattice) (c : Lattice) (R : ℕ) (a b : Lattice)
    (k : ℤ) (H : ASM m) (J : ASM n) : Prop :=
  ∃ v p t, word c R a b = v ++ p :: t ∧ Bad k (run (act S) v H, run (act T) v J) p

theorem crossing (H : ASM m) (J : ASM n)
    (hm : square c R ⊆ Moves.box m) (hn : square c R ⊆ Moves.box n)
    (hf : ∀ p, Inside c R p → p ∈ S ∧ p ∈ T)
    (hr : r ≤ R) (ha : a ∈ square c r) (hb : b ∈ square c r)
    (hx : table H a < table J a + k) (hy : table J b + k < table H b) :
    Low J c R r ∨ Defect S T c R a b k H J := by
  apply or_iff_not_imp_right.mpr
  intro hd
  obtain ⟨z,hz,he⟩ := meeting H J ha hb hx hy
  have hu : Clear (both S T) (Bad k) (word c R a b) (H,J) := by
    intro v p t h
    rw [run_both]
    exact fun h' => hd ⟨v,p,t,h,h'⟩
  have ha' := sub_square hr ha
  have hb' := sub_square hr hb
  obtain ⟨q,hq,hpin,hq'⟩ :=
    cone (both S T) (top k) (Bad k)
      (fun p x _ h => top_mono k S T p x (hm h) (hn h))
      (fun p x _ h => top_fixed k S T p x (hm h) (hn h))
      (fun x p h => top_origin x (h.1.site hm) (h.1.site hn) (hf p h.1).1 (hf p h.1).2)
      (top_lipschitz k) ha' (H,J) hu (sub_square hr hz)
  rw [run_both] at hq'
  have hh := lipschitz (sweep S c R a b H) z a
  have hj := lipschitz (sweep T c R a b J) z b
  rw [sweep_fixed S H (hm ha') (fun h => h.2.1 rfl)] at hh
  rw [sweep_fixed T J (hn hb') (fun h => h.2.2 rfl)] at hj
  have hcone : top k (H,J) q + tax z q ≤ signed J b + 2*k + tax z b := by
    rw [← hq']
    change max (signed (sweep S c R a b H) z) (signed (sweep T c R a b J) z + 2*k) ≤ _
    omega
  simp only [top] at hcone
  refine ⟨q,hq,?_,?_⟩
  · intro hi
    apply hpin
    refine ⟨hi,?_,?_⟩
    · rintro rfl
      have h : signed H q < signed J q + 2*k := by unfold signed; omega
      omega
    · rintro rfl
      have h : signed J q + 2*k < signed H q := by unfold signed; omega
      omega
  · have h₁ := tax_triangle q z c
    rw [tax_comm q z] at h₁
    have := tax_center hz
    have := tax_center hb
    have := diam hz hb
    have := lipschitz J b c
    omega

theorem word_translate (c : Lattice) (R : ℕ) (a b : Lattice) :
    word c R (c+a) (c+b) = (word 0 R a b).map (c + ·) := by
  have h (w : List Lattice) (i : ℕ) :
      repeatPass (w.map (c + ·)) i = (repeatPass w i).map (c + ·) := by
    induction i <;> simp [repeatPass, *]
  simp [word, pass, h]

/-- Prefixes in the preimage argument range over a single fixed word of offsets. -/
theorem Defect.offsets {H : ASM m} {J : ASM n}
    (h : Defect S T c R (c+a) (c+b) k H J) :
    ∃ v p t, word 0 R a b = v ++ p :: t ∧
      Bad k (run (act S) (v.map (c + ·)) H,run (act T) (v.map (c + ·)) J) (c+p) := by
  obtain ⟨u,q,w,hu,hb⟩ := h
  rw [word_translate] at hu
  obtain ⟨v,z,hz,rfl,he⟩ := List.map_eq_append_iff.mp hu
  obtain ⟨p,t,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp he
  exact ⟨v,p,t,hz,hb⟩

theorem oscillation (H : ASM m) (J : ASM n) {D : ℤ}
    (hm : square c R ⊆ Moves.box m) (hn : square c R ⊆ Moves.box n)
    (hf : ∀ p, Inside c R p → p ∈ S ∧ p ∈ T) (hr : r ≤ R)
    (hl : ¬Low J c R r)
    (hc : ∀ p ∈ square c r, |table H p - table J p| ≤ D)
    (hd : ∀ a ∈ square c r, ∀ b ∈ square c r, ∀ k : ℤ, |k| ≤ D →
      ¬Defect S T c R a b k H J)
    (ha : a ∈ square c r) (hb : b ∈ square c r) :
    |(table H a - table J a) - (table H b - table J b)| ≤ 1 := by
  have h (p : Lattice) (hp : p ∈ square c r) (q : Lattice) (hq : q ∈ square c r) :
      table H q - table J q ≤ table H p - table J p + 1 := by
    by_contra! he
    let k := table H p - table J p + 1
    have hk : |k| ≤ D := by
      rw [abs_le]
      have := abs_le.mp (hc p hp)
      have := abs_le.mp (hc q hq)
      unfold k
      omega
    exact (crossing H J hm hn hf hr hp hq (by unfold k; omega) (by unfold k; omega)).elim
      hl (hd p hp q hq k hk)
  have := h a ha b hb
  have := h b hb a ha
  rw [abs_le]
  omega

end AlternatingHeight.Heat.Sweep

end

noncomputable section
/-! Displacement and maximal inequalities with no restriction on the pins. -/

open ASM.Paper.Surface Finset Real
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Board

open Moves Contour Sweep
variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {p q : Lattice} {t D : ℝ}

theorem mg_abs (S : Finset Lattice) (W : ASM n) (p q : Lattice)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (𝔼 x : Board S W, exp (t * |centered p q x|)) ≤ 2 * exp ((tax p q:ℝ)*t^2) := by
  have h (x : Board S W) :
      exp (t * |centered p q x|) ≤ exp (t * centered p q x) + exp (t * centered q p x) := by
    rcases le_total 0 (centered p q x) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h,← centered_swap]
    exact le_add_of_nonneg_left (exp_pos _).le
  refine (expect_le_expect (fun x _ => h x)).trans ?_
  rw [expect_add_distrib,two_mul]
  have e := mg_path S W q p ht ht'
  rw [tax_comm] at e
  exact add_le_add (mg_path S W p q ht ht') e

theorem deviation (S : Finset Lattice) (W : ASM n) (p q : Lattice) (b : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (𝔼 x : Board S W, if b ≤ |centered p q x| then (1:ℝ) else 0) ≤
      2 * exp ((tax p q:ℝ)*t^2 - t*b) := by
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),expect_mul]
  refine le_trans (expect_le_expect fun x _ => ?_) (mg_abs S W p q ht ht')
  split
  · next h => rw [one_mul]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
  rw [zero_mul]
  exact (exp_pos _).le

private theorem exp_mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    exp (𝔼 x, f x) ≤ 𝔼 x, exp (f x) := by
  let m := 𝔼 x, f x
  have h (x : α) : (f x - m + 1) * exp m ≤ exp (f x) := by
    rw [←le_div_iff₀ (exp_pos m),← exp_sub]
    exact add_one_le_exp _
  have he := expect_le_expect (s := univ) (fun x _ => h x)
  rw [←expect_mul,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    Fintype.expect_const,sub_self,zero_add,one_mul] at he
  exact he

theorem max_deviation (S : Finset Lattice) (W : ASM n) (p : Lattice) {U : Finset Lattice}
    (hu : U.Nonempty) (hd : ∀ q ∈ U, (tax p q:ℝ) ≤ D) (ht : 0 < t) (ht' : t ≤ 1) :
    (𝔼 x : Board S W, U.sup' hu (fun q => |centered p q x|)) ≤
      D * t + log (2 * #U) / t := by
  let A (x : Board S W) := U.sup' hu (fun q => |centered p q x|)
  have h (x : Board S W) : exp (t * A x) ≤ ∑ q ∈ U, exp (t * |centered p q x|) := by
    obtain ⟨q,hq,e⟩ := exists_mem_eq_sup' hu (fun q => |centered p q x|)
    unfold A
    rw [e]
    exact single_le_sum (f := fun r => exp (t * |centered p r x|)) (fun _ _ => (exp_pos _).le) hq
  have h₁ := (exp_mean _).trans (expect_le_expect (fun x _ => h x))
  rw [←mul_expect,expect_sum_comm] at h₁
  have h₂ := h₁.trans (sum_le_sum (s := U) (fun q hq => (mg_abs S W p q ht.le ht').trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hd q hq)
      (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))))
  have hp : (0:ℝ) < #U := by exact_mod_cast card_pos.mpr hu
  rw [sum_const,nsmul_eq_mul,←mul_assoc,mul_comm _ (2:ℝ),
    ←exp_log (show 0 < 2 * (#U:ℝ) by positivity),←exp_add,exp_le_exp] at h₂
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  unfold A at h₂
  linarith only [h₂]

end AlternatingHeight.Heat.Board
