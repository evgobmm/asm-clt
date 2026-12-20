module

public import ASMCLT.Packing

@[expose] public section

noncomputable section
/-! Recover the cost of a single layer from a packing of many layers.
The error in the exponent is twice the relative loss in the packing. -/

open Real Finset
open scoped Classical

namespace AlternatingHeight.Stack

variable {P : Pins} {A B k m j : ℕ} {p q : ℝ}

theorem positive (hA : k ≤ A) (hB : k ≤ B) (hp : ∀ i j, P i j → k ≤ i ∧ k ≤ j) :
    0 < count P A B k := by
  unfold count
  rw [Nat.cast_pos,card_pos]
  refine ⟨fun i j => min (min i j) k,mem.mpr ?_⟩
  constructor
  · intro i j u v
    dsimp only
    omega
  · intros; exact le_rfl
  · intros; omega
  · intro i j h
    exact min_eq_right (le_min (hp i j h).1 (hp i j h).2)

theorem start (P : Pins) (A B : ℕ) : count P A B 0 = 1 := by
  have he : space P A B 0 = {0} := by
    ext x
    rw [mem,mem_singleton]
    refine ⟨fun h => ?_,?_⟩
    · funext i j
      exact Nat.eq_zero_of_le_zero ((h.bound i j).trans (min_le_right ..))
    · rintro rfl
      constructor <;> simp [Legal]
  simp [count,he]

theorem marginal (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hpos : ∀ i ≤ 2*(k+1), 0 < count P A B i)
    {c : ℝ} (hc : exp (c*(2*((k:ℝ)+1))) ≤ count P A B (2*(k+1))) :
    exp (2*c - cost p A B) * count P A B k ≤ count P A B (k+1) := by
  let F i := log (count P A B i)
  have hu (i : ℕ) (hi : i ≤ k+1) : F i ≤ i * cost p A B := by
    induction i with
    | zero => simp [F,start]
    | succ i ih =>
      have h := log_le_log (hpos _ (by omega : i+1 ≤ _)) (count_step hp)
      rw [log_mul (hpos i (by omega)).ne' (exp_pos _).ne',log_exp] at h
      push_cast
      unfold F at *
      linarith only [h,ih (by omega)]
  have hl (i : ℕ) (hi : i ≤ k+1) :
      F (k+1+i) ≤ F (k+1) + i * (F (k+1)-F k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := log_le_log (mul_pos (hpos k (by omega))
        (hpos (k+1+i+1) (by omega))) (concave (by omega))
      rw [log_mul (hpos _ (by omega)).ne' (hpos _ (by omega)).ne',
        log_mul (hpos _ (by omega)).ne' (hpos _ (by omega)).ne'] at h
      push_cast
      unfold F at *
      rw [←Nat.add_assoc]
      linarith only [h,ih (by omega)]
  rw [←log_le_log_iff (mul_pos (exp_pos _) (hpos _ (by omega))) (hpos _ (by omega)),
    log_mul (exp_pos _).ne' (hpos _ (by omega)).ne',log_exp]
  have h := log_le_log (exp_pos _) hc
  rw [log_exp,two_mul (k+1)] at h
  have hu' := hu (k+1) le_rfl
  have hl' := hl (k+1) le_rfl
  push_cast at hu' hl'
  unfold F at hu' hl'
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  linarith only [h,hu',hl']

theorem layer_bound {a b L : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : a*(L+3*(2*(k+1))) ≤ A) (hB : b*(L+3*(2*(k+1))) ≤ B)
    (ht : ∀ i j, P i j → 2*(k+1) ≤ i ∧ 2*(k+1) ≤ j ∧
      L+3*(2*(k+1)) ≤ diag a b i j)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ico p 1)
    (hm : m ≤ A) (hj : j < B) :
    ((hit P A B (k+1) m j).card : ℝ) ≤
      (j+1) * exp (2 * (cost p A B - L * log ((a+b).choose a)) -
        gain p q m (B-j)) * count P A B (k+1) := by
  have hl := packed ha hb hA hB ht
  have hc : 0 < ((a+b).choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let c := L * log ((a+b).choose a)
  have hpos (i : ℕ) (hi : i ≤ 2*(k+1)) : 0 < count P A B i := by
    have := Nat.mul_le_mul_right (L+3*(2*(k+1))) ha
    have := Nat.mul_le_mul_right (L+3*(2*(k+1))) hb
    exact positive (by omega) (by omega)
      (fun x y h => ⟨hi.trans (ht x y h).1,hi.trans (ht x y h).2.1⟩)
  have h := marginal hp hpos (c := c) (by
    refine le_trans (le_of_eq ?_) hl
    rw [←exp_log (pow_pos hc _),log_pow]
    unfold c
    push_cast
    congr 1
    ring)
  apply (short_path hp hq hm hj).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [←mul_assoc,←mul_assoc,mul_assoc _ (exp _) (exp _),←exp_add]
  unfold c
  rw [show 2*(cost p A B - L * log ((a+b).choose a)) - gain p q m (B-j) +
    (2*(L*log ((a+b).choose a)) - cost p A B) = cost p A B - gain p q m (B-j) by ring]
  ring

end AlternatingHeight.Stack

end

noncomputable section
/-! A comparison without conditioning on a particular outer trace.
At a pinned site the upper comparison surface is put above every board. -/

open scoped Classical

namespace AlternatingHeight.Stack

variable {P : Pins} {A B k R : ℕ} {x y : Board}

theorem legal_of_steps (f : Board)
    (h : ∀ i j, f i j ≤ f (i+1) j ∧ f (i+1) j ≤ f i j + 1 ∧
      f i j ≤ f i (j+1) ∧ f i (j+1) ≤ f i j + 1) : Legal f := by
  have aux (g : ℕ → ℕ) (he : ∀ i, g i ≤ g (i+1) ∧ g (i+1) ≤ g i + 1)
      (i p : ℕ) : g i ≤ g p + (i-p) := by
    rcases le_total i p with hp|hp
    · exact (monotone_nat_of_le_succ (fun i => (he i).1) hp).trans (Nat.le_add_right ..)
    induction i, hp using Nat.le_induction with
    | base => omega
    | succ i h ih => have := (he i).2; omega
  intro i j p q
  have h₁ := aux (fun t => f t j) (fun t => ⟨(h t j).1,(h t j).2.1⟩) i p
  have h₂ := aux (fun t => f p t) (fun t => (h p t).2.2) j q
  omega

def Safeguard (P : Pins) (k : ℕ) (x : Board) :=
  ∀ i j, k < x i j → P i j ∧ P (i-1) j ∧ P i (j-1)

def raise (P : Pins) (y : Board) (i j : ℕ) := if P i j then i+j else y i j

theorem raise_inj {z : Board} (hy : Admits P A B k y) (hz : Admits P A B k z)
    (h : raise P y = raise P z) : y = z := by
  funext i j
  by_cases hp : P i j
  · rw [hy.pinned i j hp,hz.pinned i j hp]
  simpa [raise,hp] using congrFun (congrFun h i) j

theorem lower_legal (hx : Legal x) (hb : ∀ i j, x i j ≤ i+j)
    (hs : Safeguard P k x) (hy : Admits P A B k y) : Legal (x ⊓ raise P y) := by
  let z := x ⊓ raise P y
  have hz (i j : ℕ) : z i j = if P i j then x i j else min (x i j) (y i j) := by
    simp only [z,Pi.inf_apply,raise]
    split <;> simp [hb]
  have ht (i j p q : ℕ) (hi : i ≤ p) (hj : j ≤ q)
      (hd : p-i+(q-j) = 1) (he : P (p-1) q ∧ P p (q-1) → P i j) :
      z i j ≤ z p q ∧ z p q ≤ z i j + 1 := by
    have h₁ := hx.mono hi hj
    have h₂ := hy.legal.mono hi hj
    have h₃ := hx p q i j
    have h₄ := hy.legal p q i j
    have h₅ := hy.bound p q
    have h₆ := hy.pinned i j
    have h₇ := hy.pinned p q
    have h₈ : k < x p q → P i j ∧ P p q := fun h =>
      ⟨he (hs p q h).2,(hs p q h).1⟩
    rw [hz,hz]
    split_ifs <;> grind
  apply legal_of_steps
  intro i j
  have h₁ := ht i j (i+1) j (Nat.le_succ i) le_rfl (by omega) (by simp; tauto)
  have h₂ := ht i j i (j+1) le_rfl (Nat.le_succ j) (by omega) (by simp)
  exact ⟨h₁.1,h₁.2,h₂⟩

def capJoin (k : ℕ) (x y : Board) (i j : ℕ) := min k (max (x i j) (y i j))

structure Frame (P : Pins) (A B R : ℕ) : Prop where
  row : R ≤ A
  col : R ≤ B
  edge : ∀ i j, R ≤ i → R ≤ j → A ≤ i ∨ B ≤ j → P i j

theorem upper_admits (hf : Frame P A B R) (hx : Legal x) (hb : ∀ i j, x i j ≤ min i j)
    (he : ∀ i j, i ≤ R ∨ j ≤ R → x i j = 0) (hy : Admits P A B k y) :
    Admits P A B k (capJoin k x y) := by
  have hs (i j : ℕ) (hp : P i j) : capJoin k x y i j = k := by
    simp [capJoin,hy.pinned i j hp]
  refine ⟨?_,?_,?_,hs⟩
  · intro i j p q
    have := hx i j p q
    have := hy.legal i j p q
    unfold capJoin
    omega
  · intro i j
    have := hb i j
    have := hy.bound i j
    unfold capJoin
    omega
  · intro i j
    by_cases ht : i ≤ R ∨ j ≤ R
    · rw [capJoin,capJoin,he _ _ ht,he _ _ (by omega),hy.clamp]
    by_cases h : i ≤ A ∧ j ≤ B
    · rw [min_eq_left h.1,min_eq_left h.2]
    have := hf.row
    have := hf.col
    rw [hs _ _ (hf.edge _ _ (by omega) (by omega) (by omega)),
      hs _ _ (hf.edge _ _ (by omega) (by omega) (by omega))]

theorem upper_eq (hs : Safeguard P k x) (hb : ∀ i j, x i j ≤ min i j)
    (hy : Admits P A B k y) :
    x ⊔ raise P y = raise P (capJoin k x y) := by
  funext i j
  have := hb i j
  have := hy.bound i j
  have hp : k < x i j → P i j := fun h => (hs _ _ h).1
  simp only [Pi.sup_apply,raise,capJoin]
  split <;> grind

end AlternatingHeight.Stack

end

noncomputable section
/-! Put a domain-wall board into the comparison rectangle. A zero margin
allows the auxiliary filling to have free heights near the original axes. -/

open ASM.Paper.Surface
open scoped Classical

namespace AlternatingHeight.Stack

open Contour

variable {P : Pins} {A B k R n : ℕ} {y : Board}

def inset (R : ℕ) (M : ASM n) (i j : ℕ) :=
  (H M (min (i-R) n) (min (j-R) n)).toNat

theorem inset_read (R : ℕ) (M : ASM n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (inset R M (i+R) (j+R) : ℤ) = H M i j := by
  simp [inset,min_eq_left hi,min_eq_left hj,(bounds M hi hj).1]

theorem inset_inj (R : ℕ) : Function.Injective (inset (n := n) R) := by
  intro M N h
  exact Contour.ext fun i hi j hj => by rw [←inset_read R M hi hj,h,inset_read R N hi hj]

theorem inset_bound (R : ℕ) (M : ASM n) (i j : ℕ) : inset R M i j ≤ min (i-R) (j-R) := by
  have := bounds M (min_le_right (i-R) n) (min_le_right (j-R) n)
  unfold inset
  omega

theorem inset_legal (R : ℕ) (M : ASM n) : Legal (inset R M) := by
  intro i j p q
  have h := valid_table M ((min (i-R) n : ℕ),(min (j-R) n : ℕ)) (Set.mem_univ _)
    ((min (p-R) n : ℕ),(min (q-R) n : ℕ)) (Set.mem_univ _)
  simp only [distanceCost] at h
  unfold inset H
  omega

theorem inset_lower (M : ASM n) (hf : Frame P A B R) (hA : A ≤ n+R) (hB : B ≤ n+R)
    (hs : Safeguard P k (inset R M)) (hy : Admits P A B k y) :
    ∃ N : ASM n, inset R N = inset R M ⊓ raise P y := by
  let z := inset R M ⊓ raise P y
  have hz : Legal z := lower_legal (inset_legal R M)
    (fun i j => (inset_bound R M i j).trans (by omega)) hs hy
  have hb (i j : ℕ) : z i j ≤ min (i-R) (j-R) :=
    (min_le_left ..).trans (inset_bound R M i j)
  have he (i j : ℕ) (hi : R ≤ i) (hj : R ≤ j) (h : n+R ≤ i ∨ n+R ≤ j) :
      z i j = inset R M i j := by
    have := inset_bound R M i j
    have hp := hf.edge i j hi hj (by omega)
    simp only [z,Pi.inf_apply,raise,ite_true,hp]
    omega
  let g (p : Lattice) : ℤ := z (p.1.toNat+R) (p.2.toNat+R)
  have hg : compatible Set.univ g := by
    intro p _ q _
    have := hz (p.1.toNat+R) (p.2.toNat+R) (q.1.toNat+R) (q.2.toNat+R)
    simp only [g,distanceCost]
    omega
  obtain ⟨N,hN⟩ := realize n g hg
  have hu (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      H N i j = z (i+R) (j+R) := by
    have hl := hz (n+R) (n+R) (i+R) (j+R)
    rw [he _ _ (by omega) (by omega) (Or.inl le_rfl)] at hl
    have ht := inset_read R M le_rfl le_rfl
    rw [(wall M le_rfl).2.2.1] at ht
    have := hb (i+R) (j+R)
    rw [hN i hi j hj]
    simp only [Contour.trim,g,Int.toNat_natCast]
    omega
  refine ⟨N,?_⟩
  funext i j
  change inset R N i j = z i j
  by_cases h : i ≤ R ∨ j ≤ R
  · have := hb i j
    have := inset_bound R N i j
    omega
  unfold inset
  rw [hu _ _ (min_le_right ..) (min_le_right ..),Int.toNat_natCast]
  by_cases ht : i ≤ n+R ∧ j ≤ n+R
  · rw [show min (i-R) n + R = i by omega,show min (j-R) n + R = j by omega]
  rw [he _ _ (by omega) (by omega) (by omega),he i j (by omega) (by omega) (by omega)]
  simp [inset]

end AlternatingHeight.Stack

end

noncomputable section
/-! Dominate the first hit before any safeguard fails, by a direct
four-functions comparison. Only the discarded probability needs an LLN. -/

open Finset
open scoped Classical FinsetFamily

namespace AlternatingHeight.Stack

variable {A B k n R m j : ℕ} {P : Pins}

def safe (n R k : ℕ) (P : Pins) :=
  (univ : Finset (ASM n)).filter fun M => Safeguard P k (inset R M)

def enters (n i j : ℕ) :=
  (univ : Finset (ASM n)).filter fun M => 0 < Contour.H M i j

theorem compare (hk : 0 < k) (hf : Frame P A B R) (hA : A ≤ n+R) (hB : B ≤ n+R)
    (hm : m < n) (hj : j < n) :
    ((safe n R k P ∩ enters n (m+1) (j+1)).card : ℝ) * count P A B k ≤
      Fintype.card (ASM n) * ((hit P A B k (m+R) (j+R)).card : ℝ) := by
  let S := safe n R k P ∩ enters n (m+1) (j+1)
  let U := univ.image (inset (n := n) R)
  let V := (hit P A B k (m+R) (j+R)).image (raise P)
  let X := S.image (inset R)
  let Y := (space P A B k).image (raise P)
  have h₁ : X ⊼ Y ⊆ U := by
    intro z hz
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_infs.mp hz
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hs := (mem_filter.mp (mem_inter.mp hM).1).2
    obtain ⟨N,hN⟩ := inset_lower M hf hA hB hs (mem.mp hy)
    exact mem_image.mpr ⟨N,mem_univ _,hN⟩
  have h₂ : X ⊻ Y ⊆ V := by
    intro z hz
    obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_sups.mp hz
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hs := (mem_filter.mp (mem_inter.mp hM).1).2
    have hm' := (mem_filter.mp (mem_inter.mp hM).2).2
    have hb (i j : ℕ) : inset R M i j ≤ min i j := (inset_bound R M i j).trans (by omega)
    have he (i j : ℕ) (h : i ≤ R ∨ j ≤ R) : inset R M i j = 0 := by
      have := inset_bound R M i j
      omega
    have ht := upper_admits hf (inset_legal R M) hb he (mem.mp hy)
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem.mpr ht,?_⟩,(upper_eq hs hb (mem.mp hy)).symm⟩
    have hr := inset_read R M (Nat.succ_le_of_lt hm) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one] at hr
    rw [Nat.add_right_comm m 1 R,Nat.add_right_comm j 1 R] at hr
    unfold capJoin
    omega
  have hi : Set.InjOn (raise P) (space P A B k) :=
    fun _ hx _ hy h => raise_inj (mem.mp hx) (mem.mp hy) h
  have hh := (le_card_infs_mul_card_sups X Y).trans
    (Nat.mul_le_mul (card_le_card h₁) (card_le_card h₂))
  have hu : U.card = Fintype.card (ASM n) := by simp [U,card_image_of_injective _ (inset_inj R)]
  rw [hu,show X.card = S.card from card_image_of_injective _ (inset_inj R),
    show Y.card = _ from card_image_iff.mpr hi] at hh
  have h := hh.trans (Nat.mul_le_mul_left _ (show V.card ≤ _ from card_image_le))
  unfold count
  exact_mod_cast h

end AlternatingHeight.Stack

end

noncomputable section
/-! Apply the exponential law of large numbers on a triangle on which the
limit shape is zero. The comparison takes place strictly inside it. -/

open ASM.Paper ASM.Paper.Surface Real Filter Finset
open scoped Classical

namespace AlternatingHeight.Stack

variable {a b k i j n N : ℕ} {r s ε : ℝ}

def barrier (a b N R : ℕ) : Pins :=
  fun i j => R ≤ i ∧ R ≤ j ∧ N ≤ diag a b i j

theorem frame (ha : 0 < a) (hb : 0 < b) {R : ℕ} (hR : R ≤ N) :
    Frame (barrier a b N R) (a*N) (b*N) R where
  row := hR.trans (Nat.le_mul_of_pos_left _ ha)
  col := hR.trans (Nat.le_mul_of_pos_left _ hb)
  edge i j hi hj h := by
    refine ⟨hi,hj,?_⟩
    unfold diag
    rcases h with h|h
    · exact ((Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm ..).le.trans h)).trans
        (Nat.le_add_right ..)
    · exact ((Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_comm ..).le.trans h)).trans
        (Nat.le_add_left ..)

def Flat (r s : ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x/r + y/s ≤ 1 → candidate (x,y) = 0

theorem on_grid (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) (hf : Flat r s)
    (h : i/r + j/s ≤ n) (hk : ε*n ≤ k) (M : ASM n)
    (hm : ¬ Deviation candidate n ε (AlternatingHeight.code M)) :
    (Contour.H M i j).toNat ≤ k := by
  have hp : 0 < (n:ℝ) := by positivity
  let z : ASM.Paper.square :=
    ⟨((i:ℝ)/n,(j:ℝ)/n),⟨by positivity,by positivity⟩,
      div_le_one_of_le₀ (by exact_mod_cast hi) hp.le,
      div_le_one_of_le₀ (by exact_mod_cast hj) hp.le⟩
  have he : candidate z = 0 := by
    apply hf _ _ (by positivity) (by positivity)
    rw [div_right_comm,div_right_comm (j:ℝ),←add_div]
    exact div_le_one_of_le₀ h hp.le
  have ht := le_of_not_gt (fun ht => hm ⟨z,ht⟩)
  have he' : bilinearHeight n (AlternatingHeight.code M) z =
      (Contour.H M i j : ℝ)/n := by
    rw [Contour.read _ hi hj]
    exact height_at_grid hn _ ⟨i,by omega⟩ ⟨j,by omega⟩
  rw [he,he',sub_zero] at ht
  apply Int.toNat_le.mpr
  exact_mod_cast ((div_le_iff₀ hp).mp ((le_abs_self _).trans ht)).trans hk

theorem before (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hA : a*((N:ℝ)+2) ≤ r*n) (hB : b*((N:ℝ)+2) ≤ s*n)
    (h : diag a b i j < N) : i/r + j/s ≤ n := by
  have one {u v : ℕ} {t : ℝ} (hu : 0 < u) (ht : 0 < t)
      (hu' : u*((N:ℝ)+2) ≤ t*n) :
      v/t * ((N:ℝ)+2) ≤ (((v/u:ℕ):ℝ)+1)*n := by
    have hl : (v:ℝ) < u * (((v/u:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ v hu
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    nlinarith only [mul_le_mul_of_nonneg_right hl.le (show 0 ≤ (N:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ ((v/u:ℕ):ℝ)+1 by positivity)]
  unfold diag at h
  have hi : ((i/a:ℕ):ℝ) + ((j/b:ℕ):ℝ) ≤ N := by exact_mod_cast h.le
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)+2 by positivity)
  linarith only [one (v := i) ha hr hA,one (v := j) hb hs hB,
    mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg n)]

theorem safeguarded (hf : Flat r s) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hk : ε*n ≤ k) (hk' : 0 < k)
    (hA : a*((N:ℝ)+2) ≤ r*n) (hB : b*((N:ℝ)+2) ≤ s*n) (M : ASM n)
    (hm : ¬ Deviation candidate n ε (AlternatingHeight.code M)) :
    M ∈ safe n (2*k) k (barrier a b N (2*k)) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i j h
  let x := min (i-2*k) n
  let y := min (j-2*k) n
  have ht : N ≤ diag a b x y := by
    by_contra! he
    exact h.not_ge (on_grid hn (min_le_right ..) (min_le_right ..) hf
      (before ha hb hr hs hA hB he) hk _ hm)
  have hh := inset_bound (2*k) M i j
  have hg (u v : ℕ) (hu : i-1 ≤ u) (hv : j-1 ≤ v) : barrier a b N (2*k) u v := by
    refine ⟨by omega,by omega,ht.trans ?_⟩
    exact Nat.add_le_add (Nat.div_le_div_right (by unfold x; omega))
      (Nat.div_le_div_right (by unfold y; omega))
  exact ⟨hg _ _ (by omega) (by omega),hg _ _ le_rfl (by omega),hg _ _ (by omega) le_rfl⟩

end AlternatingHeight.Stack

end

noncomputable section
/-! Bound the probability of a positive height in a flat triangle by the
sum of a macroscopic deviation probability and a single path cost. -/

open ASM.Paper ASM.Paper.Surface Real Finset
open scoped Classical

namespace AlternatingHeight.Stack

variable {a b k i j n N L : ℕ} {r s ε p q : ℝ}

def probability (n i j : ℕ) : ℝ := (enters n i j).card / (Fintype.card (ASM n) : ℝ)

theorem union (P : Pins) (R k : ℕ)
    (hs : ∀ M : ASM n, ¬ Deviation candidate n ε (AlternatingHeight.code M) → M ∈ safe n R k P)
    {c : ℝ} (h : ((safe n R k P ∩ enters n i j).card : ℝ) ≤ Fintype.card (ASM n) * c) :
    probability n i j ≤ deviationProbability candidate n ε + c := by
  let W := (asmSpace n).filter (Deviation candidate n ε)
  let U := enters n i j
  have ha : (asmSpace n).card = Fintype.card (ASM n) := by
    have he : asmSpace n = univ.image AlternatingHeight.code := by
      ext X
      simp only [asmSpace,mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun h => ⟨decode X h,code_decode ..⟩,by rintro ⟨M,rfl⟩; exact valid M⟩
    rw [he,card_image_of_injective _ code_inj,card_univ]
  have ht : (U \ safe n R k P).card ≤ W.card := by
    apply card_le_card_of_injOn AlternatingHeight.code _ code_inj.injOn
    intro M hM
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,valid M⟩,
      by_contra fun hd => (mem_sdiff.mp hM).2 (hs M hd)⟩
  have hc : U.card ≤ W.card + (safe n R k P ∩ U).card := by
    have := card_sdiff_add_card_inter U (safe n R k P)
    rw [inter_comm U] at this
    omega
  have hp : 0 < (Fintype.card (ASM n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [probability,deviationProbability,ha,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm c]
  refine le_trans ?_ (add_le_add le_rfl h)
  exact_mod_cast hc

def exponent (p q : ℝ) (a b N L i j : ℕ) :=
  2 * (cost p (a*N) (b*N) - L * log ((a+b).choose a)) - gain p q i (b*N-j)

theorem entrance (hf : Flat r s) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hk : ε*n ≤ k) (hk' : 0 < k)
    (hA : a*((N:ℝ)+2) ≤ r*n) (hB : b*((N:ℝ)+2) ≤ s*n)
    (hr' : r < 1) (hs' : s < 1) (he : L + 6*k = N)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ico p 1)
    (hi : i+2*k < a*N) (hj : j+2*k < b*N) :
    probability n (i+1) (j+1) ≤ deviationProbability candidate n ε +
      ((j+2*k:ℕ)+1:ℝ) * exp (exponent p q a b N L (i+2*k) (j+2*k)) := by
  let P := barrier a b N (2*k)
  have h₁ : a*N ≤ n := by
    exact_mod_cast (show (a:ℝ)*N ≤ n by nlinarith)
  have h₂ : b*N ≤ n := by
    exact_mod_cast (show (b:ℝ)*N ≤ n by nlinarith)
  apply union P (2*k) k (safeguarded hf hr hs ha hb hn hk hk' hA hB)
  have h₃ := frame ha hb (show 2*k ≤ N by omega)
  have hc := compare hk' h₃ (by omega) (by omega) (show i < n by omega) (show j < n by omega)
  have hn' : L+3*(2*k) = N := by omega
  have he' :
    ((hit P (a*N) (b*N) k (i+2*k) (j+2*k)).card : ℝ) ≤
        ((j+2*k:ℕ)+1:ℝ) * exp (exponent p q a b N L (i+2*k) (j+2*k)) * count P (a*N) (b*N) k := by
      cases k with
      | zero => omega
      | succ k =>
        unfold exponent
        push_cast
        have h := layer_bound ha hb (le_of_eq (congrArg (a*·) hn'))
          (le_of_eq (congrArg (b*·) hn')) (P := P)
          (fun u v h => ⟨h.1,h.2.1,hn'.le.trans h.2.2⟩) hp hq hi.le hj
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  apply le_of_mul_le_mul_right _ (show 0 < count P (a*N) (b*N) k from
    positive (by omega) (by omega) (fun u v h => ⟨by have := h.1; omega,by have := h.2.1; omega⟩))
  rw [mul_assoc (Fintype.card (ASM n) : ℝ)]
  exact hc.trans (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _))

end AlternatingHeight.Stack

end

noncomputable section
/-! All roundings are absorbed in open inequalities in the normalized
tile, level and position parameters. -/

open Real Set Filter
open scoped Topology

namespace AlternatingHeight.Stack

variable {a b n k N m j : ℕ} {p q r s t x y ε c : ℝ}

def rate (a b : ℕ) (p q t x y ε : ℝ) :=
  2 * (cost p (a*t) (b*t) - (t-6*ε)*log ((a+b).choose a)) -
    gain p q (x+2*ε) (b*t-(y+2*ε))

theorem density (ht : 0 < t) (hu : a*t ∈ Ioo x r) (hv : b*t ∈ Ioo y s)
    (he : 2 * (cost p (a*t) (b*t) - t * log ((a+b).choose a)) < gain p q x (b*t-y)) :
    ∃ ε > (0:ℝ), ∃ c > (0:ℝ), 6*ε < t ∧ x+2*ε < a*t ∧ y+2*ε < b*t ∧
      rate a b p q t x y ε < -c := by
  have h : Continuous (fun d => rate a b p q t x y d) := by unfold rate gain cost; fun_prop
  have hh : rate a b p q t x y 0 < 0 := by simpa [rate] using sub_neg.mpr he
  let c := -rate a b p q t x y 0/2
  have hn : rate a b p q t x y 0 < -c := by unfold c; linarith
  have hh' : ∀ᶠ d in 𝓝[>] (0:ℝ), 6*d < t ∧ x+2*d < a*t ∧ y+2*d < b*t ∧
      rate a b p q t x y d < -c := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (((continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by simpa)).and
      (((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt_const
        (by simpa using hu.1)).and
      (((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt_const
        (by simpa using hv.1)).and (h.continuousAt.eventually_lt_const hn))))
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h₁⟩ := (hp.and hh').exists
  exact ⟨d,hd,c,by unfold c; linarith,h₁⟩

theorem rate_eq (hn : 0 < n) (hk : 6*k ≤ N) :
    rate a b p q (N/n) (m/n) (j/n) (k/n) =
      exponent p q a b N (N-6*k) (m+2*k) (j+2*k) / n := by
  simp only [rate,exponent,gain,cost,Nat.cast_sub hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem fit (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε)
    (hu : a*t ∈ Ioo x r) (hv : b*t ∈ Ioo y s)
    (hk : 6*ε < t) (hi : x+2*ε < a*t) (hj : y+2*ε < b*t)
    (he : rate a b p q t x y ε < -c) :
    ∀ᶠ n : ℕ in atTop,
      let N := ⌊t*n⌋₊
      let k := ⌈ε*n⌉₊
      let m := ⌊x*n⌋₊
      let j := ⌊y*n⌋₊
      a*((N:ℝ)+2) ≤ r*n ∧ b*((N:ℝ)+2) ≤ s*n ∧ 6*k ≤ N ∧
      m+2*k < a*N ∧ j+2*k < b*N ∧
      exponent p q a b N (N-6*k) (m+2*k) (j+2*k) ≤ -c*n := by
  have h₀ := floor_ratio ht
  have h₁ := floor_ratio hx
  have h₂ := floor_ratio hy
  have h₃ : Tendsto (fun n : ℕ => (⌈ε*n⌉₊ : ℝ)/n) atTop (𝓝 ε) :=
    (tendsto_nat_ceil_mul_div_atTop hε.le).comp tendsto_natCast_atTop_atTop
  have h₄ := h₀.add (tendsto_const_div_atTop_nhds_zero_nat 2)
  rw [add_zero] at h₄
  have W : Continuous (fun z : ℝ × ℝ × ℝ × ℝ =>
        rate a b p q z.1 z.2.1 z.2.2.1 z.2.2.2) := by unfold rate gain cost; fun_prop
  have hl := (W.tendsto (t,x,y,ε)).comp (h₀.prodMk_nhds (h₁.prodMk_nhds (h₂.prodMk_nhds h₃)))
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (h₄.const_mul (a:ℝ)).eventually_lt_const hu.2,(h₄.const_mul (b:ℝ)).eventually_lt_const hv.2,
    (h₃.const_mul 6).eventually_lt h₀ hk,(h₁.add (h₃.const_mul 2)).eventually_lt
      (h₀.const_mul (a:ℝ)) hi,(h₂.add (h₃.const_mul 2)).eventually_lt (h₀.const_mul (b:ℝ)) hj,
    hl.eventually_lt_const he] with n hn hA hB hK hM hJ hL
  have hn' : 0 < (n:ℝ) := by positivity
  dsimp only
  simp only [Function.comp_apply] at hL
  rw [←add_div,←mul_div_assoc,div_lt_iff₀ hn'] at hA hB
  rw [←mul_div_assoc,div_lt_div_iff_of_pos_right hn'] at hK
  rw [←mul_div_assoc,←add_div,←mul_div_assoc,div_lt_div_iff_of_pos_right hn'] at hM hJ
  have hk' : 6*⌈ε*n⌉₊ ≤ ⌊t*n⌋₊ := by exact_mod_cast hK.le
  rw [rate_eq hn hk',div_lt_iff₀ hn'] at hL
  exact ⟨hA.le,hB.le,hk',by exact_mod_cast hM,by exact_mod_cast hJ,hL.le⟩

end AlternatingHeight.Stack

end

noncomputable section
/-! Exponential decay of a positive height anywhere strictly below a
straight segment in the zero region, with a fixed macroscopic gap. -/

open ASM.Paper ASM.Paper.Surface Real Set Filter Finset
open scoped Topology Classical

namespace AlternatingHeight.Stack

variable {r s x y : ℝ}

theorem triangle (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (hf : Flat r s) (hx : 0 < x) (hy : 0 < y) (h : x/r + y/s < 1) :
    ∃ d > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      probability n (⌊x*n⌋₊+1) (⌊y*n⌋₊+1) ≤ exp (-d*n) := by
  obtain ⟨a,ha,b,hb,t,ht,p,hp,q,hq,hu,hv,he⟩ := design hr.1 hs.1 hx hy h
  obtain ⟨ε,hε,c,hc,hk,hi,hj,hg⟩ := density ht hu hv he
  obtain ⟨w,hw,n₀,_,hd⟩ := candidate_law _ hε
  let d := min w c / 2
  have hd' : 0 < d := half_pos (lt_min hw hc)
  have hw' : 2*d ≤ w := by unfold d; linarith [min_le_left w c]
  have hc' : 2*d ≤ c := by unfold d; linarith [min_le_right w c]
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨d,hd',?_⟩
  filter_upwards [fit ht hx hy hε hu hv hk hi hj hg,eventually_ge_atTop n₀,
    eventually_ge_atTop 2,hl.eventually_lt_const (half_pos hd')] with n h₀ hn hn' hl'
  let k := ⌈ε*n⌉₊
  let N := ⌊t*n⌋₊
  have hn₁ : 0 < n := by omega
  have hn₂ : 0 < (n:ℝ) := by positivity
  have hk' : 0 < k := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨hA,hB,hL,hM,hJ,hE⟩ := h₀
  have hv' := entrance hf hr.1 hs.1 ha hb hn₁ (Nat.le_ceil _) hk' hA hB hr.2 hs.2
    (Nat.sub_add_cancel hL) hp hq hM hJ
  refine hv'.trans ?_
  have h₁ := (hd n hn).trans (show exp (-w*(n:ℝ)^2) ≤ exp (-(2*d)*n) from
    exp_le_exp.mpr (by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn'
      nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hw.le,
        mul_le_mul_of_nonneg_right hw' hn₂.le]))
  have h₂ : ((⌊y*n⌋₊+2*k:ℕ)+1:ℝ) ≤ n := by
    have hh : b*N ≤ n := by
      exact_mod_cast (show (b:ℝ)*N ≤ n by
        change (b:ℝ)*((N:ℝ)+2) ≤ s*n at hB
        nlinarith [hs.2])
    exact_mod_cast (show ⌊y*n⌋₊+2*k+1 ≤ n from (Nat.succ_le_of_lt hJ).trans hh)
  have h₃ := exp_le_exp.mpr (hE.trans
    (mul_le_mul_of_nonneg_right (neg_le_neg hc') hn₂.le))
  have h₄ : (1:ℝ)+n ≤ exp (d*n) := by
    have h' : (2:ℝ) ≤ n := by exact_mod_cast hn'
    apply le_trans (show 1+(n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    rw [←exp_log (pow_pos hn₂ 2),log_pow,exp_le_exp]
    push_cast
    linarith [(div_lt_iff₀ hn₂).mp hl']
  refine (add_le_add h₁ (mul_le_mul h₂ h₃ (exp_pos _).le hn₂.le)).trans ?_
  rw [←one_add_mul]
  refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
  rw [←exp_add]
  exact le_of_eq (congrArg exp (by ring))

end AlternatingHeight.Stack

end

noncomputable section
/-! Every point strictly inside the northwest frozen region has a
protecting chord. The supporting line of the quadratic arctic polynomial
also bounds both intercepts by one half. -/

open ASM.Paper ASM.Paper.Surface Real Set Filter
open scoped Topology Classical

namespace AlternatingHeight.Stack

variable {x y : ℝ}

theorem zero_shape (hx : x < 1/2) (hy : y < 1/2) (h : 0 ≤ arctic (x,y)) :
    candidate (x,y) = 0 := by
  have hz : (x,y) ∉ lowerLiquid := fun hl => h.not_gt hl.2
  have he := lowerShape (x,y)
  rw [ite_eq_right hz] at he
  rw [←surface_eq]
  simp only [surface,sigma,hx,hy,ite_true,fold,min_eq_left (by linarith : x ≤ 1-x),
    min_eq_left (by linarith : y ≤ 1-y),he]
  ring

theorem chord (hx : x ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Ioo (0:ℝ) (1/2))
    (h : 0 < arctic (x,y)) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1, Flat r s ∧ x/r+y/s < 1 := by
  let a := 1-2*x+y
  let b := 1-2*y+x
  let c := a*x + b*y + arctic (x,y)/2
  have ha : 0 < a := by unfold a; linarith [hx.2,hy.1]
  have hb : 0 < b := by unfold b; linarith [hy.2,hx.1]
  have hc : 0 < c := by
    have := hx.1
    have := hy.1
    unfold c
    positivity
  have ht (u v : ℝ) : c + arctic (x,y)/2 ≤ arctic (u,v) + a*u + b*v := by
    simp only [c,a,b,arctic]
    linarith only [sq_nonneg (u-x),sq_nonneg (v-y),sq_nonneg (u-x-(v-y))]
  have h₁ : c/a < 1/2 := by
    have he := ht (1/2) 0
    rw [show arctic (1/2,0) = 0 by norm_num [arctic]] at he
    exact (div_lt_iff₀ ha).mpr (by linarith)
  have h₂ : c/b < 1/2 := by
    have he := ht 0 (1/2)
    rw [show arctic (0,1/2) = 0 by norm_num [arctic]] at he
    exact (div_lt_iff₀ hb).mpr (by linarith)
  refine ⟨c/a,⟨by positivity,by linarith⟩,c/b,⟨by positivity,by linarith⟩,?_,?_⟩
  · intro u v hu hv he
    have hu' := (div_le_one (div_pos hc ha)).mp (show u/(c/a) ≤ 1 by
      linarith [div_nonneg hv (div_pos hc hb).le])
    have hv' := (div_le_one (div_pos hc hb)).mp (show v/(c/b) ≤ 1 by
      linarith [div_nonneg hu (div_pos hc ha).le])
    apply zero_shape (hu'.trans_lt h₁) (hv'.trans_lt h₂)
    rw [div_div_eq_mul_div,div_div_eq_mul_div,←add_div,div_le_one hc] at he
    linarith [ht u v]
  · rw [div_div_eq_mul_div,div_div_eq_mul_div,←add_div,div_lt_one hc]
    unfold c
    linarith

theorem frozen (hx : x ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Ioo (0:ℝ) (1/2))
    (h : 0 < arctic (x,y)) :
    ∃ d > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      probability n (⌊x*n⌋₊+1) (⌊y*n⌋₊+1) ≤ exp (-d*n) := by
  obtain ⟨r,hr,s,hs,hf,he⟩ := chord hx hy h
  exact triangle hr hs hf hx.1 hy.1 he

end AlternatingHeight.Stack
