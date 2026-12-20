module

public import ASMCLT.Linked

@[expose] public section

noncomputable section
/-! Comparing fillings with different boundary heights via the four functions
theorem. A common set of pins is held at the ceiling in each filling. -/

open Finset
open scoped Classical FinsetFamily

namespace AlternatingHeight.Stack

abbrev Board := ℕ → ℕ → ℕ
abbrev Pins := ℕ → ℕ → Prop

def Legal (x : Board) : Prop :=
  ∀ i j u v, x i j ≤ x u v + (i - u) + (j - v)

structure Admits (P : Pins) (A B k : ℕ) (x : Board) : Prop where
  legal : Legal x
  bound : ∀ i j, x i j ≤ min (min i j) k
  clamp : ∀ i j, x i j = x (min i A) (min j B)
  pinned : ∀ i j, P i j → x i j = k

variable {P : Pins} {A B k l : ℕ} {x y : Board}

theorem Legal.mono (h : Legal x) {i j u v : ℕ} (hi : i ≤ u) (hj : j ≤ v) :
    x i j ≤ x u v := by
  have := h i j u v
  omega

theorem finite (P : Pins) (A B k : ℕ) :
    {x | Admits P A B k x}.Finite := by
  let f (x : Board) (i : Fin (A+1)) (j : Fin (B+1)) : Fin (k+1) :=
    ⟨min (x i j) k,by omega⟩
  apply Set.Finite.of_injOn (f := f) (fun _ _ => Set.mem_univ _) _ Set.finite_univ
  intro x hx y hy he
  change Admits P A B k x at hx
  change Admits P A B k y at hy
  funext i j
  rw [hx.clamp,hy.clamp]
  have h := congrArg Fin.val (congrFun (congrFun he ⟨min i A,by omega⟩) ⟨min j B,by omega⟩)
  simp only [f] at h
  have := hx.bound (min i A) (min j B)
  have := hy.bound (min i A) (min j B)
  omega

def space (P : Pins) (A B k : ℕ) := (finite P A B k).toFinset

@[simp] theorem mem : x ∈ space P A B k ↔ Admits P A B k x := by simp [space]

def up (x : Board) (i j : ℕ) := x i j + 1
def drop (x : Board) (i j : ℕ) := x i j - 1

theorem up_inj : Function.Injective up := by
  intro x y h
  funext i j
  exact Nat.succ.inj (congrFun (congrFun h i) j)

theorem Admits.drop (hx : Admits P A B (k+1) x) : Admits P A B k (Stack.drop x) where
  legal i j u v := by
    have := hx.legal i j u v
    unfold Stack.drop
    omega
  bound i j := by
    have := hx.bound i j
    unfold Stack.drop
    omega
  clamp i j := congrArg (· - 1) (hx.clamp i j)
  pinned i j h := by rw [Stack.drop,hx.pinned i j h,Nat.add_sub_cancel]

theorem Admits.meet (hx : Admits P A B k x) (hy : Admits P A B (l+1) y)
    (h : k ≤ l) : Admits P A B (k+1) (up x ⊓ y) where
  legal i j u v := by
    have := hx.legal i j u v
    have := hy.legal i j u v
    simp only [Pi.inf_apply,up]
    omega
  bound i j := by
    have := hx.bound i j
    have := hy.bound i j
    simp only [Pi.inf_apply,up]
    omega
  clamp i j := congrArg₂ min (congrArg (·+1) (hx.clamp i j)) (hy.clamp i j)
  pinned i j hp := by simp [up,hx.pinned i j hp,hy.pinned i j hp,h]

theorem Admits.join (hx : Admits P A B k x) (hy : Admits P A B (l+1) y)
    (h : k ≤ l) : up x ⊔ y ∈ (space P A B l).image up := by
  refine mem_image.mpr ⟨x ⊔ Stack.drop y,mem.mpr ?_,?_⟩
  · have hz := hy.drop
    constructor
    · intro i j u v
      have := hx.legal i j u v
      have := hz.legal i j u v
      simp only [Pi.sup_apply]
      omega
    · intro i j
      have := hx.bound i j
      have := hz.bound i j
      simp only [Pi.sup_apply]
      omega
    · intro i j
      exact congrArg₂ max (hx.clamp i j) (hz.clamp i j)
    · intro i j hp
      simp [hx.pinned i j hp,hz.pinned i j hp,h]
  · funext i j
    simp only [Pi.sup_apply,up,Stack.drop]
    omega

def count (P : Pins) (A B k : ℕ) : ℝ := (space P A B k).card

theorem concave (h : k ≤ l) :
    count P A B k * count P A B (l+1) ≤ count P A B (k+1) * count P A B l := by
  have hm : (space P A B k).image up ⊼ space P A B (l+1) ⊆ space P A B (k+1) := by
    intro z hz
    obtain ⟨u,hu,y,hy,rfl⟩ := Finset.mem_infs.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem.mpr ((mem.mp hx).meet (mem.mp hy) h)
  have hp : (space P A B k).image up ⊻ space P A B (l+1) ⊆ (space P A B l).image up := by
    intro z hz
    obtain ⟨u,hu,y,hy,rfl⟩ := Finset.mem_sups.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (mem.mp hx).join (mem.mp hy) h
  have ht := (le_card_infs_mul_card_sups _ _).trans
    (Nat.mul_le_mul (card_le_card hm) (card_le_card hp))
  rw [card_image_of_injective _ up_inj,card_image_of_injective _ up_inj] at ht
  unfold count
  exact_mod_cast ht

end AlternatingHeight.Stack

end

noncomputable section
/-! The first contour is a decreasing list of row lengths. A mark encoding
bounds the cost of each part of the list by a binomial coefficient. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Stack

variable {P : Pins} {A B k i j m u : ℕ} {x y : Board}

def width (B : ℕ) (x : Board) (i : ℕ) :=
  ((range B).filter fun j => x (i+1) (j+1) = 0).card

theorem width_le (x : Board) (B i : ℕ) : width B x i ≤ B :=
  (card_le_card (filter_subset ..)).trans_eq (card_range _)

theorem Legal.width_anti (h : Legal x) (B : ℕ) : Antitone (width B x) := by
  intro i j he
  apply card_le_card
  intro l hl
  obtain ⟨hl,hz⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨hl,Nat.eq_zero_of_le_zero ((h.mono (Nat.succ_le_succ he) le_rfl).trans_eq hz)⟩

theorem Legal.width_eq (h : Legal x) (hj : j < B) :
    x (i+1) (j+1) = 0 ↔ j < width B x i := by
  constructor
  · intro hz
    rw [←Nat.succ_le_iff,←card_range j.succ]
    apply card_le_card
    intro l hl
    rw [mem_range] at hl
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),Nat.eq_zero_of_le_zero
      ((h.mono le_rfl (show l+1 ≤ j+1 by omega)).trans_eq hz)⟩
  · contrapose!
    intro hz
    rw [←card_range j]
    apply card_le_card
    intro l hl
    obtain ⟨_,he⟩ := mem_filter.mp hl
    exact mem_range.mpr (lt_of_not_ge fun ht =>
      hz (Nat.eq_zero_of_le_zero ((h.mono le_rfl (Nat.succ_le_succ ht)).trans_eq he)))

theorem recover (hx : Admits P A B (k+1) x) (hy : Admits P A B (k+1) y)
    (he : drop x = drop y) (hw : ∀ i < A, width B x i = width B y i) : x = y := by
  funext i j
  rw [hx.clamp,hy.clamp]
  suffices ∀ a ≤ A, ∀ b ≤ B, x a b = y a b from this _ (min_le_right ..) _ (min_le_right ..)
  intro a ha b hb
  have := hx.bound a b
  have := hy.bound a b
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hd := congrFun (congrFun he (a+1)) (b+1)
      unfold drop at hd
      have hz := hx.legal.width_eq (i := a) (Nat.lt_of_succ_le hb)
      rw [hw _ (by omega),←hy.legal.width_eq (Nat.lt_of_succ_le hb)] at hz
      omega

def code (w : ℕ → ℕ) (start len cap : ℕ) :=
  univ.image (fun i : Fin len => cap - w (start+i.val) + i.val)

theorem code_order {w : ℕ → ℕ} (h : Antitone w) (a l b : ℕ) :
    StrictMono (fun i : Fin l => b - w (a+i.val) + i.val) := by
  intro i j hij
  have := h (Nat.add_le_add_left (Fin.le_def.mp hij.le) a)
  simp only
  omega

theorem code_mem {w : ℕ → ℕ} (h : Antitone w) (a l b r : ℕ)
    (hr : ∀ i < l, r ≤ w (a+i)) :
    code w a l b ∈ powersetCard l (range (b-r+l)) := by
  rw [mem_powersetCard,code,card_image_of_injective _ (code_order h a l b).injective]
  refine ⟨?_,by simp⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  have := hr _ i.isLt
  rw [mem_range]
  omega

theorem code_read {w v : ℕ → ℕ} (hw : Antitone w) (hv : Antitone v)
    {a l b : ℕ} (he : code w a l b = code v a l b) (hi : i < l)
    (h₁ : w (a+i) ≤ b) (h₂ : v (a+i) ≤ b) : w (a+i) = v (a+i) := by
  have hc := (mem_powersetCard.mp (code_mem hw a l b 0 (fun _ _ => Nat.zero_le _))).2
  have h := orderEmbOfFin_unique hc (fun j => mem_image_of_mem _ (mem_univ j))
    (code_order hw a l b)
  have h' := orderEmbOfFin_unique hc (fun j => he.symm ▸
    (show b - v (a + j.val) + j.val ∈ code v a l b from mem_image_of_mem _ (mem_univ j)))
    (code_order hv a l b)
  have e := congrFun (h.trans h'.symm) ⟨i,hi⟩
  simp only at e
  omega

def part (P : Pins) (A B k m u : ℕ) :=
  (space P A B (k+1)).filter (fun x => width B x m = u)

theorem split_bound (P : Pins) (k : ℕ) (hm : m ≤ A) (B u : ℕ) :
    (part P A B k m u).card ≤
      (space P A B k).card * ((B-u+m).choose m * (u+(A-m)).choose (A-m)) := by
  let f (x : Board) := (drop x, code (width B x) 0 m B, code (width B x) m (A-m) u)
  let s := powersetCard m (range (B-u+m))
  let t := powersetCard (A-m) (range (u-0+(A-m)))
  have hi : Set.InjOn f (part P A B k m u) := by
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have ax := (mem.mp hx).legal.width_anti B
    have ay := (mem.mp hy).legal.width_anti B
    simp only [f,Prod.mk.injEq] at he
    apply recover (mem.mp hx) (mem.mp hy) he.1
    intro i h
    by_cases e : i < m
    · simpa only [zero_add] using code_read ax ay he.2.1 e (width_le ..) (width_le ..)
    have q := code_read ax ay he.2.2 (show i-m < A-m by omega)
      ((ax (Nat.le_add_right ..)).trans_eq h₁) ((ay (Nat.le_add_right ..)).trans_eq h₂)
    rwa [Nat.add_sub_of_le (by omega : m ≤ i)] at q
  have hc := card_le_card_of_injOn (s := part P A B k m u)
    (t := space P A B k ×ˢ (s ×ˢ t)) f (by
      intro x hx
      obtain ⟨hx,h₁⟩ := mem_filter.mp hx
      have ax := (mem.mp hx).legal.width_anti B
      refine mem_product.mpr ⟨mem.mpr (mem.mp hx).drop,mem_product.mpr ⟨?_,?_⟩⟩
      · exact code_mem ax 0 m B u (fun i h => h₁.ge.trans (ax (by omega)))
      · exact code_mem ax m (A-m) u 0 (fun _ _ => Nat.zero_le _)) hi
  simpa [s,t,card_powersetCard] using hc

end AlternatingHeight.Stack

end

noncomputable section
open Real Finset
open scoped Classical
namespace AlternatingHeight.Stack

section
/-! A path through a point strictly below the chord has an exponential
discount. Use different Bernoulli parameters on the two segments. -/

variable {P : Pins} {A B k m j : ℕ} {p q : ℝ}

def cost (p x y : ℝ) := -(x * log (1-p) + y * log p)

theorem choose_bound (hp : p ∈ Set.Ioo (0:ℝ) 1) (a b : ℕ) :
    ((b+a).choose a : ℝ) ≤ exp (cost p a b) := by
  obtain ⟨hp,hu⟩ := hp
  have h₁ := sub_pos.mpr hu
  have h := single_le_sum (s := range (b+a+1))
    (f := fun i => (1-p)^i * p^(b+a-i) * ((b+a).choose i:ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (show a < b+a+1 by omega))
  rw [←add_pow,sub_add_cancel,one_pow,Nat.add_sub_cancel] at h
  rw [cost,exp_neg,exp_add,exp_nat_mul,exp_nat_mul,exp_log h₁,exp_log hp,
    ←one_div,le_div_iff₀ (by positivity),mul_comm]
  exact h

theorem count_step (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    count P A B (k+1) ≤ count P A B k * exp (cost p A B) := by
  let f (x : Board) := (drop x,code (width B x) 0 A B)
  have hi : Set.InjOn f (space P A B (k+1)) := by
    intro x hx y hy he
    have ax := (mem.mp hx).legal.width_anti B
    have ay := (mem.mp hy).legal.width_anti B
    apply recover (mem.mp hx) (mem.mp hy) (congrArg Prod.fst he)
    intro i h
    simpa only [zero_add] using code_read ax ay (a := 0) (b := B)
      (congrArg Prod.snd he) h (width_le ..) (width_le ..)
  have hc := card_le_card_of_injOn (s := space P A B (k+1))
    (t := space P A B k ×ˢ powersetCard A (range (B-0+A))) f (by
      intro x hx
      exact mem_product.mpr ⟨mem.mpr (mem.mp hx).drop,
        code_mem ((mem.mp hx).legal.width_anti B) _ _ _ 0 (fun _ _ => Nat.zero_le _)⟩) hi
  rw [card_product,card_powersetCard,card_range,Nat.sub_zero] at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left (choose_bound hp A B)
    (show 0 ≤ count P A B k by unfold count; positivity))
  unfold count
  exact_mod_cast hc

def hit (P : Pins) (A B k m j : ℕ) :=
  (space P A B k).filter fun x => 0 < x (m+1) (j+1)

def gain (p q x y : ℝ) := cost p x y - cost q x y

theorem short_path (hp : p ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ico p 1)
    (hm : m ≤ A) (hj : j < B) :
    ((hit P A B (k+1) m j).card : ℝ) ≤
      (j+1) * (count P A B k * exp (cost p A B - gain p q m (B-j))) := by
  let t := part P A B k m
  have hs : hit P A B (k+1) m j ⊆ (range (j+1)).biUnion t := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨width B x m,mem_range.mpr ?_,mem_filter.mpr ⟨hx,rfl⟩⟩
    have := (mem.mp hx).legal.width_eq (i := m) hj
    omega
  have hb := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hb
  apply hb.trans
  have ht : (j:ℝ)+1 = (range (j+1)).card := by simp
  rw [ht,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro u hu
  have hu := mem_range.mp hu
  have he := Nat.cast_le (α := ℝ) |>.mpr (split_bound P k hm B u)
  rw [Nat.cast_mul,Nat.cast_mul] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (mul_le_mul (choose_bound ⟨hp.1.trans_le hq.1,hq.2⟩ _ _) (choose_bound hp _ _)
    (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp,Nat.cast_sub (by omega : u ≤ B),Nat.cast_sub hm]
  have h := log_le_log hp.1 hq.1
  unfold gain cost
  nlinarith [mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr
    (show u ≤ j by omega))) (sub_nonneg.mpr h)]
end

section
/-! The maximum term of a binomial expansion with integral mean. -/

variable {a b : ℕ} {p : ℝ}

def term (a b : ℕ) (p : ℝ) (i : ℕ) :=
  (1-p)^i * p^(a+b-i) * ((a+b).choose i : ℝ)

theorem adjacent {i : ℕ} (hi : i < a+b) :
    term a b p (i+1) * (p*(i+1)) =
      term a b p i * ((1-p)*((a:ℝ)+b-i)) := by
  have he : ((a+b).choose (i+1) : ℝ)*(i+1) = ((a+b).choose i : ℝ)*((a:ℝ)+b-i) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq (a+b) i)
    simpa only [Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_add,Nat.cast_one] using h
  unfold term
  rw [show a+b-i = a+b-(i+1)+1 by omega,pow_succ p,pow_succ]
  linear_combination (1-p)^i * p^(a+b-(i+1)) * (1-p) * p * he

theorem maximal (hp : p ∈ Set.Ioo (0:ℝ) 1) (he : p*(a+b) = b)
    (i : ℕ) (hi : i ≤ a+b) : term a b p i ≤ term a b p a := by
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  have ht (i : ℕ) : 0 ≤ term a b p i := by unfold term; positivity
  rcases le_total a i with h|h
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < p*((i:ℝ)+1) by positivity)
      rw [adjacent hi]
      apply mul_le_mul_of_nonneg_left _ (ht i)
      linarith only [he,h₀,Nat.cast_le (α := ℝ) |>.mpr h]
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i h ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (show 0 < p*((i:ℝ)+1) by positivity)
      rw [adjacent (by omega : i < a+b)]
      apply mul_le_mul_of_nonneg_left _ (ht i)
      have hu : (i:ℝ)+1 ≤ a := by exact_mod_cast h
      linarith only [he,hu,hp.2]

theorem mode (hp : p ∈ Set.Ioo (0:ℝ) 1) (he : p*(a+b) = b) :
    cost p a b - log ((a+b).choose a) ≤ log ((a:ℝ)+b+1) := by
  have hl := sum_le_sum (s := range (a+b+1)) fun i hi =>
    maximal hp he i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold term at hl
  rw [←add_pow,sub_add_cancel,one_pow,sum_const,card_range,nsmul_eq_mul,Nat.add_sub_cancel_left] at hl
  push_cast at hl
  have hh := log_le_log zero_lt_one hl
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  have hc : 0 < ((a+b).choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [log_one,log_mul (by positivity) (by positivity),log_mul (by positivity) hc.ne',
    log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
  unfold cost
  linarith
end

end AlternatingHeight.Stack

end

noncomputable section
open Real Set Filter
open scoped Topology
namespace AlternatingHeight.Stack

section
/-! Choose a tile shape and a layer spacing. The strict inequality below
survives both integer rounding and a small positive density of layers. -/

variable {r s u v x y p q : ℝ} {a b : ℕ}

theorem improve (hp : p ∈ Ioo (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y) < y) : ∃ q ∈ Ioo p 1, 0 < gain p q x y := by
  let q := y/(x+y)
  have hq : p < q := (lt_div_iff₀ (by positivity)).mpr he
  have hq' : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp' := hp.1
  have ha := sub_pos.mpr hp.2
  have hb := sub_pos.mpr hq'
  have hc := hp'.trans hq
  have h₁ := log_lt_sub_one_of_pos (div_pos hp' hc)
    (ne_of_lt (div_lt_one hc |>.mpr hq))
  have h₂ := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div hp'.ne' hc.ne'] at h₁
  rw [log_div ha.ne' hb.ne'] at h₂
  have h₃ : y * (p/q-1) + x * ((1-p)/(1-q)-1) = 0 := by
    have he : y = (x+y)*q := by unfold q; field_simp
    have hf : x = (x+y)*(1-q) := by linarith
    calc
      _ = (x+y)*q * (p/q-1) + (x+y)*(1-q)*((1-p)/(1-q)-1) := by
        rw [←he,←hf]
      _ = 0 := by field_simp; ring
  refine ⟨q,⟨hq,hq'⟩,?_⟩
  unfold gain cost
  linarith only [h₃,mul_lt_mul_of_pos_left h₁ hy,mul_le_mul_of_nonneg_left h₂ hx.le]

theorem margin (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (h : x/r+y/s < 1) :
    ∃ u ∈ Ioo x r, ∃ v ∈ Ioo y s, ∃ q ∈ Ioo (v/(u+v)) 1,
      0 < gain (v/(u+v)) q x (v-y) := by
  have ht : ∀ᶠ c in 𝓝[<] (1:ℝ), x/(r*c)+y/(s*c) < 1 := by
    have hc : ContinuousAt (fun c => x/(r*c)+y/(s*c)) (1:ℝ) := by fun_prop (disch := positivity)
    exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  have hpos : ∀ᶠ c in 𝓝[<] (1:ℝ), 0 < c :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ c in 𝓝[<] (1:ℝ), c < 1 := self_mem_nhdsWithin
  obtain ⟨c,hc,hcp,hd⟩ := (hlt.and (hpos.and ht)).exists
  let u := r*c
  let v := s*c
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hx' : x < u := (div_lt_one hu).mp (by
    change x/u+y/v < 1 at hd
    linarith [div_pos hy hv])
  have hy' : y < v := (div_lt_one hv).mp (by
    change x/u+y/v < 1 at hd
    linarith [div_pos hx hu])
  refine ⟨u,⟨hx',mul_lt_of_lt_one_right hr hc⟩,v,⟨hy',mul_lt_of_lt_one_right hs hc⟩,
    improve ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩ hx
      (sub_pos.mpr hy') ?_⟩
  change x/u+y/v < 1 at hd
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  field_simp at hd
  linarith
end

section
/-! Choose fixed integer dimensions with a strict exponential margin. -/

variable {r s u v x y p q t : ℝ} {a b : ℕ}

theorem scaled_tile (hp : p ∈ Ioo (0:ℝ) 1) (he : p*(a+b) = b)
    (ht : 0 < t) :
    cost p (a*t) (b*t) - t * log ((a+b).choose a) ≤ t * log ((a:ℝ)+b+1) := by
  have h := mul_le_mul_of_nonneg_left (mode hp he) ht.le
  unfold cost at *
  linarith

theorem floor_ratio {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n : ℕ => (⌊w*n⌋₊ : ℝ) / n) atTop (𝓝 w) :=
  (tendsto_nat_floor_mul_div_atTop hw.le).comp tendsto_natCast_atTop_atTop

theorem design (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (h : x/r+y/s < 1) :
    ∃ a > (0:ℕ), ∃ b > (0:ℕ), ∃ t > (0:ℝ), ∃ p ∈ Ioo (0:ℝ) 1, ∃ q ∈ Ico p 1,
      a*t ∈ Ioo x r ∧ b*t ∈ Ioo y s ∧
      2 * (cost p (a*t) (b*t) - t * log ((a+b).choose a)) < gain p q x (b*t-y) := by
  obtain ⟨u,hu,v,hv,q,hq,hg⟩ := margin hr hs hx hy h
  have hu' := hx.trans hu.1
  have hv' := hy.trans hv.1
  have hp : v/(u+v) ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  let a (n : ℕ) := ⌊u*n⌋₊
  let b (n : ℕ) := ⌊v*n⌋₊
  let p (n : ℕ) := (b n/n:ℝ)/(a n/n+b n/n)
  have h₁ := floor_ratio hu'
  have h₂ := floor_ratio hv'
  have h₃ : Tendsto p atTop (𝓝 (v/(u+v))) :=
    h₂.div (h₁.add h₂) (by positivity)
  have h₄ : Tendsto (fun n : ℕ => gain (p n) q x (b n/n-y)) atTop
      (𝓝 (gain (v/(u+v)) q x (v-y))) := by
    have ha := sub_pos.mpr hp.2
    have hb := hp.1
    unfold gain cost
    exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub h₃).log ha.ne')).add
      ((h₂.sub_const _).mul (h₃.log hb.ne'))).neg.sub
      (tendsto_const_nhds.add ((h₂.sub_const _).mul_const _)).neg
  let z (n : ℕ) := (a n:ℝ)+b n+1
  have hz : Tendsto z atTop atTop := by
    have ht : Tendsto a atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hu')
    exact tendsto_atTop_mono (f := fun n => (a n:ℝ)) (fun n => by unfold z; linarith [Nat.cast_nonneg (α := ℝ) (b n)])
      (tendsto_natCast_atTop_atTop.comp ht)
  have hl : Tendsto (fun n : ℕ => 2*(log (z n)/n)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => z n/n) atTop (𝓝 (u+v+0)) := by
      simpa only [z,add_div] using (h₁.add h₂).add (tendsto_const_div_atTop_nhds_zero_nat 1)
    have hh := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hz).mul hi).const_mul 2
    rw [zero_mul,mul_zero] at hh
    apply hh.congr
    intro n
    have hzz : 0 < z n := by unfold z; positivity
    simp only [Function.comp_apply,id]
    field_simp
  obtain ⟨n,hn,ha,hb,hp',hpq,hg'⟩ := ((eventually_gt_atTop 0).and
    ((h₁.eventually (Ioo_mem_nhds hu.1 hu.2)).and
    ((h₂.eventually (Ioo_mem_nhds hv.1 hv.2)).and
    ((h₃.eventually (Ioo_mem_nhds hp.1 hp.2)).and
    ((h₃.eventually_lt_const hq.1).and (hl.eventually_lt h₄ hg)))))).exists
  change (a n:ℝ)/n ∈ Ioo x r at ha
  change (b n:ℝ)/n ∈ Ioo y s at hb
  have hna : 0 < (a n:ℝ) := by simpa using (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (hx.trans ha.1)
  have hnb : 0 < (b n:ℝ) := by simpa using (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (hy.trans hb.1)
  refine ⟨a n,by exact_mod_cast hna,b n,by exact_mod_cast hnb,(n:ℝ)⁻¹,by positivity,p n,hp',
    q,⟨hpq.le,hq.2⟩,by rwa [←div_eq_mul_inv],by rwa [←div_eq_mul_inv],?_⟩
  have he : p n * (a n+b n) = (b n:ℝ) := by
    unfold p
    field_simp
  have ht := scaled_tile hp' he (show 0 < (n:ℝ)⁻¹ by positivity)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [←div_eq_mul_inv,inv_mul_eq_div]
  exact hg'
end

end AlternatingHeight.Stack

end

noncomputable section
open Finset
open scoped Classical
namespace AlternatingHeight.Stack

section
/-! A rectangular tile carries one freely chosen monotone path. Place tiles
on spaced diagonals so all choices at all levels are compatible. -/

abbrev Tile (a b : ℕ) := ↥(powersetCard a (range (a+b)))

variable {a b k L : ℕ} {u v : Tile a b}

def rank (s : Tile a b) := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

theorem slope (s : Tile a b) {i j : Fin a} (he : i ≤ j) :
    rank s i + j.val ≤ rank s j + i.val := by
  cases a with
  | zero => exact Fin.elim0 i
  | succ a =>
  induction j using Fin.induction with
  | zero =>
    rw [show i = 0 by exact le_antisymm he (Fin.zero_le _)]
  | succ j ih =>
    by_cases hi : i ≤ j.castSucc
    · have h := (rank s).strictMono j.castSucc_lt_succ
      have := ih hi
      simp only [Fin.val_castSucc,Fin.val_succ] at this ⊢
      omega
    · have e : i = j.succ := by
        apply Fin.ext
        simp only [Fin.le_def,Fin.val_castSucc,Fin.val_succ] at he hi ⊢
        omega
      rw [e]

theorem rank_range (s : Tile a b) (i : Fin a) :
    i.val ≤ rank s i ∧ rank s i ≤ b+i.val := by
  have hi := i.isLt
  let m : Fin a := ⟨a-1,by omega⟩
  have hr : rank s m < a+b := mem_range.mp
    ((mem_powersetCard.mp s.property).1 (orderEmbOfFin_mem ..))
  have := slope s (show i ≤ m by simp only [Fin.le_def,m]; omega)
  have := slope s (show (⟨0,by omega⟩ : Fin a) ≤ i by exact Nat.zero_le _)
  simp only [m] at *
  omega

def high (s : Tile a b) (i j : ℕ) := ∃ h : i < a, i+b ≤ rank s ⟨i,h⟩ + j

theorem high_mono (s : Tile a b) {i j i' j' : ℕ}
    (hi : i ≤ i') (hj : j ≤ j') (hi' : i' < a) (h : high s i j) : high s i' j' := by
  obtain ⟨h,e⟩ := h
  have := slope s (i := ⟨i,h⟩) (j := ⟨i',hi'⟩) hi
  simp only at this
  exact ⟨hi',by omega⟩

theorem tile_ext (h : ∀ i < a, ∀ j < b, high u i j ↔ high v i j) : u = v := by
  have ht (s t : Tile a b) (hs : ∀ i < a, ∀ j < b, high s i j → high t i j)
      (i : Fin a) : rank s i ≤ rank t i := by
    have := rank_range s i
    have := rank_range t i
    by_contra! e
    rcases i with ⟨i,hi⟩
    simp only at *
    let j := i+b-rank s ⟨i,hi⟩
    obtain ⟨_,hj⟩ := hs i hi j (by unfold j; omega) ⟨hi,by unfold j; omega⟩
    unfold j at hj
    omega
  have he : (rank u : Fin a → ℕ) = rank v := funext fun i =>
    le_antisymm (ht _ _ (fun i hi j hj => (h i hi j hj).mp) i)
      (ht _ _ (fun i hi j hj => (h i hi j hj).mpr) i)
  apply Subtype.ext
  have hv := congrArg (fun f : Fin a → ℕ => univ.image f) he
  simpa only [rank,image_orderEmbOfFin_univ] using hv

abbrev Data (a b k L : ℕ) := Fin k → Fin L → Tile a b

def diag (a b i j : ℕ) := i/a + j/b

def readTile (D : Data a b k L) (r x i j : ℕ) : Prop :=
  ∃ hr : r < k, ∃ hx : x < L, high (D ⟨r,hr⟩ ⟨x,hx⟩) i j

def low (L z : ℕ) := (z+1-L)/3

def tier (D : Data a b k L) (z x i j : ℕ) : ℕ :=
  let r := low L z
  r + if z = L + 3*r + 1 ∧ readTile D r (x-(r+1)) i j then 1 else 0

def level (D : Data a b k L) (i j : ℕ) :=
  tier D (diag a b i j) (i/a) (i%a) (j%b)

def fill (D : Data a b k L) (i j : ℕ) := min (min (min i j) k) (level D i j)

theorem level_range (D : Data a b k L) (i j : ℕ) :
    low L (diag a b i j) ≤ level D i j ∧ level D i j ≤ low L (diag a b i j + 1) := by
  simp only [level,tier]
  split_ifs <;> unfold low at * <;> omega

theorem fill_legal (D : Data a b k L) (ha : 0 < a) (hb : 0 < b) :
    Legal (fill D) := by
  have div (w x y : ℕ) (hw : 0 < w) : x/w ≤ y/w + (x-y) := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hw,Nat.succ_mul,Nat.add_mul]
    have hz := Nat.lt_mul_div_succ y hw
    rw [Nat.mul_succ,Nat.mul_comm w] at hz
    have hh := Nat.mul_le_mul_left (x-y) hw
    rw [Nat.mul_one] at hh
    omega
  intro i j p q
  have h₁ := level_range D i j
  have h₂ := level_range D p q
  have hi := div a i p ha
  have hj := div b j q hb
  simp only [low,diag] at h₁ h₂
  suffices level D i j ≤ level D p q + (i-p) + (j-q) by
    unfold fill
    omega
  by_cases h : i ≤ p ∧ j ≤ q ∧ i/a = p/a ∧ j/b = q/b
  · obtain ⟨hu,hv,he,hf⟩ := h
    have hm : level D i j ≤ level D p q := by
      simp only [level,diag,he,hf,tier]
      split
      · next ha' =>
          have hi' : i%a ≤ p%a := by
            have hh := Nat.div_add_mod i a
            rw [he] at hh
            have := Nat.div_add_mod p a
            omega
          have hj' : j%b ≤ q%b := by
            have hh := Nat.div_add_mod j b
            rw [hf] at hh
            have := Nat.div_add_mod q b
            omega
          obtain ⟨hz,hr,hx,hh⟩ := ha'
          apply Nat.add_le_add_left
          apply le_of_eq
          symm
          apply ite_eq_left
          exact ⟨hz,hr,hx,high_mono _ hi' hj' (Nat.mod_lt _ ha) hh⟩
      · omega
    omega
  · omega
end

section
/-! The tiling gives a lower bound for any pin set beyond the last diagonal. -/

variable {a b k L A B : ℕ} {P : Pins}

theorem high_read (D : Data a b k L) (r : Fin k) (x : Fin L)
    {i j : ℕ} (hi : i < a) (hj : j < b) :
    r.val < fill D (i+a*(r.val+1+x.val)) (j+b*(2*r.val+(L-x.val))) ↔
      high (D r x) i j := by
  let u := r.val+1+x.val
  let v := 2*r.val+(L-x.val)
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have h₁ : r.val < i+a*u := by
    have h := Nat.mul_le_mul_right u ha
    rw [Nat.one_mul] at h
    unfold u at *
    omega
  have h₂ : r.val < j+b*v := by
    have h := Nat.mul_le_mul_right v hb
    rw [Nat.one_mul] at h
    unfold v at *
    omega
  change r.val < fill D (i+a*u) (j+b*v) ↔ _
  have he : low L (u+v) = r.val := by unfold low u v; omega
  simp only [fill,level,diag,Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,lt_min_iff,h₁,h₂,r.isLt,true_and]
  simp only [tier,he,show u-(r.val+1) = x.val by unfold u; omega]
  have hr : readTile D r x i j ↔ high (D r x) i j := by
    exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨r.isLt,x.isLt,h⟩⟩
  simp only [hr,
    show u+v = L+3*r.val+1 by unfold u v; omega,true_and]
  split_ifs with h <;> simp [h]

theorem fill_injective : Function.Injective (@fill a b k L) := by
  intro D E h
  funext r x
  apply tile_ext
  intro i hi j hj
  rw [←high_read D r x hi hj,h,high_read E r x hi hj]

theorem fill_flat (D : Data a b k L) {i j : ℕ} (h : L+3*k ≤ diag a b i j) :
    fill D i j = min (min i j) k := by
  have ht := (level_range D i j).1
  unfold low at ht
  exact min_eq_left (by omega)

theorem packed (ha : 0 < a) (hb : 0 < b)
    (hA : a*(L+3*k) ≤ A) (hB : b*(L+3*k) ≤ B)
    (hp : ∀ i j, P i j → k ≤ i ∧ k ≤ j ∧ L+3*k ≤ diag a b i j) :
    ((a+b).choose a : ℝ)^(L*k) ≤ count P A B k := by
  have h₁ : k ≤ A := by have := Nat.mul_le_mul_right (L+3*k) ha; omega
  have h₂ : k ≤ B := by have := Nat.mul_le_mul_right (L+3*k) hb; omega
  have hm (D : Data a b k L) : Admits P A B k (fill D) := by
    refine ⟨fill_legal D ha hb,fun _ _ => min_le_left ..,?_,?_⟩
    · intro i j
      by_cases h : i ≤ A ∧ j ≤ B
      · rw [min_eq_left h.1,min_eq_left h.2]
      have he (x y : ℕ) (hl : A ≤ x ∨ B ≤ y) : L+3*k ≤ diag a b x y := by
        rw [diag]
        rcases hl with hl|hl
        · exact ((Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm ..).le.trans
            (hA.trans hl))).trans (Nat.le_add_right ..)
        · exact ((Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_comm ..).le.trans
            (hB.trans hl))).trans (Nat.le_add_left ..)
      rw [fill_flat D (he _ _ (by omega)),fill_flat D (he _ _ (by omega))]
      omega
    · intro i j h
      obtain ⟨hi,hj,h⟩ := hp i j h
      rw [fill_flat _ h,min_eq_right (le_min hi hj)]
  have hc := Fintype.card_le_of_injective (fun D : Data a b k L =>
    (⟨fill D,mem.mpr (hm D)⟩ : ↥(space P A B k))) (fun _ _ h => fill_injective (congrArg Subtype.val h))
  simp only [Data,Tile,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powersetCard,
    card_range,←pow_mul] at hc
  unfold count
  exact_mod_cast hc
end

end AlternatingHeight.Stack
