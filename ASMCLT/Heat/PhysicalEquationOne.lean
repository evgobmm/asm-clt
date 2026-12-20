module

public import ASMCLT.Heat.PhysicalFactorApprox
public import ASMCLT.Heat.PhysicalEquationMass

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Edge.ShortField
open Moves

section
/-! Deterministic incidence bounds for short moves with a prescribed endpoint. -/

variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {L T : ℝ}

local notation "Mark" => Edge (Board (sites n) W)

def pool (R : Rank (Board (sites n) W)) (L : ℝ) (i : Bool) (x : Board (sites n) W) :=
  univ.filter fun e : Mark => e.side i = x ∧ R.graph.len e ≤ L

theorem mem_pool {i : Bool} {x : Board (sites n) W} {e : Mark} :
    e ∈ pool R L i x ↔ e.side i = x ∧ R.graph.len e ≤ L := by simp [pool]

def count (L : ℝ) : ℕ := 2^((2*⌈L⌉₊+1)^2)

def cost (L : ℝ) : ℝ := (count L : ℝ) * (4*L)

theorem cost_nonneg (hL : 0 < L) : 0 ≤ cost L := by unfold cost; positivity

private theorem hits (h : LocalRule R) {i : Bool} {x : Board (sites n) W}
    (A : Finset Mark) (ha : A ⊆ pool R L i x) (p : Lattice) :
    #{e ∈ A | p ∈ e.support} ≤ count L := by
  have hm : #{e ∈ A | p ∈ e.support} ≤ #((Sweep.square p ⌈L⌉₊).powerset) := by
    refine card_le_card_of_injOn Edge.support ?_ ?_
    · intro e he
      obtain ⟨he,hp⟩ := mem_filter.mp he
      have hl := (mem_pool.mp (ha he)).2
      rw [h.len] at hl
      have hk : #e.support ≤ ⌈L⌉₊ := by exact_mod_cast hl.trans (Nat.le_ceil L)
      apply mem_powerset.mpr
      intro q hq
      have hx := small_diam hp hq
      unfold Sweep.Inside at hx
      apply Sweep.mem_square.mpr
      omega
    · intro e he f hf hef
      exact eq_of_support ((mem_pool.mp (ha (mem_filter.mp he).1)).1.trans
        (mem_pool.mp (ha (mem_filter.mp hf).1)).1.symm) hef
  rwa [card_powerset,Triangle.card_square] at hm

private theorem mass_cover (h : LocalRule R) (hL : 0 < L) {i : Bool}
    {x : Board (sites n) W} (A : Finset Mark) (ha : A ⊆ pool R L i x)
    (V : Finset Lattice) (hv : ∀ e ∈ A, ∃ p ∈ V, p ∈ e.support) :
    ∑ e ∈ A, R.graph.mass e ≤ cost L * #V := by
  have hh : #A ≤ #V * count L := by
    calc
      _ ≤ #(V.biUnion fun p => A.filter (fun e => p ∈ e.support)) := by
        apply card_le_card
        intro e he
        obtain ⟨p,hp,hq⟩ := hv e he
        exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨he,hq⟩⟩
      _ ≤ ∑ p ∈ V, #{e ∈ A | p ∈ e.support} := card_biUnion_le
      _ ≤ ∑ _ ∈ V, count L := sum_le_sum fun p _ => hits h A ha p
      _ = _ := by simp
  calc
    _ ≤ ∑ _ ∈ A, 4*L := sum_le_sum fun e he => mul_le_mul (h.mult e)
      (mem_pool.mp (ha he)).2 (R.graph.len_pos e).le (by norm_num)
    _ = (#A:ℝ) * (4*L) := by simp
    _ ≤ ((#V:ℝ) * count L) * (4*L) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ = _ := by unfold cost; ring

theorem pool_mass (h : LocalRule R) (hL : 0 < L) (i : Bool) (x : Board (sites n) W) :
    ∑ e ∈ pool R L i x, R.graph.mass e ≤ cost L * (n:ℝ)^2 := by
  refine (mass_cover h hL _ (Subset.refl (pool R L i x)) (sites n) ?_).trans
    (mul_le_mul_of_nonneg_left (Outer.card_sites_le n) (cost_nonneg hL))
  intro e _
  obtain ⟨p,hp⟩ := card_pos.mp e.support_pos
  exact ⟨p,e.support_free hp,hp⟩

theorem near_mass (h : LocalRule R) (hL : 0 < L) (i : Bool) (x : Board (sites n) W)
    (f : Mark) :
    ∑ e ∈ pool R L i x with ¬ e.Far f, R.graph.mass e ≤
      9 * cost L * R.graph.len f := by
  let V := f.support.biUnion fun p => Sweep.square p 1
  have hv : #V ≤ #f.support * 9 := by
    apply card_biUnion_le.trans
    simp [Triangle.card_square]
  rw [h.len]
  refine (mass_cover h hL _ (filter_subset _ (pool R L i x)) V ?_).trans ?_
  · intro e he
    have hh := (mem_filter.mp he).2
    unfold Far at hh
    push Not at hh
    obtain ⟨p,hp,q,hq,hd⟩ := hh
    exact ⟨p,mem_biUnion.mpr ⟨q,hq,Sweep.mem_square.mpr (by
      have := abs_nonneg (p.1-q.1)
      have := abs_nonneg (p.2-q.2)
      omega)⟩,hp⟩
  · have hv' : (#V:ℝ) ≤ #f.support * (9:ℝ) := by exact_mod_cast hv
    exact (mul_le_mul_of_nonneg_left hv' (cost_nonneg hL)).trans_eq (by ring)
end

section
/-! Transport short distant marks across a move, retaining their weights. -/

variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {L T : ℝ}

local notation "Mark" => Edge (Board (sites n) W)

local notation "Rect" => Crossing (Far (S := sites n) (W := W))

def fiber (R : Rank (Board (sites n) W)) (L : ℝ) (f : Mark) (i : Bool) :=
  univ.filter fun s : Rect => s.f = f ∧ s.i = i ∧ s.j = false ∧ R.graph.len s.e ≤ L

private theorem left (R : Rank (Board (sites n) W)) (L : ℝ) (f : Mark) (i : Bool)
    (U : Mark → ℝ) :
    ∑ s ∈ fiber R L f i, U s.e = ∑ e ∈ pool R L i f.lo with e.Far f, U e := by
  refine sum_bij (fun s _ => s.e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    obtain ⟨hf,hi,hj,hl⟩ := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_pool.mpr ⟨?_,hl⟩,hf ▸ s.sep⟩
    rw [← hi,s.sq.common,hf,hj,side_false]
  · intro s hs t ht he
    obtain ⟨hf,hi,hj,_⟩ := (mem_filter.mp hs).2
    obtain ⟨hf',hi',hj',_⟩ := (mem_filter.mp ht).2
    apply Crossing.key_inj
    rw [Crossing.key,Crossing.key,he,hf,hf',hi,hi',hj,hj']
  · intro e he
    obtain ⟨hm,hd⟩ := mem_filter.mp he
    obtain ⟨hx,hl⟩ := mem_pool.mp hm
    obtain ⟨g,k,h⟩ := hd.square (j := false) hx
    exact ⟨⟨e,f,g,k,i,false,h,hd⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl,rfl,hl⟩,rfl⟩

private def reverse (s : Rect) : Rect :=
  ⟨s.g,s.f,s.e,s.k,s.i,!s.j,s.sq.swap_row,s.sq.swap_row.far⟩

private theorem right (R : Rank (Board (sites n) W)) (L : ℝ) (f : Mark) (i : Bool)
    (U : Mark → ℝ) :
    ∑ s ∈ fiber R L f i, U s.g = ∑ e ∈ pool R L i f.hi with e.Far f, U e := by
  refine sum_bij (fun s _ => s.g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    obtain ⟨hf,hi,hj,hl⟩ := (mem_filter.mp hs).2
    rw [(s.sq.same_rank R).1] at hl
    refine mem_filter.mpr ⟨mem_pool.mpr ⟨?_,hl⟩,hf ▸ s.sq.swap_row.far⟩
    rw [← hi,← s.sq.col,hf,hj,Bool.not_false,side_true]
  · intro s hs t ht he
    obtain ⟨hf,hi,hj,_⟩ := (mem_filter.mp hs).2
    obtain ⟨hf',hi',hj',_⟩ := (mem_filter.mp ht).2
    have hh : reverse s = reverse t := by
      apply Crossing.key_inj
      simp only [Crossing.key,reverse,he,hf,hf',hi,hi',hj,hj']
    apply Crossing.key_inj
    rw [Crossing.key,Crossing.key,show s.e = t.e from congrArg Crossing.g hh,
      hf,hf',hi,hi',hj,hj']
  · intro e he
    obtain ⟨hm,hd⟩ := mem_filter.mp he
    obtain ⟨hx,hl⟩ := mem_pool.mp hm
    obtain ⟨g,k,h⟩ := hd.square (j := true) hx
    rw [(h.same_rank R).1] at hl
    exact ⟨⟨g,f,e,k,i,false,h.swap_row,h.swap_row.far⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,rfl,rfl,hl⟩,rfl⟩

def term (R : Rank (Board (sites n) W)) (T : ℝ) (q Q : Mark → ℝ) (e : Mark) :=
  R.graph.mass e * (q e * clip T (Q e))

def toll (R : Rank (Board (sites n) W)) (Q : Mark → ℝ) (s : Rect) :=
  R.graph.mass s.e * (Q s.e - Q s.g)^2

theorem toll_nonneg (R : Rank (Board (sites n) W)) (Q : Mark → ℝ) (s : Rect) :
    0 ≤ toll R Q s := mul_nonneg (R.graph.mass_pos _).le (sq_nonneg _)

theorem term_diff {q : Mark → ℝ} (R : Rank (Board (sites n) W)) (T : ℝ)
    (hq : ∀ e : Mark, |q e| ≤ 1) (hs : ∀ e g : Mark, e.SameMark g → q e = q g) (Q : Mark → ℝ)
    (s : Rect) :
    (term R T q Q s.g - term R T q Q s.e)^2 ≤ R.graph.mass s.e * toll R Q s := by
  obtain ⟨hl,hm⟩ := s.sq.same_rank R
  have hh : R.graph.mass s.g = R.graph.mass s.e := by
    rw [Network.mass,Network.mass,hl,hm]
  have hh' : |q s.e * (clip T (Q s.g) - clip T (Q s.e))| ≤ |Q s.e - Q s.g| := by
    rw [abs_mul,abs_sub_comm (Q s.e)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq s.e)).trans (clip_diff _ _ _)
  unfold term toll
  rw [hh,← hs _ _ s.sq.horiz,← mul_sub,← mul_sub,mul_pow]
  rw [← mul_assoc (R.graph.mass s.e) (R.graph.mass s.e),← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh' 2

theorem far_sq {q : Mark → ℝ} (h : LocalRule R) (hL : 0 < L) (T : ℝ)
    (hq : ∀ e : Mark, |q e| ≤ 1) (hs : ∀ e g : Mark, e.SameMark g → q e = q g)
    (Q : Mark → ℝ) (f : Mark) (i : Bool) :
    ((∑ e ∈ pool R L i f.hi with e.Far f, term R T q Q e) -
      ∑ e ∈ pool R L i f.lo with e.Far f, term R T q Q e)^2 ≤
      cost L * (n:ℝ)^2 * ∑ s ∈ fiber R L f i, toll R Q s := by
  rw [← left R L f i,← right R L f i,← sum_sub_distrib]
  have hm : ∑ s ∈ fiber R L f i, R.graph.mass s.e ≤ cost L * (n:ℝ)^2 := by
    rw [left R L f i]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun e _ _ => (R.graph.mass_pos e).le)).trans (pool_mass h hL i f.lo)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sum_nonneg
    (fun s _ => toll_nonneg R Q s)))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => (R.graph.mass_pos s.e).le)
    (fun s _ => toll_nonneg R Q s) (fun s _ => term_diff R T hq hs Q s)
end

section
/-! The local part of the jump grows at most linearly in its length.
The remaining part is controlled by the parallel links. -/

variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {L T : ℝ}

local notation "Mark" => Edge (Board (sites n) W)

def sideRead (R : Rank (Board (sites n) W)) (L T : ℝ) (q Q : Mark → ℝ) (i : Bool)
    (x : Board (sites n) W) :=
  ∑ e ∈ pool R L i x, term R T q Q e

theorem read_eq (R : Rank (Board (sites n) W)) (L T : ℝ) (q Q : Mark → ℝ)
    (x : Board (sites n) W) :
    R.graph.read (q * R.graph.trim L T Q) x =
      (sideRead R L T q Q false x + sideRead R L T q Q true x)/2 := by
  simp only [Network.read,sideRead,pool,sum_filter,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro e _
  change ((if e.lo = x then R.graph.mass e else 0) +
    (if e.hi = x then R.graph.mass e else 0)) * _ / 2 = _
  simp only [side_false,side_true,Pi.mul_apply,Network.trim,term]
  by_cases hl : R.graph.len e ≤ L <;> by_cases ha : e.lo = x <;> by_cases hb : e.hi = x <;>
    simp [hl,ha,hb,add_mul]

private theorem near_abs {q : Mark → ℝ} (h : LocalRule R) (hL : 0 < L) (hT : 0 < T)
    (hq : ∀ e : Mark, |q e| ≤ 1) (Q : Mark → ℝ) (f : Mark) (i : Bool)
    (x : Board (sites n) W) :
    |∑ e ∈ pool R L i x with ¬e.Far f, term R T q Q e| ≤
      9 * cost L * R.graph.len f * T := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (near_mass h hL i x f) hT.le)
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [term,abs_mul,abs_of_pos (R.graph.mass_pos e),abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (hq e)).trans (clip_bound hT.le _))
    (R.graph.mass_pos e).le

def jumpCost (L T : ℝ) : ℝ := 2 * (18 * cost L * T)^2

private theorem side_sq {q : Mark → ℝ} (h : LocalRule R) (hL : 0 < L) (hT : 0 < T)
    (hq : ∀ e : Mark, |q e| ≤ 1) (hs : ∀ e g : Mark, e.SameMark g → q e = q g)
    (Q : Mark → ℝ) (f : Mark) (i : Bool) :
    (sideRead R L T q Q i f.hi - sideRead R L T q Q i f.lo)^2 ≤
      jumpCost L T * (R.graph.len f)^2 +
      2 * cost L * (n:ℝ)^2 * ∑ s ∈ fiber R L f i, toll R Q s := by
  let a (x : Board (sites n) W) := ∑ e ∈ pool R L i x with e.Far f, term R T q Q e
  let b (x : Board (sites n) W) := ∑ e ∈ pool R L i x with ¬ e.Far f, term R T q Q e
  have halve (x) : sideRead R L T q Q i x = a x + b x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hb : |b f.hi - b f.lo| ≤ 18 * cost L * T * R.graph.len f := by
    exact (abs_sub _ _).trans ((add_le_add (near_abs h hL hT hq Q f i f.hi)
      (near_abs h hL hT hq Q f i f.lo)).trans_eq (by ring))
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow] at hb'
  have ha : (a f.hi - a f.lo)^2 ≤ _ := far_sq h hL T hq hs Q f i
  rw [halve,halve,jumpCost]
  linarith only [ha,hb',sq_nonneg ((a f.hi - a f.lo) - (b f.hi - b f.lo))]

theorem jump_sq {q : Mark → ℝ} (h : LocalRule R) (hL : 0 < L) (hT : 0 < T)
    (hq : ∀ e : Mark, |q e| ≤ 1) (hs : ∀ e g : Mark, e.SameMark g → q e = q g)
    (Q : Mark → ℝ) (f : Mark) :
    let F := R.graph.read (q * R.graph.trim L T Q)
    (F f.hi - F f.lo)^2 ≤ jumpCost L T * (R.graph.len f)^2 +
      cost L * (n:ℝ)^2 * ((∑ s ∈ fiber R L f false, toll R Q s) +
        ∑ s ∈ fiber R L f true, toll R Q s) := by
  dsimp only
  rw [read_eq,read_eq]
  have a := side_sq h hL hT hq hs Q f false
  have b := side_sq h hL hT hq hs Q f true
  let F := sideRead R L T q Q
  linarith only [a,b,sq_nonneg
    ((F false f.hi - F false f.lo) - (F true f.hi - F true f.lo))]
end

section
/-! Each distant crossing is used at most once at each endpoint. -/

variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)} {L T : ℝ}

local notation "Mark" => Edge (Board (sites n) W)

local notation "Rect" => Crossing (Far (S := sites n) (W := W))

def paid (R : Rank (Board (sites n) W)) (L : ℝ) (Q : Mark → ℝ) (i : Bool) (f : Mark) :=
  R.graph.mult f / R.graph.len f * ∑ s ∈ fiber R L f i, toll R Q s

private theorem paid_le (R : Rank (Board (sites n) W)) (L : ℝ)
    (hr : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e) (Q : Mark → ℝ) (i : Bool) :
    ∑ f, paid R L Q i f ≤ 2 * R.graph.form R.z R.coeff Q := by
  refine le_trans ?_ (Crossing.parallel_cost (far := Far) R Q i hr)
  simp only [paid,fiber,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  have hn : 0 ≤ R.graph.mass s.e * R.graph.mult s.f / R.graph.len s.f * (Q s.e - Q s.g)^2 :=
    mul_nonneg (div_nonneg (mul_nonneg (R.graph.mass_pos _).le
      (R.graph.mult_pos _).le) (R.graph.len_pos _).le) (sq_nonneg _)
  rw [sum_eq_single s.f]
  · by_cases hi : s.i = i
    · rw [ite_eq_left hi]
      split
      · unfold toll; exact le_of_eq (by ring)
      · rw [mul_zero]; exact hn
    · simp [hi]
  · intro f _ hf
    simp [Ne.symm hf]
  · simp

private theorem edge_le {q : Mark → ℝ} (h : LocalRule R) (hL : 0 < L) (hT : 0 < T)
    (hq : ∀ e : Mark, |q e| ≤ 1) (hs : ∀ e g : Mark, e.SameMark g → q e = q g)
    (Q : Mark → ℝ) (f : Mark) :
    let F := R.graph.read (q * R.graph.trim L T Q)
    R.graph.mass f * (R.graph.d F f)^2 ≤ jumpCost L T * R.graph.mass f +
      cost L * (n:ℝ)^2 * (paid R L Q false f + paid R L Q true f) := by
  intro F
  have hl := R.graph.len_pos f
  have hp := div_nonneg (R.graph.mult_pos f).le hl.le
  have eq : R.graph.mass f * (R.graph.d F f)^2 =
      R.graph.mult f / R.graph.len f * (F f.hi - F f.lo)^2 := by
    change R.graph.mult f * R.graph.len f * ((F f.hi - F f.lo) / R.graph.len f)^2 = _
    field_simp
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (jump_sq h hL hT hq hs Q f) hp).trans_eq ?_
  unfold paid Network.mass
  field_simp

theorem energy_le {q : Mark → ℝ} (h : LocalRule R) (hL : 0 < L) (hT : 0 < T)
    (hr : ∀ e, 0 ≤ R.graph.kappa R.z R.coeff e)
    (hq : ∀ e : Mark, |q e| ≤ 1) (hs : ∀ e g : Mark, e.SameMark g → q e = q g)
    (Q : Mark → ℝ) :
    R.graph.energy (R.graph.read (q * R.graph.trim L T Q)) ≤
      jumpCost L T * (∑ f, R.graph.mass f) +
        cost L * (n:ℝ)^2 * (4 * R.graph.form R.z R.coeff Q) := by
  have ht := sum_le_sum (s := univ) (fun f _ => edge_le h hL hT hq hs Q f)
  simp only [sum_add_distrib,← mul_sum] at ht
  refine ht.trans (add_le_add (le_refl _) ?_)
  have hc := cost_nonneg hL
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [paid_le R L hr Q false,paid_le R L hr Q true]

theorem scaled_read (R : Rank (Board (sites n) W)) {b : ℝ} (hb : 0 < b)
    (c : ℝ) (F : Board (sites n) W → ℝ) :
    pair (fun _ => c) (b⁻¹ • F) (R.graph.A b (b⁻¹ • F)) = c / b * R.graph.energy F := by
  have hd : R.graph.D b (b⁻¹ • F) = R.graph.d F := by
    funext e
    simp only [Network.D_apply,Network.d,Pi.smul_apply,smul_eq_mul,← mul_sub,
      ← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
  rw [R.graph.dirichlet_pair c hb.ne',hd,pair_scale]
  simp only [pair,Network.energy,sq]
end

end AlternatingHeight.Heat.Edge.ShortField

end

noncomputable section
/-! A bounded sampled label acting on a smoothed board statistic
produces a slow board field after clipping the derivative and the length. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.Edge

open Moves Network

namespace ShortField

variable {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
  {L T ε C b c s : ℝ} {φ : Plane → ℝ}

theorem form_D (R : Rank (Board (sites n) W)) (b c : ℝ) (F : Board (sites n) W → ℝ) :
    c * R.graph.form R.z R.coeff (R.graph.D b F) =
      pair (fun _ => c) (R.graph.A b F) (R.graph.A b F) := by
  have hd : R.graph.D b F = R.graph.d (b • F) := by
    funext e
    simp only [D_apply,d,Pi.smul_apply,smul_eq_mul,← mul_sub,← mul_div_assoc]
  rw [hd,R.graph.form_d _ _ R.curl]
  simp only [Network.lap,← hd,R.graph.div_D,pair,sq,mul_sum]

theorem form_res (R : Rank (Board (sites n) W)) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    {F : Board (sites n) W → ℝ} (hF : pair (fun _ => c) F (R.graph.A b F) ≤ C) :
    c * R.graph.form R.z R.coeff (R.graph.D b (res (R.graph.A b) s F)) ≤ C / s := by
  have h := R.graph.A_prob hb hc
  have hd := h.res_close hs.le F
  rw [h.diff_eq hs.le,pair_smul,pair_comm _ (s • _),pair_smul] at hd
  rw [form_D,le_div_iff₀ hs,mul_comm]
  exact (le_of_mul_le_mul_left hd hs).trans hF

theorem sample_le (h : Bulk R ε) (hb : 0 < diffusive n) (hL : 0 < L) (hT : 0 < T)
    (hφ : ∀ x, |φ x| ≤ 1) (H : Board (sites n) W → ℝ)
    (hF : normalizer (sites n) W * R.graph.form R.z R.coeff (R.graph.D (diffusive n) H) ≤ C) :
    let u := R.graph.truncated (diffusive n) L T (sampled R φ) H
    pair (fun _ => normalizer (sites n) W) u (R.graph.A (diffusive n) u) ≤
      jumpCost L T * 6 + 4 * cost L * C := by
  intro u
  have he := energy_le h.toLocalRule hL hT h.kill (h.toLocalRule.sample_abs hφ)
    (fun e g hs => by
      rw [sampled,h.toLocalRule.avg_eq,h.toLocalRule.avg_eq,hs.support])
    (R.graph.D (diffusive n) H)
  have hc := normalizer_pos (sites n) W
  have hh := cost_nonneg hL
  have ht : 0 ≤ jumpCost L T := by unfold jumpCost; positivity
  unfold u truncated sample
  rw [scaled_read R hb]
  refine (mul_le_mul_of_nonneg_left he (div_nonneg hc.le hb.le)).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left h.total ht)
    (mul_le_mul_of_nonneg_left hF (show 0 ≤ 4 * cost L by positivity)))
  unfold totalMass normalizer diffusive
  rw [div_eq_mul_inv _ (_ * _),mul_inv_rev]
  unfold diffusive at hb
  have hn : (n:ℝ) ≠ 0 := by intro h; simp [h] at hb
  field_simp

end ShortField

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {l : Filter ℕ} {ε C : ℝ} {φ : Plane → ℝ}
    {H : ∀ n, Board (sites n) (W n) → ℝ}

theorem regular_direction (hl : l ≤ atTop) (h : ∀ᶠ n in l, Bulk (R n) ε)
    (hφ : ∀ z, |φ z| ≤ 1) (hh : BoardControl l (fun n => (R n).graph) diffusive (scale W) H C)
    (s : ℝ) (hs : 0 < s) :
    RegularDirection l (fun n => (R n).graph) diffusive (scale W) (labels R φ)
      (regularized (fun n => (R n).graph) diffusive H s) := by
  intro L T hL hT
  refine ⟨ShortField.jumpCost L T * 6 + 4 * ShortField.cost L * (C / s),?_⟩
  filter_upwards [h,diffusion_pos hl,hh.energy] with n hn hb he
  exact ShortField.sample_le hn hb hL hT hφ _
    (ShortField.form_res (R n) hb (normalizer_pos _ _) hs he)

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Factorization of the marked short-time pairing on the liquid.
Both the four-direction operator and the mixed operators need only a
uniform board-energy estimate in the four-direction network. -/

open ASM.Paper.Surface Filter Metric Finset
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Edge
open Moves Network

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {ε B a : ℝ} {f g : Plane → ℝ}
    {H : ∀ n, Board (sites n) (W n) → ℝ}

def Spreads (l : Filter ℕ) (R : ∀ n, Rank (Board (sites n) (W n))) : Prop :=
  ∀ (K : Set Plane), IsCompact K → (∀ x ∈ K, SmoothGrid.Regular x) →
    ∀ (q : ∀ n, Edge (Board (sites n) (W n)) → ℝ) (P F : ℝ),
    (∀ᶠ n in l, pair (scaledMass (R n)) (q n) (q n) ≤ P) →
    (∀ᶠ n in l, pair (scaledMass (R n)) (q n) (operator (R n) (q n)) ≤ F) →
    ∃ M : ℝ, 0 < M ∧ SpreadBound l (fun n => scaledLink (R n)) (fun _ => jumpSq K) q M

theorem physical_factor (hl : (U : Filter ℕ) ≤ atTop)
    (hε : 0 < ε) (h : ∀ᶠ n in (U : Filter ℕ), Bulk (R n) ε) (hs : Spreads (U : Filter ℕ) R)
    (hB : 0 ≤ B) (hb : ∀ᶠ n in (U : Filter ℕ), ∀ x, |H n x| ≤ B)
    (he : ∀ᶠ n in (U : Filter ℕ), pair (fun _ => scale W n) (H n)
      ((Board.rank (sites n) (W n)).graph.A (diffusive n) (H n)) ≤ B)
    (hm : Tendsto (fun n => 𝔼 x, H n x) (U : Filter ℕ) (𝓝 a))
    (hf : Effective.Test liquid f) (hg : Effective.Test liquid g) :
    Tendsto (markedPair (fun n => (R n).graph) diffusive (scale W)
      (fun n => operator (R n)) H (labels R f) (labels R g))
      (shortTime (U : Filter ℕ)) (𝓝 (a * physicalForm U R f g)) := by
  let Ω := tsupport f ∪ tsupport g
  have hΩ : IsCompact Ω := IsCompact.union hf.2.1 hg.2.1
  have hΩ' : Ω ⊆ liquid := Set.union_subset hf.2.2 hg.2.2
  have hf' : Effective.Test Ω f := ⟨hf.1,hf.2.1,Set.subset_union_left⟩
  have hg' : Effective.Test Ω g := ⟨hg.1,hg.2.1,Set.subset_union_right⟩
  obtain ⟨σ,hσ,hu⟩ := hΩ.exists_cthickening_subset_open open_liquid hΩ'
  let K := cthickening σ Ω
  have hk : IsCompact K := hΩ.cthickening
  obtain ⟨ρ,hρ,hv⟩ := hk.exists_cthickening_subset_open open_liquid hu
  let D := cthickening ρ K
  have hD : IsCompact D := hk.cthickening
  obtain ⟨hF,hsum,hH⟩ := centered_bounds hl h hb he
  obtain ⟨q,hp,hq⟩ := physical_poisson hl hε h (by positivity : 0 ≤ 2*B) hF hsum
  obtain ⟨M,_,hM⟩ := hs D hD (fun _ hx => SmoothGrid.liquid_regular (hv hx)) q _ _ hp.norm hq
  obtain ⟨A,hA,ha⟩ := hats_control hl h hk hu
  let C := max (max 6 (A+1)) (max (max (4*B) ((2*B)^4)) (2*B + 36864/ε * (2*B)^2))
  have hC : 6 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc : A+1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hH' := hH.mono (show _ ≤ C from (le_max_left _ _).trans (le_max_right _ _))
  have hp' := hp.mono (show _ ≤ C from (le_max_right _ _).trans (le_max_right _ _))
  have hr (x) (hx : x ∈ liquid) := SmoothGrid.liquid_regular hx
  obtain ⟨_,hf₀⟩ := score_bound hl h hr hf
  obtain ⟨_,hg₀⟩ := score_bound hl h hr hg
  apply (label_evolves hl h f).factor hH' hp' (by linarith) hm hf₀ hg₀
  exact physical_approx hl hε h hk hu hσ
    (fun x hx y => mem_cthickening_of_dist_le y x σ Ω hx) hD hv hρ
    (fun x hx y => mem_cthickening_of_dist_le y x ρ K hx)
    hf' hg' hq hM hA ha hC hc hH' (fun _ hφ => regular_direction hl h hφ hH')

section
variable (W : ∀ n, ASM n) {H : ∀ n, Board (sites n) (W n) → ℝ}

local notation "R₄" => fun n => Board.rank (sites n) (W n)

variable (T : Reflection) (hε : 0 < ε)
local notation "Rₘ" => fun n => Board.mixRank (sites n) (W n) T.allowed hε

end
end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! The lower board may be replaced by the endpoint average in a
resolvent pairing. The replacement uses fixed time before short time. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat

variable {ι : Type*} {T : ι → Type} [∀ n, Fintype (T n)] {l : Filter ι}
  {m F Y Z : ∀ n, T n → ℝ} {K : ∀ n, Module.End ℝ (T n → ℝ)} {C b : ℝ}

theorem MassClose.swap_res (hc : MassClose l m Y Z) (hr : ∀ᶠ i in l, Reversible (m i) (K i))
    (hf : ∀ᶠ i in l, pair (m i) (F i) (F i) ≤ C)
    (h : Tendsto (resPair m K F Y) (shortTime l) (𝓝 b)) :
    Tendsto (resPair m K F Z) (shortTime l) (𝓝 b) := by
  have hz : Tendsto (fun p => resPair m K F Y p - resPair m K F Z p) (shortTime l) (𝓝 0) := by
    apply shortTime.limit (f := fun t n => resPair m K F Y (t,n) - resPair m K F Z (t,n))
      (g := fun _ => 0) tendsto_const_nhds
    intro t ht
    unfold MassClose at hc
    have hd := hc.const_mul (C/t^2)
    rw [mul_zero] at hd
    apply zero_of_sq_le hd
    filter_upwards [hr,hf] with n hn hn'
    have h₁ : pair (m n) (K n (res (K n) t (F n))) (K n (res (K n) t (F n))) ≤ C/t^2 :=
      (le_div_iff₀' (by positivity)).mpr ((hn.op_bound ht.le _).trans hn')
    rw [resPair,resPair,hn.symm,hn.symm,← pair_sub]
    exact (pair_sq_le (fun e => (hn.mass_pos e).le) _ _).trans
      (mul_le_mul_of_nonneg_right h₁ (hn.sq_nonneg _))
  simpa only [sub_zero,sub_sub_cancel] using h.sub hz

namespace Edge
open Moves

private theorem bar_error {n : ℕ} {W : ASM n} {R : Rank (Board (sites n) W)}
    (hn : 0 < n) (h : LocalRule R) (H : Board (sites n) W → ℝ) :
    let d := R.graph.bar H - (fun e => H e.lo)
    pair (scaledMass R) d d ≤ pair (fun _ => normalizer (sites n) W) H (R.graph.A ((n:ℝ)^2) H)
      / (n:ℝ)^2 := by
  dsimp only
  rw [le_div_iff₀' (by positivity),R.graph.const_pair_A,pair,mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun e _ => ?_
  have he : R.graph.len e ≤ (n:ℝ) := by
    obtain ⟨a,d,l,ht⟩ := e.chain.straight
    rw [h.len,support_eq ht,ht.dir.card_segment]
    exact_mod_cast ht.length_le
  have hm := normalizer_pos (sites n) W
  have hs := R.graph.mass_pos e
  have hl := R.graph.len_pos e
  have hd : (R.graph.bar H - (fun e : Edge (Board (sites n) W) => H e.lo)) e = R.graph.len e * R.graph.d H e / 2 := by
    change (H e.lo + H e.hi)/2 - H e.lo = R.graph.len e * ((H e.hi-H e.lo)/R.graph.len e) / 2
    rw [mul_div_cancel₀ _ hl.ne']
    ring
  rw [hd,← sq,div_pow,mul_pow]
  simp only [scaledMass,Network.markWeight,Pi.smul_apply,smul_eq_mul]
  have hu := pow_le_pow_left₀ hl.le he 2
  field_simp
  nlinarith only [hu,sq_nonneg (n:ℝ)]

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
  {U : Ultrafilter ℕ} {δ B : ℝ} {f g : Plane → ℝ}
  {H : ∀ n, Board (sites n) (W n) → ℝ}

local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "R₄" => fun n => Board.rank (sites n) (W n)

theorem lower_close (hl : ℓ ≤ atTop) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (he : ∀ᶠ n in ℓ, pair (fun _ => scale W n) (H n)
      ((R₄ n).graph.A (diffusive n) (H n)) ≤ B) (hg : Effective.Test liquid g) :
    MassClose ℓ m₀ (fun n => labels R g n * (R n).graph.bar (H n))
      (fun n e => labels R g n e * H n e.lo) := by
  obtain ⟨D,_,hd⟩ := test_bound hg
  have ht : Tendsto (fun n : ℕ => 4*B/(n:ℝ)^2) ℓ (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.mono_left hl))
  have ht' := ht.const_mul (D^2)
  rw [mul_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
  · filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with _ hn hn'
    exact (hn.links hn').reversible.sq_nonneg _
  filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl,he] with n hn hn' he'
  have hu : pair (fun _ => scale W n) (H n) ((R n).graph.A (diffusive n) (H n)) ≤ 4*B :=
    (hn.four_compare (H n) (sq_nonneg _) (normalizer_pos _ _).le).trans
      (mul_le_mul_of_nonneg_left he' (by norm_num))
  let d := (R n).graph.bar (H n) - (fun e => H n e.lo)
  have h₁ := (bar_error hn' hn.toLocalRule (H n)).trans (div_le_div_of_nonneg_right hu (sq_nonneg _))
  have hh : labels R g n * (R n).graph.bar (H n) - (fun e => labels R g n e * H n e.lo) =
      d * labels R g n := by
    ext e
    simp only [d,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [hh]
  exact (mul_l2 (fun e => ((hn.links hn').mass_pos e).le) (hn.sample_abs hd) d).trans
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))

end Edge
end AlternatingHeight.Heat

end

noncomputable section
/-! Identify a single product for the mass and resolvent pairings. -/

open ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat.Edge
open Moves Network

variable {W : ∀ n, ASM n} {R : ∀ n, Rank (Board (sites n) (W n))}
    {U : Ultrafilter ℕ} {δ b B : ℝ} {f g : Plane → ℝ}
    {H : ∀ n, Board (sites n) (W n) → ℝ}
local notation "m₀" => fun n => scaledMass (R n)
local notation "A₀" => fun n => operator (R n)
local notation "ℓ" => (U : Filter ℕ)
local notation "R₄" => fun n => Board.rank (sites n) (W n)

theorem rev_bulk (hl : ℓ ≤ atTop) (h : ∀ᶠ n in ℓ, Bulk (R n) δ) :
    ∀ᶠ n in ℓ, Reversible (m₀ n) (A₀ n) := by
  filter_upwards [h,(eventually_gt_atTop 0).filter_mono hl] with _ hn hn'
  exact (hn.links hn').reversible

theorem label_res (hl : ℓ ≤ atTop) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hf : Effective.Test liquid f) (hg : Effective.Test liquid g) :
    Tendsto (resPair m₀ A₀ (labels R f) (labels R g))
      (shortTime ℓ) (𝓝 (physicalForm U R f g)) := by
  have hr := fun x (hx : x ∈ liquid) => SmoothGrid.liquid_regular hx
  obtain ⟨_,hf'⟩ := score_bound hl h hr hf
  obtain ⟨_,hg'⟩ := score_bound hl h hr hg
  exact (label_evolves hl h f).res_pair (diffusion_pos hl) (scale_pos W) (rev_bulk hl h) hf' hg'

theorem lower_res (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ)
    (hs : Spreads ℓ R) (hB : 0 ≤ B) (hb : ∀ᶠ n in ℓ, ∀ x, |H n x| ≤ B)
    (he : ∀ᶠ n in ℓ, pair (fun _ => scale W n) (H n) ((R₄ n).graph.A (diffusive n) (H n)) ≤ B)
    (hm : Tendsto (fun n => 𝔼 x, H n x) ℓ (𝓝 b))
    (hf : Effective.Test liquid f) (hg : Effective.Test liquid g) :
    Tendsto (resPair m₀ A₀ (labels R f) (fun n e => labels R g n e * H n e.lo))
      (shortTime ℓ) (𝓝 (b * physicalForm U R f g)) := by
  obtain ⟨D,_,hd⟩ := test_bound hf
  have hF : ∀ᶠ n in ℓ, pair (m₀ n) (labels R f n) (labels R f n) ≤ 6 * D^2 := by
    filter_upwards [h,rev_bulk hl h] with n hn hn'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.mass_bound (sq_nonneg _))
    rw [sum_mul]
    apply sum_le_sum
    intro e _
    rw [← sq]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr ((hn.sample_abs hd e).trans (le_abs_self _))) (hn'.mass_pos e).le
  refine (lower_close hl h he hg).swap_res (rev_bulk hl h) hF ?_
  apply (physical_factor hl hδ h hs hB hb he hm hf hg).congr'
  filter_upwards [shortTime.size.eventually (rev_bulk hl h)] with p hp
  rw [resPair,hp.symm]
  rfl

def avgLimit (U : Ultrafilter ℕ) (H : ∀ n, Board (sites n) (W n) → ℝ) :=
  limUnder (U : Filter ℕ) (fun n => 𝔼 x, H n x)

def lowTerm (R : ∀ n, Rank (Board (sites n) (W n))) (g : Plane → ℝ)
    (H : ∀ n, Board (sites n) (W n) → ℝ) (n : ℕ) (e : Edge (Board (sites n) (W n))) :=
  labels R g n e * H n e.lo

theorem one_product (D : MassLaw.Rule) (hr : ∀ n, D.Realizes (R n))
    (hl : ℓ ≤ atTop) (hδ : 0 < δ) (h : ∀ᶠ n in ℓ, Bulk (R n) δ) (hs : Spreads ℓ R)
    (hb : ∀ᶠ n in ℓ, (∀ x, |H n x| ≤ B) ∧
      pair (fun _ => scale W n) (H n) ((R₄ n).graph.A (diffusive n) (H n)) ≤ B)
    (hf : Effective.Test liquid f) (hg : Effective.Test liquid g) :
    let Y := lowTerm R g H - (avgLimit U H) • labels R g
    Tendsto (fun n => pair (m₀ n) (Y n) (labels R f n)) ℓ (𝓝 0) ∧
      Tendsto (resPair m₀ A₀ (labels R f) Y) (shortTime ℓ) (𝓝 0) := by
  have hh := hb.mono fun _ hn x => (hn.1 x).trans (le_abs_self _)
  have hm : Tendsto (fun n => 𝔼 x, H n x) ℓ (𝓝 (avgLimit U H)) := by
    apply bounded_ultralimit (a := -|B|) (b := |B|)
    filter_upwards [hh] with n hn
    exact abs_le.mp ((abs_expect_le ..).trans (expect_le univ_nonempty fun x _ => hn x))
  constructor
  · have hm' := (D.weighted_law hr hl Set.Subset.rfl (abs_nonneg B) hh hm hg hf).sub
      (((D.law W hr Set.Subset.rfl hg hf).mono_left hl).const_mul (avgLimit U H))
    have eq : (fun z => (g*f) z * D.activity z) = fun z => f z * D.activity z * g z := by
      ext z
      rw [Pi.mul_apply]
      ring
    rw [eq,sub_self] at hm'
    apply hm'.congr
    intro n
    simp only [Pi.sub_apply,Pi.smul_apply,pair_sub_left,pair_smul_left]
    rfl
  have hl' := lower_res hl hδ h hs (abs_nonneg B) hh
    (hb.mono fun _ hn => hn.2.trans (le_abs_self _)) hm hf hg
  have hz := hl'.sub ((label_res hl h hf hg).const_mul (avgLimit U H))
  rw [sub_self] at hz
  apply hz.congr
  intro p
  simp only [resPair,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,pair_sub,pair_smul]
  rfl

end AlternatingHeight.Heat.Edge
