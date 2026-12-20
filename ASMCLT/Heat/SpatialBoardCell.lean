module

public import ASMCLT.Heat.SpatialBoard

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Contour

section
/-! Sites near a move. Away from them, pit indicators are unchanged.
The move rate pays for the size of this neighborhood. -/

variable {n A : ℕ} {W : ASM n} {S T : Finset Lattice} {p : Lattice}
  {x y : Board S W} {e : Edge (Board S W)} {q : Edge (Board S W) → ℝ}
  {B a : ℝ} {t : Lattice → ℝ}
  {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ} {w m : ι → ℝ} {α D : ℝ}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)
local notation "R" => Board.rank S W

local notation "G" => Rank.graph (Board.rank S W)

open Sweep

def halo (e : E) : Finset Lattice :=
  e.support.biUnion fun b => Sweep.square b 1

theorem mem_halo : p ∈ halo e ↔ ∃ b ∈ e.support, b ∈ Sweep.square p 1 := by
  simp only [halo, mem_biUnion, mem_square, abs_sub_comm p.1, abs_sub_comm p.2]

theorem halo_card (e : E) : #(halo e) ≤ 9 * #e.support := by
  unfold halo
  refine card_biUnion_le.trans ?_
  simp only [Triangle.card_square, sum_const, smul_eq_mul]
  omega

theorem seed_equal (t : Lattice → ℝ) (hp : p ∉ halo e) :
    seed t e.lo p = seed t e.hi p := by
  by_cases hs : p ∈ sites n
  · have ho {b} (hb : b ∈ Moves.box n) (h : b ∈ Sweep.square p 1) :
        table e.hi.val b = table e.lo.val b :=
      e.outside hb fun h' => hp (mem_halo.mpr ⟨b,h',h⟩)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := neighbors hs
    simp only [seed, pits, mem_filter, pit, backFlat, ho (Moves.subset hs) (by simp [mem_square]),
      ho h₁ (by simp [mem_square,ex]), ho h₂ (by simp [mem_square,ey]),
      ho h₃ (by simp [mem_square,ex]), ho h₄ (by simp [mem_square,ey])]
  · simp [seed, pits, hs]

def rate (e : E) : ℝ := (G).mult e / (G).len e

theorem rate_nonneg (e : E) : 0 ≤ rate e :=
  div_nonneg ((G).mult_pos e).le ((G).len_pos e).le

theorem length_eq (e : E) : (G).len e = (#e.support : ℝ) := by
  obtain ⟨b,d,l,h⟩ := e.chain.straight
  rw [Edge.support_eq h,h.dir.card_segment]
  exact h.dist

theorem mass_lower (e : E) : 1 ≤ (G).mass e := by
  obtain ⟨b,d,l,h⟩ := e.chain.straight
  rw [Network.mass]
  change 1 ≤ (R).copies e.lo e.hi * (R).dist e.lo e.hi
  rw [h.copies,h.dist]
  have : (1 : ℝ) ≤ l := by exact_mod_cast h.pos
  split <;> linarith

theorem rate_card (e : E) : rate e * #(halo e) ≤ 18 := by
  obtain ⟨b,d,l,h⟩ := e.chain.straight
  have hm : (G).mult e ≤ 2 := by
    change (R).copies e.lo e.hi ≤ 2
    rw [h.copies]
    split <;> norm_num
  have hc : (#(halo e) : ℝ) ≤ 9 * (G).len e := by
    rw [length_eq]
    exact_mod_cast halo_card e
  refine (mul_le_mul_of_nonneg_left hc (rate_nonneg e)).trans ?_
  rw [rate,mul_comm 9, ← mul_assoc,div_mul_cancel₀ _ ((G).len_pos e).ne']
  linarith

theorem energy_eq (F : V → ℝ) : (G).energy F =
    ∑ e : E, rate e * (F e.hi - F e.lo)^2 := by
  refine sum_congr rfl fun e _ => ?_
  change (G).mult e * (G).len e * ((F e.hi - F e.lo) / (G).len e)^2 = _
  rw [rate]
  have := (G).len_pos e
  field_simp

theorem halo_incident (hA : 0 < A) (x : V) (p : Lattice) :
    #{e : E | p ∈ halo e ∧ Edge.Incident x e} ≤ 72 * Edge.budget A x.val p ^ 2 := by
  have hsub : (univ.filter fun e : E => p ∈ halo e ∧ Edge.Incident x e) ⊆
      (Sweep.square p 1).biUnion (Edge.through x) := by
    intro e he
    obtain ⟨_,h,he'⟩ := mem_filter.mp he
    obtain ⟨b,hb,hp⟩ := mem_halo.mp h
    exact mem_biUnion.mpr ⟨b,hp,Edge.mem_through.mpr ⟨he',hb⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine le_trans (b := ∑ _ ∈ Sweep.square p 1, 8 * Edge.budget A x.val p ^ 2) ?_ ?_
  · refine sum_le_sum fun b hb => Edge.through_card fun e he => ?_
    have := (Edge.Close.refl x).reach_length hA he hb (by decide)
    omega
  rw [sum_const, smul_eq_mul, Triangle.card_square]
  exact le_of_eq (by ring)

theorem halo_sum (hA : 0 < A) {F : V → Lattice → ℝ} (hf : ∀ x, ∀ p ∈ T, 0 ≤ F x p) :
    ∑ e : E, ∑ p ∈ T ∩ halo e, (F e.lo p + F e.hi p) ≤
      72 * ∑ x : V, ∑ p ∈ T, (Edge.budget A x.val p : ℝ)^2 * F x p := by
  have he (e : E) (p : Lattice) :
      (if p ∈ halo e then F e.lo p + F e.hi p else 0) =
        ∑ x : V, if p ∈ halo e ∧ Edge.Incident x e then F x p else 0 := by
    by_cases hp : p ∈ halo e
    · have ht (x : V) :
          (if Edge.Incident x e then F x p else 0) =
          (if e.lo = x then F x p else 0) + (if e.hi = x then F x p else 0) := by
        by_cases hx : e.lo = x
        · subst x
          simp [Edge.Incident,e.lt.ne']
        simp [Edge.Incident,hx]
      simp [hp,ht,sum_add_distrib]
    simp [hp]
  simp_rw [← filter_mem_eq_inter, sum_filter, he]
  rw [sum_comm, sum_comm (s := univ) (t := T) (f := fun x p => (Edge.budget A x.val p : ℝ)^2 * F x p),
    mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast halo_incident hA x p) (hf x p hp)
end

section
/-! The label at any marked site is a subinterval of the move.
Two conductance comparisons, through its initial segment, suffice.
The load counts extensions of this initial segment from a fixed board. -/

variable {n A : ℕ} {W : ASM n} {S T : Finset Lattice} {p : Lattice}
  {x y : Board S W} {e : Edge (Board S W)} {q : Edge (Board S W) → ℝ}
  {B a : ℝ} {t : Lattice → ℝ}
  {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ} {w m : ι → ℝ} {α D : ℝ}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)
local notation "R" => Board.rank S W

local notation "G" => Rank.graph (Board.rank S W)

variable {k : ℕ} {f g : Edge (Board S W)} {H : Finset (Edge (Board S W))}

theorem all_inside (hp : p ∈ e.support) : all e.lo.val p ⊆ e.support := by
  intro b hb
  obtain ⟨hb,h⟩ := mem_all.mp hb
  have ht := valid_table e.hi.val p (Set.mem_univ _) b (Set.mem_univ _)
  have hh := e.change (Moves.subset (e.support_site hp))
  rw [ite_eq_left hp] at hh
  exact mem_filter.mpr ⟨hb,by omega⟩

theorem mark_inside (hp : p ∈ e.support) :
    ∃ f, Mark e.lo p f ∧ e.lo ≤ f.lo ∧ f.hi ≤ e.hi := by
  have h := all_inside hp
  have hg : Good e.lo p :=
    ⟨Moves.subset (e.support_site hp),h.trans e.support_free,h.trans e.support_site⟩
  obtain ⟨f,hf⟩ := hg.exists_mark
  refine ⟨f,hf,hf.1.le,?_⟩
  intro b hb
  rw [hf.2.eq _ hb, e.change hb]
  split_ifs with h₁ h₂ <;> first | omega | exact (h₂ (h h₁)).elim

private def Prefix (e f : E) : Prop := f.lo = e.lo ∧ f.hi ≤ e.hi

private theorem Prefix.sub (h : Prefix e f) : f.support ⊆ e.support := by
  intro b hb
  rw [Edge.support,changed,mem_filter] at hb ⊢
  obtain ⟨hb,h'⟩ := hb
  rw [h.1] at h'
  exact ⟨hb,h'.trans_le (h.2 b hb)⟩

private theorem extensions (hH : ∀ e ∈ H, #e.support ≤ k) (f : E) :
    #(H.filter (fun e => Prefix e f)) ≤ 4 * k^2 := by
  let p := (card_pos.mp f.support_pos).choose
  have hp : p ∈ f.support := (card_pos.mp f.support_pos).choose_spec
  let D : Finset Lattice := {ex,ey,-ex,-ey}
  let C := (D ×ˢ range k ×ˢ range k).image
    (fun a => segment (p - a.2.1 • a.1) a.1 (a.2.2+1))
  have hc : #C ≤ 4*k^2 := by
    refine card_image_le.trans ?_
    rw [card_product,card_product,card_range,sq]
    exact Nat.mul_le_mul_right _ (by decide)
  refine le_trans (card_le_card_of_injOn Edge.support ?_ ?_) hc
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have hk := hH e he
    have ht := Prefix.sub h hp
    obtain ⟨a,d,l,u⟩ := e.chain.straight
    rw [Edge.support_eq u] at ht hk ⊢
    rw [u.dir.card_segment] at hk
    obtain ⟨i,hi,heq⟩ := mem_segment.mp ht
    have hd : d ∈ D := by simpa [D,UnitDir] using u.dir
    refine mem_image.mpr ⟨(d,i,l-1),mem_product.mpr ⟨hd,mem_product.mpr
      ⟨mem_range.mpr (show i < k by omega),mem_range.mpr (show l-1 < k by omega)⟩⟩,?_⟩
    simp [← heq,Nat.sub_add_cancel u.pos]
  intro e he g hg hs
  exact Edge.eq_of_support (j := false)
    ((mem_filter.mp he).2.1.symm.trans (mem_filter.mp hg).2.1) hs

private def bill (q : E → ℝ) (f : E) :=
  ∑ g, (G).link (R).z (R).coeff f g * (q f - q g)^2

private theorem bill_nonneg (q : E → ℝ) (f : E) : 0 ≤ bill q f :=
  sum_nonneg fun g _ => mul_nonneg ((R).link_nonneg f g) (sq_nonneg _)

private def expense (q : E → ℝ) (e : E) :=
  ∑ f, if Prefix e f then bill q f else 0

private theorem expense_nonneg (q : E → ℝ) (e : E) : 0 ≤ expense q e := by
  refine sum_nonneg fun f _ => ?_
  split
  · exact bill_nonneg q f
  exact le_rfl

private theorem hop (q : E → ℝ) (hk : 0 < (k:ℝ)) (hf : Prefix e f)
    (hg : 1 / (k:ℝ) ≤ (G).link (R).z (R).coeff g f) :
    (q f - q g)^2 ≤ k * expense q e := by
  have h : bill q f ≤ expense q e := by
    have hh := single_le_sum (s := univ)
      (f := fun f : E => if Prefix e f then bill q f else 0)
      (fun f _ => by split; exact bill_nonneg q f; exact le_rfl) (mem_univ f)
    rwa [ite_eq_left hf] at hh
  have hh : (G).link (R).z (R).coeff f g * (q f-q g)^2 ≤ bill q f :=
    single_le_sum (f := fun g : E => (G).link (R).z (R).coeff f g * (q f-q g)^2)
      (fun g _ => mul_nonneg ((R).link_nonneg f g) (sq_nonneg _)) (mem_univ g)
  rw [Network.link_symm] at hg
  rw [← div_le_iff₀' hk,div_eq_inv_mul,← one_div]
  exact (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans (hh.trans h)

private theorem split_error (q : E → ℝ) (hp : p ∈ e.support) (hl : #e.support ≤ k) :
    (q e - label q e.lo p)^2 ≤ 4 * k * expense q e := by
  obtain ⟨f,hf,ha,hb⟩ := mark_inside hp
  rw [hf.label_eq]
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (e.support_pos.trans_le hl)
  have hB : (R).dist e.lo e.hi ≤ k := by
    change (G).len e ≤ k
    rw [length_eq]
    exact_mod_cast hl
  have j := e.chain.sub le_rfl hb (ha.trans_lt f.lt)
  have h₀ := mul_nonneg hk.le (expense_nonneg q e)
  have h₁ : (q e - q (Edge.mk j))^2 ≤ k * expense q e := by
    rcases hb.eq_or_lt with h|h
    · rw [show Edge.mk j = e from Edge.ext rfl h, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact h₀
    have u := e.chain.sub j.1.le le_rfl h
    have ht := (sub_le_sub_left ((R).mono.monotone j.1.le) ((R).val e.hi)).trans hB
    exact hop (f := e) (g := Edge.mk j) q hk ⟨rfl,le_rfl⟩ (MarkComponent.split_left (R) j u e.chain ht)
  have h₂ : (q (Edge.mk j) - q f)^2 ≤ k * expense q e := by
    rcases ha.eq_or_lt with h|h
    · rw [show Edge.mk j = f from Edge.ext h rfl, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact h₀
    have u := j.sub le_rfl f.lt.le h
    have ht := (sub_le_sub_right ((R).mono.monotone (f.lt.le.trans hb)) ((R).val e.lo)).trans hB
    exact hop (f := Edge.mk j) (g := f) q hk ⟨rfl,hb⟩ (MarkComponent.split_right (R) u f.chain j ht)
  nlinarith only [h₁,h₂,sq_nonneg (q e + q f - 2*q (Edge.mk j))]

private theorem expense_sum (q : E → ℝ) (hH : ∀ e ∈ H, #e.support ≤ k) :
    ∑ e ∈ H, expense q e ≤ 4*(k:ℝ)^2 * (2*(G).form (R).z (R).coeff q) := by
  have ht : ∑ f, bill q f ≤ 2 * (G).form (R).z (R).coeff q := by
    have hκ : 0 ≤ ∑ e, (G).kappa (R).z (R).coeff e * q e ^ 2 :=
      sum_nonneg fun e _ => mul_nonneg (Board.kappa_nonneg _ _ (R).curl e) (sq_nonneg _)
    rw [Network.form_dirichlet]
    unfold bill
    linarith only [hκ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold expense
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast extensions hH f) (bill_nonneg q f)

theorem mark_error (q : E → ℝ) (c : E → Lattice) (hc : ∀ e ∈ H, c e ∈ e.support)
    (hH : ∀ e ∈ H, #e.support ≤ k) :
    ∑ e ∈ H, (G).mass e * (q e - label q e.lo (c e))^2 ≤
      64 * (k:ℝ)^4 * (G).form (R).z (R).coeff q := by
  calc
    _ ≤ 8 * (k:ℝ)^2 * ∑ e ∈ H, expense q e := by
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      have hm : (G).mult e ≤ 2 := by
        obtain ⟨b,d,l,h⟩ := e.chain.straight
        change (R).copies e.lo e.hi ≤ 2
        rw [h.copies]
        split <;> norm_num
      have hl : (G).len e ≤ k := by rw [length_eq]; exact_mod_cast hH e he
      have h := mul_le_mul hm hl ((G).len_pos e).le (by norm_num : (0:ℝ) ≤ 2)
      rw [Network.mass]
      exact (mul_le_mul h (split_error q (hc e he) (hH e he)) (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (expense_sum q hH) (by positivity)).trans_eq (by ring)
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Edge MassLaw

section
/-! Replace short marked labels by the associated descendant labels.
The worst site in each mark still gives a small total error. -/

variable {n k a : ℕ} {W : ASM n} {L : MassLaw.Rule}
    {p : Lattice} {B C : ℝ}
local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)

def worst (q : E → ℝ) (e : E) : Lattice :=
  (exists_max_image e.support (fun p => |q e - label q e.lo p|)
    (card_pos.mp e.support_pos)).choose

private theorem worst_spec (q : E → ℝ) (e : E) :
    worst q e ∈ e.support ∧
    ∀ p ∈ e.support, |q e - label q e.lo p| ≤ |q e - label q e.lo (worst q e)| :=
  (exists_max_image e.support (fun p => |q e - label q e.lo p|)
    (card_pos.mp e.support_pos)).choose_spec

def mismatch (k : ℕ) (q : E → ℝ) (e : E) :=
  if #e.support ≤ k then |q e - label q e.lo (worst q e)| else 0

theorem mismatch_nonneg (k : ℕ) (q : E → ℝ) (e : E) : 0 ≤ mismatch k q e := by
  unfold mismatch
  split <;> simp

theorem mismatch_le (q : E → ℝ) (e : E) (hp : p ∈ e.support) (hk : #e.support ≤ k) :
    |q e - label q e.lo p| ≤ mismatch k q e := by
  rw [mismatch,ite_eq_left hk]
  exact (worst_spec q e).2 _ hp

theorem mismatch_sq (k : ℕ) (q : E → ℝ) (hn : 0 < n)
    (hq : pair (scaledMass (R₀)) q (operator (R₀) q) ≤ B) :
    pair (scaledMass (R₀)) (mismatch k q) (mismatch k q) ≤
      64 * ((k:ℝ)^2 / n)^2 * B := by
  rw [scaledMass,operator,Network.scaled_form _ _ _ (by positivity)] at hq
  have h := mark_error q (worst q) (H := univ.filter fun e => #e.support ≤ k)
    (fun e _ => (worst_spec q e).1) (fun _ he => (mem_filter.mp he).2)
  rw [sum_filter] at h
  rw [scaledMass,Network.markWeight,pair_scale]
  have hh : pair (G₀).mass (mismatch k q) (mismatch k q) ≤
      64 * (k:ℝ)^4 * (G₀).form (R₀).z (R₀).coeff q := by
    unfold pair
    refine le_trans (sum_le_sum fun e _ => ?_) h
    rw [← sq,mismatch]
    split <;> simp
  refine (mul_le_mul_of_nonneg_left hh
    (div_nonneg (normalizer_pos _ _).le (sq_nonneg _))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq (by positivity))
  field_simp

theorem mismatch_mean (k : ℕ) (q : E → ℝ) (hn : 0 < n) (hB : 0 ≤ B)
    (hq : pair (scaledMass (R₀)) q (operator (R₀) q) ≤ B) :
    (∑ p ∈ sites n, 𝔼 x : V, four.markRead (mismatch k q) x p) / (n:ℝ)^2 ≤
      (6 + 64 * B) * ((k:ℝ)^2 / n) := by
  have h := realizes_four (sites n) W
  have he : sampled (R₀) (fun _ => 1) = 1 := by
    funext e
    rw [h.sample,sum_const,nsmul_eq_mul,mul_one,div_self]
    · rfl
    exact (Nat.cast_pos.mpr e.support_pos).ne'
  have ht := h.pair_sum (mismatch k q) (fun _ => 1)
  simp only [one_mul,he] at ht
  rw [← ht]
  have hm (e : E) : 0 ≤ scaledMass (R₀) e :=
    ((bulk_four W).links hn).mass_pos e |>.le
  have hu : pair (scaledMass (R₀)) 1 1 ≤ 6 := by
    simpa [pair] using (bulk_four W).mass_bound
  have hh := (pair_sq_le hm (mismatch k q) 1).trans
    (mul_le_mul (mismatch_sq k q hn hq) hu (pair_nonneg hm _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ?_
  have hz : 64 * B * 6 ≤ (6 + 64 * B)^2 := by nlinarith
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
  ring
end

section
/-! Replace an arbitrary bounded, low-energy marked field by the
descendant label at each site in a pairing with a test function. -/

variable {n k a : ℕ} {W : ASM n} {L : MassLaw.Rule}
    {p : Lattice} {B C : ℝ}
local notation "V" => Board (sites n) W
local notation "E" => Edge (Board (sites n) W)
local notation "R₀" => Board.rank (sites n) W
local notation "G₀" => Rank.graph (Board.rank (sites n) W)

variable {q : Edge (Board (sites n) W) → ℝ} {b c : ℝ}

private theorem read_error (L : MassLaw.Rule) (hB : 0 ≤ B) (hq : ∀ e, |q e| ≤ B)
    (hk : 0 < k) (x : V) (p : Lattice) :
    |L.markRead q x p - label q x p * L.read k x p| ≤
      L.top * B / k * (∑ e ∈ through x p, (#e.support:ℝ)^1) +
      L.top * four.markRead (mismatch k q) x p := by
  have ht := L.top_pos
  rw [Rule.markRead,Rule.read,mul_sum,← sum_sub_distrib,Rule.markRead,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  rw [pow_one]
  by_cases hx : e.lo = x
  · subst x
    simp only [ite_true,true_and]
    have h₄ : 1 ≤ four.val e :=
      ((bulk_four W).lower e).trans_eq ((realizes_four _ _).mult e)
    by_cases hl : #e.support ≤ k
    · rw [ite_eq_left hl,mul_comm (label ..),← mul_sub,abs_mul,abs_of_nonneg (L.nonneg e)]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact mul_le_mul (L.le_top e) ((mismatch_le q e (mem_through.mp he).2 hl).trans
        (le_mul_of_one_le_left (mismatch_nonneg k q e) h₄)) (abs_nonneg _) ht.le
    rw [ite_eq_right hl,mul_zero,sub_zero,abs_mul,abs_of_nonneg (L.nonneg e)]
    refine le_add_of_le_of_nonneg ?_
      (mul_nonneg ht.le (mul_nonneg (four.nonneg e) (mismatch_nonneg k q e)))
    refine (mul_le_mul (L.le_top e) (hq e) (abs_nonneg _) ht.le).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hl)) (by positivity)
  simp only [hx,ite_false,false_and,mul_zero,sub_zero,abs_zero]
  positivity

private theorem read_mean_error (L : MassLaw.Rule) (hB : 0 ≤ B) (hq : ∀ e, |q e| ≤ B)
    (hk : 0 < k) (hr : RunTail (sites n) W p a b c) :
    |(𝔼 x : V, L.markRead q x p) - (𝔼 x : V, label q x p * L.read k x p)| ≤
      L.top * B / k * (8 * budgetCost a 3 b c) +
      L.top * 𝔼 x : V, four.markRead (mismatch k q) x p := by
  have ht := L.top_pos
  rw [← expect_sub_distrib]
  refine (abs_expect_le ..).trans ((expect_le_expect (fun x _ => read_error L hB hq hk x p)).trans ?_)
  rw [expect_add_distrib,← mul_expect,← mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (moment_bound hr 1) (by positivity)) le_rfl

private theorem mismatch_read_nonneg (k : ℕ) (q : E → ℝ) (p : Lattice) :
    0 ≤ 𝔼 x : V, four.markRead (mismatch k q) x p := by
  refine expect_nonneg fun x _ => sum_nonneg fun e _ => ?_
  split
  · exact mul_nonneg (four.nonneg e) (mismatch_nonneg k q e)
  exact le_rfl

theorem pairing (L : MassLaw.Rule) {U : Set Plane} (hr : HasRuns U) {f : Plane → ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) (hs : tsupport f ⊆ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ W : ASM n, ∀ R : Rank (Board (sites n) W),
      L.Realizes R → ∀ k : ℕ, 0 < k → ∀ q, (∀ e, |q e| ≤ B) →
        pair (scaledMass (Board.rank (sites n) W)) q (operator (Board.rank (sites n) W) q) ≤ B →
        |pair (scaledMass R) q (sampled R f) -
          (∑ p ∈ sites n, f (meshPoint n p) *
            𝔼 x, label q x p * L.read k x p) / (n:ℝ)^2| ≤
        D * (1/(k:ℝ) + (k:ℝ)^2/n) := by
  obtain ⟨a,b,c,_,hb,_,hr⟩ := hr
  let D₁ := C * (L.top * B) * (8 * budgetCost a 3 b c)
  let D₂ := C * L.top * (6 + 64*B)
  have ht := L.top_pos
  have hc := budgetCost_nonneg a 3 hb.le c
  have h₁ : 0 ≤ D₁ := by unfold D₁; positivity
  have h₂ : 0 ≤ D₂ := by unfold D₂; positivity
  refine ⟨max D₁ D₂, le_max_of_le_left h₁,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with n hrun hn
  intro W R hR k hk q hq h
  let u (p : Lattice) := 𝔼 x, four.markRead (mismatch k q) x p
  rw [scaledMass,hR.pair_sum,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    ← sum_sub_distrib]
  have hs' (p : Lattice) :
      |f (meshPoint n p) * (𝔼 x, L.markRead q x p) -
       f (meshPoint n p) * (𝔼 x, label q x p * L.read k x p)| ≤
        D₁ * (1/(k:ℝ)) + C * L.top * u p := by
    rw [← mul_sub,abs_mul]
    have hu : 0 ≤ u p := mismatch_read_nonneg k q p
    by_cases hp : meshPoint n p ∈ U
    · refine (mul_le_mul (hf _) (read_mean_error L hB hq hk (hrun p hp W))
        (abs_nonneg _) hC).trans_eq ?_
      unfold D₁ u
      ring
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs _) hp),abs_zero,zero_mul]
    positivity
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun p _ => hs' p)) (sq_nonneg _)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,add_div,mul_add (max D₁ D₂)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) (by positivity))
    rw [div_le_iff₀ (by positivity),mul_comm _ ((n:ℝ)^2)]
    exact mul_le_mul_of_nonneg_right (Outer.card_sites_le n) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) (by positivity))
  unfold D₂
  rw [mul_div_assoc,mul_assoc (C * L.top)]
  exact mul_le_mul_of_nonneg_left (mismatch_mean k q hn hB h) (by positivity)
end

end AlternatingHeight.Heat.SpatialBoard

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.SpatialBoard
open Moves Descend Contour

section
/-! A distant change of a pit label is paid for by a parallel link.
Its endpoints recover the original board move. -/

variable {n A : ℕ} {W : ASM n} {S T : Finset Lattice} {p : Lattice}
  {x y : Board S W} {e : Edge (Board S W)} {q : Edge (Board S W) → ℝ}
  {B a : ℝ} {t : Lattice → ℝ}
  {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ} {w m : ι → ℝ} {α D : ℝ}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)
local notation "R" => Board.rank S W

local notation "G" => Rank.graph (Board.rank S W)

def active (e : E) (p : Lattice) : Prop := p ∉ halo e ∧ p ∈ pits e.lo.val

def transport (q : E → ℝ) (e : E) (p : Lattice) : ℝ :=
  if active e p then |label q e.hi p - label q e.lo p| else 0

theorem transport_nonneg (q : E → ℝ) (e : E) (p : Lattice) :
    0 ≤ transport q e p := by
  unfold transport
  split <;> simp

theorem single_of_pit (hp : p ∈ S) (h : p ∈ pits x.val) : ∃ y, Single x y p := by
  obtain ⟨M,hM⟩ := forced_raise (pit_rise h)
  simp only [pit_reach h,mem_singleton] at hM
  have hf : Fixed S W M := by
    intro b hb hs
    have hu : b ≠ p := fun u => hs (u ▸ hp)
    rw [hM b hb,ite_eq_right hu,add_zero,x.fixed b hb hs]
  exact ⟨⟨M,hf⟩,⟨(pit_rise h).1,hM⟩⟩

theorem single_iff : Single e.lo e.hi p ↔ e.support = {p} := by
  constructor
  · intro h
    ext b
    rw [mem_singleton]
    constructor
    · intro hb
      have ht := h.change b (Moves.subset (e.support_site hb))
      rw [e.change (Moves.subset (e.support_site hb)), ite_eq_left hb] at ht
      split at ht <;> first | assumption | omega
    rintro rfl
    exact mem_filter.mpr ⟨Moves.subset h.site, by rw [h.at_site]; omega⟩
  intro h
  refine ⟨e.support_site (by simp [h]),fun b hb => ?_⟩
  simpa only [h,mem_singleton] using e.change hb

private def fee (q : E → ℝ) (p : Lattice) (c : E × E) : ℝ :=
  if Single c.1.lo c.1.hi p then
    (G).link (R).z (R).coeff c.1 c.2 * (q c.1 - q c.2)^2 else 0

private theorem fee_nonneg (q : E → ℝ) (p : Lattice) (c : E × E) : 0 ≤ fee q p c := by
  unfold fee
  split
  · exact mul_nonneg ((R).link_nonneg _ _) (sq_nonneg _)
  exact le_rfl

private theorem fee_sum (q : E → ℝ) (p : Lattice) :
    ∑ c, fee q p c = baseCharge (R) q p := by
  unfold baseCharge charge
  rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single e.lo]
  · by_cases h : Single e.lo e.hi p <;> simp [fee,h]
  · intro x _ hx
    rw [ite_eq_right (fun h => hx h.1.symm)]
  · simp

private theorem transport_link (q : E → ℝ) (hp : p ∈ S) (h : active e p) :
    ∃ c : E × E, e.lo = c.1.lo ∧ e.hi = c.2.lo ∧
      rate e * transport q e p ^ 2 ≤ fee q p c := by
  obtain ⟨y,hy⟩ := single_of_pit hp h.2
  let f := ticket hy
  have hs : Single f.lo f.hi p := hy
  have hf : f.Far e := by
    rw [Edge.Far,single_iff.mp hs]
    intro b hb a ha
    obtain rfl := mem_singleton.mp hb
    by_contra hn
    apply h.1
    refine mem_halo.mpr ⟨a,ha,?_⟩
    simp only [Sweep.mem_square,abs_le]
    simp only [abs_eq_max_neg] at hn
    omega
  obtain ⟨g,k,u⟩ := hf.square (i := false) (j := false) rfl
  have hg : Single g.lo g.hi p := single_iff.mpr
    (u.horiz.support.symm.trans (single_iff.mp hs))
  have he : e.hi = g.lo := u.col
  refine ⟨(f,g),rfl,he,?_⟩
  have hf' : label q e.lo p = q f := (mark_singleton hs).label_eq q
  simp only [fee,transport,ite_eq_left hs,ite_eq_left h,hf',he,
    (mark_singleton hg).label_eq q,u.link (R),sq_abs]
  rw [sub_sq_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (rate_nonneg e) (mass_lower f))
    (sq_nonneg _)

theorem transport_sum (q : E → ℝ) (hp : p ∈ S) :
    ∑ e : E, rate e * transport q e p ^ 2 ≤ baseCharge (R) q p := by
  let c (e : E) := if h : active e p then (transport_link q hp h).choose else (e,e)
  have hc (e : E) (he : active e p) :
      e.lo = (c e).1.lo ∧ e.hi = (c e).2.lo ∧
        rate e * transport q e p ^ 2 ≤ fee q p (c e) := by
    simp only [c,dite_eq_left he]
    exact (transport_link q hp he).choose_spec
  rw [← fee_sum, ← sum_filter_of_ne (p := fun e => active e p)]
  · apply sum_le_sum_of_injOn c
    · intro e he f hf h
      obtain ⟨hl,hu,_⟩ := hc e (mem_filter.mp he).2
      obtain ⟨hl',hu',_⟩ := hc f (mem_filter.mp hf).2
      exact Edge.ext (by rw [hl,hl',h]) (by rw [hu,hu',h])
    · exact subset_univ _
    · exact fun e he => (hc e (mem_filter.mp he).2).2.2
    · exact fun c _ _ => fee_nonneg q p c
  intro e _ he
  by_contra h
  simp [transport,h] at he
end

section
/-! Comparison across one move. Removing the halo from the normalizer
leaves the same number on both sides unless one cell has too few pits. -/

variable {n A : ℕ} {W : ASM n} {S T : Finset Lattice} {p : Lattice}
  {x y : Board S W} {e : Edge (Board S W)} {q : Edge (Board S W) → ℝ}
  {B a : ℝ} {t : Lattice → ℝ}
  {ι : Type*} {I : Finset ι} {θ : ι → Lattice → ℝ} {w m : ι → ℝ} {α D : ℝ}
local notation "V" => Board S W
local notation "E" => Edge (Board S W)
local notation "R" => Board.rank S W

local notation "G" => Rank.graph (Board.rank S W)

variable {H : Finset Lattice}

private def core (T H : Finset Lattice) (t : Lattice → ℝ) (a : ℝ) (x : V) : ℝ :=
  max a (hits T t x) - hits H t x

private def localPart (T H : Finset Lattice) (t : Lattice → ℝ) (a : ℝ)
    (q : E → ℝ) (x : V) :=
  ∑ p ∈ H, seed t x p * (label q x p - mean T t a q x)

private def farPart (T H : Finset Lattice) (t : Lattice → ℝ) (q : E → ℝ) (x : V) :=
  ∑ p ∈ T \ H, seed t x p * label q x p

private theorem split_mean (h : H ⊆ T) (ha : 0 < a) (x : V) :
    core T H t a x * mean T t a q x =
      farPart T H t q x + localPart T H t a q x := by
  rw [core, sub_mul, mean_eq ha, localPart, farPart]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← add_sub_assoc, sum_sdiff h, hits]

private theorem local_bound (ht : ∀ p ∈ H, 0 ≤ t p) (x : V) :
    |localPart T H t a q x| ≤ ∑ p ∈ H, t p * |label q x p - mean T t a q x| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [abs_mul,abs_of_nonneg (seed_nonneg (ht p hp) x)]
  exact mul_le_mul_of_nonneg_right (seed_le (ht p hp) x) (abs_nonneg _)

private theorem far_bound (ht : ∀ p ∈ T, 0 ≤ t p) (e : E) :
    |farPart T (T ∩ halo e) t q e.hi - farPart T (T ∩ halo e) t q e.lo| ≤
      ∑ p ∈ T, t p * transport q e p := by
  rw [farPart,farPart,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := T ∩ halo e)) (fun p hp _ =>
      mul_nonneg (ht p hp) (transport_nonneg q e p))))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have h : p ∉ halo e := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
  rw [← seed_equal t h, ← mul_sub, abs_mul, abs_of_nonneg (seed_nonneg (ht p hp) e.lo)]
  by_cases hm : p ∈ pits e.lo.val <;> simp [seed,transport,active,h,hm]

private theorem same_far (t : Lattice → ℝ) (T : Finset Lattice) (e : E) :
    hits T t e.lo - hits (T ∩ halo e) t e.lo =
    hits T t e.hi - hits (T ∩ halo e) t e.hi := by
  have he (x : V) : hits T t x - hits (T ∩ halo e) t x = hits (T \ (T ∩ halo e)) t x := by
    exact sub_eq_of_eq_add (sum_sdiff inter_subset_left).symm
  rw [he,he]
  refine sum_congr rfl fun p hp => seed_equal t fun h => ?_
  exact (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)

private theorem hits_bounds (h : H ⊆ T) (ht : ∀ p ∈ T, 0 ≤ t p) (x : V) :
    0 ≤ hits H t x ∧ hits H t x ≤ ∑ p ∈ H, t p :=
  ⟨sum_nonneg (fun p hp => seed_nonneg (ht p (h hp)) x),
   sum_le_sum (fun p hp => seed_le (ht p (h hp)) x)⟩

private theorem core_lower (ht : ∀ p ∈ T, 0 ≤ t p) (hu : ∀ p ∈ T, t p ≤ 1)
    (hs : 20 * (n : ℝ) ≤ a) (e : E) :
    a / 2 ≤ core T (T ∩ halo e) t a e.hi := by
  have h : hits (T ∩ halo e) t e.hi ≤ 9 * (n : ℝ) := by
    refine (hits_bounds (H := T ∩ halo e) inter_subset_left ht e.hi).2.trans
      ((sum_le_sum (fun p hp => hu p (mem_inter.mp hp).1)).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card inter_subset_right).trans ((halo_card e).trans
      (Nat.mul_le_mul_left 9 e.support_bound))
  unfold core
  linarith only [h,hs,le_max_left a (hits T t e.hi),Nat.cast_nonneg (α := ℝ) n]

private theorem core_diff (ht : ∀ p ∈ T, 0 ≤ t p) (hq : ∀ e, |q e| ≤ B) (ha : 0 < a)
    (hB : 0 ≤ B) (e : E) :
    |(core T (T ∩ halo e) t a e.lo - core T (T ∩ halo e) t a e.hi) *
      mean T t a q e.lo| ≤
      ∑ p ∈ T ∩ halo e, t p * (bad T t a B e.hi + bad T t a B e.lo) := by
  have hl := hits_bounds (H := T ∩ halo e) inter_subset_left ht e.lo
  have hu := hits_bounds (H := T ∩ halo e) inter_subset_left ht e.hi
  have h := same_far t T e
  rw [abs_mul, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mean_bound hq hB ht ha e.lo) (abs_nonneg _)).trans ?_
  by_cases hx : hits T t e.lo < a ∨ hits T t e.hi < a
  · apply mul_le_mul _ _ hB (hl.1.trans hl.2)
    · unfold core
      rw [abs_le]
      simp only [max_def]
      split_ifs <;> constructor <;> linarith
    · unfold bad
      rcases hx with hx|hx <;> rw [ite_eq_left hx] <;> split <;> linarith
  push Not at hx
  simp only [core,bad, max_eq_right hx.1, max_eq_right hx.2, h, sub_self, abs_zero, zero_mul,
    ite_eq_right (not_lt.mpr hx.1), ite_eq_right (not_lt.mpr hx.2),add_zero,mul_zero,le_refl]

theorem cell_drift (ht : ∀ p ∈ T, 0 ≤ t p) (hu : ∀ p ∈ T, t p ≤ 1)
    (ha : 0 < a) (hs : 20 * (n : ℝ) ≤ a) (hq : ∀ e, |q e| ≤ B) (hB : 0 ≤ B) (e : E) :
    a / 2 * |mean T t a q e.hi - mean T t a q e.lo| ≤
      (∑ p ∈ T, t p * transport q e p) +
      ∑ p ∈ T ∩ halo e, t p * (err T t a q B e.lo p + err T t a q B e.hi p) := by
  let H := T ∩ halo e
  have ht' : ∀ p ∈ H, 0 ≤ t p := fun p hp => ht p (mem_inter.mp hp).1
  have hc := core_lower ht hu hs e
  refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
  have h : core T H t a e.hi * (mean T t a q e.hi - mean T t a q e.lo) =
      (farPart T H t q e.hi - farPart T H t q e.lo) +
      ((localPart T H t a q e.hi - localPart T H t a q e.lo) +
        (core T H t a e.lo - core T H t a e.hi) * mean T t a q e.lo) := by
    rw [mul_sub, split_mean inter_subset_left ha, sub_mul, split_mean inter_subset_left ha]
    ring
  rw [← abs_of_nonneg (show 0 ≤ core T H t a e.hi from (half_pos ha).le.trans hc),
    ← abs_mul,h]
  refine (abs_add_le _ _).trans (add_le_add (far_bound ht e) ((abs_add_le _ _).trans ?_))
  refine le_trans (add_le_add ((abs_sub _ _).trans (add_le_add
    (local_bound ht' e.hi) (local_bound ht' e.lo))) (core_diff ht hq ha hB e)) ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  unfold err
  exact le_of_eq (by ring)
end

end AlternatingHeight.Heat.SpatialBoard
