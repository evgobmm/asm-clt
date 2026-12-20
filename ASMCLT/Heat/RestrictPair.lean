module

public import ASMCLT.Heat.LocalLimitBox
public import ASMCLT.Heat.Load

@[expose] public section

noncomputable section
/-! Every plateau candidate carrying a nonzero weight fits inside the
pinning square when the original board has short flat runs there. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat

open Moves Contour Law FlatEdge Sweep

variable {n L R K : ℕ} {S U : Finset Lattice} {M W : ASM n} {c p q : Lattice}
    {w : Lattice → ℝ}

theorem generator_eq_flow (hi : S ⊆ sites n) (L : ℕ) (w : Lattice → ℝ) (M : ASM n) :
    generator S L w M = ∑ p ∈ S, clockFlow S L w M p :=
  drift_clock (Subset.refl S) (fun _ h => Moves.subset (hi h)) L w M

theorem Board.drift_generator (hi : S ⊆ sites n) (L : ℕ) (w : Lattice → ℝ) (x : Board S W) :
    Law.drift weight (Board.tick : Bell S L → Board S W → _) (Board.linear w) x =
      generator S L w x.val := by
  rw [generator_eq_flow hi,← drift_clock hi (fun _ hp => Moves.subset hp)]
  simp only [Law.drift,Board.linear,tick_val]
  rfl

theorem FlatEdge.generator_eq (hi : S ⊆ sites n) (hl : #S ≤ L)
    (w : Lattice → ℝ) (x : Board S W) : generator S L w x.val = -Z w x := by
  rw [← Board.drift_generator hi,drift_linear hl]

variable (hK : 2*R+10 ≤ K) (hs : Short c K M)
include hK hs

private theorem root_core (hq : q ∈ Sweep.square c R) (h : p ≤ q ∨ q ≤ p)
    (he : table M q = table M p) : Core c K p := by
  have hc : Core c K q := by
    simp only [Core,mem_square,abs_eq_max_neg] at hq ⊢
    omega
  rcases h with h | h
  · have hp := hc.down_mem (by omega) hs h (by omega)
    have := hs.flat hp hc.mem h he.symm
    simp only [Core,mem_square,abs_eq_max_neg,Prod.le_def] at h hq ⊢
    omega
  have hp := hc.up_mem (by omega) hs h (by omega)
  have := hs.flat hc.mem hp h he
  simp only [Core,mem_square,abs_eq_max_neg,Prod.le_def] at h hq ⊢
  omega

variable (hS : Sweep.square c K ⊆ S) (hw : ∀ p ∉ Sweep.square c R, w p = 0)
include hS hw

private theorem restrict_mean (L : ℕ)
    (hu : ∀ q ∈ U, (p ≤ q ∨ q ≤ p) ∧ table M q = table M p) :
    clockMean S L w U =
      if p ∈ Sweep.square c K then clockMean (Sweep.square c K) L w U else 0 := by
  by_cases hz : ∀ q ∈ U, w q = 0
  · simp only [clockMean,sum_eq_zero hz,mul_zero,ite_self]
  push Not at hz
  obtain ⟨q,hq,hne⟩ := hz
  have hc := root_core hK hs (by_contra fun hn => hne (hw q hn)) (hu q hq).1 (hu q hq).2
  have hu' : U ⊆ Sweep.square c K := by
    intro z hz
    obtain ⟨h,he⟩ := hu z hz
    rcases h with h|h
    · exact hc.up_mem (by omega) hs h (by omega)
    exact hc.down_mem (by omega) hs h (by omega)
  simp [hc.mem,clockMean,hu',hu'.trans hS]

theorem clockFlow_restrict (L : ℕ) (p : Lattice) :
    clockFlow S L w M p =
      if p ∈ Sweep.square c K then clockFlow (Sweep.square c K) L w M p else 0 := by
  have hu := restrict_mean hK hs hS hw L (p := p) (U := reach M p)
    (fun _ h => ⟨Or.inl (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩)
  have hd := restrict_mean hK hs hS hw L (p := p) (U := past M p)
    (fun _ h => ⟨Or.inr (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩)
  by_cases hp : p ∈ Sweep.square c K <;> simp [clockFlow,hu,hd,hp]

theorem generator_restrict (hi : S ⊆ sites n) (L : ℕ) :
    generator S L w M = generator (Sweep.square c K) L w M := by
  rw [generator_eq_flow hi,generator_eq_flow (hS.trans hi)]
  simp_rw [clockFlow_restrict hK hs hS hw]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS]

end AlternatingHeight.Heat

end

noncomputable section
/-! Bound the good-board part of the full second moment by near pairs
and the wall correction for the smaller resampled square. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.FlatEdge

open Moves Sweep

variable {n L R K : ℕ} {S T : Finset Lattice} {W : ASM n} {c : Lattice}
    {w : Lattice → ℝ}

theorem resample_second (hT : T ⊆ S) (hi : S ⊆ sites n) (hl : #T ≤ L)
    (w : Lattice → ℝ) (W : ASM n) :
    2 * (𝔼 x : Board S W, generator T L w x.val ^ 2) ≤
      𝔼 x : Board S W, 𝔼 y : Board T x.val, (correction w y + differences w y) := by
  rw [← Board.resample hT W (fun M => generator T L w M ^ 2),mul_expect]
  apply expect_le_expect
  intro x _
  simp only [generator_eq (hT.trans hi) hl,neg_sq]
  exact avg_second w

theorem restrict_second (hK : 2*R+10 ≤ K) (hS : Sweep.square c K ⊆ S)
    (hi : S ⊆ sites n) (hl : #(Sweep.square c K) ≤ L)
    (hw : ∀ p ∉ Sweep.square c R, w p = 0) (W : ASM n) :
    2 * (𝔼 x : Board S W, if Short c K x.val then generator S L w x.val ^ 2 else 0) ≤
      𝔼 x : Board S W, 𝔼 y : Board (Sweep.square c K) x.val,
        (correction w y + differences w y) := by
  apply le_trans _ (resample_second hS hi hl w W)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine expect_le_expect fun x _ => ?_
  split
  · next hs => rw [generator_restrict hK hs hS hw hi]
  exact sq_nonneg _

end AlternatingHeight.Heat.FlatEdge

end

noncomputable section
/-! Work of a paired triangular signal, split by the presence of a long
flat interval separately on the two boards. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Law Moves FlatEdge Sweep

variable {n R L K : ℕ} {S T : Finset Lattice} {W V : ASM n} {c : Lattice}

def exceptional (S T : Finset Lattice) (R L K : ℕ) (M : ASM n) :=
  ∑ c ∈ T, if Short c K M then 0 else (generator S L (fun p => w R (p-c)) M)^2

def shortWork (S T : Finset Lattice) (R L K : ℕ) (M : ASM n) :=
  ∑ c ∈ T, if Short c K M then (generator S L (fun p => w R (p-c)) M)^2 else 0

theorem signal_generator (hs : Sweep.square c (2*R) ⊆ S) (L : ℕ) (x : Pair S W V) :
    drift weight (simultaneous (L := L)) (signal R c) x =
      generator S L (fun p => w R (p-c)) x.1.val -
      generator S L (fun p => w R (p-c)) x.2.val := by
  simp only [generator,drift,signal_tested hs,simultaneous,Prod.map_fst,Prod.map_snd,
    tick_val,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem split_work (hs : ∀ c ∈ T, Sweep.square c (2*R) ⊆ S) (L K : ℕ) (x : Pair S W V) :
    work T R L x ≤ 2 * (shortWork S T R L K x.1.val + shortWork S T R L K x.2.val) +
      2 * (exceptional S T R L K x.1.val + exceptional S T R L K x.2.val) := by
  simp only [work,exceptional,shortWork,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro c hc
  rw [signal_generator (hs c hc)]
  have h (a b : ℝ) : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a+b)]
  apply (h _ _).trans_eq
  split_ifs <;> ring

end AlternatingHeight.Heat.Triangle

end

noncomputable section
/-! The squared drift on sites with long flat segments can be discarded
after estimating the fraction of these sites. -/

open Finset ASM.Paper.Surface
open scoped Classical
namespace AlternatingHeight.Heat

open Moves Contour Law
variable {n L R K : ℕ} {S E T : Finset Lattice} {ε : ℝ}

namespace Cover

theorem activity_square (M : ASM n) (S : Finset Lattice) (L : ℕ)
    (hε : 0 < ε) (he : E ⊆ Moves.box n) :
    (∑ q ∈ E, activity S L M q ^ 2) ≤ 4 * (40 * ε * #S + 200 * (#E : ℝ) / ε^3) := by
  let f (b : Bool) := load S (fun p => interval S L M p b)
  have hb (b : Bool) : (∑ q ∈ E, f b q ^ 2) ≤ 40 * ε * #S + 200 * (#E : ℝ) / ε^3 :=
    load_sq (fun p _ => interval_line _ _ _ p b) hε _
  have h (q : Lattice) (hq : q ∈ E) : activity S L M q ^ 2 ≤
      2 * (f true q ^ 2 + f false q ^ 2) := by
    have h' := activity_le S L M (he hq)
    rw [Fintype.sum_bool] at h'
    have e : activity S L M q ≤ f true q + f false q := h'
    refine (pow_le_pow_left₀ (activity_nonneg ..) e 2).trans ?_
    linarith only [sq_nonneg (f true q - f false q)]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith only [hb true,hb false]

open Triangle

theorem generator_square (M : ASM n) (L : ℕ) (hε : 0 < ε) (hr : 0 < R)
    (hs : S ⊆ Moves.box n) (he : ∀ c ∈ E, Sweep.square c (2*R) ⊆ S) :
    (∑ c ∈ E, generator S L (fun p => w R (p-c)) M ^ 2) ≤
      ((#(Sweep.square 0 (2*R)) : ℝ)^2 * 4) * (40 * ε * #S + 200 * (#E : ℝ) / ε^3) := by
  let D := Sweep.square 0 (2*R)
  have hq (d : Lattice) (hd : d ∈ D) :
      (∑ c ∈ E, activity S L M (c+d)^2) ≤ 4 * (40 * ε * #S + 200 * (#E : ℝ) / ε^3) := by
    have h : shifted E d ⊆ Moves.box n := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
      exact hs (he c hc ((translate_square ..).mpr (by simpa using hd)))
    have hb := activity_square M S L hε h
    rw [shifted_card,shifted,sum_image (add_left_injective d).injOn] at hb
    exact hb
  have h (c : Lattice) (_ : c ∈ E) : generator S L (fun p => w R (p-c)) M ^ 2 ≤
      #D * (∑ d ∈ D, activity S L M (c+d) ^ 2) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (generator_window hs L M c hr) 2).trans ?_
    exact sq_sum_le_card_mul_sum_sq (s := D) (f := fun d => activity S L M (c+d))
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hq) (Nat.cast_nonneg #D)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  unfold D
  ring

end Cover

namespace Triangle

def longCount (T : Finset Lattice) (K : ℕ) (M : ASM n) : ℝ :=
  #{c ∈ T | ¬ FlatEdge.Short c K M}

def windowFactor (R : ℕ) : ℝ := (#(Sweep.square 0 (2*R)) : ℝ)^2 * 4

theorem exceptional_bound (M : ASM n) (L K : ℕ) (hε : 0 < ε) (hr : 0 < R)
    (hs : S ⊆ Moves.box n) (ht : ∀ c ∈ T, Sweep.square c (2*R) ⊆ S) :
    exceptional S T R L K M ≤
      windowFactor R * (40 * ε * #S + 200 * longCount T K M / ε^3) := by
  have h := Cover.generator_square (E := {c ∈ T | ¬ FlatEdge.Short c K M})
    M L hε hr hs (fun c hc => ht c (mem_filter.mp hc).1)
  simpa only [exceptional,windowFactor,longCount,sum_filter,ite_not] using h

end Triangle
end AlternatingHeight.Heat

end

noncomputable section
/-! Split the paired work into separate uniform marginal estimates. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Triangle
open Embed Sweep

variable {n R L N : ℕ} {S T : Finset Lattice} {W V : ASM n}

theorem avg_split_work (π : Paired S L W V) (hs : ∀ c ∈ T, Sweep.square c (2*R) ⊆ S)
    (K : ℕ) :
    π.avg (work T R L) ≤
      2 * ((𝔼 x : Board S W, shortWork S T R L K x.val) +
        𝔼 y : Board S V, shortWork S T R L K y.val) +
      2 * ((𝔼 x : Board S W, exceptional S T R L K x.val) +
        𝔼 y : Board S V, exceptional S T R L K y.val) := by
  let f (A : ASM n) := fun x : Board S A => shortWork S T R L K x.val
  let g (A : ASM n) := fun x : Board S A => exceptional S T R L K x.val
  have h : work T R L ≤
      (2:ℝ) • ((f W ∘ Prod.fst) + (f V ∘ Prod.snd)) +
      (2:ℝ) • ((g W ∘ Prod.fst) + (g V ∘ Prod.snd)) :=
    fun x => split_work hs L K x
  have hb := π.mono h
  simp only [map_add,map_smul,smul_eq_mul,π.marginal.1,π.marginal.2] at hb
  exact hb

variable {A : Tile n} {k : Lattice} [NeZero N]
    (π : ∀ u : Period N k, Coupling A L u)

end AlternatingHeight.Heat.Triangle
