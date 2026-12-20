module

public import ASMCLT.Heat.Period
public import Mathlib.Order.Lattice

@[expose] public section

noncomputable section
/-! Concentration on the reference torus by reanchoring at a common site. -/

open ASM.Paper.Surface Finset
open scoped BigOperators Classical

namespace AlternatingHeight.Heat

/-- Two real observables of opposite monotonicity are negatively correlated. -/
theorem opposite {Ω : Type} [DistribLattice Ω] [Fintype Ω] [Nonempty Ω]
    {f g : Ω → ℝ} (hf : Antitone f) (hg : Monotone g) :
    𝔼 x, f x * g x ≤ (𝔼 x, f x) * 𝔼 x, g x := by
  obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
  obtain ⟨c,hc⟩ := (Set.finite_range g).bddBelow
  have h := fkg (fun x => b - f x) (fun x => g x - c) (fun _ => (1:ℝ))
    (fun _ => zero_le_one) (fun x => sub_nonneg.mpr (hb (Set.mem_range_self x)))
    (fun x => sub_nonneg.mpr (hc (Set.mem_range_self x)))
    (fun _ _ h => sub_le_sub le_rfl (hf h)) (fun _ _ h => sub_le_sub (hg h) le_rfl)
    (fun _ _ => le_rfl)
  simp only [one_mul,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at h
  simp only [Fintype.expect_eq_sum_div_card]
  have : 0 < (Fintype.card Ω : ℝ) := by positivity
  field_simp
  linarith only [h]

namespace Period

variable {N : ℕ} {k : Lattice}

def combine (op : ℤ → ℤ → ℤ)
    (hm : ∀ {a b c d}, a ≤ c → b ≤ d → op a b ≤ op c d)
    (hs : ∀ a b t, op (a+t) (b+t) = op a b + t) (hz : op 0 0 = 0)
    (u v : Period N k) : Period N k where
  H p := op (u.H p) (v.H p)
  zero := by simp only [u.zero,v.zero,hz]
  valid p hp q hq := (hm (u.valid p hp q hq) (v.valid p hp q hq)).trans_eq (hs ..)
  wind p q := by rw [u.wind,v.wind,hs]

instance : LE (Period N k) := ⟨fun u v => u.H ≤ v.H⟩
instance : LT (Period N k) := ⟨fun u v => u.H < v.H⟩
instance : Max (Period N k) :=
  ⟨combine max (fun h k => max_le_max h k) max_add_add_right (max_self _)⟩
instance : Min (Period N k) :=
  ⟨combine min (fun h k => min_le_min h k) min_add_add_right (min_self _)⟩

instance : DistribLattice (Period N k) :=
  Function.Injective.distribLattice Period.H (fun _ _ h => ext h)
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

variable [NeZero N] [Nonempty (Period N k)]

def dev (p : Lattice) (u : Period N k) := (u.H p : ℝ) - mean N k p

theorem dev_mean (p : Lattice) : 𝔼 u : Period N k, dev p u = 0 := by
  simp only [dev,expect_sub_distrib,Fintype.expect_const,mean,sub_self]

omit [Nonempty (Period N k)] in
theorem dev_mono (p : Lattice) : Monotone (dev (N := N) (k := k) p) :=
  fun _ _ h => sub_le_sub (Int.cast_le.mpr (h p)) le_rfl

theorem spread_add (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (p q : Lattice) :
    (𝔼 u : Period N k, (dev (p+q) u)^2) ≤
      (𝔼 u : Period N k, (dev p u)^2) + 𝔼 u : Period N k, (dev q u)^2 := by
  let f (u : Period N k) := dev p (shift (-p) u)
  have t : Antitone f := by
    intro u v h
    have hh := h (-p)
    simp only [f,dev,shift_H,neg_add_cancel,u.zero,v.zero]
    gcongr
  have h := opposite t (dev_mono q)
  rw [dev_mean,mul_zero] at h
  have hf (u : Period N k) : dev (p+q) (shift (-p) u) = f u + dev q u := by
    simp only [dev,f,shift_H,mean_add,neg_add_cancel,neg_add_cancel_left,u.zero,Int.cast_sub,
      Int.cast_zero]
    ring
  rw [← stationary (-p) (fun u : Period N k => (dev (p+q) u)^2),
    ← stationary (-p) (fun u : Period N k => (dev p u)^2)]
  simp only [hf,add_sq,mul_assoc,expect_add_distrib,← mul_expect]
  change (𝔼 u, (f u)^2) + 2 * (𝔼 u, f u * dev q u) + _ ≤ (𝔼 u, (f u)^2) + _
  linarith

theorem spread_mul (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (p : Lattice) (l : ℕ) :
    (𝔼 u : Period N k, (dev (l • p) u)^2) ≤ l * 𝔼 u : Period N k, (dev p u)^2 := by
  induction l with
  | zero => simp [dev,mean,zero]
  | succ l ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (spread_add N k _ _).trans (add_le_add_left ih _)

theorem spread_axis (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    {d : Lattice} (hd : d = (1,0) ∨ d = (0,1)) :
    (𝔼 u : Period N k, (dev d u)^2) ≤ 1 := by
  have bound (u : Period N k) : (u.H d : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    have a := u.valid 0 (Set.mem_univ _) d (Set.mem_univ _)
    have b := u.valid d (Set.mem_univ _) 0 (Set.mem_univ _)
    have hm : 0 ≤ u.H d ∧ u.H d ≤ 1 := by
      rcases hd with rfl|rfl <;> simp [distanceCost,u.zero] at a b <;> omega
    exact ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩
  have h₁ : 0 ≤ mean N k d := expect_nonneg fun u _ => (bound u).1
  have h₂ : mean N k d ≤ 1 := expect_le univ_nonempty (fun u _ => (bound u).2)
  apply expect_le univ_nonempty
  intro u _
  rw [sq_le_one_iff_abs_le_one,abs_le,dev]
  constructor <;> linarith [(bound u).1,(bound u).2]

theorem spread (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (a b : ℕ) :
    (𝔼 u : Period N k, dev (a,b) u ^ 2) ≤ (a:ℝ) + b := by
  rw [show ((a:ℤ),(b:ℤ)) = a • ((1,0):Lattice) + b • ((0,1):Lattice) by simp]
  apply (spread_add N k _ _).trans
  apply add_le_add
  · exact (spread_mul N k _ a).trans
      (mul_le_of_le_one_right (by positivity) (spread_axis N k (Or.inl rfl)))
  exact (spread_mul N k _ b).trans
    (mul_le_of_le_one_right (by positivity) (spread_axis N k (Or.inr rfl)))

/-- Saturation in either direction includes flat segments by reversing the axis. -/
def full (d : Lattice) (r : ℤ) (l : ℕ) (u : Period N k) : ℝ :=
  if l * r ≤ u.H (l • d) then 1 else 0

theorem saturated (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (d : Lattice) (r : ℤ)
    (hr : ∀ u : Period N k, r - 1 ≤ u.H d ∧ u.H d ≤ r) (l : ℕ) :
    (𝔼 u : Period N k, full d r l u) ≤ (1 + mean N k d - r) ^ l := by
  let f (u : Period N k) := 1 + ((shift (-d) u).H d : ℝ) - (r : ℝ)
  have hs (u : Period N k) : f u = if (shift (-d) u).H d = r then 1 else 0 := by
    have h := hr (shift (-d) u)
    unfold f
    split
    · next he => rw [he]; ring
    · rw [show (shift (-d) u).H d = r-1 by omega,Int.cast_sub,Int.cast_one]
      ring
  have hf : Antitone f := by
    intro u v h
    have := h (-d)
    simp only [f,shift_H,neg_add_cancel,u.zero,v.zero]
    gcongr
  have hm : 𝔼 u, f u = 1 + mean N k d - r := by
    simp only [f,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
      stationary (-d) (fun u : Period N k => (u.H d : ℝ)),mean]
  have hp : 0 ≤ 1 + mean N k d - r := by
    rw [← hm]
    exact expect_nonneg fun u _ => by rw [hs]; split <;> norm_num
  induction l with
  | zero => simp [full,zero]
  | succ l ih =>
    have hg : Monotone (full (N := N) (k := k) d r l) := by
      intro u v h
      have hle : u.H (l • d) ≤ v.H (l • d) := h _
      unfold full
      split_ifs <;> norm_num
      omega
    have split (u : Period N k) :
        full d r (l+1) (shift (-d) u) ≤ f u * full d r l u := by
      rw [hs]
      have he : (shift (-d) u).H ((l+1) • d) = (shift (-d) u).H d + u.H (l • d) := by
        rw [add_smul,one_smul,add_comm]
        simp [shift_H,← add_assoc,u.zero]
        ring
      unfold full
      rw [he,Nat.cast_succ,add_mul,one_mul]
      split
      · next h =>
        have hc := hr (shift (-d) u)
        have hd : ∀ m : ℕ, u.H (m • d) ≤ m * r := by
          intro m
          induction m with
          | zero => simp [u.zero]
          | succ m ih =>
            have ht := (hr (shift (m • d) u)).2
            rw [shift_H] at ht
            rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
            omega
        have := hd l
        rw [ite_eq_left (by omega),ite_eq_left (by omega),one_mul]
      · split_ifs <;> norm_num
    rw [← stationary (-d) (full d r (l+1)),pow_succ']
    exact (expect_le_expect (fun u _ => split u)).trans ((opposite hf hg).trans
      (by rw [hm]; exact mul_le_mul_of_nonneg_left ih hp))

end Period
end AlternatingHeight.Heat

end

noncomputable section
/-! A simultaneous family of finite updates admits a stationary coupling
with prescribed invariant marginals. The averaging proof needs no
irreducibility of the chain on pairs. -/

open Filter Finset
open scoped Classical Topology BigOperators

namespace AlternatingHeight.Heat

structure Law (Ω : Type) where
  avg : (Ω → ℝ) →ₗ[ℝ] ℝ
  mono : Monotone avg
  const : ∀ c : ℝ, avg (fun _ => c) = c

namespace Law

variable {Ω : Type}

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  avg := {
    toFun := fun f => 𝔼 x, f x
    map_add' := fun f g => expect_add_distrib _ f g
    map_smul' := fun c f => (smul_expect c univ f).symm }
  mono _ _ h := expect_le_expect fun x _ => h x
  const c := Fintype.expect_const c

variable {I : Type} [Fintype I] (w : I → ℝ) (T : I → Ω → Ω)

def update (f : Ω → ℝ) (x : Ω) := ∑ i, w i * f (T i x)

def evolve (hw : 0 ≤ w) (hs : ∑ i, w i = 1) (μ : Law Ω) : Law Ω where
  avg := {
    toFun f := μ.avg (update w T f)
    map_add' f g := by
      rw [← map_add]
      congr 1
      ext x
      simp [update,mul_add,sum_add_distrib]
    map_smul' c f := by
      rw [RingHom.id_apply,← map_smul]
      congr 1
      ext x
      simp [update,mul_sum,mul_left_comm c] }
  mono _ _ h := μ.mono fun _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h _) (hw i)
  const c := by
    change μ.avg (fun _ => ∑ i, w i * c) = c
    simp only [← sum_mul,hs,one_mul,μ.const]

def Stationary (μ : Law Ω) : Prop := ∀ f, μ.avg (update w T f) = μ.avg f

section Cesaro

variable (μ : ℕ → Law Ω)

private abbrev U := Ultrafilter.of (atTop : Filter ℕ)
private abbrev L := (U : Filter ℕ)

private def avgSeq (f : Ω → ℝ) (n : ℕ) := 𝔼 k ∈ range (n+1), (μ k).avg f

private def limit (f : Ω → ℝ) := limUnder L (avgSeq μ f)

variable [Fintype Ω]

private theorem limit_spec (f : Ω → ℝ) : Tendsto (avgSeq μ f) L (𝓝 (limit μ f)) := by
  obtain ⟨a,ha⟩ := (Set.finite_range f).bddBelow
  obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
  have h (n : ℕ) : avgSeq μ f n ∈ Set.Icc a b := by
    have hr : (range (n+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
    exact ⟨le_expect hr fun k _ =>
      (μ k).const a ▸ (μ k).mono (show (fun _ => a) ≤ f from
        fun x => ha (Set.mem_range_self x)), expect_le hr fun k _ =>
      ((μ k).mono (show f ≤ fun _ => b from
        fun x => hb (Set.mem_range_self x))).trans_eq ((μ k).const b)⟩
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (avgSeq μ f))
    (show Set.Icc a b ∈ U.map (avgSeq μ f) from
      (show ∀ᶠ n in L, avgSeq μ f n ∈ Set.Icc a b from Eventually.of_forall h))
  exact ⟨x,hx⟩

private theorem preserved {f : Ω → ℝ} {c : ℝ} (h : ∀ n, (μ n).avg f = c) :
    limit μ f = c := by
  apply tendsto_nhds_unique (limit_spec μ f)
  exact tendsto_const_nhds.congr fun n => (show c = avgSeq μ f n by
    unfold avgSeq
    simp only [h,expect_const (show (range (n+1)).Nonempty from ⟨0,by simp⟩)])

private def average : Law Ω where
  avg := {
    toFun := limit μ
    map_add' f g := by
      apply tendsto_nhds_unique (limit_spec μ _)
      apply ((limit_spec μ f).add (limit_spec μ g)).congr
      intro n
      simp [avgSeq,expect_add_distrib]
    map_smul' c f := by
      apply tendsto_nhds_unique (limit_spec μ _)
      apply ((limit_spec μ f).const_smul c).congr
      intro n
      simp only [avgSeq,map_smul,← smul_expect] }
  mono f g h := le_of_tendsto_of_tendsto (limit_spec μ f) (limit_spec μ g)
    (Eventually.of_forall fun _ => expect_le_expect fun k _ => (μ k).mono h)
  const c := preserved μ (fun n => (μ n).const c)

private theorem shift_eq (f g : Ω → ℝ) (h : ∀ k, (μ k).avg g = (μ (k+1)).avg f) :
    limit μ g = limit μ f := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x => |f x|)).bddAbove
  have bound (k : ℕ) : |(μ k).avg f| ≤ b := by
    rw [abs_le]
    exact ⟨((μ k).const (-b)).ge.trans ((μ k).mono
      fun x => (abs_le.mp (hb (Set.mem_range_self x))).1),
      ((μ k).mono (show f ≤ fun _ => b from fun x =>
        (abs_le.mp (hb (Set.mem_range_self x))).2)).trans_eq ((μ k).const b)⟩
  have hu : Tendsto (fun n : ℕ => n+1) L atTop :=
    (tendsto_add_atTop_nat 1).mono_left (Ultrafilter.of_le _)
  have ht : Tendsto (fun n : ℕ => (2*b) / (↑(n+1:ℕ) : ℝ)) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hu)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((limit_spec μ g).sub (limit_spec μ f))
  apply squeeze_zero_norm (fun n => ?_) ht
  simp only [Real.norm_eq_abs,avgSeq,expect_eq_sum_div_card,← sub_div,← sum_sub_distrib,
    h,card_range]
  rw [sum_range_sub (fun k => (μ k).avg f),abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(n+1:ℕ) : ℝ))]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (by linarith only [bound (n+1),bound 0])) (by positivity)

end Cesaro

variable {X Y : Type} [Fintype X] [Fintype Y]

def Joint (μ : Law X) (ν : Law Y) (π : Law (X × Y)) : Prop :=
  (∀ f, π.avg (f ∘ Prod.fst) = μ.avg f) ∧ ∀ g, π.avg (g ∘ Prod.snd) = ν.avg g

def product (μ : Law X) (ν : Law Y) : Law (X × Y) where
  avg := {
    toFun f := μ.avg (fun x => ν.avg (fun y => f (x,y)))
    map_add' f g := by
      rw [← map_add]
      congr 1
      ext x
      exact map_add ν.avg (fun y => f (x,y)) (fun y => g (x,y))
    map_smul' c f := by
      rw [RingHom.id_apply,← map_smul]
      congr 1
      ext x
      exact map_smul ν.avg c (fun y => f (x,y)) }
  mono _ _ h := μ.mono fun x => ν.mono fun y => h (x,y)
  const c := by simp [μ.const,ν.const]

theorem coupling (A : I → X → X) (B : I → Y → Y) (μ : Law X) (ν : Law Y)
    (hw : 0 ≤ w) (hs : ∑ i, w i = 1) (ha : Stationary w A μ) (hb : Stationary w B ν) :
    ∃ π, Joint μ ν π ∧ Stationary w (fun i => Prod.map (A i) (B i)) π := by
  let T (i : I) := Prod.map (A i) (B i)
  let π (n : ℕ) := (evolve w T hw hs)^[n] (product μ ν)
  have step (n : ℕ) : π (n+1) = evolve w T hw hs (π n) :=
    Function.iterate_succ_apply' _ _ _
  have hj (n : ℕ) : Joint μ ν (π n) := by
    induction n with
    | zero =>
      change Joint μ ν (product μ ν)
      constructor
      · intro f
        change μ.avg (fun x => ν.avg (fun _ => f x)) = μ.avg f
        simp only [ν.const]
      intro g
      exact μ.const (ν.avg g)
    | succ n ih =>
      rw [step]
      exact ⟨fun f => (ih.1 (update w A f)).trans (ha f),
        fun g => (ih.2 (update w B g)).trans (hb g)⟩
  exact ⟨average π, ⟨fun f => preserved π (fun n => (hj n).1 f),
    fun g => preserved π (fun n => (hj n).2 g)⟩,
    fun f => shift_eq π f (update w T f) (fun k => by rw [step]; rfl)⟩

end Law
end AlternatingHeight.Heat

end

noncomputable section
/-! FKG with a moving anchor on the uniform completions of pinned heights. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Board
open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}

/-- The canonical extension outside the box reads a clamped site
plus a deterministic offset. -/
theorem clamp_read (n : ℕ) (p : Lattice) :
    ∃ q ∈ Moves.box n, ∃ t : ℤ, ∀ W : ASM n, table W p = table W q + t := by
  by_cases hn : 0 < n
  · let q : Lattice := (min (max p.1 0) n, min (max p.2 0) n)
    have hq : q ∈ latticeBox n n := box_membership.mpr (by omega)
    refine ⟨q, in_box.mpr (by simp only [q]; omega), distanceCost p q, fun W => ?_⟩
    rw [table, dite_eq_left hn, (globalPatch_valid _).2 hq]
    apply IsLeast.csInf_eq
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have h (a b : ℤ) (hb : 0 ≤ b) (hu : b ≤ n) : max (a-b) 0 =
        max (a-min (max a 0) n) 0 + max (min (max a 0) n-b) 0 := by omega
    obtain ⟨h₁,h₂,h₃,h₄⟩ := box_membership.mp hz
    have he : distanceCost p z = distanceCost p q + distanceCost q z := by
      simp only [distanceCost,q]
      rw [h p.1 z.1 h₁ h₂,h p.2 z.2 h₃ h₄]
      abel
    have ht := (actualPatch hn (valid W)).compat q hq z hz
    dsimp only
    omega
  refine ⟨0,in_box.mpr (by simp),0,fun W => ?_⟩
  simp [table,hn]

def anchored (a : Lattice) (x : Board S W) (p : Lattice) :=
  table x.val p - table x.val a

theorem anchored_inj (a : Lattice) : Function.Injective (anchored (S := S) (W := W) a) := by
  intro x y he
  have hz (M : ASM n) : table M 0 = 0 := by
    simpa only [H,Nat.cast_zero, Prod.mk_zero_zero] using (wall M (Nat.zero_le n)).1
  have h := congrFun he 0
  simp only [anchored,hz] at h
  apply eq_of_table
  intro p _
  have h' := congrFun he p
  unfold anchored at h'
  omega

private theorem anchored_closed (a : Lattice) (op : ℤ → ℤ → ℤ)
    (hm : ∀ {u v x y}, u ≤ x → v ≤ y → op u v ≤ op x y)
    (hs : ∀ u v t, op (u+t) (v+t) = op u v + t) (hz : op 0 0 = 0)
    (x y : Board S W) : (fun p => op (anchored a x p) (anchored a y p)) ∈
      Set.range (anchored (S := S) (W := W) a) := by
  by_cases hn : 0 < n
  · let f (u v : ℤ) := op (u - table x.val a) (v - table y.val a)
    have ht (u v t : ℤ) : f (u+t) (v+t) = f u v + t := by
      unfold f
      rw [add_sub_right_comm,add_sub_right_comm v,hs]
    obtain ⟨M,hM⟩ := closed_pins hn S W (fun u v => f u v - f 0 0)
      (fun h k => sub_le_sub (hm (sub_le_sub h le_rfl) (sub_le_sub k le_rfl)) le_rfl)
      (fun u v t => by rw [ht,add_sub_right_comm])
      (fun t => by have := ht 0 0 t; rw [zero_add] at this; omega)
      (equiv S W x) (equiv S W y)
    let z := (equiv S W).symm M
    have he (p : Lattice) : table z.val p = f (table x.val p) (table y.val p) - f 0 0 := by
      obtain ⟨q,hq,t,ht'⟩ := clamp_read n p
      obtain ⟨i,hi⟩ := anchor_at hq
      rw [ht',ht',ht',ht,add_sub_right_comm,← hi,← hi,← hi]
      exact congrArg (· + t) (congrFun hM i)
    refine ⟨z,funext fun p => ?_⟩
    simp only [anchored,he,f,sub_self,hz]
    ring
  refine ⟨x,funext fun p => ?_⟩
  simp [anchored,table,hn,hz]

def anchors (S : Finset Lattice) (W : ASM n) (a : Lattice) : Sublattice (Lattice → ℤ) where
  carrier := Set.range (anchored (S := S) (W := W) a)
  supClosed' := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact anchored_closed a max (fun h k => max_le_max h k) max_add_add_right (max_self _) x y
  infClosed' := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact anchored_closed a min (fun h k => min_le_min h k) min_add_add_right (min_self _) x y

theorem anchored_fkg (a : Lattice) {f g : Board S W → ℝ}
    (hf : ∀ x y, anchored a x ≤ anchored a y → f y ≤ f x)
    (hg : ∀ x y, anchored a x ≤ anchored a y → g x ≤ g y) :
    𝔼 x, f x * g x ≤ (𝔼 x, f x) * 𝔼 x, g x := by
  let e : Board S W ≃ ↥(anchors S W a) := Equiv.ofInjective _ (anchored_inj a)
  let :=  Fintype.ofEquiv _ e
  let : Nonempty ↥(anchors S W a) := ⟨e default⟩
  have h {x y : ↥(anchors S W a)} (hxy : x ≤ y) :
      anchored a (e.symm x) ≤ anchored a (e.symm y) := by
    change e (e.symm x) ≤ e (e.symm y)
    rwa [e.apply_symm_apply,e.apply_symm_apply]
  have he (F : Board S W → ℝ) : (𝔼 x, F x) = 𝔼 y, F (e.symm y) :=
    Fintype.expect_equiv e _ _ (fun _ => by rw [e.symm_apply_apply])
  rw [he,he f,he g]
  exact opposite (fun _ _ k => hf _ _ (h k)) (fun _ _ k => hg _ _ (h k))

end AlternatingHeight.Heat.Board

end

noncomputable section
/-! Chain intervals and cancellation partners in a distributive lattice. -/

namespace AlternatingHeight.Heat

section Order

variable {V : Type*} [PartialOrder V] {x v w y p q : V}

def ChainBetween (x y : V) : Prop :=
  x < y ∧ ∀ ⦃v w : V⦄, x ≤ v → v ≤ y → x ≤ w → w ≤ y → v ≤ w ∨ w ≤ v

def ChainPath (x v y : V) : Prop := ChainBetween x v ∧ ChainBetween v y

theorem ChainBetween.sub (h : ChainBetween x y) (hxp : x ≤ p) (hqy : q ≤ y)
    (hpq : p < q) : ChainBetween p q :=
  ⟨hpq, fun _ _ a b c d => h.2 (hxp.trans a) (b.trans hqy) (hxp.trans c) (d.trans hqy)⟩

theorem ChainBetween.dual (h : ChainBetween x y) :
    ChainBetween (V := Vᵒᵈ) y x :=
  ⟨h.1, fun _ _ a b c d => (h.2 b a d c).symm⟩

theorem ChainPath.dual (h : ChainPath x v y) :
    ChainPath (V := Vᵒᵈ) y v x :=
  ⟨h.2.dual, h.1.dual⟩

theorem ChainPath.lt (h : ChainPath x v y) : x < y := h.1.1.trans h.2.1

end Order

variable {V : Type*} [DistribLattice V] {x v w y p q t : V}

/-- A chain from x to t cannot reach the join of two smaller elements above x. -/
theorem ChainBetween.le_sup (h : ChainBetween x t) (hv : x ≤ v) (hw : x ≤ w)
    (ht : t ≤ v ⊔ w) : t ≤ v ∨ t ≤ w := by
  have e : t ⊓ v ⊔ t ⊓ w = t := by rw [← inf_sup_left, inf_eq_left.mpr ht]
  rcases h.2 (le_inf h.1.le hv) inf_le_left (le_inf h.1.le hw) inf_le_left with l | r
  · exact Or.inr (e.ge.trans (sup_le (l.trans inf_le_right) inf_le_right))
  · exact Or.inl (e.ge.trans (sup_le inf_le_right (r.trans inf_le_right)))

/-- Moving a chain to the opposite arm at a join preserves comparability. -/
theorem ChainBetween.join (hv : ChainBetween x v) (hw : x ≤ w) (hn : ¬ v ≤ w) :
    ChainBetween w (v ⊔ w) := by
  have recov : ∀ {t : V}, w ≤ t → t ≤ v ⊔ w → t ⊓ v ⊔ w = t := by
    intro t a b
    rw [← inf_eq_right.mpr a, ← inf_sup_left, inf_eq_left.mpr b]
  refine ⟨right_lt_sup.mpr hn, ?_⟩
  intro p q a b c d
  rcases hv.2 (le_inf (hw.trans a) hv.1.le) inf_le_right
      (le_inf (hw.trans c) hv.1.le) inf_le_right with l | r
  · exact Or.inl ((recov a b).ge.trans (sup_le (l.trans inf_le_left) c))
  · exact Or.inr ((recov c d).ge.trans (sup_le (r.trans inf_le_left) a))

/-- Two strictly ordered middles force a direct path. -/
theorem ChainPath.direct (hv : ChainPath x v y) (hw : ChainPath x w y)
    (h : v < w) : ChainBetween x y := by
  have cmp : ∀ {t : V}, x ≤ t → t ≤ y → t ≤ w ∨ w ≤ t := by
    intro t a b
    rcases hv.2.2 le_sup_right (sup_le b hv.2.1.le) h.le hw.2.1.le with l | r
    · exact Or.inl (le_sup_left.trans l)
    · exact Or.inr ((hw.1.le_sup a hv.1.1.le r).resolve_right h.not_ge)
  refine ⟨hv.lt, ?_⟩
  intro p q a b c d
  rcases cmp a b with l | r
  · rcases cmp c d with l' | r'
    · exact hw.1.2 a l c l'
    · exact Or.inl (l.trans r')
  · rcases cmp c d with l' | r'
    · exact Or.inr (l'.trans r)
    · exact hw.2.2 r b r' d

theorem ChainPath.eq_of_le (hv : ChainPath x v y) (hw : ChainPath x w y)
    (hn : ¬ ChainBetween x y) (h : v ≤ w) : v = w :=
  h.eq_or_lt.resolve_right (fun l => hn (hv.direct hw l))

theorem ChainPath.two_middles (hv : ChainPath x v y) (hw : ChainPath x w y)
    (ht : ChainPath x t y) (hn : ¬ ChainBetween x y)
    (he : v ⊔ w = y ∨ v ⊓ w = x) : t = v ∨ t = w := by
  rcases he with he | he
  · have h : t ≤ v ⊔ w := he.symm ▸ ht.2.1.le
    exact (ht.1.le_sup hv.1.1.le hw.1.1.le h).imp
      (ht.eq_of_le hv hn) (ht.eq_of_le hw hn)
  · have h : v ⊓ w ≤ t := he.symm ▸ ht.1.1.le
    exact (ht.2.dual.le_sup hv.2.1.le hw.2.1.le h).imp
      (fun a => (hv.eq_of_le ht hn a).symm) (fun a => (hw.eq_of_le ht hn a).symm)

/-- A pair of competing two-step paths. -/
def ChainDiamond (x v y w : V) : Prop :=
  ChainPath x v y ∧ ChainPath x w y ∧ ¬ ChainBetween x y ∧ (v ⊔ w = y ∨ v ⊓ w = x)

theorem ChainDiamond.symm (h : ChainDiamond x v y w) : ChainDiamond x w y v := by
  refine ⟨h.2.1, h.1, h.2.2.1, ?_⟩
  rw [sup_comm, inf_comm]
  exact h.2.2.2

theorem ChainDiamond.dual (h : ChainDiamond x v y w) :
    ChainDiamond (V := Vᵒᵈ) y v x w :=
  ⟨h.1.dual, h.2.1.dual, fun hb => h.2.2.1 hb.dual, h.2.2.2.symm⟩

theorem ChainDiamond.ne (h : ChainDiamond x v y w) : v ≠ w := by
  intro e
  subst w
  rcases h.2.2.2 with h' | h'
  · exact h.1.2.1.ne ((sup_idem v).symm.trans h')
  · exact h.1.1.1.ne (h'.symm.trans (inf_idem v))

theorem ChainDiamond.unique (h : ChainDiamond x v y w) (h' : ChainDiamond x v y t) :
    w = t :=
  ((h.1.two_middles h.2.1 h'.2.1 h.2.2.1 h.2.2.2).resolve_left h'.ne.symm).symm

/-- The direct edge, when present, uses x in the partner slot. -/
def ChainPartner (x v y w : V) : Prop :=
  (ChainPath x v y ∧ ChainBetween x y ∧ w = x) ∨ ChainDiamond x v y w

theorem ChainPartner.unique (h : ChainPartner x v y w) (h' : ChainPartner x v y t) :
    w = t := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h.2.2.trans h'.2.2.symm
  · exact (h'.2.2.1 h.2.1).elim
  · exact (h.2.2.1 h'.2.1).elim
  · exact h.unique h'

/-- At a common lower endpoint the other arms are subintervals or the join arms. -/
theorem ChainBetween.fork (hv : ChainBetween x v) (hw : ChainBetween x w) (hne : v ≠ w) :
    (ChainPath x v w ∧ ChainBetween x w) ∨
    (ChainPath x w v ∧ ChainBetween x v) ∨ ChainDiamond x v (v ⊔ w) w := by
  by_cases l : v ≤ w
  · exact Or.inl ⟨⟨hv, hw.sub hv.1.le le_rfl (l.lt_of_ne hne)⟩, hw⟩
  by_cases r : w ≤ v
  · exact Or.inr (Or.inl ⟨⟨hw, hv.sub hw.1.le le_rfl (r.lt_of_ne hne.symm)⟩, hv⟩)
  have a : ChainBetween v (v ⊔ w) := sup_comm w v ▸ hw.join hv.1.le r
  refine Or.inr (Or.inr ⟨⟨hv, a⟩, ⟨hw, hv.join hw.1.le l⟩, ?_, Or.inl rfl⟩)
  intro h
  exact (h.2 hv.1.le le_sup_left hw.1.le le_sup_right).elim l r

theorem ChainBetween.cofork (hv : ChainBetween v y) (hw : ChainBetween w y) (hne : v ≠ w) :
    (ChainPath w v y ∧ ChainBetween w y) ∨
    (ChainPath v w y ∧ ChainBetween v y) ∨ ChainDiamond (v ⊓ w) v y w := by
  rcases hv.dual.fork hw.dual hne with h | h | h
  · exact Or.inl ⟨h.1.dual, hw⟩
  · exact Or.inr (Or.inl ⟨h.1.dual, hv⟩)
  · exact Or.inr (Or.inr h.dual)

end AlternatingHeight.Heat
