module

public import ASMCLT.Heat.SparseUpperGood

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical
namespace AlternatingHeight.Heat.Sparse.UpperBound
open Moves Contour FlatEdge

section
/-! Exact second-moment control using only nearby successive rises. -/

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
local notation "E" => FlatEdge S W
local notation "V" => Board S W

def Meets (e f : E) : Prop := e.val.hi = f.val.lo ∧ ¬far e f

def Rare (e f : E) : Prop :=
  Meets e f ∧ ¬Step ex e f ∧ ¬Step ey e f

def charge (w : Lattice → ℝ) (e f : E) : ℝ :=
  (if e = f then flatDrift e.val.lo e.val.hi * (avg w e)^2 else 0) +
  (if Rare e f then (avg w e - avg w f)^2 else 0)

theorem charge_nonneg (w : Lattice → ℝ) (e f : E) : 0 ≤ charge w e f := by
  have := flatDrift_nonneg e.val.lt.le
  unfold charge
  split_ifs <;> positivity

private def work (w : Lattice → ℝ) (e f : E) :=
  if Meets e f then (avg w e - avg w f)^2 else 0

private theorem split_work (w : Lattice → ℝ) (e f : E) :
    work w e f ≤ (gain w ex e f + gain w ey e f) +
      (if Rare e f then (avg w e - avg w f)^2 else 0) := by
  have h := sq_nonneg (avg w e - avg w f)
  unfold work gain Rare
  split_ifs <;> first | linarith | grind

private theorem pair (w : Lattice → ℝ) (e f : E) :
    -(∑ x, (graph S W).nearWeight far x e f * (avg w e - avg w f)^2) ≤
      work w e f + work w f e := by
  have hf : far f e ↔ far e f := ⟨Edge.Far.symm,Edge.Far.symm⟩
  by_cases h : far e f
  · simp [Network.nearWeight,Network.nearInc,h,work,Meets,hf]
  have hs (x : V) : (graph S W).nearWeight far x e f =
      ((if e.val.hi = x then 1 else 0) - (if e.val.lo = x then 1 else 0)) *
      ((if f.val.hi = x then 1 else 0) - (if f.val.lo = x then 1 else 0)) := by
    rw [Network.nearWeight,Network.nearInc,ite_eq_right h]
    rfl
  rw [← sum_mul]
  simp only [hs,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
    mem_univ,ite_true,work,Meets,hf,h,not_false_eq_true,and_true,
    eq_comm (a := e.val.hi) (b := f.val.lo)]
  rw [sub_sq_comm (avg w f)]
  have := sq_nonneg (avg w e - avg w f)
  split_ifs <;> linarith

set_option maxHeartbeats 550000 in
theorem second {w G : Lattice → ℝ} (hw : UnitEstimate w G) :
    (∑ x : V, Z w x ^ 2) ≤
      (∑ e : E, fee G e) + ∑ e : E, ∑ f : E, charge w e f := by
  let t := fun (x : V) (e f : E) =>
    (graph S W).nearWeight far x e f * (avg w e - avg w f)^2
  have ha : -(∑ x, ∑ e, ∑ f, t x e f) ≤ 2 * ∑ e : E, ∑ f : E, work w e f := by
    have ht : (∑ x, ∑ e, ∑ f, t x e f) = ∑ e, ∑ f, ∑ x, t x e f := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [ht]
    rw [← sum_neg_distrib]
    simp only [← Finset.sum_neg_distrib (s := (univ : Finset E))]
    refine (sum_le_sum (s := (univ : Finset E)) (fun e _ => sum_le_sum (s := univ) (fun f _ => pair w e f))).trans_eq ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun e f : E => work w f e),two_mul]
  have hb := sum_le_sum (s := (univ : Finset E))
    (fun e _ => sum_le_sum (s := univ) (fun f _ => split_work w e f))
  have hc := sum_gain (S := S) (W := W) hw
  rw [second_eq]
  simp only [t,charge,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at ha hb hc ⊢
  linarith only [ha,hb,hc]
end

section
/-! Every exceptional term has a witness of length at least two. -/

variable {n A k l : ℕ} {S T : Finset Lattice} {W : ASM n} {p : Lattice}
  {x : Board S W} {e f : FlatEdge S W} {w : Lattice → ℝ}
local notation "E" => FlatEdge S W
local notation "V" => Board S W

structure Near (e : E) (x : V) (p : Lattice) (k : ℕ) : Prop where
  inc : Incident x e
  sub : e.val.support ⊆ Sweep.square p (2*k)

theorem Near.mem (h : Near e x p k) : e ∈ nearby x p k :=
  mem_nearby.mpr ⟨h.inc,h.sub⟩

theorem Near.bad (h : Near e x p k) (ht : #e.val.support = k) :
    Bad p x.val k := bad_of_nearby h.mem ht

structure Witness (A : ℕ) (e f : E) (x : V) (p : Lattice) (k : ℕ) : Prop where
  bad : Bad p x.val k
  two : 2 ≤ k
  bound : k ≤ Edge.budget A x.val p ^ 2
  head : Near e x p k
  tail : Near f e.val.hi p k
  len : #e.val.support ≤ k

private theorem rare_dir (h : Rare e f) (he : #e.val.support = 1)
    (hf : #f.val.support = 1) (hd : avg w e ≠ avg w f) :
    ∃ q d : Lattice, e.val.support = {q} ∧ f.val.support = {q+d} ∧ (d = -ex ∨ d = -ey) := by
  obtain ⟨q,hq⟩ := card_eq_one.mp he
  obtain ⟨r,hr⟩ := card_eq_one.mp hf
  have hn : q ≠ r := by
    intro t
    apply hd
    simp [avg_eq,hq,hr,t]
  have hs : ¬2 ≤ |q.1-r.1| + |q.2-r.2| := by
    intro hu
    apply h.1.2
    simp [Edge.Far,far,hq,hr,hu]
  have hu : UnitDir (r-q) := by
    simp [UnitDir,ex,ey,Prod.ext_iff,ne_eq,abs_eq_max_neg] at hn hs ⊢
    omega
  have t : f.val.support = {q+(r-q)} := by simpa
  refine ⟨q,r-q,hq,t,?_⟩
  rcases hu with a|a|a
  · exact (h.2.1 ⟨h.1.1,q,hq,a ▸ t⟩).elim
  · exact (h.2.2 ⟨h.1.1,q,hq,a ▸ t⟩).elim
  exact a

private theorem two_bad (h : Rare e f) (he : #e.val.support = 1)
    (hf : #f.val.support = 1) (hd : avg w e ≠ avg w f)
    (a : Near e e.val.hi p 2) (b : Near f e.val.hi p 2) :
    Bad p e.val.lo.val 2 := by
  obtain ⟨q,d,u,v,w⟩ := rare_dir h he hf hd
  have hm := successive_single h.1.1 u v (Or.inr (Or.inr w))
  let g := Edge.mk hm.chain
  have hg : StraightMark g.lo g.hi q d 2 := hm
  apply bad_of_flat (hg.flat_iff.mpr (.inr w)) (Or.inl rfl)
  · rw [Edge.support_eq hg]
    have ha := a.sub (show q ∈ e.val.support by simp [u])
    have hb := b.sub (show q+d ∈ f.val.support by simp [v])
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_segment.mp hz
    interval_cases i <;> simp only [zero_smul,one_smul,add_zero,Sweep.mem_square] at ha hb ⊢ <;> omega
  rw [Edge.support_eq hg,hg.dir.card_segment]

private theorem pair_length (hA : 0 < A) (he : Incident x e) (hf : Incident x f)
    (h : ¬far e f) (hp : p ∈ e.val.support) :
    #e.val.support ≤ Edge.budget A x.val p ^ 2 ∧
    #f.val.support ≤ Edge.budget A x.val p ^ 2 := by
  let b := Edge.budget A x.val p
  have h₀ : 0 < b := lt_of_lt_of_le (by decide) (Edge.budget_lower hA _ _)
  have h₁ : e.val ∈ Edge.cluster x p 1 := Edge.mem_cluster.mpr
    ⟨Or.symm he,p,hp,by simp [Sweep.mem_square]⟩
  have h₂ := Edge.next_cluster h₁ hA (by decide) h (Or.symm hf)
  rw [Nat.mul_one] at h₂
  have h₃ := (Edge.Close.refl x).cluster_length hA h₀ h₂
  have h₄ := Edge.length_le_budget hA (p := p) (x := x) (e := e.val)
    (Edge.mem_through.mpr ⟨Or.symm he,hp⟩)
  rw [sq]
  dsimp only [b] at h₃
  omega

private theorem two_sq (b : ℕ) (hb : 128 ≤ b) : 2 ≤ b ^ 2 := by nlinarith

private theorem near (ha : Incident x e) (hb : Incident x f)
    (h : ¬far e f) (he : #e.val.support ≤ k) (hf : #f.val.support ≤ k)
    (hp : p ∈ e.val.support) : Near e x p k ∧ Near f x p k := by
  have hn := near_cover ha hb h he hf hp
  exact ⟨⟨ha,(mem_nearby.mp hn.1).2⟩,⟨hb,(mem_nearby.mp hn.2).2⟩⟩

private theorem cover_swap (hA : 0 < A) (ha : Incident x e) (hb : Incident x f)
    (h : ¬far e f) (he : #e.val.support ≤ k) (hf : #f.val.support ≤ k)
    (hp : p ∈ e.val.support ∨ p ∈ f.val.support) :
    Near e x p k ∧ Near f x p k ∧
      #e.val.support ≤ Edge.budget A x.val p ^ 2 ∧
      #f.val.support ≤ Edge.budget A x.val p ^ 2 := by
  rcases hp with u|u
  · have hn := near ha hb h he hf u
    exact ⟨hn.1,hn.2,pair_length hA ha hb h u⟩
  have h' : ¬far f e := fun ht => h (Edge.Far.symm ht)
  have hn := near hb ha h' hf he u
  have hr := pair_length hA hb ha h' u
  exact ⟨hn.2,hn.1,hr.2,hr.1⟩

private theorem length_exists (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ k, a ≤ k ∧ b ≤ k ∧ 2 ≤ k ∧ (a = k ∨ b = k ∨ (k = 2 ∧ a = 1 ∧ b = 1)) := by
  exact ⟨max 2 (max a b),by omega⟩

private theorem pair_cover (hA : 0 < A) (h : Rare e f)
    (hd : avg w e ≠ avg w f) (hp : p ∈ e.val.support ∨ p ∈ f.val.support) :
    ∃ x k, Witness A e f x p k := by
  obtain ⟨k,he,hf,h₂,hr⟩ := length_exists _ _ e.support_pos f.support_pos
  have ha : Incident e.val.hi e := .inl rfl
  have hb : Incident e.val.hi f := .inr h.1.1.symm
  obtain ⟨a,b,c,d⟩ := cover_swap hA ha hb h.1.2 he hf hp
  rcases hr with he'|hf'|⟨rfl,he₁,hf₁⟩
  · exact ⟨e.val.hi,k,a.bad he',h₂,he'.ge.trans c,a,b,he⟩
  · exact ⟨e.val.hi,k,b.bad hf',h₂,hf'.ge.trans d,a,b,he⟩
  exact ⟨e.val.lo,2,two_bad h he₁ hf₁ hd a b,le_rfl,
    two_sq _ (Edge.budget_lower hA _ _),
    ⟨.inr rfl,a.sub⟩,b,he⟩

def Wall (n : ℕ) (w : Lattice → ℝ) :=
  ∀ p ∈ sites n, p.1 = 1 ∨ p.2 = 1 → w p = 0

theorem wall_of_drift (hS : sites n ⊆ S) (h : flatDrift e.val.lo e.val.hi ≠ 0)
    (hw : Wall n w) : ∃ q ∈ e.val.support, w q = 0 := by
  by_contra! hn
  exact h (free_drift_zero hS e (fun p hp => ⟨fun b => hn p hp
    (hw p (e.val.support_site hp) (.inl b)),fun b => hn p hp
      (hw p (e.val.support_site hp) (.inr b))⟩))

private theorem self_cover' (hk' : #e.val.support = k) (hA : 0 < A) (hS : sites n ⊆ S)
    (hw : Wall n w) (hp : p ∈ e.val.support) (h : flatDrift e.val.lo e.val.hi ≠ 0)
    (hh : avg w e ≠ 0) : ∃ x k, Witness A e e x p k := by
  obtain ⟨q,hq,ht⟩ := wall_of_drift hS h hw
  have hk : 2 ≤ #e.val.support := by
    by_contra! h₁
    have := e.support_pos
    obtain ⟨z,hz⟩ := card_eq_one.mp (show #e.val.support = 1 by omega)
    rw [hz,mem_singleton] at hq
    subst z
    exact hh (by simp [avg_eq,hz,ht])
  rw [hk'] at hk
  have hn : e.val.support ⊆ Sweep.square p (2*k) := by
    intro a ha
    have hq := FlatEdge.small_diam hp ha
    rw [hk'] at hq
    rw [Sweep.mem_square]
    unfold Sweep.Inside at hq
    omega
  have he : Near e e.val.lo p k := ⟨.inr rfl,hn⟩
  have hc : #e.val.support ≤ Edge.budget A e.val.lo.val p :=
    Edge.length_le_budget hA (x := e.val.lo) (e := e.val) (Edge.mem_through.mpr ⟨.inl rfl,hp⟩)
  have h₁ : 1 ≤ Edge.budget A e.val.lo.val p := e.support_pos.trans_le hc
  rw [hk'] at hc
  exact ⟨e.val.lo,k,he.bad hk',hk,
    hc.trans (le_self_pow₀ h₁ (by decide)),he,⟨.inl rfl,hn⟩,hk'.le⟩

theorem charge_cover (hA : 0 < A) (hS : sites n ⊆ S)
    (hw : Wall n w) (hs : ∀ p ∈ sites n, p ∉ T → w p = 0)
    (h : 0 < charge w e f) : ∃ p ∈ T, ∃ x k, Witness A e f x p k := by
  have supp (g : E) (hg : avg w g ≠ 0) : ∃ p ∈ T, p ∈ g.val.support := by
    by_contra! hn
    apply hg
    rw [avg_eq,sum_eq_zero (fun p hp => hs p (g.val.support_site hp)
      (fun h => hn p h hp)),zero_div]
  by_cases he : e = f
  · subst f
    simp only [charge,ite_true,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,ite_self,add_zero] at h
    have hd := left_ne_zero_of_mul h.ne'
    have ht := left_ne_zero_of_mul (show avg w e * avg w e ≠ 0 by
      rw [← sq]; exact right_ne_zero_of_mul h.ne')
    obtain ⟨p,hp,he⟩ := supp e ht
    exact ⟨p,hp,self_cover' rfl hA hS hw he hd ht⟩
  rw [charge,ite_eq_right he,zero_add] at h
  split at h
  next h₁ =>
    have ht : avg w e ≠ avg w f := by intro k; simp [k] at h
    by_cases h₂ : avg w e = 0
    · obtain ⟨p,hp,hf⟩ := supp f (fun k => ht (h₂.trans k.symm))
      exact ⟨p,hp,pair_cover hA h₁ ht (.inr hf)⟩
    obtain ⟨p,hp,he⟩ := supp e h₂
    exact ⟨p,hp,pair_cover hA h₁ ht (.inl he)⟩
  exact (lt_irrefl _ h).elim
end

section
/-! Count all exceptional pairs at a given site inside a single square of the
largest witnessed radius. -/

variable {n A k l : ℕ} {S T : Finset Lattice} {W : ASM n} {p : Lattice}
  {x : Board S W} {e f : FlatEdge S W} {w : Lattice → ℝ}
local notation "E" => FlatEdge S W
local notation "V" => Board S W

def radius (A : ℕ) (M : ASM n) (p : Lattice) :=
  Nat.findGreatest (fun l => l = 0 ∨ 2 ≤ l ∧ Bad p M l) (Edge.budget A M p ^ 2)

theorem rad_spec (A : ℕ) (M : ASM n) (p : Lattice) :
    radius A M p = 0 ∨ 2 ≤ radius A M p ∧ Bad p M (radius A M p) :=
  Nat.findGreatest_spec (P := fun l => l = 0 ∨ 2 ≤ l ∧ Bad p M l) (Nat.zero_le _) (.inl rfl)

theorem rad_bound (A : ℕ) (M : ASM n) (p : Lattice) :
    radius A M p ≤ Edge.budget A M p ^ 2 :=
  Nat.findGreatest_le _

def slots (x : V) (p : Lattice) (k : ℕ) : Finset (E × E) :=
  ((nearby x p k).filter fun e => #e.val.support ≤ k).biUnion
    (fun e => (nearby e.val.hi p k).image fun f => (e,f))

theorem near_iff : e ∈ nearby x p k ↔ Near e x p k :=
  ⟨fun h => ⟨(mem_nearby.mp h).1,(mem_nearby.mp h).2⟩,Near.mem⟩

theorem slots_mem : (e,f) ∈ slots x p k ↔
    (Near e x p k ∧ #e.val.support ≤ k) ∧ Near f e.val.hi p k := by
  simp [slots,near_iff]

private theorem nearby_mono (h : k ≤ l) (he : Near e x p k) : Near e x p l := by
  refine ⟨he.inc,fun a ha => ?_⟩
  have hb := he.sub ha
  rw [Sweep.mem_square] at hb ⊢
  omega

theorem Witness.slots_mem (h : Witness A e f x p k) : (e,f) ∈ slots x p (radius A x.val p) := by
  have hr : k ≤ radius A x.val p := Nat.le_findGreatest (P := fun l => l = 0 ∨ 2 ≤ l ∧ Bad p x.val l) h.bound (.inr ⟨h.two,h.bad⟩)
  exact UpperBound.slots_mem.mpr ⟨⟨nearby_mono hr h.head,h.len.trans hr⟩,nearby_mono hr h.tail⟩

private theorem slots_card (x : V) (p : Lattice) (hk : 1 ≤ k) :
    (#(slots x p k):ℝ) ≤ 2500 * k^4 := by
  let t := (nearby x p k).filter (fun e => #e.val.support ≤ k)
  have he (e : E) (_ : e ∈ t) :
      #((nearby e.val.hi p k).image (fun f => (e,f))) ≤ 50 * k^2 :=
    card_image_le.trans (nearby_card _ _ hk)
  have h : #(slots x p k) ≤ 2500 * k^4 := by
    refine (card_biUnion_le.trans (sum_le_sum he)).trans ?_
    rw [sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ ((card_filter_le ..).trans (nearby_card x p hk))).trans_eq
    ring
  exact_mod_cast h

private theorem drift_size (e : FlatEdge S W) :
    flatDrift e.val.lo e.val.hi ≤ 36 * (e.val.support.card:ℝ) := by
  let U := (sites n).filter (fun p => flatCharge e.val.lo e.val.hi p ≠ 0)
  have hu : U ⊆ e.val.support.biUnion (fun p => Sweep.square p 1) := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨q,hq,h⟩ := charge_near (e := e) hp hn
    exact mem_biUnion.mpr ⟨q,hq,h⟩
  have hq : U.card ≤ e.val.support.card*9 := by
    apply ((card_le_card hu).trans card_biUnion_le).trans
    simp [square_size]
  have hn : (U.card:ℝ) ≤ e.val.support.card * 9 := by exact_mod_cast hq
  calc
    _ = ∑ p ∈ U, flatCharge e.val.lo e.val.hi p := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      exact fun p hp h => Classical.byContradiction fun hn => h (mem_filter.mpr ⟨hp,hn⟩)
    _ ≤ ∑ _p ∈ U, (4:ℝ) := sum_le_sum fun _ h => charge_le_four e (mem_filter.mp h).1
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith

def Osc (w : Lattice → ℝ) (p : Lattice) (k : ℕ) (D : ℝ) :=
  ∀ a ∈ Sweep.square p (2*k), ∀ b ∈ Sweep.square p (2*k), (w a - w b)^2 ≤ D

private theorem avg_sq {D a : ℝ} (hD : 0 ≤ D)
    (h : ∀ q ∈ e.val.support, (w q - a)^2 ≤ D) :
    (avg w e - a)^2 ≤ D := by
  refine (sq_le_sq.mpr ((avg_bound e (b := Real.sqrt D) ?_).trans (le_abs_self _))).trans_eq (Real.sq_sqrt hD)
  exact fun q hq => Real.abs_le_sqrt (h q hq)

private theorem slot_charge {D : ℝ} (hS : sites n ⊆ S)
    (hw : Wall n w) (ho : Osc w p k D) (hk : 1 ≤ k) (hD : 0 ≤ D)
    (h : (e,f) ∈ slots x p k) : charge w e f ≤ (36 * k + 1) * D := by
  obtain ⟨⟨he,hk'⟩,hf⟩ := slots_mem.mp h
  rw [charge,add_mul,one_mul]
  refine add_le_add ?_ ?_
  · split
    · by_cases h₀ : flatDrift e.val.lo e.val.hi = 0
      · rw [h₀,zero_mul]; positivity
      obtain ⟨q,hq,hq'⟩ := wall_of_drift hS h₀ hw
      refine mul_le_mul ((drift_size e).trans ?_) ?_ (sq_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk') (by norm_num : 0 ≤ (36:ℝ))
      simpa only [hq',sub_zero] using avg_sq (e := e) hD (a := w q)
        (fun a ha => ho a (he.sub ha) q (he.sub hq))
    positivity
  split
  · refine avg_sq hD fun a ha => ?_
    rw [sub_sq_comm]
    exact avg_sq hD (fun b hb => ho b (hf.sub hb) a (he.sub ha))
  exact hD

def bill (A : ℕ) (w : Lattice → ℝ) (x : V) (p : Lattice) :=
  ∑ t ∈ slots x p (radius A x.val p), charge w t.1 t.2

theorem bill_le {D : ℝ} (hS : sites n ⊆ S) (hw : Wall n w) (hD : 0 ≤ D)
    (ho : Osc w p k D) (hr : radius A x.val p = k) :
    bill A w x p ≤ 100000 * (k : ℝ)^5 * D := by
  rw [bill,hr]
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have h : slots x p 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨e,f⟩ h
      exact e.support_pos.not_ge (slots_mem.mp h).1.2
    simp [h]
  apply (sum_le_sum (fun t ht => slot_charge hS hw ho hk hD
    (e := t.1) (f := t.2) ht)).trans
  rw [sum_const,nsmul_eq_mul]
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hD
  exact (mul_le_mul (slots_card x p hk) (show (36 * (k:ℝ) + 1) ≤ 40*k by linarith)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem finite (hA : 0 < A) (hS : sites n ⊆ S)
    (hw : Wall n w) (hs : ∀ p ∈ sites n, p ∉ T → w p = 0)
    {G : Lattice → ℝ} (hu : UnitEstimate w G) :
    (∑ x : V, Z w x ^ 2) ≤
      (∑ e : E, fee G e) + ∑ x : V, ∑ p ∈ T, bill A w x p := by
  apply (second hu).trans
  apply add_le_add_right
  have h (e f : E) : charge w e f ≤ ∑ x : V, ∑ p ∈ T,
      if (e,f) ∈ slots x p (radius A x.val p) then charge w e f else 0 := by
    have he (x : V) (p : Lattice) :
        0 ≤ if (e,f) ∈ slots x p (radius A x.val p) then charge w e f else 0 :=
      by split <;> first | exact charge_nonneg _ _ _ | exact le_rfl
    rcases (charge_nonneg w e f).eq_or_lt with hz|ht
    · exact hz.ge.trans (sum_nonneg fun x _ => sum_nonneg (fun p _ => he x p))
    obtain ⟨p,hp,x,k,ha⟩ := charge_cover hA hS hw hs ht
    apply le_trans _ (single_le_sum (fun x _ => sum_nonneg fun p _ => he x p) (mem_univ x))
    apply le_trans _ (single_le_sum (fun p _ => he x p) hp)
    exact (ite_eq_left ha.slots_mem).ge
  have he (x : V) (p : Lattice) : bill A w x p = ∑ a : E × E,
      if a ∈ slots x p (radius A x.val p) then charge w a.1 a.2 else 0 := by
    simp [bill]
  simp only [he]
  rw [← Fintype.sum_prod_type']
  simp_rw [sum_comm (s := T) (t := (univ : Finset (E × E)))]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_le_sum (fun a _ => h a.1 a.2)
end

end AlternatingHeight.Heat.Sparse.UpperBound

end

noncomputable section
/-! The truncated cost has a uniform dilute limit. Larger displacements
are controlled by one higher moment of the run budget. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse.UpperBound
open Moves FlatEdge

variable {n A : ℕ} {M : ASM n} {p : Lattice} {C H : ℝ}
    {S : Finset Lattice} {W : ASM n} {x : Board S W} {w : Lattice → ℝ}

private theorem nine (A : ℕ) (M : ASM n) (p : Lattice) :
    (radius A M p:ℝ)^9 ≤ (Edge.budget A M p:ℝ)^18 := by
  rw [show 18 = 2 * 9 by decide, pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (rad_bound A M p) 9

private theorem overflow (hn : 0 < n) (hA : 0 < A) :
    (radius A M p:ℝ)^7 ≤ badCost A 7 M p +
      (6*A:ℝ)^2 * (Edge.budget A M p:ℝ)^18 / (n:ℝ)^2 := by
  have hb := badCost_nonneg A 7 M p
  rcases rad_spec A M p with h₀|⟨h₂,hr⟩
  · rw [h₀]; simp only [Nat.cast_zero,zero_pow (by decide : 7 ≠ 0)]; positivity
  by_cases h : radius A M p ≤ n/A/6
  · exact (hr.cost h₂ h 7).trans (le_add_of_nonneg_right (by positivity))
  have hu : (n:ℝ) ≤ 6*A*radius A M p := by
    have ht := lt_of_not_ge h
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 6),Nat.div_lt_iff_lt_mul hA] at ht
    exact_mod_cast ht.le.trans_eq (show radius A M p * 6 * A = 6*A*radius A M p by ring)
  apply le_add_of_nonneg_of_le hb
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (radius A M p:ℝ)^7 * (6*A*radius A M p)^2 := by gcongr
    _ = (6*A:ℝ)^2 * (radius A M p:ℝ)^9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (nine ..) (sq_nonneg _)

def overshoot (A : ℕ) (C : ℝ) := C*((6*A:ℝ)^2+1)

theorem overshoot_nonneg (A : ℕ) (hc : 0 ≤ C) : 0 ≤ overshoot A C := by
  unfold overshoot
  positivity

private theorem bound_product (hn : 0 < n) (hA : 0 < A) (hH : 0 ≤ H) (hC : H ≤ C) :
    (radius A M p:ℝ)^7 * (H + C * (radius A M p:ℝ)^2 / n^2) ≤
    H * badCost A 7 M p + overshoot A C * (Edge.budget A M p:ℝ)^18 / n^2 := by
  have hc := hH.trans hC
  let r := (radius A M p:ℝ)
  let b := (Edge.budget A M p:ℝ)
  calc
    _ = r^7 * H + C * r^9 / n^2 := by dsimp [r]; ring
    _ ≤ (badCost A 7 M p + (6*A:ℝ)^2 * b^18 / n^2) * H + C * b^18 / n^2 :=
      add_le_add (mul_le_mul_of_nonneg_right (overflow hn hA) hH)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (nine ..) hc) (sq_nonneg _))
    _ = H * badCost A 7 M p + (H * (6*A:ℝ)^2+C)*b^18/n^2 := by ring
    _ ≤ H * badCost A 7 M p + (C * (6*A:ℝ)^2+C)*b^18/n^2 := by
      gcongr
    _ = _ := by dsimp [b,overshoot]; ring

theorem board_bound (hn : 0 < n) (hA : 0 < A) (hS : sites n ⊆ S) (hw : Wall n w)
    (hH : 0 ≤ H) (hC : H ≤ C)
    (ho : ∀ k, Osc w p k (100 * (k:ℝ)^2 * (H + C * k^2 / (n:ℝ)^2) / (n:ℝ)^2)) :
    bill A w x p ≤ 10000000 *
      (H * badCost A 7 x.val p + overshoot A C * (Edge.budget A x.val p:ℝ)^18 / n^2) / n^2 := by
  have hc := hH.trans hC
  apply (bill_le hS hw (by positivity) (ho (radius A x.val p)) rfl).trans
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bound_product (p := p) (M := x.val) hn hA hH hC)
      (by norm_num : 0 ≤ (10000000:ℝ))) (sq_nonneg (n:ℝ)))
  ring

end AlternatingHeight.Heat.Sparse.UpperBound

end

noncomputable section
/-! Charge a singleton step to the full local reading at its initial site. -/

open ASM.Paper ASM.Paper.Surface Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Sparse.UpperBound
open Moves FlatEdge

variable {n : ℕ} {W : ASM n} {g : Plane → ℝ} {c : ℝ}
local notation "E" => FlatEdge (sites n) W
local notation "V" => Board (sites n) W
local notation "L" => Side.rule Reflection.id

private theorem payment (hn : 0 < n) (hg : ∀ z, 0 ≤ g z)
    (e : E) (he : e.val.support.card = 1) :
    g (meshPoint n e.property.rise) + c ≤
      g (meshPoint n e.property.rise) * (L).read n e.val.lo e.property.rise + c := by
  apply add_le_add_left
  apply le_mul_of_one_le_right (hg _)
  have hs := (L).single_le (e := e.val)
    (Edge.mem_through.mpr ⟨.inl rfl,e.rise_mem⟩) rfl (he.le.trans hn)
  have hm : (L).val e.val = 1 := by
    have h : mult e.val.lo e.val.hi = 1 := (mult_flat e.val).trans (ite_eq_left e.property)
    have ht : Board.Admits Reflection.id.allowed e.val.lo e.val.hi := by
      by_contra hf
      simp [mult,hf] at h
    simp [Side.rule,MassLaw.Rule.val,ht]
  exact hm.ge.trans hs

private theorem inject_sum {α β : Type} [Fintype α] {T : Finset β}
    (P : α → Prop) [DecidablePred P] (u : α → β) (F : β → ℝ) (f : α → ℝ)
    (hf : ∀ a, P a → f a ≤ F (u a)) (hF : ∀ b, 0 ≤ F b)
    (ht : ∀ a, u a ∈ T)
    (hi : ∀ e f, P e → P f → u e = u f → e = f) :
    (∑ a, if P a then f a else 0) ≤ ∑ b ∈ T, F b := by
  let t := univ.filter P
  have inj : Set.InjOn u t := fun e he f h => hi e f (mem_filter.mp he).2 (mem_filter.mp h).2
  have h : t.image u ⊆ T := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact ht a
  rw [← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := F) h (fun z _ _ => hF z))
  rw [sum_image inj]
  exact sum_le_sum (fun a ha => hf a (mem_filter.mp ha).2)

private theorem fees (hn : 0 < n) (hg : ∀ z, 0 ≤ g z) (hc : 0 ≤ c) :
    (∑ e : E, fee (fun p => (g (meshPoint n p) + c) / (n:ℝ)^2) e) ≤
    ∑ x : V, ∑ p ∈ sites n, (g (meshPoint n p) * (L).read n x p + c) / (n:ℝ)^2 := by
  let u (e : E) := (e.val.lo,e.property.rise)
  let F (v : V × Lattice) :=
    (g (meshPoint n v.2) * (L).read n v.1 v.2 + c) / (n:ℝ)^2
  rw [← sum_product']
  apply inject_sum (T := univ ×ˢ sites n) _ u F
  · exact fun e he => div_le_div_of_nonneg_right (payment (c := c) hn hg e he) (sq_nonneg _)
  · intro v
    exact div_nonneg (add_nonneg (mul_nonneg (hg _) ((L).read_nonneg ..)) hc) (sq_nonneg _)
  · exact fun e => mem_product.mpr ⟨mem_univ _,e.val.support_site e.rise_mem⟩
  · intro e f he hf a
    have h (e : E) (he : #e.val.support = 1) : e.val.support = {e.property.rise} := by
      obtain ⟨p,hp⟩ := card_eq_one.mp he
      have ht := e.rise_mem
      rw [hp,mem_singleton] at ht
      rw [hp,ht]
    have ha : e.val.lo = f.val.lo := congrArg (fun z : V × Lattice => z.1) a
    have hb : e.property.rise = f.property.rise := congrArg (fun z : V × Lattice => z.2) a
    apply Subtype.ext
    apply Edge.eq_of_support (j := false) ha
    rw [h e he,h f hf,hb]

theorem fee_bound (hn : 0 < n) (hg : ∀ z, 0 ≤ g z) (hc : 0 ≤ c) :
    (Fintype.card V:ℝ)⁻¹ *
      (∑ e : E, fee (fun p => (g (meshPoint n p) + c) / (n:ℝ)^2) e) ≤
      (L).sum n W g + c := by
  apply (mul_le_mul_of_nonneg_left (fees hn hg hc) (by positivity :
    0 ≤ (Fintype.card V:ℝ)⁻¹)).trans
  rw [← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card]
  simp only [expect_sum_comm,← expect_div,expect_add_distrib,← mul_expect,
    Fintype.expect_const,← Finset.sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [add_div,MassLaw.Rule.sum]
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (Outer.card_sites_le n) hc).trans_eq (mul_comm _ _)

end AlternatingHeight.Heat.Sparse.UpperBound

end

noncomputable section
/-! An explicit second moment bound, summed under the uniform law. -/

open ASM.Paper ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Sparse.UpperBound
open Moves FlatEdge

variable {n A : ℕ} {W : ASM n} {p : Lattice} {C B b H : ℝ}
  {w : Lattice → ℝ} {T : Finset Lattice}
local notation "V" => Board (sites n) W

def error (A : ℕ) (C B b : ℝ) := overshoot A C * Edge.budgetCost A 18 B b

theorem error_nonneg (A : ℕ) (hc : 0 ≤ C) (hB : 0 ≤ B) (b : ℝ) : 0 ≤ error A C B b :=
  mul_nonneg (overshoot_nonneg _ hc) (Edge.budgetCost_nonneg _ _ hB _)

private theorem bill_average (hn : 0 < n) (hw : Wall n w) (ht : Edge.RunTail (sites n) W p A B b)
    (hH : 0 ≤ H) (hC : H ≤ C)
    (ho : ∀ k, Osc w p k (100 * (k:ℝ)^2 * (H + C * k^2 / (n:ℝ)^2) / (n:ℝ)^2)) :
    (𝔼 x : V, bill A w x p) ≤ 10000000 *
      (H * (𝔼 x : V, badCost A 7 x.val p) + error A C B b / n^2) / n^2 := by
  apply (expect_le_expect (s := (univ : Finset V)) (fun x _ =>
    board_bound (x := x) hn ht.margin (Subset.refl _) hw hH hC ho)).trans
  simp only [← expect_div,← mul_expect,expect_add_distrib,error]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht.moment 18) (overshoot_nonneg A (hH.trans hC))) (sq_nonneg _)) _

private theorem total (hn : 0 < n) (he : 0 ≤ C) (hs : T ⊆ sites n)
    {F : Lattice → ℝ} (hF : ∀ p, 0 ≤ F p) :
    (∑ p ∈ T, 10000000 * (F p + C / (n:ℝ)^2) / (n:ℝ)^2) ≤
      10000000 * ((∑ p ∈ sites n, F p) / (n:ℝ)^2 + C / (n:ℝ)^2) := by
  have h₁ := sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hF p)
  have h₂ : (#T:ℝ) * (C / (n:ℝ)^2) ≤ C := by
    have h := (Nat.cast_le.mpr (card_le_card hs)).trans (Outer.card_sites_le n)
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C / (n:ℝ)^2)).trans_eq
      (mul_div_cancel₀ C (by positivity))
  rw [← Finset.sum_div,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 10000000)) (sq_nonneg (n:ℝ))).trans_eq
  ring

theorem moment {g h : Plane → ℝ}
    (hn : 0 < n) (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 ≤ C) (hw : Wall n w)
    (hs : T ⊆ sites n) (hd : ∀ p ∈ sites n, p ∉ T → w p = 0)
    (ht : ∀ p ∈ T, Edge.RunTail (sites n) W p A B b)
    (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z) (hC : ∀ z, h z ≤ C)
    (hu : UnitEstimate w (fun p => (g (meshPoint n p) + C/n) / (n:ℝ)^2))
    (ho : ∀ p k, Osc w p k (100 * (k:ℝ)^2 * (h (meshPoint n p) + C * k^2 / (n:ℝ)^2)
      / (n:ℝ)^2)) :
    (𝔼 x : V, Z w x ^ 2) ≤
      (Side.rule .id).sum n W g + C / n +
      10000000 * ((∑ p ∈ sites n, h (meshPoint n p) * 𝔼 x : V, badCost A 7 x.val p) /
        (n:ℝ)^2 + error A C B b / (n:ℝ)^2) := by
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  apply (mul_le_mul_of_nonneg_left (finite (W := W) hA (Subset.refl _) hw hd hu)
    (by positivity : 0 ≤ (Fintype.card V:ℝ)⁻¹)).trans
  rw [mul_add]
  refine add_le_add (fee_bound hn hg (by positivity)) ?_
  rw [← div_eq_inv_mul,← Fintype.expect_eq_sum_div_card,expect_sum_comm]
  apply (sum_le_sum (fun p hp =>
    bill_average hn hw (ht p hp) (hh _) (hC _) (ho p))).trans
  exact total hn (error_nonneg _ hc hB _) hs (fun p => mul_nonneg (hh _)
    (expect_nonneg fun _ _ => badCost_nonneg ..))

end AlternatingHeight.Heat.Sparse.UpperBound

end

noncomputable section
/-! First-order Taylor estimates for the sparse upper bound. The
coefficient on both singleton steps is the larger squared partial
derivative, with a cubic mesh error. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Sparse.UpperBound
open Moves

variable {f : Plane → ℝ} {Ω : Set Plane} {n k : ℕ} {p q : Lattice} {L : ℝ}

def G (f : Plane → ℝ) (z : Plane) := max ((grad f z).1 ^ 2) ((grad f z).2 ^ 2)

theorem G_nonneg (f : Plane → ℝ) (z : Plane) : 0 ≤ G f z :=
  (sq_nonneg _).trans (le_max_left ..)

theorem G_cont (hf : Effective.Test Ω f) : Continuous (G f) := by
  have hd := hf.1.continuous_fderiv (by simp)
  exact ((hd.clm_apply continuous_const).pow 2).max ((hd.clm_apply continuous_const).pow 2)

theorem G_support (f : Plane → ℝ) : tsupport (G f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [G,grad,fderiv_of_notMem_tsupport ℝ hn])

private theorem one_step (h : Effective.Regular f L) (x y d : Plane)
    (he : x-y = (n:ℝ)⁻¹ • d) (hd : ‖d‖ = 1) (hu : (fderiv ℝ f x d)^2 ≤ G f x) :
    (f x - f y)^2 ≤ (G f x + (4*L^2)/(n:ℝ))/(n:ℝ)^2 := by
  have ha := (abs_le.mp (h.prod h x y)).2
  rw [he,map_smul,smul_eq_mul,norm_smul,hd,mul_one,Real.norm_eq_abs,
    abs_inv,Nat.abs_cast,← sq,← sq] at ha
  refine (sub_le_iff_le_add'.mp ha).trans ?_
  rw [mul_pow]
  calc
    _ ≤ ((n:ℝ)⁻¹)^2 * G f x + (4*L^2) * ((n:ℝ)⁻¹)^3 :=
      add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) (by positivity))
    _ = _ := by ring

private theorem local_diff (h : Effective.Regular f L) (hn : 0 < n)
    (hq : q ∈ Sweep.square p (2*k)) :
    |f (meshPoint n p)-f (meshPoint n q)| ≤
      ‖fderiv ℝ f (meshPoint n p)‖ * (2*k/n) + L * (2*k/n)^2 := by
  have hd : ‖meshPoint n p-meshPoint n q‖ ≤ (2*(k:ℝ)/n) := by
    rw [← dist_eq_norm,le_div_iff₀ (by positivity)]
    simpa using Edge.mesh_range hn hq
  have ha := h.taylor (meshPoint n p) (meshPoint n q)
  have hb := (fderiv ℝ f (meshPoint n p)).le_opNorm (meshPoint n p - meshPoint n q)
  rw [Real.norm_eq_abs] at hb
  have ht := (abs_add_le (fderiv ℝ f (meshPoint n p) (meshPoint n p-meshPoint n q))
    (f (meshPoint n p)-f (meshPoint n q)-
      fderiv ℝ f (meshPoint n p) (meshPoint n p-meshPoint n q)))
  rw [add_comm,sub_add_cancel] at ht
  exact ht.trans (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    (ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) h.pos)))

private theorem arithmetic {a b x u v t : ℝ}
    (ha : |x-a| ≤ u*(2*t)+v*(2*t)^2) (hb : |x-b| ≤ u*(2*t)+v*(2*t)^2) :
    (a-b)^2 ≤ 100*t^2 * (u^2 + (4*v^2)*t^2) := by
  have hc := (abs_sub_le a x b)
  rw [abs_sub_comm a x] at hc
  have h₁ := sq_le_sq.mpr ((hc.trans (add_le_add ha hb)).trans (le_abs_self _))
  refine h₁.trans ?_
  nlinarith only [sq_nonneg (u*t-2*v*t^2),sq_nonneg (u*t),sq_nonneg (v*t^2)]

theorem taylor (hf : Effective.Test Ω f) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z, ‖fderiv ℝ f z‖^2 ≤ C) ∧ ∀ {n : ℕ}, 0 < n →
      UnitEstimate (f ∘ meshPoint n) (fun p => (G f (meshPoint n p) + C/n) / (n:ℝ)^2) ∧
      ∀ p k a, a ∈ Sweep.square p (2*k) → ∀ b, b ∈ Sweep.square p (2*k) →
      (f (meshPoint n a) - f (meshPoint n b))^2 ≤
      100 * (k:ℝ)^2 * (‖fderiv ℝ f (meshPoint n p)‖^2 + C * k^2 / (n:ℝ)^2) / (n:ℝ)^2 := by
  obtain ⟨L,hL⟩ := hf.regular
  refine ⟨4*L^2,by positivity,?_,?_⟩
  · intro z
    exact (pow_le_pow_left₀ (norm_nonneg _) (hL.bound z) _).trans (by nlinarith [sq_nonneg L])
  intro n hn
  constructor
  · intro p
    dsimp only [Function.comp_apply]
    refine ⟨div_nonneg (add_nonneg (G_nonneg ..) (by positivity)) (by positivity),?_,?_⟩
    · apply one_step hL _ _ (-(1,0))
      · ext <;> simp [meshPoint,ex]; ring
      · simp [Prod.norm_def]
      rw [map_neg,neg_sq]
      exact le_max_left _ _
    apply one_step hL _ _ (0,1)
    · ext <;> simp [meshPoint,ey]; ring
    · simp [Prod.norm_def]
    exact le_max_right _ _
  intro p k a ha b hb
  have hu := local_diff hL hn ha
  have hv := local_diff hL hn hb
  simp only [mul_div_assoc] at hu hv
  exact (arithmetic hu hv).trans_eq (by ring)

end AlternatingHeight.Heat.Sparse.UpperBound
