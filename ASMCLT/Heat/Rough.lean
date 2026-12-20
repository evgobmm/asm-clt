module

public import Mathlib.Algebra.BigOperators.Expect
public import ASMCLT.Heat.BoardRank
public import ASMCLT.Heat.GridMeanImprove

@[expose] public section

noncomputable section
/-! Quadratic first moment for every window in a nearly planar box.
Both suppressions and both orientations are included. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Trace

open Moves Contour

variable {n : ℕ} {S T : Finset Lattice} {W : ASM n} {P : Lattice → ℝ}
    {D K : ℕ} {σ : ℝ} {p : Lattice}

variable (h : Extension S W P) (w : Window S T P D K σ)

include h w

theorem up_bound (x : Board S W) (hp : p ∈ S) :
    upLength S T x.val p ≤ 2 + (K / σ) * upCost S P x.val p := by
  by_cases hu : Rise x.val p
  case neg => simp [upLength,upCost,hu]
  rw [upLength,ite_eq_left hu,upCost,ite_eq_left hu]
  let q := upTip x.val p
  obtain ⟨hq,hm⟩ := up_spec hu
  obtain ⟨hb,hpq,ht⟩ := mem_filter.mp hq
  have hs : p ∈ reach x.val p := mem_filter.mpr ⟨Moves.subset hu.1,le_rfl,rfl⟩
  have ha := (Moves.straight hpq ht).imp_right (fun a => a.resolve_right (fun b => hu.2.2 b.1))
  have hn := h.mono (Moves.subset hu.1) hb hpq
  refine (Window.hit h w (Moves.subset hu.1) hb hpq ha
    (fun r hr => ⟨(mem_filter.mp hr).2.1,hm r hr⟩) ⟨p,mem_inter.mpr ⟨hs,hp⟩⟩).trans ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) w.pos.le)) _
  split
  · exact le_rfl
  next hd =>
    have ho : q ∉ S := fun hc => hd fun r hr =>
      w.convex p hp q hc r (mem_filter.mp hr).2.1 (hm r hr)
    have hg := h.error_fixed x q hb ho
    simp only [error,q] at hg ⊢
    rw [ht] at hg
    linarith only [hn,hg]

theorem down_bound (x : Board S W) (hp : p ∈ S) :
    downLength S T x.val p ≤ 2 + (K / σ) * downCost S P x.val p := by
  by_cases hu : Fall x.val p
  case neg => simp [downLength,downCost,hu]
  rw [downLength,ite_eq_left hu,downCost,ite_eq_left hu]
  let q := downTip x.val p
  obtain ⟨hq,hm⟩ := down_spec hu
  obtain ⟨hb,hqp,ht⟩ := mem_filter.mp hq
  have hs : p ∈ past x.val p := mem_filter.mpr ⟨Moves.subset hu.1,le_rfl,rfl⟩
  have ha := (Moves.straight hqp ht.symm).imp_right (fun a => a.resolve_right (fun b => hu.2.2 b.2))
  have hn := h.mono hb (Moves.subset hu.1) hqp
  refine (Window.hit h w hb (Moves.subset hu.1) hqp ha
    (fun r hr => ⟨hm r hr,(mem_filter.mp hr).2.1⟩) ⟨p,mem_inter.mpr ⟨hs,hp⟩⟩).trans ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) w.pos.le)) _
  split
  · exact le_rfl
  next hd =>
    have ho : q ∉ S := fun hc => hd fun r hr =>
      w.convex q hc p hp r (hm r hr) (mem_filter.mp hr).2.1
    have hg := h.error_fixed x q hb ho
    simp only [error,q] at hg ⊢
    rw [ht] at hg
    linarith only [hn,hg]

theorem total_bound :
    (∑ x : Board S W, totalLength S T x.val) ≤
      Fintype.card (Board S W) * ((4 + 14 * (K / σ)) * #S) := by
  have he (x : Board S W) : totalLength S T x.val ≤
      4 * (#S : ℝ) + K / σ * (∑ p ∈ S, (upCost S P x.val p + downCost S P x.val p)) := by
    rw [totalLength,mul_sum,show 4 * (#S : ℝ) = ∑ _p ∈ S, (4 : ℝ) by
      rw [sum_const,nsmul_eq_mul,mul_comm],← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    linarith only [up_bound h w x hp,down_bound h w x hp]
  have ha := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at ha
  have hb := mul_le_mul_of_nonneg_left h.cost_bound
    (div_nonneg (Nat.cast_nonneg K) w.pos.le)
  linarith only [ha,hb]

open scoped BigOperators

theorem first_moment :
    (𝔼 x : Board S W, totalLength S T x.val) ≤ (4 + 14 * (K / σ)) * #S := by
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),mul_comm]
  exact total_bound h w

end AlternatingHeight.Heat.Trace

end

noncomputable section
/-! A real extension matching the trace and a strictly sloped plane in the
interior. Only the trace, not a typical filling, must be close to the plane. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Trace

open Moves Contour Embed Sweep

variable {n r D : ℕ} {S T : Finset Lattice} {W : ASM n} {P : Lattice → ℝ}
    {a p q : Lattice} {σ : ℝ}

def Strict (P : Lattice → ℝ) (σ : ℝ) : Prop :=
  ∀ p q, P p + σ * tax p q ≤ P q + distanceCost p q

private theorem axis_slack {t : ℝ} (ht : t ∈ Set.Icc σ (1-σ)) (x : ℤ) :
    t * x + σ * (|x| : ℤ) ≤ ((max x 0 : ℤ) : ℝ) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,max_eq_left hx]
    linarith only [mul_le_mul_of_nonneg_right ht.2 (show (0:ℝ) ≤ x by exact_mod_cast hx)]
  rw [abs_of_nonpos hx,max_eq_right hx,Int.cast_neg,Int.cast_zero]
  linarith only [mul_le_mul_of_nonpos_right ht.1 (show (x:ℝ) ≤ 0 by exact_mod_cast hx)]

theorem affine_strict {u v : ℝ} (hu : u ∈ Set.Icc σ (1-σ)) (hv : v ∈ Set.Icc σ (1-σ))
    (c : ℝ) (a : Lattice) :
    Strict (fun p => c + u * ((p-a).1 : ℝ) + v * ((p-a).2 : ℝ)) σ := by
  intro p q
  have hx := axis_slack hu (p.1-q.1)
  have hy := axis_slack hv (p.2-q.2)
  simp only [tax,distanceCost,Prod.fst_sub,Prod.snd_sub,Int.cast_add] at *
  push_cast at hx hy ⊢
  linarith only [hx,hy]

private theorem realize (U : Finset Lattice) (hu : U.Nonempty) (F : Lattice → ℝ)
    (h : ∀ p ∈ U, ∀ q ∈ U, F p ≤ F q + distanceCost p q) :
    ∃ Q : Lattice → ℝ, (∀ p ∈ U, Q p = F p) ∧ ∀ p q, Q p ≤ Q q + distanceCost p q := by
  let g (p t : Lattice) := F t - distanceCost t p
  let Q (p : Lattice) := U.sup' hu (g p)
  have hb (p t : Lattice) (ht : t ∈ U) : F t - distanceCost t p ≤ Q p := le_sup' (g p) ht
  refine ⟨Q,?_,?_⟩
  · intro p hp
    refine le_antisymm (sup'_le _ _ ?_) ?_
    · intro t ht
      exact sub_le_iff_le_add.mpr (h t ht p hp)
    simpa only [cost_self,Int.cast_zero,sub_zero] using hb p p hp
  intro p q
  refine sup'_le _ _ ?_
  intro t ht
  have hh : (distanceCost t q : ℝ) ≤ distanceCost t p + (distanceCost p q : ℝ) := by
    exact_mod_cast cost_triangle t p q
  unfold g
  linarith only [hh,hb q t ht]

def Deep (r : ℕ) (a : Lattice) (D : ℕ) (p : Lattice) : Prop :=
  (D : ℤ) ≤ p.1-a.1 ∧ (D : ℤ) ≤ p.2-a.2 ∧
  p.1-a.1+D ≤ (r : ℤ) ∧ p.2-a.2+D ≤ (r : ℤ)

theorem Deep.mem (hp : Deep r a D p) (hd : 0 < D) : p ∈ region r a := by
  simp only [mem_region,interior,Prod.fst_sub,Prod.snd_sub,Deep] at *
  omega

def Close (W : ASM n) (r : ℕ) (a : Lattice) (P : Lattice → ℝ) (ε : ℝ) : Prop :=
  ∀ p ∈ latticeBoundary r r, |(table W (a+p) : ℝ) - P (a+p)| ≤ ε

private theorem split_cost (x y u : ℤ) (h : 0 ≤ x-u ∧ x-u ≤ (r : ℤ)) :
    let z := u + min (r:ℤ) (max 0 (y-u))
    max (x-y) 0 = max (x-z) 0 + max (z-y) 0 ∧
    max (y-x) 0 = max (y-z) 0 + max (z-x) 0 := by
  dsimp only
  omega

private theorem cross (hp : Deep r a D p) (hq : q ∉ region r a)
    (hs : 0 < σ) (hf : Strict P σ) (hc : Close W r a P (σ * D)) :
    P p ≤ table W q + (distanceCost p q : ℝ) ∧
    (table W q : ℝ) ≤ P p + distanceCost q p := by
  let z := a + Embed.project r (q-a)
  have hz := project_boundary (mt mem_region.mpr hq)
  have hd : (D : ℤ) ≤ tax p z := by
    have he := boundary_iff.mp hz
    change (D : ℤ) ≤ tax p (a + Embed.project r (q-a))
    simp only [in_box,interior,tax,Deep,Prod.fst_add,Prod.snd_add,abs_eq_max_neg] at he hp ⊢
    omega
  have hsx : σ * D ≤ σ * tax p z := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hs.le
  have a₁ : P p + σ * D ≤ P z + distanceCost p z :=
    (add_le_add_right hsx _).trans (hf _ _)
  have a₂ : P z + σ * D ≤ P p + distanceCost z p := by
    rw [show tax p z = tax z p by rw [tax,tax,abs_sub_comm p.1,abs_sub_comm p.2]] at hsx
    exact (add_le_add_right hsx _).trans (hf _ _)
  have a₃ : |(table W z : ℝ) - P z| ≤ σ * D := hc _ hz
  have hW (x y : Lattice) : (table W x : ℝ) ≤ table W y + distanceCost x y := by
    exact_mod_cast valid_table W x (Set.mem_univ _) y (Set.mem_univ _)
  have he : distanceCost p q = distanceCost p z + distanceCost z q ∧
      distanceCost q p = distanceCost q z + distanceCost z p := by
    unfold Deep at hp
    have := split_cost (r := r) p.1 q.1 a.1 (by omega)
    have := split_cost (r := r) p.2 q.2 a.2 (by omega)
    simp only [distanceCost,z,Embed.project,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    omega
  rw [he.1,he.2,Int.cast_add,Int.cast_add]
  rw [abs_le] at a₃
  constructor <;> linarith only [a₁,a₂,a₃,hW q z,hW z q]

theorem extend_plane (fit : Fits n r a) (hd : 0 < D) (hs : 0 < σ) (hf : Strict P σ)
    (hc : Close W r a P (σ * D)) :
    ∃ Q, Extension (region r a) W Q ∧ ∀ p, Deep r a D p → Q p = P p := by
  let U := (Moves.box n).filter fun p => Deep r a D p ∨ p ∉ region r a
  let F (p) := if Deep r a D p then P p else (table W p : ℝ)
  have hu : U.Nonempty := ⟨a,mem_filter.mpr ⟨fit.corner_mem,
    Or.inr (by simp [mem_region,interior])⟩⟩
  have hr (p) (hp : p ∈ U) (ht : ¬Deep r a D p) : p ∉ region r a :=
    (mem_filter.mp hp).2.resolve_left ht
  have hv (p) (hp : p ∈ U) (q) (hq : q ∈ U) : F p ≤ F q + distanceCost p q := by
    unfold F
    split <;> split
    · have hn : 0 ≤ σ * tax p q := by unfold tax; positivity
      exact (le_add_of_nonneg_right hn).trans (hf p q)
    · next h₁ h₂ => exact (cross h₁ (hr q hq h₂) hs hf hc).1
    · next h₁ h₂ => exact (cross h₂ (hr p hp h₁) hs hf hc).2
    · exact_mod_cast valid_table W p (Set.mem_univ _) q (Set.mem_univ _)
  obtain ⟨Q,hQ,hv⟩ := realize U hu F hv
  refine ⟨Q,⟨fit.region_subset,?_,fun p _ q _ => hv p q⟩,?_⟩
  · intro p hp ho
    rw [hQ p (mem_filter.mpr ⟨hp,Or.inr ho⟩)]
    exact ite_eq_right (fun hd' => ho (hd'.mem hd))
  intro p hp
  rw [hQ p (mem_filter.mpr ⟨Moves.subset (fit.region_subset (hp.mem hd)),Or.inl hp⟩)]
  exact ite_eq_left hp

variable {K : ℕ}

/-- A collar of depth D absorbs trace error σD. Candidates hitting T, another
D sites inside the collar, have a uniform first moment, even if suppressed. -/
theorem length_box (fit : Fits n r a) (hd : 0 < D) (hk : 1 ≤ K) (hw : 2*r ≤ K*D)
    (hs : 0 < σ) (hf : Strict P σ) (hc : Close W r a P (σ * D))
    (ht : ∀ p ∈ T, Deep r a (2*D) p) :
    (𝔼 x : Board (region r a) W, totalLength (region r a) T x.val) ≤
      (4 + 14 * (K / σ)) * (r:ℝ)^2 := by
  obtain ⟨Q,hQ,he⟩ := extend_plane fit hd hs hf hc
  have hc : #(region r a) ≤ r^2 := by
    refine card_image_le.trans ?_
    rw [sites,card_Icc_prod,Int.card_Icc,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (first_moment hQ (D := D) (K := K) (σ := σ) ?_).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))
  refine ⟨?_,?_,hk,hs,?_⟩
  · intro p hp q hq z h₁ h₂
    simp only [mem_region,Moves.interior,Prod.le_def,Prod.fst_sub,Prod.snd_sub] at *
    omega
  · intro p hp q hq
    have : 2 * (r : ℤ) ≤ (K : ℤ) * D := by exact_mod_cast hw
    simp only [rankAt,mem_region,Moves.interior,Prod.fst_sub,Prod.snd_sub] at hp hq ⊢
    omega
  intro p q hpq hz hD
  have hx : Deep r a (2*D) p ∨ Deep r a (2*D) q :=
    hz.imp (ht _) (ht _)
  have hy : Deep r a D p ∧ Deep r a D q := by
    simp only [Deep,rankAt,Prod.le_def] at hx hpq hD ⊢
    omega
  have hcost : distanceCost p q = 0 := by
    simp only [distanceCost,Prod.le_def] at hpq ⊢
    omega
  have htax : tax p q = rankAt q - rankAt p := by
    simp only [tax,rankAt,abs_eq_max_neg,Prod.le_def] at hpq ⊢
    omega
  have hl := hf p q
  rw [htax,hcost,Int.cast_zero] at hl
  rw [he p hy.1,he q hy.2]
  linarith only [hl]

theorem length_fill (H : Tile r) (hd : 0 < D) (hk : 1 ≤ K) (hw : 2*r ≤ K*D)
    (hs : 0 < σ) {u v : ℝ} (hu : u ∈ Set.Icc σ (1-σ)) (hv : v ∈ Set.Icc σ (1-σ))
    (hc : ∀ p ∈ latticeBoundary r r, |(H.valAt p : ℝ) - (u*p.1 + v*p.2)| ≤ σ * D)
    (ht : ∀ p ∈ T, Deep r (Embed.corner r) (2*D) p) :
    (𝔼 x : Fill H, totalLength (free r) T x.val) ≤
      (4 + 14 * (K / σ)) * (r:ℝ)^2 := by
  have fit : Fits (size r) r (Embed.corner r) := fun _ hp => Moves.subset (inside hp)
  refine length_box fit hd hk hw hs (affine_strict hu hv (base r) (Embed.corner r)) ?_ ht
  intro p hp
  simp only [board_read H (boundary_iff.mp hp).1,add_sub_cancel_left,Int.cast_add]
  rw [add_assoc,add_sub_add_left_eq_sub]
  exact hc p hp

end AlternatingHeight.Heat.Trace

end

noncomputable section
/-! A cutoff which rises linearly between two concentric squares. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Trace

open Moves Embed

variable {r t n : ℕ} {a p q : Lattice}

def deepSites (r : ℕ) (a : Lattice) (t : ℕ) :=
  (region r a).filter (Deep r a t)

theorem mem_deepSites (ht : 0 < t) : p ∈ deepSites r a t ↔ Deep r a t p :=
  mem_filter.trans ⟨And.right, fun h => ⟨h.mem ht,h⟩⟩

def depth (r : ℕ) (a p : Lattice) : ℤ :=
  min (min (p.1-a.1) (p.2-a.2)) (min (r-(p.1-a.1)) (r-(p.2-a.2)))

private theorem deep_iff : Deep r a t p ↔ (t : ℤ) ≤ depth r a p := by
  simp only [Deep,depth,le_min_iff]
  omega

def ramp (t : ℕ) (x : ℤ) := max 0 (min (t : ℤ) (x-t))

def wallWeight (r : ℕ) (a : Lattice) (t : ℕ) (p : Lattice) : ℝ :=
  (ramp t (depth r a p) : ℝ) / (t : ℝ)

theorem wallWeight_nonneg (r : ℕ) (a : Lattice) (t : ℕ) : 0 ≤ wallWeight r a t := by
  intro p
  change (0:ℝ) ≤ (ramp t (depth r a p) : ℝ) / (t : ℝ)
  apply div_nonneg _ (Nat.cast_nonneg t)
  exact_mod_cast (show 0 ≤ ramp t (depth r a p) from le_max_left ..)

theorem wallWeight_one (ht : 0 < t) (hp : Deep r a (2*t) p) :
    wallWeight r a t p = 1 := by
  rw [deep_iff] at hp
  have he : ramp t (depth r a p) = (t : ℤ) := by unfold ramp; omega
  rw [wallWeight,he,Int.cast_natCast,div_self (by positivity)]

private theorem ramp_lip (t : ℕ) {x y : ℤ} (h : |x-y| ≤ 1) :
    |ramp t x - ramp t y| ≤ 1 := by
  rw [abs_le] at h ⊢
  unfold ramp
  omega

private theorem depth_lip (r : ℕ) (a : Lattice) (h : |p.1-q.1| + |p.2-q.2| = 1) :
    |depth r a p - depth r a q| ≤ 1 := by
  have hx : |p.1-q.1| ≤ 1 := by have := abs_nonneg (p.2-q.2); omega
  have hy : |p.2-q.2| ≤ 1 := by have := abs_nonneg (p.1-q.1); omega
  rw [abs_le] at hx hy ⊢
  unfold depth
  omega

theorem wallCutoff (hs : region r a ⊆ sites n) (ht : 0 < t) :
    ClockCutoff n (region r a) (deepSites r a t) (1 / (t : ℝ)) (wallWeight r a t) := by
  refine ⟨hs,filter_subset ..,?_,fun p _ => wallWeight_nonneg r a t p,by positivity,?_⟩
  · intro p _ hp
    rw [mem_deepSites ht,deep_iff] at hp
    have he : ramp t (depth r a p) = 0 := by unfold ramp; omega
    rw [wallWeight,he,Int.cast_zero,zero_div]
  intro p _ q _ h
  rw [wallWeight,wallWeight,← sub_div,abs_div,show |(t:ℝ)| = (t:ℝ) from abs_of_nonneg (Nat.cast_nonneg t)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
  exact_mod_cast ramp_lip t (depth_lip r a h)

end AlternatingHeight.Heat.Trace

end

noncomputable section
/-! The same quadratic estimate on the reference side follows by conditioning
on its trace. On exceptional traces the cubic deterministic bound suffices. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.Embed
open Moves Contour

variable {r N K D : ℕ} {k : Lattice} {σ d : ℝ} {T : Tile r} {U : Finset Lattice}

theorem NearTrace.length {a b : ℝ} (h : NearTrace (plane a b) T d)
    (hs : 0 < σ) (ha : a ∈ Set.Icc σ (1-σ)) (hb : b ∈ Set.Icc σ (1-σ))
    (hd : d ≤ σ * D) (hD : 0 < D) (hK : 1 ≤ K) (hw : 2*r ≤ K*D)
    (ht : ∀ p ∈ U, Trace.Deep r (corner r) (2*D) p) :
    (𝔼 x : Fill T, totalLength (free r) U x.val) ≤
      (4 + 14 * (K / σ)) * (r:ℝ)^2 :=
  Trace.length_fill T hD hK hw hs ha hb (fun p hp => (h p hp).trans hd) ht

private theorem cubic (hr : 2 ≤ r) (U : Finset Lattice) (M : ASM (size r)) :
    totalLength (free r) U M ≤ (r:ℝ)^3 := by
  have hc : #(free r) ≤ r^2 := by
    refine card_image_le.trans ?_
    rw [sites,card_Icc_prod,Int.card_Icc,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have he : flatSpan (free r) M ≤ r := by
    apply flatSpan_le hr
    intro p hp q hq _ ha _
    simp only [free,mem_region,Moves.interior,Prod.fst_sub,Prod.snd_sub,rankAt] at hp hq ⊢
    omega
  rw [totalLength]
  refine (sum_le_sum (s := free r) fun p _ =>
    (root_span _ U M p).trans (Nat.cast_le (α := ℝ) |>.mpr he)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

variable [NeZero N] [Nonempty (Period N k)]

theorem sample_length (hr : 2 ≤ r) (hn : r ≤ N) (hs : 0 < σ) (hk : Period.Margin N k σ)
    (hD : 0 < D) (hK : 1 ≤ K) (hw : 2*r ≤ K*D)
    (ht : ∀ p ∈ U, Trace.Deep r (corner r) (2*D) p) :
    (𝔼 u : Period N k, totalLength (free r) U (board (sample r u))) ≤
      (4 + 14 * (K / σ) + 2304 / (σ / K)^4) * (r:ℝ)^2 := by
  let ε := σ / K
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0:ℝ) < K := lt_of_lt_of_le zero_lt_one hK'
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hk.1.1,hk.1.2,hK'])
  have hd : ε * r ≤ σ * D := by
    have h : (r:ℝ) ≤ K * (D:ℝ) := by exact_mod_cast (show r ≤ K*D by omega)
    apply (mul_le_mul_of_nonneg_left h he.le).trans
    rw [← mul_assoc, show ε * (K:ℝ) = σ from div_mul_cancel₀ _ hp.ne']
  let C := 4 + 14 * (K / σ)
  let Z (u : Period N k) := if Period.Near r ε u then (0:ℝ) else 1
  have hm : (𝔼 u : Period N k, Z u) ≤ (2304 / ε^4) / r :=
    Period.max_spread N k (by omega) he he'
  have est (u : Period N k) : (𝔼 x : Fill (sample r u), totalLength (free r) U x.val) ≤
      C * (r:ℝ)^2 + Z u * (r:ℝ)^3 := by
    unfold Z
    split
    · next h =>
      rw [zero_mul,add_zero]
      refine Trace.length_fill _ hD hK hw hs hk.1 hk.2 ?_ ht
      intro p hp
      rw [← Period.mean_plane N k p]
      exact (le_error _ _ (box_iff.mpr hp.1)).trans (((sample_error_iff u).mpr h).trans hd)
    rw [one_mul]
    exact (expect_le univ_nonempty fun x _ => cubic hr U x.val).trans
      (le_add_of_nonneg_left (by unfold C; positivity))
  rw [← sample_uniform hn (fun T => totalLength (free r) U (board T))]
  simp only [board_trace]
  apply (expect_le_expect (fun u _ => est u)).trans
  rw [expect_add_distrib,Fintype.expect_const,← expect_mul]
  conv_rhs => rw [add_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (r:ℝ)^3)).trans
  have hrp : 0 < r := by omega
  rw [pow_succ (r:ℝ) 2,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]

theorem NearTrace.coupled_length {L : ℕ} (π : ∀ u : Period N k, Coupling T L u)
    {a b : ℝ} (h : NearTrace (plane a b) T d) (hr : 2 ≤ r) (hn : r ≤ N)
    (hs : 0 < σ) (ha : a ∈ Set.Icc σ (1-σ)) (hb : b ∈ Set.Icc σ (1-σ))
    (hk : Period.Margin N k σ) (hd : d ≤ σ * D) (hD : 0 < D) (hK : 1 ≤ K)
    (hw : 2*r ≤ K*D) (ht : ∀ p ∈ U, Trace.Deep r (corner r) (2*D) p) :
    (𝔼 u, (π u).avg (fun x =>
      totalLength (free r) U x.1.val + totalLength (free r) U x.2.val)) ≤
      (8 + 28 * (K / σ) + 2304 / (σ / K)^4) * (r:ℝ)^2 := by
  let F := totalLength (free r) U (n := size r)
  have he (u : Period N k) := map_add (π u).avg
    (fun x => F x.1.val) (fun x => F x.2.val)
  simp only [Pi.add_def,F] at he
  simp_rw [he]
  rw [expect_add_distrib,first π (fun x => F x.val),second π hn F]
  unfold F
  linarith only [h.length hs ha hb hd hD hK hw ht,sample_length hr hn hs hk hD hK hw ht]

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Average the maximum's drift bound first over the coupling and then
over periodic exteriors. Both costs reduce to estimates on the inputs. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat

private theorem avg_pair {n L : ℕ} {S : Finset Lattice} {W V : ASM n}
    (π : Paired S L W V) (f : ASM n → ℝ) :
    (𝔼 x : Board S W, f x.val) + (𝔼 y : Board S V, f y.val) =
      π.avg (fun x => f x.1.val + f x.2.val) := by
  exact (congrArg₂ (· + ·) (π.marginal.1 (fun x => f x.val)).symm
    (π.marginal.2 (fun y => f y.val)).symm).trans (map_add π.avg _ _).symm

namespace Embed

open Moves Trace
variable {r L N D : ℕ} {k : Lattice} {T : Tile r} {U : Finset Lattice} {I : Finset ℤ}

private theorem defect_cut {u : Period N k} (π : Coupling T L u)
    (hL : (size r)^2 ≤ L) (hD : 0 < D) (hu : ∀ p ∈ U, Deep r (corner r) (4*D) p)
    (hi : ∀ j ∈ I, j ≤ r + (2:ℤ)) :
    Mass π U (defectAt I) ≤
      2 * (1 / (2 * (D:ℝ)) * (#I * (6 * #(free r) + π.avg (fun x =>
        totalLength (free r) (deepSites r (corner r) (2*D)) x.1.val +
        totalLength (free r) (deepSites r (corner r) (2*D)) x.2.val)) +
        #(free r) * π.avg (fun x =>
          (flatSpan (free r) x.1.val : ℝ) + flatSpan (free r) x.2.val))) := by
  have hl : size r ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hL
  have hc := wallCutoff (r := r) (a := corner r) (free_subset r)
    (show 0 < 2*D by omega)
  have hw (p) (hp : p ∈ U) : wallWeight r (corner r) (2*D) p = 1 := by
    apply wallWeight_one (by omega)
    rw [← mul_assoc]
    exact hu p hp
  have ht := π.defect_mass hc (Or.inl hl) (by unfold size at hl; omega)
    (fun p hp => (hu p hp).mem (by omega)) (wallWeight_nonneg _ _ _) hw I
    (fun j hj x => joins (hi j hj) x)
  rw [avg_pair π (totalLength (free r) (deepSites r (corner r) (2*D))),
    avg_pair π (fun M => (flatSpan (free r) M : ℝ)),Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht

variable [NeZero N] [Nonempty (Period N k)]

theorem defect_bound (π : ∀ u : Period N k, Coupling T L u)
    (hL : (size r)^2 ≤ L) (hD : 0 < D) (hu : ∀ p ∈ U, Deep r (corner r) (4*D) p)
    (hi : ∀ j ∈ I, j ≤ r + (2:ℤ)) :
    (𝔼 u, Mass (π u) U (defectAt I)) ≤
      2 * (1 / (2 * (D:ℝ)) * (#I * (6 * #(free r) + 𝔼 u, (π u).avg (fun x =>
        totalLength (free r) (deepSites r (corner r) (2*D)) x.1.val +
        totalLength (free r) (deepSites r (corner r) (2*D)) x.2.val)) +
        #(free r) * 𝔼 u, (π u).avg (fun x =>
          (flatSpan (free r) x.1.val : ℝ) + flatSpan (free r) x.2.val))) := by
  refine (expect_le_expect fun u _ => defect_cut (π u) hL hD hu hi).trans_eq ?_
  rw [← mul_expect,← mul_expect,expect_add_distrib,← mul_expect,← mul_expect,
    expect_add_distrib,Fintype.expect_const]

end Embed
end AlternatingHeight.Heat

end

noncomputable section
/-! Averaging the two exceptional events over the reference torus. -/

open Finset ASM.Paper.Surface Filter
open scoped Classical BigOperators
namespace AlternatingHeight.Heat

open Moves Sweep
variable {n L R r : ℕ} {S U : Finset Lattice} {W V : ASM n}

theorem Mass.sum (π : Paired S L W V) (U : Finset Lattice)
    (E : Pair S W V → Lattice → Prop) :
    Mass π U E = ∑ c ∈ U, π.avg (fun x => if E x c then (1:ℝ) else 0) := by
  rw [Mass,← map_sum]
  congr 1
  ext x
  rw [Finset.sum_apply]
  simp only [countAt,event,sum_boole]

namespace Embed

variable {l N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)] {T : Tile l}
    {δ σ η : ℝ}

def Middle (U : Finset Lattice) (l R : ℕ) :=
  ∀ c ∈ U, Sweep.square c R ⊆ free l

theorem Middle.fit (h : Middle U l R) (c : Lattice) (hc : c ∈ U) :
    Sweep.square (c - corner l) R ⊆ Moves.box l := by
  intro p hp
  apply Moves.subset
  rw [← add_mem_free]
  apply h c hc
  simp only [mem_square,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,abs_le] at hp ⊢
  omega

theorem Middle.room (h : Middle U l R) : Room U (free l) (size l) R := by
  have e (c : Lattice) (hc : c ∈ U) (d : Lattice) (hd : d ∈ Sweep.square 0 R) :
      c+d ∈ free l :=
    h c hc ((translate_square _ _ _).mpr (by simpa using hd))
  exact ⟨fun c hc d hd => Moves.subset (free_subset l (e c hc d hd)),
    fun c hc d hd => e c hc d hd.mem⟩

theorem Middle.subset (h : Middle U l R) : U ⊆ free l := fun c hc =>
  h c hc (by simp [mem_square])

theorem low_mass (r : ℕ) (hσ : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)],
      Period.Margin N k σ → ∀ {l L : ℕ} {T : Tile l} {U : Finset Lattice}
      (π : ∀ u : Period N k, Coupling T L u), l ≤ N → Middle U l R →
      (𝔼 u, Mass (π u) U (lowAt R r)) ≤ δ * #U := by
  filter_upwards [low_eventually r hσ hd] with R h N i k j hk l L T U π hl hu
  simp only [Mass.sum,lowAt]
  rw [expect_sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => δ) ?_) ?_
  · intro c hc
    have ht := h N k hk l hl _ (hu.fit c hc) π
    rw [add_sub_cancel] at ht
    exact ht
  · rw [sum_const,nsmul_eq_mul,mul_comm]
omit [Nonempty (Period N k)] in
theorem apart_mass (π : ∀ u : Period N k, Coupling T L u) (D : ℤ) (hu : Middle U l R)
    (hr : r ≤ R) (he : (𝔼 u, (π u).avg (fun x =>
      if (D:ℝ) < distance (trace x.1).val (trace x.2).val then (1:ℝ) else 0)) ≤ δ) :
    (𝔼 u, Mass (π u) U (apart r D)) ≤ δ * #U := by
  simp only [Mass.sum]
  rw [expect_sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => δ) ?_) ?_
  · intro c hc
    refine le_trans (expect_le_expect fun u _ => (π u).mono ?_) he
    intro x
    dsimp only
    split
    · next h =>
      obtain ⟨p,hp,hd⟩ := h
      have hb := free_distance x.1 x.2 (hu c hc (sub_square hr hp))
      have hh : (D:ℝ) < distance (trace x.1).val (trace x.2).val :=
        lt_of_lt_of_le (by exact_mod_cast hd) hb
      rw [ite_eq_left hh]
    · split <;> norm_num
  · rw [sum_const,nsmul_eq_mul,mul_comm]

theorem rough_bound (π : ∀ u : Period N k, Coupling T L u) {B : Finset Lattice}
    {D : ℤ} {C t : ℝ}
    (ha : ∀ u, Mass (π u) U (rough r) ≤
      Mass (π u) U (lowAt R r) + Mass (π u) U (apart r D) +
        C * Mass (π u) B (defectAt (Icc (-D) D)) + δ * #(free l))
    (hb : (𝔼 u, Mass (π u) U (lowAt R r)) ≤ δ * #U)
    (hc : (𝔼 u, Mass (π u) U (apart r D)) ≤ δ * #U)
    (hd : (𝔼 u, Mass (π u) B (defectAt (Icc (-D) D))) ≤ t * (l:ℝ)^2)
    (hU : U ⊆ free l) (hδ : 0 ≤ δ) (hC : 0 ≤ C) :
    (𝔼 u, Mass (π u) U (rough r)) ≤ (3 * δ + C*t) * (l:ℝ)^2 := by
  have hf : (#(free l) : ℝ) ≤ (l:ℝ)^2 := by
    have he : #(free l) ≤ l^2 := by
      apply card_image_le.trans
      simp only [sites,card_Icc_prod,Int.card_Icc,sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast he
  have hf' : (#U : ℝ) ≤ (l:ℝ)^2 := (Nat.cast_le.mpr (card_le_card hU)).trans hf
  refine (expect_le_expect (fun u _ => ha u)).trans ?_
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect]
  linarith only [hb,hc,mul_le_mul_of_nonneg_left hf hδ,mul_le_mul_of_nonneg_left hf' hδ,
    mul_le_mul_of_nonneg_left hd hC]

open Trace

def Core (l : ℕ) (U : Finset Lattice) := ∀ p ∈ U, Deep l (corner l) (l/4) p

theorem Core.sub (h : Core l U) {c d : Lattice} (hc : c ∈ U)
    (hl : 8 * (R+1) ≤ l) (hd : d ∈ Sweep.square 0 R) :
    c+d ∈ deepSites l (corner l) (l/8) := by
  rw [mem_deepSites (by omega)]
  have := h c hc
  simp only [Deep,Prod.fst_add,Prod.snd_add,mem_square,abs_le,Prod.fst_zero,Prod.snd_zero]
    at hd this ⊢
  omega

theorem Core.middle (h : Core l U) (hl : 8 * (R+1) ≤ l) : Middle U l R := by
  intro c hc p hp
  have ht := (mem_filter.mp (h.sub hc hl ((translate_square c p R).mp hp))).1
  rw [add_sub_cancel] at ht
  exact ht

theorem rough_ready (r : ℕ) (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ l : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice}
      [Nonempty (Period N k)] {L : ℕ} {T : Tile l} {U : Finset Lattice}
      (π : ∀ u : Period N k, Coupling T L u) (D : ℤ),
      l ≤ N → 2 ≤ L → Period.Margin N k σ → Core l U →
      (𝔼 u, (π u).avg (fun x => if (D:ℝ) < distance (trace x.1).val (trace x.2).val
        then (1:ℝ) else 0)) ≤ δ/4 →
      (𝔼 u, Mass (π u) (deepSites l (corner l) (l/8)) (defectAt (Icc (-D) D))) ≤ t*(l:ℝ)^2 →
      (𝔼 u, Mass (π u) U (rough r)) ≤ δ*(l:ℝ)^2 := by
  have h₀ : 0 < δ/4 := by positivity
  obtain ⟨R,hR,hr⟩ := ((low_mass r hσ h₀).and (eventually_ge_atTop r)).exists
  obtain ⟨C,hC,h⟩ := rough_mass r R hr (δ/4) h₀
  let t := δ/4 / (C+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_⟩
  filter_upwards [eventually_ge_atTop (8*(R+1))] with l hl N i k j L T U π D hn hL hk hu ha hb
  have hm := hu.middle hl
  have hlow := hR hk π hn hm
  have hfar := apart_mass π D hm hr ha
  have hh := rough_bound π (fun u => h (π u) D hL hm.room
    (fun _ hc _ hd => hu.sub hc hl hd.mem)) hlow hfar hb hm.subset h₀.le hC
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have eq : (C+1)*t = δ/4 := mul_div_cancel₀ _ (by positivity)
  linarith only [eq,ht]

end Embed
end AlternatingHeight.Heat
