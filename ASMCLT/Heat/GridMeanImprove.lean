module

public import ASMCLT.Heat.CompareMean
public import ASMCLT.Heat.Mesh
public import ASMCLT.Heat.SmoothGridBound

@[expose] public section

noncomputable section
/-! Macroscopic error of a uniform filling of a nearly planar trace.
The reference winding and square size need not coincide. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves

variable {r N : ℕ} {k : Lattice} {p : Lattice} {a b d ε : ℝ}

def plane (a b : ℝ) (p : Lattice) := a * p.1 + b * p.2

def slopeError (N : ℕ) (k : Lattice) (a b : ℝ) :=
  |(k.1:ℝ) / N - a| + |(k.2:ℝ) / N - b|

theorem tile_bounds (T : Tile r) (hp : p ∈ Moves.box r) :
    0 ≤ (T.valAt p : ℝ) ∧ (T.valAt p : ℝ) ≤ 2 * r := by
  have h := normalized_range T.compat (box_iff.mp hp)
  rw [T.origin, sub_zero] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast (show T.valAt p ≤ 2 * (r:ℤ) by omega)⟩

variable [NeZero N]

theorem sample_error_iff (u : Period N k) :
    error (Period.mean N k) (sample r u) ≤ ε * r ↔ Period.Near r ε u := by
  rw [error_le_iff, Period.Near]
  exact forall_congr' fun p => forall_congr' fun hp => by rw [sample_read _ hp, Period.dev]

variable [Nonempty (Period N k)]

theorem sample_error_bound (r : ℕ) (u : Period N k) :
    error (Period.mean N k) (sample r u) ≤ 2 * r := by
  refine error_le_iff.mpr fun p hp => ?_
  have h (v : Period N k) : 0 ≤ (v.H p : ℝ) ∧ (v.H p : ℝ) ≤ 2 * r := by
    simpa only [sample_read _ hp] using tile_bounds (sample r v) hp
  have h₀ : 0 ≤ Period.mean N k p := expect_nonneg fun v _ => (h v).1
  have h₁ : Period.mean N k p ≤ 2 * r := expect_le univ_nonempty fun v _ => (h v).2
  rw [sample_read _ hp, abs_le]
  constructor <;> linarith only [h₀,h₁,(h u).1,(h u).2]

theorem sample_error_le (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (r : ℕ) (he : 0 ≤ ε) :
    (𝔼 u : Period N k, error (Period.mean N k) (sample r u)) ≤
      ε * r + 2 * r * 𝔼 u : Period N k, if Period.Near r ε u then (0:ℝ) else 1 := by
  rw [mul_expect, ← Fintype.expect_const (ι := Period N k) (ε * r), ← expect_add_distrib]
  refine expect_le_expect fun u _ => ?_
  split
  · next h =>
    rw [mul_zero, add_zero]
    exact (sample_error_iff _).mpr h
  rw [mul_one]
  exact (sample_error_bound _ _).trans (le_add_of_nonneg_left (by positivity))

theorem mean_error_eventually (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)],
      (𝔼 u : Period N k, error (Period.mean N k) (sample r u)) ≤ ε * r := by
  filter_upwards [Period.near_eventually (show 0 < ε / 2 by positivity)
    (show 0 < ε / 4 by positivity)] with r hr N i k j
  apply (sample_error_le N k r (show 0 ≤ ε / 2 by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (hr N k) (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

theorem plane_diff (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (a b : ℝ) (hp : p ∈ Moves.box r) :
    |Period.mean N k p - plane a b p| ≤ slopeError N k a b * r := by
  obtain ⟨hx,hy,hx',hy'⟩ := in_box.mp hp
  have h (s t : ℝ) (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x ≤ r) :
      |(s-t)*x| ≤ |s-t| * r := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x by exact_mod_cast h₀)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (abs_nonneg _)
  rw [Period.mean_plane, plane, slopeError, add_mul]
  rw [show (k.1:ℝ)/N*p.1 + (k.2:ℝ)/N*p.2 - (a*p.1 + b*p.2) =
    (k.1/N-a)*p.1 + (k.2/N-b)*p.2 by ring]
  exact (abs_add_le _ _).trans (add_le_add (h _ _ _ hx hx') (h _ _ _ hy hy'))

theorem error_plane (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)]
    (a b : ℝ) (T : Tile r) :
    error (plane a b) T ≤ error (Period.mean N k) T + slopeError N k a b * r := by
  refine error_le_iff.mpr fun p hp => ?_
  exact (abs_sub_le _ (Period.mean N k p) _).trans
    (add_le_add (le_error _ _ hp) (plane_diff N k a b hp))

theorem plane_error_eventually (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] (a b : ℝ),
      (𝔼 u : Period N k, error (plane a b) (sample r u)) ≤ (ε + slopeError N k a b) * r := by
  filter_upwards [mean_error_eventually he] with r hr N i k j a b
  rw [add_mul]
  have h := expect_le_expect (s := (univ : Finset (Period N k))) fun u _ =>
    error_plane N k a b (sample r u)
  rw [expect_add_distrib, Fintype.expect_const] at h
  exact h.trans (add_le_add (hr N k) le_rfl)

theorem trace_error_eventually (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (k : Lattice) [Nonempty (Period N k)] (a b d : ℝ)
      (T : Tile r), r ≤ N → NearTrace (plane a b) T d →
      (𝔼 x : Fill T, error (plane a b) (trace x).val) ≤ d + (ε + 2 * slopeError N k a b) * r := by
  filter_upwards [plane_error_eventually (show 0 < ε / 2 by positivity)]
    with r hr N i k j a b d T hN ht
  apply (ht.expect_error (k := k) hN).trans
  linarith only [hr N k a b]

private theorem round_axis (hr : 0 < r) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ⌊a*r⌋ ∧ ⌊a*r⌋ ≤ (r:ℤ) ∧ |(⌊a*r⌋:ℝ) / r - a| * r ≤ 1 := by
  have h : 0 < (r:ℝ) := by positivity
  have hu := Int.floor_le (a*r)
  have hl := Int.lt_floor_add_one (a*r)
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg ha.1 h.le), ?_, ?_⟩
  · have h₁ : a * r ≤ (r:ℝ) := by simpa using mul_le_mul_of_nonneg_right ha.2 h.le
    exact_mod_cast hu.trans h₁
  calc
    _ = |((⌊a*r⌋:ℝ) / r - a) * r| := by rw [abs_mul, abs_of_nonneg h.le]
    _ ≤ 1 := by
      rw [sub_mul, div_mul_cancel₀ _ h.ne', abs_le]
      constructor <;> linarith only [hu,hl]

theorem winding_exists (hr : 0 < r) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ∃ k : Lattice, Nonempty (Period r k) ∧ slopeError r k a b * r ≤ 2 := by
  obtain ⟨a₀,a₁,ax⟩ := round_axis hr ha
  obtain ⟨b₀,b₁,bx⟩ := round_axis hr hb
  refine ⟨(⌊a*r⌋,⌊b*r⌋), ⟨Period.seed hr ⟨a₀,a₁,b₀,b₁⟩⟩, ?_⟩
  simp only [slopeError,add_mul]
  linarith only [ax,bx]

/-- Uniform over the closed square of slopes and all boundary traces.
Only the side length needs to be large compared with ε. -/
theorem uniform_error_eventually (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ {a b d : ℝ} {T : Tile r}, a ∈ Set.Icc (0:ℝ) 1 →
      b ∈ Set.Icc (0:ℝ) 1 → NearTrace (plane a b) T d →
      (𝔼 x : Fill T, error (plane a b) (trace x).val) ≤ d + ε * r := by
  filter_upwards [trace_error_eventually (show 0 < ε / 2 by positivity),
    eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (8 / ε))] with r h hr he' a b d T ha hb ht
  obtain ⟨k,hk,hk'⟩ := winding_exists hr ha hb
  have : NeZero r := ⟨hr.ne'⟩
  apply (h r k a b d T le_rfl ht).trans
  linarith only [hk', (div_le_iff₀ he).mp he']

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! A discrepancy in the stationary coupling forces an exceptional
periodic exterior. No union bound over sites of the filling is needed. -/

open ASM.Paper.Surface Finset Filter
open scoped Classical BigOperators Topology

namespace AlternatingHeight.Heat.Embed
open Moves Contour

variable {r L N : ℕ} {k p : Lattice} {T U : Tile r} {a b d ε δ η t : ℝ}

theorem table_distance (x : Fill T) (y : Fill U) (hp : p ∈ Moves.box r) :
    |(table x.val (corner r + p) : ℝ) - table y.val (corner r + p)| ≤
      distance (trace x).val (trace y).val := by
  rw [trace_read x hp, trace_read y hp, Int.cast_add, Int.cast_add, add_sub_add_left_eq_sub]
  exact le_error (fun q => (trace y).val.valAt q) _ hp

theorem free_distance (x : Fill T) (y : Fill U) (hp : p ∈ free r) :
    |(table x.val p : ℝ) - table y.val p| ≤ distance (trace x).val (trace y).val := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact table_distance x y (Moves.subset hq)

variable [NeZero N] [Nonempty (Period N k)] (π : ∀ u : Period N k, Coupling T L u)

theorem NearTrace.discrepancy (h : NearTrace (plane a b) T d) (hl : 2 ≤ L)
    (ht : d + (ε + slopeError N k a b) * r ≤ t) :
    (𝔼 u, (π u).avg (fun x =>
      if t < distance (trace x.1).val (trace x.2).val then (1:ℝ) else 0)) ≤
    𝔼 u : Period N k, if Period.Near r ε u then (0:ℝ) else 1 := by
  refine expect_le_expect fun u _ => ?_
  rw [← (π u).const (if Period.Near r ε u then (0:ℝ) else 1)]
  refine (π u).toLaw.mono_support fun x hx => ?_
  by_cases hu : Period.Near r ε u
  · have he := (sample_error_iff u).mpr hu
    have hf := error_plane N k a b (sample r u)
    have hm := h.support (π u) hl x hx
    have hd : distance (trace x.1).val (trace x.2).val ≤ t := by linarith only [ht,he,hf,hm]
    simp [hu, not_lt.mpr hd]
  simp only [ite_eq_right hu]
  split <;> norm_num

/-- For any fixed positive relative threshold, the exceptional probability
vanishes uniformly when both trace and winding errors are small. -/
theorem discrepancy_eventually (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ} [NeZero N] {k : Lattice} [Nonempty (Period N k)]
      {a b d t : ℝ} {T : Tile r} {L : ℕ} (π : ∀ u : Period N k, Coupling T L u),
      2 ≤ L → NearTrace (plane a b) T d → d ≤ η / 3 * r → slopeError N k a b ≤ η / 3 →
      η * r ≤ t → (𝔼 u, (π u).avg (fun x =>
        if t < distance (trace x.1).val (trace x.2).val then (1:ℝ) else 0)) ≤ δ := by
  filter_upwards [Period.near_eventually (show 0 < η / 3 by positivity) hδ]
    with r h N i k j a b d t T L π hl ht hd hs he
  apply le_trans _ (h N k)
  apply ht.discrepancy π hl
  linarith only [hd, he, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

end AlternatingHeight.Heat.Embed

end

noncomputable section
/-! Restrict a periodic filling, then balance all traces in its translation
ensemble. The slope error is continuous, so the estimate passes to the
closed block hypograph defining entropy. -/

open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.Entropy
open Embed
variable {n N : ℕ} {s t a : ℝ}

theorem sampled_count (X : Tile n) (N : ℕ) [NeZero N] (k : Lattice)
    [Nonempty (Period N k)]
    (h : ∀ p ∈ latticeBoundary n n, |(X.valAt p:ℝ) - planeAt s t p| ≤ a) :
    (𝔼 u : Period N k, logCount (sample n u)) ≤
      logCount X + price n * (1+(a + slopeError N k s t * n)) := by
  apply average
  intro p hp
  have hb := box_iff.mpr hp.1
  have hq : (𝔼 u : Period N k, ((sample n u).valAt p:ℝ)) =
      planeAt ((k.1:ℝ)/N) ((k.2:ℝ)/N) p := by
    simp only [sample_read _ hb]
    exact Period.mean_plane N k p
  rw [hq,abs_sub_comm]
  apply (abs_sub_le _ (planeAt s t p) _).trans
  refine add_le_add (h p hp) ?_
  obtain ⟨hx,hy,hx',hy'⟩ := Moves.in_box.mp hb
  rw [abs_sub_comm]
  simp only [slopeError,planeAt,add_sub_add_comm,← sub_mul,add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ p.1 by exact_mod_cast hx),
    abs_of_nonneg (show (0:ℝ) ≤ p.2 by exact_mod_cast hy)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hx') (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hy') (abs_nonneg _))

private theorem close_lower (X : Tile n) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : ∀ B : Block, (n:ℝ)^2 * B.rate ≤ logCount X +
      price n * (1 + (a + (|B.s-s|+|B.t-t|)*n)) + 4*n) :
    (n:ℝ)^2 * entropy (s,t) ≤ logCount X + price n * (1+a) + 4*n := by
  let C : Set EntropyPoint := {x | (n:ℝ)^2 * x.2 ≤ logCount X +
    price n * (1 + (a + (|x.1.1-s|+|x.1.2-t|)*n)) + 4*n}
  have hc : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have hu : blockHypograph ⊆ C := by
    rintro ⟨p,u⟩ ⟨B,hp,hu⟩
    change p = (B.s,B.t) at hp
    subst p
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (h B)
  have hp : (s,t) ∈ ASM.Paper.square := ⟨⟨hs.1,ht.1⟩,hs.2,ht.2⟩
  have ht' := closure_minimal hu hc (entropy_mem hp)
  simpa [C] using ht'

theorem affine_lower (X : Tile n) (hn : 0 < n)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : ∀ z ∈ latticeBoundary n n, |(X.valAt z:ℝ) - planeAt s t z| ≤ a) :
    (n:ℝ)^2 * entropy (s,t) ≤ logCount X + price n * (1+a) + 4*n := by
  apply close_lower X hs ht
  intro B
  obtain ⟨N,hN,i,v,hv,hd,h₁,h₂,hb⟩ := repeat_rate B hn
  have hc := sampled_count X N v h
  rw [slopeError,h₁,h₂] at hc
  have hu := hb.trans ((Mosaic.periodic_upper (v := v) hn hd).trans
    (add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) le_rfl))
  apply le_of_mul_le_mul_left _ (show 0 < ((N:ℝ)/n)^2 by positivity)
  rw [←mul_assoc,div_pow,div_mul_cancel₀ _ (by positivity)]
  refine hu.trans_eq ?_
  rw [mul_add _ (_ + _)]
  rw [div_pow]
  congr 1
  field_simp

end AlternatingHeight.Heat.Entropy

end

noncomputable section
open ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.SmoothGrid
open Embed Entropy

section
/-! Compare each tile to the tangent plane at each of its cells.
Summing the comparisons bypasses any need to round a mean slope. -/

variable {s k n : ℕ} {w : Lattice → ℝ}

private theorem piece_lower (hw : Valid (latticeBox s s) w) (hk : 0 < k)
    (a : Lattice) (hB : (⟨a,k,k⟩ : Frame).carrier ⊆ latticeBox s s) :
    ∑ p ∈ cells k, entropy (grad (smooth s (k^2) w) (a+p)) ≤
      logCount (piece (competitor hw hk) ⟨a,k,k⟩) + (price k * 10 + 4*k) := by
  let B : Frame := ⟨a,k,k⟩
  let u := smooth s (k^2) w
  let T := competitor hw hk
  have hu : Valid Set.univ u := hw.smooth (pow_pos hk 2)
  have hh (p) (hp : p ∈ cells k) :
      (k:ℝ)^2 * entropy (grad u (a+p)) ≤ logCount (piece T B) + price k * (1+9) + 4*k := by
    have hg := hu.grad (a+p)
    refine affine_lower (piece T B) hk ⟨hg.1.1,hg.2.1⟩ ⟨hg.1.2,hg.2.2⟩ ?_
    intro z hz
    have hm := B.shift_mem hz.1
    have hr := piece_read T B hm
    rw [add_sub_cancel_left,(globalPatch_valid T).2 (hB hm),
      (globalPatch_valid T).2 (hB B.origin_mem)] at hr
    rw [hr,Int.cast_sub]
    refine (abs_sub_le _ (u (a+z) - u a) _).trans ?_
    have h₁ := (hu.box s).tile_diff (hB hm) (hB B.origin_mem)
    have hb := mem_cells.mp hp
    have h₂ := hw.affine hk a (p := p) (box_membership.mpr (by omega)) hz.1
    exact (add_le_add h₁ h₂).trans (by norm_num)
  have hs := sum_le_sum hh
  rw [← mul_sum,sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow] at hs
  rw [← add_assoc,show (10:ℝ) = 1+9 by norm_num]
  exact le_of_mul_le_mul_left hs (by positivity)

theorem grid_lower (hw : Valid (latticeBox s s) w) (hk : 0 < k) :
    ∑ p ∈ cells s, entropy (grad w p) ≤ logCount (competitor hw hk) +
      (↑(s/k):ℝ)^2 * (price k * 10 + 4*k) + 2*s*k + 2*s*(k:ℝ)^2 := by
  have h := smooth_sum hw (pow_pos hk 2)
  rw [Nat.cast_pow] at h
  refine h.trans (add_le_add (grid_sum (hw.smooth (pow_pos hk 2)) hk (competitor hw hk) ?_) le_rfl)
  rintro ⟨a,l,m⟩ hl hm hb
  change l = k at hl
  change m = k at hm
  subst l m
  exact piece_lower hw hk a hb

theorem competitor_lower (S : Finset Lattice) (W : ASM n) (a : Lattice)
    (hw : Valid (latticeBox s s) w) (hk : 0 < k) (hs : s ≤ k^3)
    (he : Set.EqOn w (smooth s (k^2) (Board.mean S W a)) (latticeBoundary s s)) :
    ∑ p ∈ cells s, entropy (grad w p) ≤
      (𝔼 x : Board S W, logCount (Embed.restrict s a x.val)) + price s * (18*(k:ℝ)^2) +
      (↑(s/k):ℝ)^2 * (price k * 10 + 4*k) + 2*s*k + 2*s*(k:ℝ)^2 :=
  (grid_lower hw hk).trans (add_le_add (add_le_add (add_le_add
    (competitor_cost S W a hw hk hs he) le_rfl) le_rfl) le_rfl)
end

section
/-! Finite variational inequality for the smoothed unconditional mean.
The mesh side k can be any positive integer with k ≤ s ≤ k³. -/

variable {n s k : ℕ} {S : Finset Lattice} {a : Lattice} {w : Lattice → ℝ}

private theorem price_le (hk : 0 < k) (hs : k ≤ s) :
    price k ≤ 16*k*Real.log (s+2) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold price
  exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by gcongr))
    (Real.log_nonneg (by linarith)) (by positivity)

theorem mesh_cost (hk : 0 < k) (hl : k ≤ s) (hs : s ≤ k^3) :
    price s * (18*(k:ℝ)^2) +
        (↑(s/k):ℝ)^2 * (price k * 10 + 4*k) + 2*s*k + 4*s*(k:ℝ)^2 +
        (s:ℝ)^2 * (price k * 12 / (k:ℝ)^2) + 4*s*(s+(k:ℝ)^2)/k ≤
      660*s*(k:ℝ)^2*(1 + Real.log (s+2)) := by
  let L := Real.log (s+2)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs' : (s:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast hs
  have h₁ := price_le hk hl
  have h₂ := price_le (hk.trans_le hl) le_rfl
  have hp : price k * 10 + 4*k ≤ 164*k*(1+L) := by
    unfold L at *
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg k) hL,Nat.cast_nonneg (α := ℝ) k]
  have hq : (↑(s/k):ℝ) * k ≤ s := by exact_mod_cast Nat.div_mul_le_self s k
  have hm : (↑(s/k):ℝ) ≤ (k:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by positivity)
    rw [← pow_succ]
    exact hq.trans hs'
  have h₃ : (↑(s/k):ℝ)^2*k ≤ s*(k:ℝ)^2 := by
    rw [sq,mul_assoc,mul_comm]
    exact mul_le_mul hq hm (by positivity) (by positivity)
  have h₄ : (↑(s/k):ℝ)^2 * (price k * 10 + 4*k) ≤
      164*s*(k:ℝ)^2*(1+L) := by
    apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 1+L by positivity)]
  have h₅ : (s:ℝ)^2 * (price k * 12 / (k:ℝ)^2) ≤
      192*s*(k:ℝ)^2*L := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold L at *
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (s:ℝ)),
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ (s:ℝ)*k*Real.log (s+2) by positivity)]
  have h₆ : 4*s*(s+(k:ℝ)^2)/k ≤ 8*s*(k:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg s),
      mul_le_mul_of_nonneg_left hk' (show 0 ≤ s*(k:ℝ)^2 by positivity)]
  unfold L at *
  linarith only [h₄,h₅,h₆,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left hk' (show 0 ≤ (s:ℝ)*k by positivity),
    show 0 ≤ s*(k:ℝ)^2 by positivity,show 0 ≤ s*(k:ℝ)^2*Real.log (s+2) by positivity]

theorem mean_compares (fit : Fits n s a) (hS : region s a ⊆ S) (W : ASM n)
    (hw : Valid (latticeBox s s) w) (hk : 0 < k) (hl : k ≤ s) (hs : s ≤ k^3)
    (he : Set.EqOn w (smooth s (k^2) (Board.mean S W a)) (latticeBoundary s s)) :
    ∑ p ∈ cells s, entropy (grad w p) ≤
      (∑ p ∈ cells s, entropy (grad (smooth s (k^2) (Board.mean S W a)) p)) +
      660*s*(k:ℝ)^2*(1 + Real.log (s+2)) := by
  linarith only [competitor_lower S W a hw hk hs he,mean_upper fit hS hk hl W,
    mesh_cost hk hl hs]

theorem mesh_exists (hs : 0 < s) :
    ∃ k : ℕ, 0 < k ∧ k ≤ s ∧ s ≤ k^3 ∧ k^3 ≤ 8*s := by
  have h : ∃ k : ℕ, s ≤ k^3 := ⟨s,le_self_pow₀ (by omega) (by decide)⟩
  let k := Nat.find h
  have h₁ : s ≤ k^3 := Nat.find_spec h
  have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by simp [hz] at h₁; omega
  refine ⟨k,hk,Nat.find_min' h (le_self_pow₀ (by omega) (by decide)),h₁,?_⟩
  by_cases he : k = 1
  · rw [he,one_pow]; omega
  have hp : (k-1)^3 < s := lt_of_not_ge (Nat.find_min h (show k-1 < k by omega))
  calc
    k^3 ≤ (2*(k-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 8*s := by rw [mul_pow]; omega
end

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! One-step improvement and its iteration on the actual mean of a pinned
board. At every radius we smooth the original mean anew. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Finset Filter
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Embed

variable {p₀ : Plane}

theorem flat_step (hp : p₀ ∈ openSquare) :
    ∃ θ C a : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < C ∧ 0 < a ∧
    ∃ R₀ : ℕ, ∀ {n : ℕ} {S : Finset Lattice} {W : ASM n} {c : Lattice}
      {R : ℕ} {p : Plane} {δ : ℝ}, R₀ ≤ R → Fits n (2*R) (lowerCorner c R) →
      region (2*R) (lowerCorner c R) ⊆ S → ‖p-p₀‖ ≤ a → δ ≤ a →
      (R:ℝ)^((-1:ℝ)/20) ≤ δ → Flat S W c R p δ →
      ∃ q, ‖q-p‖ ≤ C*δ ∧ Flat S W c ⌊θ*R⌋₊ q (δ/2) := by
  obtain ⟨θ,C,a,hθ,hu,hC,ha,h⟩ := improvement hp
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (grid_rates hθ ha)
  refine ⟨θ,2*C,a/2,hθ,hu,by positivity,by positivity,max R₀ 1,?_⟩
  intro n S W c R p δ hR fit hS hp' hδ' hδ hflat
  have hpos : 0 < R := by omega
  have hs : 0 < 2*R := by positivity
  have hd : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  obtain ⟨k,hk,hl,h₁,h₂⟩ := mesh_exists hs
  obtain ⟨i₁,i₂,i₃,i₄,i₅,i₆⟩ := hR₀ R (by omega) k hk h₁ h₂ δ hδ
  obtain ⟨b,hb⟩ := hflat.anchored
  let μ := Board.mean S W (lowerCorner c R)
  let u := smooth (2*R) (k^2) μ
  let X : Scene := ⟨2*R,k,p,b,2*δ,rateE (2*R) k,u⟩
  have hv : Valid (latticeBox (2*R) (2*R)) μ := (mean_valid S W (lowerCorner c R)).box _
  have hc (z) (hz : z ∈ latticeBox (2*R) (2*R)) : |u z - μ z| ≤ 2*(k:ℝ)^2 := by
    simpa only [Nat.cast_pow] using hv.smooth_close (pow_pos hk 2) hz
  have hg : X.Good := by
    refine ⟨hs,hk,mul_pos (by norm_num) hd,?_,hv.smooth (pow_pos hk 2),?_,?_⟩
    · change 0 ≤ rateE (2*R) k
      have ht : 0 ≤ Real.log ((↑(2*R:ℕ):ℝ)+2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2*R)])
      unfold rateE
      positivity
    · exact fun _ hw => mean_compares fit hS W hw hk hl h₁
    intro z hz
    change |u z - (planeAt p.1 p.2 z + b)| ≤ 2*δ*(↑(2*R:ℕ):ℝ)
    apply (abs_sub_le _ (μ z) _).trans
    apply (add_le_add (hc z hz) (hb z hz)).trans
    push_cast at i₅ ⊢
    linarith only [i₅]
  obtain ⟨q,hq,b',hb'⟩ := h X hg (hp'.trans (by linarith))
    (show 2*δ ≤ a by linarith) i₁ i₂ i₃ i₄
  refine ⟨q,hq.trans_eq (show C*(2*δ) = 2*C*δ by ring),?_⟩
  apply Flat.of_shrunk (b := b') hpos hθ hu
  intro z hz ht
  apply (abs_sub_le _ (u z) _).trans
  rw [abs_sub_comm (Board.mean ..),add_comm]
  rw [← mul_assoc]
  exact (add_le_add (hb' z ht) (hc z hz)).trans i₆

theorem nested_fits {n R r : ℕ} {c : Lattice} (hr : r ≤ R)
    (fit : Fits n (2*R) (lowerCorner c R)) : Fits n (2*r) (lowerCorner c r) := by
  simp only [fits_iff,lowerCorner] at fit ⊢
  omega

theorem nested_region {R r : ℕ} {c : Lattice} (hr : r ≤ R) :
    region (2*r) (lowerCorner c r) ⊆ region (2*R) (lowerCorner c R) := by
  intro z hz
  simp only [mem_region,Moves.interior,lowerCorner,Prod.fst_sub,Prod.snd_sub] at hz ⊢
  omega

theorem uniform_flat (hp : p₀ ∈ openSquare) :
    ∃ θ a : ℝ, 0 < θ ∧ θ < 1/16 ∧ 0 < a ∧ ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ r₀ : ℕ, 0 < r₀ ∧
    ∀ {n : ℕ} {S : Finset Lattice} {W : ASM n} {c : Lattice} {R r : ℕ} {p : Plane},
      Fits n (2*R) (lowerCorner c R) → region (2*R) (lowerCorner c R) ⊆ S →
      r₀ ≤ r → r ≤ R → ‖p-p₀‖ ≤ a → Flat S W c R p η →
      ∃ t : ℕ, r ≤ t ∧ θ*t ≤ 2*r ∧ ∃ q, ‖q-p‖ ≤ ε ∧ Flat S W c t q ε := by
  obtain ⟨θ,C,a,hθ,hu,hC,ha,R₀,hstep⟩ := flat_step hp
  refine ⟨θ,a/2,hθ,hu,by positivity,?_⟩
  intro ε he
  obtain ⟨η,hη,r₀,hr₀,h⟩ := iterate_flat hθ hu hC ha R₀ he
  refine ⟨η,hη,r₀,hr₀,?_⟩
  intro n S W c R r p fit hS hr hR hp' hflat
  let P (k : ℕ) (q : Plane) (δ : ℝ) := k ≤ R ∧ Flat S W c k q δ
  have step (k : ℕ) (q : Plane) (δ : ℝ) (hk : R₀ ≤ k)
      (h₁ : (k:ℝ)^((-1:ℝ)/20) ≤ δ) (h₂ : δ ≤ a) (hq : ‖q-p₀‖ ≤ a) (hb : P k q δ) :
      ∃ q', ‖q'-q‖ ≤ C*δ ∧ P ⌊θ*k⌋₊ q' (δ/2) := by
    obtain ⟨q',hq',h'⟩ := hstep hk (nested_fits hb.1 fit)
      ((nested_region hb.1).trans hS) hq h₂ h₁ hb.2
    have ht : ⌊θ*k⌋₊ ≤ k := Nat.floor_le_of_le
      (mul_le_of_le_one_left (Nat.cast_nonneg k) (by linarith))
    exact ⟨q',hq',ht.trans hb.1,h'⟩
  obtain ⟨t,ht,ht',q,hq,_,hf'⟩ := h p₀ P
    (fun _ _ _ _ hδ hb => ⟨hb.1,hb.2.mono hδ⟩) step R r p hr hR hp' ⟨le_rfl,hflat⟩
  exact ⟨t,ht,ht',q,hq,hf'⟩

end AlternatingHeight.Heat.SmoothGrid
