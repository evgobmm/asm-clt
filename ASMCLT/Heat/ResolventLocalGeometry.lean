module

public import Mathlib.Data.Int.Interval
public import ASMCLT.Heat.MassLawCompare
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section
/-! A logarithmic cutoff obtained by averaging m nested tents. The
cross terms of all larger tents are paid for by a geometric series. -/

open Finset
open scoped Classical

namespace AlternatingHeight.Heat.MeshCut

def cap (u : ℝ) := max 0 (min 1 (2 - u))

theorem cap_nonneg (u : ℝ) : 0 ≤ cap u := le_max_left _ _

theorem cap_le (u : ℝ) : cap u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cap_one {u : ℝ} (h : u ≤ 1) : cap u = 1 := by
  rw [cap,min_eq_left (by linarith : 1 ≤ 2-u),max_eq_right zero_le_one]

theorem cap_zero {u : ℝ} (h : 2 ≤ u) : cap u = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem cap_lip (u v : ℝ) : |cap u - cap v| ≤ |u-v| := by
  rw [cap,cap,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, show (2:ℝ)-u-(2-v)=v-u by ring,abs_sub_comm v u]
  exact max_le (abs_nonneg _) le_rfl

def tower : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m+1, a, d => cap (d/a) + tower m (2*a) d

def cutoff (m : ℕ) (a d : ℝ) := tower m a d / m

theorem tower_bound (m : ℕ) (a d : ℝ) : 0 ≤ tower m a d ∧ tower m a d ≤ m := by
  induction m generalizing a with
  | zero => simp [tower]
  | succ m ih =>
    rw [tower,Nat.cast_succ,add_comm (m:ℝ)]
    exact ⟨add_nonneg (cap_nonneg _) (ih _).1,add_le_add (cap_le _) (ih _).2⟩

theorem tower_full (m : ℕ) {a d : ℝ} (ha : 0 < a) (hd : d ≤ a) : tower m a d = m := by
  induction m generalizing a with
  | zero => simp [tower]
  | succ m ih =>
    rw [tower,cap_one ((div_le_one ha).mpr hd),ih (by positivity) (by linarith),
      Nat.cast_succ,add_comm]

theorem tower_zero (m : ℕ) {a d : ℝ} (ha : 0 < a) (hd : 2^m*a ≤ d) : tower m a d = 0 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have hv : 2^m*(2*a) ≤ d := by rwa [← mul_assoc,← pow_succ]
    have he : 2 * a ≤ d :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans hv
    rw [tower,cap_zero ((le_div_iff₀ ha).mpr he),ih (by positivity) hv,add_zero]

theorem cutoff_one {m : ℕ} (hm : 0 < m) {a d : ℝ} (ha : 0 < a) (hd : d ≤ a) :
    cutoff m a d = 1 := by
  rw [cutoff,tower_full m ha hd,div_self (by positivity)]

theorem cutoff_zero (m : ℕ) {a d : ℝ} (ha : 0 < a) (hd : 2^m*a ≤ d) :
    cutoff m a d = 0 := by
  rw [cutoff,tower_zero m ha hd,zero_div]

theorem cutoff_range {m : ℕ} (hm : 0 < m) (a d : ℝ) :
    0 ≤ cutoff m a d ∧ cutoff m a d ≤ 1 := by
  have hp : 0 < (m:ℝ) := by positivity
  exact ⟨div_nonneg (tower_bound m a d).1 hp.le,(div_le_one hp).mpr (tower_bound m a d).2⟩

theorem cap_scaled {a x y D : ℝ} (ha : 0 < a) (hd : |x-y| ≤ D) :
    |cap (x/a) - cap (y/a)| ≤ D/a := by
  apply (cap_lip _ _).trans
  rw [← sub_div,abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right hd ha.le

theorem tower_lip (m : ℕ) {a x y D : ℝ} (ha : 0 < a) (hd : |x-y| ≤ D) :
    |tower m a x - tower m a y| ≤ 2 * (D/a) := by
  induction m generalizing a with
  | zero =>
    have := (abs_nonneg _).trans hd
    simp only [tower,sub_self,abs_zero]
    positivity
  | succ m ih =>
    rw [tower,tower,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    exact (add_le_add (cap_scaled ha hd) (ih (a := 2*a) (by positivity))).trans_eq (by ring)

def inside (a x : ℝ) : ℝ := if x ≤ 2*a then 1 else 0

theorem inside_nonneg (a x : ℝ) : 0 ≤ inside a x := by
  unfold inside; split <;> simp

private theorem step_sq {a x y D : ℝ} (ha : 0 < a) (hd : |x-y| ≤ D) (m : ℕ) :
    (tower (m+1) a x - tower (m+1) a y)^2 ≤
      (tower m (2*a) x - tower m (2*a) y)^2 +
      3 * (D/a)^2 * (inside a x + inside a y) := by
  rw [tower,tower,add_sub_add_comm]
  by_cases h : x ≤ 2*a ∨ y ≤ 2*a
  · have hu : 1 ≤ inside a x + inside a y := by
      rcases h with h|h
      · rw [inside,ite_eq_left h]; exact le_add_of_nonneg_right (inside_nonneg _ _)
      · rw [show inside a y = 1 from ite_eq_left h]; exact le_add_of_nonneg_left (inside_nonneg _ _)
    have ht := tower_lip m (a := 2*a) (by positivity) hd
    rw [show 2 * (D / (2*a)) = D/a by ring] at ht
    have hb := cap_scaled ha hd
    have hx := sq_le_sq.mpr (hb.trans (le_abs_self _))
    have hy := sq_le_sq.mpr (ht.trans (le_abs_self _))
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (D/a)),hx,hy,
      sq_nonneg ((cap (x/a) - cap (y/a)) - (tower m (2*a) x - tower m (2*a) y))]
  push Not at h
  rw [cap_zero ((le_div_iff₀ ha).mpr h.1.le),cap_zero ((le_div_iff₀ ha).mpr h.2.le),
    sub_self,zero_add]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg (inside_nonneg _ _) (inside_nonneg _ _)))

variable {I : Type*} [Fintype I] {w a C D : ℝ} {x y : I → ℝ} {m : ℕ}

def Growth (w a C : ℝ) (x : I → ℝ) := ∀ s ≥ a, w * ∑ i, inside s (x i) ≤ C * s^2

theorem tower_sq (hw : 0 ≤ w) (ha : 0 < a) (hx : Growth w a C x) (hy : Growth w a C y)
    (h : ∀ i, |x i - y i| ≤ D) (m : ℕ) :
    w * ∑ i, (tower m a (x i) - tower m a (y i))^2 ≤ m * (6 * C * D^2) := by
  induction m generalizing a with
  | zero => simp [tower]
  | succ m ih =>
    have hm : a ≤ 2*a := by linarith
    have hv := ih (a := 2*a) (by positivity) (fun s hs => hx s (hm.trans hs))
      (fun s hs => hy s (hm.trans hs))
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => step_sq ha (h i) m) hw).trans
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,mul_add, mul_left_comm w (3 * _),mul_add,
      Nat.cast_succ,add_mul,one_mul]
    apply add_le_add hv
    apply (mul_le_mul_of_nonneg_left (add_le_add (hx a le_rfl) (hy a le_rfl))
      (show 0 ≤ 3*(D/a)^2 by positivity)).trans
    exact le_of_eq (by field_simp; ring)

theorem grad (hw : 0 ≤ w) (ha : 0 < a) (hx : Growth w a C x) (hy : Growth w a C y)
    (h : ∀ i, |x i - y i| ≤ D) (hm : 0 < m) :
    w * ∑ i, (cutoff m a (x i) - cutoff m a (y i))^2 ≤ (6 * C / m) * D^2 := by
  simp only [cutoff,← sub_div,div_pow]
  simp only [div_eq_mul_inv,← sum_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (tower_sq hw ha hx hy h m) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem mass (hw : 0 ≤ w) (ha : 0 < a) (hx : Growth w a C x) (hm : 0 < m) :
    w * ∑ i, cutoff m a (x i)^2 ≤ C * (2^m*a)^2 := by
  apply le_trans _ (hx (2^m*a) (le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))))
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hw
  rw [inside]
  split
  · exact pow_le_one₀ (cutoff_range hm a (x i)).1 (cutoff_range hm a (x i)).2
  · rename_i hn
    rw [cutoff_zero m ha (by linarith [show 0 ≤ (2:ℝ)^m*a by positivity]),zero_pow (by decide : 2 ≠ 0)]

theorem grad_local (hw : 0 ≤ w) (ha : 0 < a) (hx : Growth w a C x) (hy : Growth w a C y)
    (h : ∀ i, |x i - y i| ≤ D) (hm : 0 < m) (P : Prop)
    (hp : ∀ i, x i < 2^m*a ∨ y i < 2^m*a → P) :
    w * ∑ i, (cutoff m a (x i) - cutoff m a (y i))^2 ≤ (6 * C / m) * (if P then D^2 else 0) := by
  by_cases hn : P
  · rw [ite_eq_left hn]
    exact grad hw ha hx hy h hm
  have he (i : I) : cutoff m a (x i) - cutoff m a (y i) = 0 := by
    have hb := mt (hp i) hn
    push Not at hb
    rw [cutoff_zero m ha hb.1,cutoff_zero m ha hb.2,sub_zero]
  simp [he,hn]

end AlternatingHeight.Heat.MeshCut

end

noncomputable section
/-! Growth of planar mesh counts with bounded multiplicity. Each center has
a grid index and a label (for example, the offset of a neighboring hat). -/

open Finset Filter
open scoped Classical Topology

namespace AlternatingHeight.Heat.MeshCut

variable {I J : Type*} [Fintype I] [Fintype J] {r a s : ℝ}

private theorem mesh_close {u v : ℤ} {x : ℝ} (hr : 0 < r)
    (hu : |(u : ℝ)*r-x| ≤ 2*s) (hv : |(v : ℝ)*r-x| ≤ 2*s) :
    u-v ∈ Icc (-⌊4*s/r⌋₊ : ℤ) ⌊4*s/r⌋₊ := by
  have h : ((u-v).natAbs : ℝ) ≤ 4*s/r := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,le_div_iff₀ hr,← abs_of_pos hr,← abs_mul,abs_le]
    rw [abs_le] at hu hv
    constructor <;> linarith only [hu,hv]
  have hh := Nat.le_floor h
  rw [mem_Icc]
  omega

theorem grid_growth (z : I → ℤ × ℤ) (j : I → J)
    (hj : Function.Injective fun i => (z i,j i)) {d : I → ℝ} {x y : ℝ}
    (hr : 0 < r) (ha : r ≤ a)
    (hd : ∀ i, |((z i).1:ℝ)*r - x| ≤ d i ∧ |((z i).2:ℝ)*r - y| ≤ d i) :
    Growth (r^2) a (81 * Fintype.card J) d := by
  intro s hs
  have hsr := ha.trans hs
  have hp := hr.trans_le hsr
  let m := ⌊4*s/r⌋₊
  let L := Icc (-(m:ℤ)) m
  let S := univ.filter fun i => d i ≤ 2*s
  have hh : #S ≤ (2*m+1)^2 * Fintype.card J := by
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have hj' : #L = 2*m+1 := by
      unfold L
      rw [Int.card_Icc]
      omega
    have he : #((L ×ˢ L) ×ˢ (univ : Finset J)) = (2*m+1)^2 * Fintype.card J := by
      rw [card_product,card_product,card_univ,hj',sq]
    rw [← he]
    refine card_le_card_of_injOn (fun k => (z k - z i,j k)) ?_ ?_
    · intro k hk
      have hk' := (mem_filter.mp hk).2
      have hi' := (mem_filter.mp hi).2
      exact mem_product.mpr ⟨mem_product.mpr
        ⟨mesh_close hr ((hd k).1.trans hk') ((hd i).1.trans hi'),
         mesh_close hr ((hd k).2.trans hk') ((hd i).2.trans hi')⟩,mem_univ _⟩
    · intro k _ l _ hkl
      exact hj (Prod.ext (sub_left_inj.mp (Prod.mk.inj hkl).1) (Prod.mk.inj hkl).2)
  have hm : (m:ℝ) ≤ 4*s/r := Nat.floor_le (by positivity)
  have ht : r * (2*(m:ℝ)+1) ≤ 9*s := by
    rw [le_div_iff₀ hr] at hm
    linarith
  have hw : ∑ i, inside s (d i) = (#S:ℝ) := by
    simp only [S,inside, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hw]
  have hk : (#S:ℝ) ≤ (2*(m:ℝ)+1)^2 * Fintype.card J := by exact_mod_cast hh
  apply (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans
  rw [← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))).trans_eq (by ring)

end AlternatingHeight.Heat.MeshCut

end

noncomputable section
/-! Interior and exterior localization use the same three level sets of
a Lipschitz function. Only the choice of the distance function changes. -/

open ASM.Paper.Surface Metric
open scoped Classical Topology

namespace AlternatingHeight.Heat.SpatialCollar
open MeshCut

variable {K D U : Set Plane} {s φ ψ : Plane → ℝ} {a B L t : ℝ}

def ramp (s : Plane → ℝ) (t : ℝ) (x : Plane) := cap (t + 2 - s x)

theorem ramp_zero {x : Plane} (h : s x ≤ t) : ramp s t x = 0 :=
  cap_zero (by linarith)

theorem ramp_one {x : Plane} (h : t + 1 ≤ s x) : ramp s t x = 1 :=
  cap_one (by linarith)

theorem ramp_bound (s : Plane → ℝ) (t : ℝ) (x : Plane) : |ramp s t x| ≤ 1 := by
  rw [ramp,abs_of_nonneg (cap_nonneg _)]
  exact cap_le _

theorem ramp_collar (hl : 0 < L) (hb : ∀ x, |φ x| + |a| ≤ L)
    (hd : ∀ x y, |s x-s y| ≤ L * dist x y)
    (hk : (∀ x, 0 ≤ s x → x ∈ K) ∨ (a = 0 ∧ ∀ x, s x ≤ 7 → x ∈ K))
    (hf : ∀ x, φ x ≠ a → s x ≤ 0) (ht : 1 ≤ t) (ht' : t ≤ 5)
    (hp : ∀ x, |ψ x| ≤ 1) (hi : ∀ x, t-1 ≤ s x → ψ x = 1) :
    SpatialCollar K φ ψ (ramp s t) a L := by
  have far (x y) (h : 1 ≤ s x - s y ∨ 1 ≤ s y - s x) : 1 ≤ L * dist x y := by
    refine le_trans ?_ (hd x y)
    exact h.elim (fun h => h.trans (le_abs_self _))
      (fun h => h.trans ((le_abs_self _).trans_eq (abs_sub_comm ..)))
  have above (x y) (h : ramp s t x ≠ ramp s t y) (hx : s x ≤ t) : t < s y := by
    by_contra! hy
    exact h ((ramp_zero hx).trans (ramp_zero hy).symm)
  refine ⟨hl,hb,hp,ramp_bound _ _,?_,?_,?_,?_,?_⟩
  · intro x y
    apply (cap_lip _ _).trans
    rw [show t+2-s x-(t+2-s y) = s y-s x by ring,abs_sub_comm]
    exact hd _ _
  · intro x y h
    rcases hk with h₁|⟨_,h₁⟩
    · rcases le_or_gt 0 (s x) with hx|hx
      · exact Or.inl (h₁ x hx)
      have hy := above x y h (by linarith)
      exact Or.inr ⟨h₁ y (by linarith),far x y (Or.inr (by linarith))⟩
    rcases le_or_gt (s x) 7 with hx|hx
    · exact Or.inl (h₁ x hx)
    have hy : s y < t+1 := by
      by_contra! hu
      exact h ((ramp_one (by linarith : t+1 ≤ s x)).trans (ramp_one hu).symm)
    exact Or.inr ⟨h₁ y (by linarith),far x y (Or.inl (by linarith))⟩
  · intro x y h hψ
    have hx : s x < t-1 := lt_of_not_ge fun hh => hψ (hi _ hh)
    have hy := above x y h (by linarith)
    exact far x y (Or.inr (by linarith))
  · intro x y hx hy
    have hu : t < s x := lt_of_not_ge fun ht => hx (ramp_zero ht)
    have hv := hf _ hy
    exact ⟨far x y (Or.inl (by linarith)),hk.elim
      (fun h => Or.inl (h x (by linarith))) (fun h => Or.inr (h.2 y (by linarith)))⟩
  intro x hx ha
  have hu : t < s x := lt_of_not_ge fun ht => hx (ramp_zero ht)
  exact hk.resolve_right (fun h => ha h.1) x (by linarith)

theorem three (hl : 0 < L) (hb : ∀ x, |φ x| + |a| ≤ L)
    (hd : ∀ x y, |s x-s y| ≤ L * dist x y)
    (hk : (∀ x, 0 ≤ s x → x ∈ K) ∨ (a = 0 ∧ ∀ x, s x ≤ 7 → x ∈ K))
    (hf : ∀ x, φ x ≠ a → s x ≤ 0) :
    SpatialCollar K φ 1 (ramp s 1) a L ∧
    SpatialCollar K φ (ramp s 1) (ramp s 3) a L ∧
    SpatialCollar K φ (ramp s 3) (ramp s 5) a L :=
  ⟨ramp_collar hl hb hd hk hf le_rfl (by norm_num) (by simp) (by simp),
    ramp_collar hl hb hd hk hf (by norm_num) (by norm_num) (ramp_bound _ _)
      (fun _ h => ramp_one (by linarith)),
    ramp_collar hl hb hd hk hf (by norm_num) le_rfl (ramp_bound _ _)
      (fun _ h => ramp_one (by linarith))⟩

theorem distance (hD : IsCompact D) (ho : IsOpen U) (hu : D ⊆ U) (B : ℝ) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ U ∧ ∃ s : Plane → ℝ, ∃ L : ℝ,
      0 < L ∧ B ≤ L ∧ (∀ x y, |s x-s y| ≤ L * dist x y) ∧
      (∀ x ∈ D, s x = 0) ∧ (∀ x, s x ≤ 7 → x ∈ K) := by
  obtain ⟨δ,hδ,hs⟩ := hD.exists_cthickening_subset_open ho hu
  let L := max (8/δ) B
  have hl : 8/δ ≤ L := le_max_left _ _
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  refine ⟨cthickening δ D,hD.cthickening,hs,?_⟩
  rcases D.eq_empty_or_nonempty with rfl|he
  · exact ⟨fun _ => 8,L,hp,le_max_right _ _,fun x y => by simp; positivity,
      by simp,fun x => by norm_num⟩
  refine ⟨fun x => L * infDist x D,L,hp,le_max_right _ _,?_,?_,?_⟩
  · intro x y
    rw [← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using
      (lipschitz_infDist_pt D).dist_le_mul x y) hp.le
  · intro x hx
    simp only [infDist_zero_of_mem hx,mul_zero]
  intro x hx
  refine thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt he).mpr ?_)
  by_contra! hn
  linarith only [hx,mul_le_mul_of_nonneg_left hn hp.le,(div_le_iff₀ hδ).mp hl]

end AlternatingHeight.Heat.SpatialCollar
