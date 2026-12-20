module

public import ASMCLT.Moment
public import ASMCLT.Heat.GridPinned
public import ASMCLT.Heat.ParallelArms

@[expose] public section

noncomputable section
open ASM.Paper.Surface Finset Filter
open scoped Classical Topology
namespace AlternatingHeight.Heat.Outer

section
/-! Uniform unscaled second moments on the strictly frozen side of the arctic curve. -/

open Moves Contour

variable {n : ℕ} {p : Lattice} {ε δ : ℝ}

def Quiet (n : ℕ) (p : Lattice) (ε : ℝ) : Prop :=
  ∃ a : ℝ, (∑ M : ASM n, ((table M p : ℝ) - a)^2) ≤ ε * Fintype.card (ASM n)

private theorem quiet_nw {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) (1/2))
    (hy : y ∈ Set.Ioo (0:ℝ) (1/2)) (h : 0 < arctic (x,y)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ sites n, (meshPoint n p).1 < x → (meshPoint n p).2 < y →
      (∑ M : ASM n, (table M p : ℝ)^2) ≤ ε * Fintype.card (ASM n) := by
  obtain ⟨c, hc, hm⟩ := Stack.exponential hx hy h
  have ht : Tendsto (fun n : ℕ => (c*n)^2 * ε) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)).atTop_mul_const he
  filter_upwards [hm, ht.eventually (eventually_ge_atTop 4), eventually_gt_atTop 0]
    with n hn h4 hpos p hp hp₁ hp₂
  have hle (i : ℤ) (x : ℝ) (hi : (i:ℝ)/n < x) : i ≤ ((⌊x*n⌋₊+1:ℕ):ℤ) := by
    rw [div_lt_iff₀ (by positivity)] at hi
    have hh : (i:ℝ) ≤ ((⌊x*n⌋₊+1:ℕ):ℝ) := by
      simpa using (hi.trans (Nat.lt_floor_add_one _)).le
    exact_mod_cast hh
  let u := ⌊x*n⌋₊ + 1
  let v := ⌊y*n⌋₊ + 1
  have hs (M : ASM n) : (c*n)^2 * (table M p : ℝ)^2 ≤
      2 * Real.exp (c*n * (H M u v : ℝ)) := by
    have hm : (table M p : ℝ) ≤ H M u v := by
      exact_mod_cast ordered M (show p ≤ ((u:ℤ),(v:ℤ)) from ⟨hle _ _ hp₁,hle _ _ hp₂⟩)
    have h₀ : 0 ≤ (table M p : ℝ) := by exact_mod_cast (limits M (Moves.subset hp)).1
    have ht := Real.pow_div_factorial_le_exp (c*n * (table M p : ℝ)) (by positivity) 2
    rw [mul_pow, Nat.factorial_two, Nat.cast_ofNat] at ht
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ c*n)))
      (by norm_num : (0:ℝ) ≤ 2))
    linarith only [ht]
  have hu := sum_le_sum (s := univ) (fun M _ => hs M)
  rw [← mul_sum, ← mul_sum] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (c*n)^2)
  apply hu.trans
  have h' := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (Fintype.card (ASM n)))
  apply (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold Stack.size
  linarith only [h']

def quarterBox : Set Plane := Set.Icc 0 (1/2) ×ˢ Set.Icc 0 (1/2)

theorem fold_box {z : Plane} (hz : z ∈ square) : fold z ∈ quarterBox := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hz
  simp only [quarterBox, fold, Set.mem_prod, Set.mem_Icc, min_def]
  split_ifs <;> constructor <;> constructor <;> linarith

theorem continuous_arctic : Continuous arctic := by unfold arctic; fun_prop

private theorem protect {z : Plane} (hz : z ∈ quarterBox) (h : 0 < arctic z) :
    ∃ x ∈ Set.Ioo (0:ℝ) (1/2), ∃ y ∈ Set.Ioo (0:ℝ) (1/2),
      0 < arctic (x,y) ∧ z.1 < x ∧ z.2 < y := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hz
  have hx : z.1 < 1/2 := hb.lt_of_ne (by
    intro he; simp only [arctic, he] at h; nlinarith)
  have hy : z.2 < 1/2 := hd.lt_of_ne (by
    intro he; simp only [arctic, he] at h; nlinarith)
  have ht : Tendsto (fun t : ℝ => (z.1 + t, z.2 + t)) (𝓝[>] 0) (𝓝 z) := by
    have h₀ := (show Continuous (fun t : ℝ => (z.1 + t, z.2 + t)) by fun_prop)
    simpa using h₀.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  obtain ⟨t,ht,hu,hv,hw⟩ := (((continuous_arctic.continuousAt.tendsto.comp ht).eventually
    (lt_mem_nhds h)).and (((continuous_fst.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hx)).and
    (((continuous_snd.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hy)).and self_mem_nhdsWithin))).exists
  change 0 < t at hw
  exact ⟨_,⟨add_pos_of_nonneg_of_pos ha hw,hu⟩,_,⟨add_pos_of_nonneg_of_pos hc hw,hv⟩,
    ht, lt_add_of_pos_right _ hw, lt_add_of_pos_right _ hw⟩

private theorem quiet_quarter (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ sites n, meshPoint n p ∈ quarterBox → δ ≤ arctic (meshPoint n p) →
      (∑ M : ASM n, (table M p : ℝ)^2) ≤ ε * Fintype.card (ASM n) := by
  let K := quarterBox ∩ {z | δ ≤ arctic z}
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_arctic)
  let U := {a : ℕ × Plane | ∀ p ∈ sites a.1, meshPoint a.1 p = a.2 →
    (∑ M : ASM a.1, (table M p : ℝ)^2) ≤ ε * Fintype.card (ASM a.1)}
  have hu : U ∈ (atTop : Filter ℕ) ×ˢ 𝓝ˢ K := by
    apply hc.mem_prod_nhdsSet_of_forall
    rintro z ⟨hz,h⟩
    obtain ⟨x,hx,y,hy,hp,h₁,h₂⟩ := protect hz (hd.trans_le h)
    apply mem_prod_iff.mpr
    refine ⟨_, quiet_nw hx hy hp he, Set.Iio x ×ˢ Set.Iio y,
      (isOpen_Iio.prod isOpen_Iio).mem_nhds ⟨h₁,h₂⟩, ?_⟩
    intro a ha p ht ht'
    exact ha.1 p ht (ht'.symm ▸ ha.2.1) (ht'.symm ▸ ha.2.2)
  obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp hu
  filter_upwards [hA] with n hn p hp hq hf
  exact h (show (n,meshPoint n p) ∈ A ×ˢ B from
    ⟨hn, subset_of_mem_nhdsSet hB ⟨hq,hf⟩⟩) p hp rfl

theorem folded (hn : 0 < n) (p : Lattice) :
    ∃ T ∈ Reflection.rules, meshPoint n (T.site n p) = fold (meshPoint n p) := by
  have h (x : ℤ) : (((n:ℤ) - x : ℤ) : ℝ) / n = 1 - (x:ℝ) / n := by
    push_cast
    field_simp
  unfold fold
  rcases le_total (meshPoint n p).1 (1-(meshPoint n p).1) with a|a <;>
    rcases le_total (meshPoint n p).2 (1-(meshPoint n p).2) with b|b
  · exact ⟨.id, by simp [Reflection.rules], by rw [min_eq_left a,min_eq_left b]; rfl⟩
  · refine ⟨.col,by simp [Reflection.rules],?_⟩
    rw [min_eq_left a,min_eq_right b]
    exact Prod.ext rfl (h _)
  · refine ⟨.row,by simp [Reflection.rules],?_⟩
    rw [min_eq_right a,min_eq_left b]
    exact Prod.ext (h _) rfl
  · refine ⟨.half,by simp [Reflection.rules],?_⟩
    rw [min_eq_right a,min_eq_right b]
    exact Prod.ext (h _) (h _)

theorem quiet_frozen (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ sites n, δ ≤ arctic (fold (meshPoint n p)) → Quiet n p ε := by
  filter_upwards [quiet_quarter hd he, eventually_gt_atTop 0] with n h hn p hp hf
  obtain ⟨T,_,ht⟩ := folded hn p
  rw [← ht] at hf
  have hq := h _ (T.site_sites.mpr hp) (ht.symm ▸ fold_box (node_location hp)) hf
  refine ⟨(T.height n (T.site n p) 0 : ℝ), le_trans (le_of_eq ?_) hq⟩
  apply Fintype.sum_equiv (T.matrices n)
  intro M
  change _ = (table (T.asm M) (T.site n p) : ℝ)^2
  rw [T.table_asm M (Moves.subset hp)]
  cases T <;> simp [Reflection.site,Reflection.height,rev] <;> ring
end

section
/-! Increasing labels for the four arctic bands and a square around the centre. -/

open Moves

variable {n : ℕ} {p q : Lattice} {r : ℝ}

theorem label_of_span {B : Finset Lattice} {D : ℤ} (hD : 1 ≤ D)
    (h : ∀ a ∈ B, ∀ b ∈ B, a ≤ b → rankAt b - rankAt a + 1 ≤ D) :
    ∃ G, ThinLabel n B D G := by
  let F (p : Lattice) := insert (0:ℤ) ((B.filter (· ≤ p)).image (fun a => rankAt p - rankAt a + 1))
  let M (p : Lattice) := (F p).max' ⟨0, mem_insert_self ..⟩
  let G (p : Lattice) := min D (M p)
  have h₀ (p : Lattice) : 0 ≤ M p := le_max' _ _ (mem_insert_self ..)
  have h₁ (p a : Lattice) (ha : a ∈ B) (hap : a ≤ p) : rankAt p - rankAt a + 1 ≤ M p :=
    le_max' (F p) (rankAt p - rankAt a + 1) (mem_insert_of_mem (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hap⟩, rfl⟩))
  have hl (p : Lattice) : (if p ∈ B then 1 else 0) ≤ G p := by
    unfold G
    split
    · next hp => exact le_min hD (by simpa using h₁ p p hp le_rfl)
    · exact le_min (by omega) (h₀ p)
  refine ⟨G, fun p _ => hl p, fun p _ => min_le_left .., ?_⟩
  intro p _ q _ hpq
  have hp : M p ∈ F p := max'_mem ..
  rcases mem_insert.mp hp with hzero|ha
  · have he : G p ≤ 0 := (min_le_right ..).trans hzero.le
    exact (add_le_add he (hl q)).trans (by simp)
  obtain ⟨a,ha,he⟩ := mem_image.mp ha
  obtain ⟨ha,hap⟩ := mem_filter.mp ha
  have haq := hap.trans hpq.le
  have hm := h₁ q a ha haq
  have hd : rankAt p < rankAt q := by
    simp only [lt_iff_le_not_ge, Prod.le_def, rankAt] at hpq ⊢
    omega
  unfold G
  split
  · next hq => have := h a ha q hq haq; omega
  · omega

def depth (n : ℕ) (r : ℝ) : ℤ := ⌊4*r*n⌋ + 1

theorem depth_bound (hr : 0 < r) :
    ∀ᶠ n in atTop, (depth n r : ℝ) ≤ 5*r*n := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hr,
    eventually_gt_atTop 0] with n h hn
  rw [div_lt_iff₀ (by positivity)] at h
  unfold depth
  push_cast
  linarith [Int.floor_le (4*r*n)]

private theorem label_of_mesh {B : Finset Lattice} (hn : 0 < n) (hr : 0 < r)
    (h : ∀ a ∈ B, ∀ b ∈ B, a ≤ b → (meshPoint n b).1 - (meshPoint n a).1 +
      ((meshPoint n b).2 - (meshPoint n a).2) ≤ 4*r) : ∃ G, ThinLabel n B (depth n r) G := by
  have h₀ : 0 ≤ ⌊4*r*n⌋ := Int.floor_nonneg.mpr (by positivity)
  apply label_of_span (by unfold depth; omega)
  intro a ha b hb hab
  have he := h a ha b hb hab
  simp only [meshPoint, ← sub_div, ← add_div] at he
  rw [div_le_iff₀ (by positivity)] at he
  apply add_le_add_left _ _
  apply Int.le_floor.mpr
  unfold rankAt
  push_cast
  linarith

def band (n : ℕ) (r : ℝ) :=
  (sites n).filter fun p => meshPoint n p ∈ quarterBox ∧ |arctic (meshPoint n p)| ≤ r^2

def central (n : ℕ) (r : ℝ) :=
  (sites n).filter fun p => dist (meshPoint n p) ((1/2,1/2) : Plane) ≤ r

theorem band_label (hn : 0 < n) (hr : 0 < r) :
    ∃ G, ThinLabel n (band n r) (depth n r) G := by
  apply label_of_mesh hn hr
  intro a ha b hb hab
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,hx⟩ := (mem_filter.mp ha).2
  obtain ⟨⟨⟨h₅,h₆⟩,h₇,h₈⟩,hy⟩ := (mem_filter.mp hb).2
  have hp : meshPoint n a ≤ meshPoint n b :=
    ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hab.1) (by positivity),
     div_le_div_of_nonneg_right (Int.cast_le.mpr hab.2) (by positivity)⟩
  have hm := mul_le_mul hp.1 hp.2 h₃ h₅
  have hq := mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h₆)
  have hs := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h₈)
  rw [abs_le, arctic] at hx hy
  have hd : ((meshPoint n b).1 - (meshPoint n a).1)^2 +
      ((meshPoint n b).2 - (meshPoint n a).2)^2 ≤ 2*r^2 := by
    linarith only [hm, hq, hs, hx.2, hy.1]
  have hx' : (meshPoint n b).1 - (meshPoint n a).1 ≤ 2*r := by
    nlinarith only [hd, hr, sq_nonneg ((meshPoint n b).2 - (meshPoint n a).2)]
  have hy' : (meshPoint n b).2 - (meshPoint n a).2 ≤ 2*r := by
    nlinarith only [hd, hr, sq_nonneg ((meshPoint n b).1 - (meshPoint n a).1)]
  linarith only [hx',hy']

theorem central_label (hn : 0 < n) (hr : 0 < r) :
    ∃ G, ThinLabel n (central n r) (depth n r) G := by
  apply label_of_mesh hn hr
  intro a ha b hb _
  have h := (mem_filter.mp ha).2
  have k := (mem_filter.mp hb).2
  simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at h k
  linarith

theorem reflected_label (hn : 0 < n) (hr : 0 < r) {T : Reflection} (ht : T ∈ Reflection.rules) :
    ∃ G, ThinLabel n (T.free n (band n r)) (depth n r) G ∨
      ThinLabel n (Reflection.col.free n (T.free n (band n r))) (depth n r) G := by
  obtain ⟨G,h⟩ := band_label hn hr
  have hi (S : Finset Lattice) : Reflection.id.free n S = S := by
    change S.image id = S
    simp
  have hc (S : Finset Lattice) : Reflection.col.free n (Reflection.row.free n S) =
      Reflection.half.free n S := by
    simp [Reflection.free, image_image, Function.comp_def, Reflection.site]
    rfl
  simp [Reflection.rules] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [hi]; exact ⟨_,.inl h⟩
  · rw [Reflection.free_free]; exact ⟨_,.inr h⟩
  · rw [hc]; exact ⟨_,.inr h.flip⟩
  · exact ⟨_,.inl h.flip⟩
end

end AlternatingHeight.Heat.Outer
