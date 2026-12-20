module

public import ASMCLT.Heat.GridRestrict

@[expose] public section

noncomputable section
/-! Affine barriers with an outer collar and a common flat interior. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Stationary Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves

variable {s : ℕ} {z d : Lattice}

def inner (s : ℕ) := (cells s).filter fun z =>
  (s:ℤ) ≤ 4*z.1 ∧ 4*z.1 ≤ 3*(s:ℤ) ∧ (s:ℤ) ≤ 4*z.2 ∧ 4*z.2 ≤ 3*(s:ℤ)

theorem mem_inner : z ∈ inner s ↔ z ∈ cells s ∧
    (s:ℤ) ≤ 4*z.1 ∧ 4*z.1 ≤ 3*(s:ℤ) ∧ (s:ℤ) ≤ 4*z.2 ∧ 4*z.2 ≤ 3*(s:ℤ) := mem_filter

namespace Interior

variable {p : Plane} {b D a : ℝ}

def rim (s : ℕ) (z : Lattice) : ℝ :=
  min (min (z.1:ℝ) z.2) (min (s-(z.1:ℝ)) (s-(z.2:ℝ)))

def cutoff (s : ℕ) (z : Lattice) := max 0 (1 - (8/(s:ℝ))*rim s z)

def wall (s : ℕ) (p : Plane) (b a : ℝ) (z : Lattice) :=
  planeAt p.1 p.2 z + b + a * cutoff s z

theorem on_boundary (hz : z ∈ latticeBoundary s s) : cutoff s z = 1 := by
  have h : rim s z = 0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := box_membership.mp hz.1
    have hv : (0:ℝ) ≤ z.1 ∧ (z.1:ℝ) ≤ s ∧ (0:ℝ) ≤ z.2 ∧ (z.2:ℝ) ≤ s := by
      exact_mod_cast (show 0 ≤ z.1 ∧ z.1 ≤ s ∧ 0 ≤ z.2 ∧ z.2 ≤ s from ⟨h₁,h₂,h₃,h₄⟩)
    unfold rim
    apply le_antisymm
    · rcases hz.2 with he|he|he|he
      · exact (min_le_of_left_le (min_le_of_left_le (by simp [he])))
      · exact (min_le_of_right_le (min_le_of_left_le (by simp [he])))
      · exact (min_le_of_left_le (min_le_of_right_le (by simp [he])))
      · exact (min_le_of_right_le (min_le_of_right_le (by simp [he])))
    simp only [le_min_iff]
    exact ⟨⟨hv.1,hv.2.2.1⟩,sub_nonneg.mpr hv.2.1,sub_nonneg.mpr hv.2.2.2⟩
  simp [cutoff,h]

theorem on_inner (hs : 8 ≤ s) (hz : z ∈ inner s)
    (hd : d = 0 ∨ d = ex ∨ d = ey) : cutoff s (z+d) = 0 := by
  have := (mem_inner.mp hz).2
  have h₀ : s ≤ 8*(z+d).1 ∧ 8*(z+d).1 ≤ 7*s ∧
      s ≤ 8*(z+d).2 ∧ 8*(z+d).2 ≤ 7*s := by
    rcases hd with rfl|rfl|rfl <;> simp [ex,ey] <;> omega
  have h : (s:ℝ) ≤ 8*((z+d).1:ℝ) ∧ 8*((z+d).1:ℝ) ≤ 7*s ∧
      (s:ℝ) ≤ 8*((z+d).2:ℝ) ∧ 8*((z+d).2:ℝ) ≤ 7*s := by exact_mod_cast h₀
  have hm : (s:ℝ)/8 ≤ rim s (z+d) := by
    simp only [rim,le_min_iff]
    constructor <;> constructor <;> linarith
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  apply max_eq_left
  rw [sub_nonpos,div_mul_eq_mul_div,le_div_iff₀ hs']
  linarith

private theorem rim_dist (s : ℕ) (x y : Lattice) : |rim s x - rim s y| ≤ taxicab x y := by
  have hx : |(x.1:ℝ)-y.1| ≤ taxicab x y := le_add_of_nonneg_right (abs_nonneg _)
  have hy : |(x.2:ℝ)-y.2| ≤ taxicab x y := le_add_of_nonneg_left (abs_nonneg _)
  refine (abs_min_sub_min_le_max ..).trans (max_le
    ((abs_min_sub_min_le_max ..).trans (max_le hx hy)) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_) <;>
    rw [sub_sub_sub_cancel_left,abs_sub_comm] <;> assumption

theorem wall_dist (ha : |a| ≤ 2*D) (s : ℕ) (p : Plane) (b : ℝ) (x y : Lattice) :
    |wall s p b a x - wall s p b a y - (planeAt p.1 p.2 x - planeAt p.1 p.2 y)| ≤
      16*D/s * taxicab x y := by
  have hD : 0 ≤ D := by linarith only [ha,abs_nonneg a]
  have h : |cutoff s x - cutoff s y| ≤ 8/s * taxicab x y := by
    refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
    · rw [sub_self,abs_zero]
      unfold taxicab
      positivity
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 8/s),
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (rim_dist _ _ _) (by positivity)
  unfold wall
  rw [show _ - _ - (planeAt p.1 p.2 x - planeAt p.1 p.2 y) =
      a*(cutoff s x - cutoff s y) from by ring,abs_mul]
  exact (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem valid_wall (ha : |a| ≤ 2*D) (hd : 16*D/s ≤ depth p) (b : ℝ) :
    Valid Set.univ (wall s p b a) := by
  have hm : interiorMargin p.1 p.2 (16*D/s) := by
    simp only [depth,fold,le_min_iff] at hd
    unfold interiorMargin
    exact ⟨hd.1.1,by linarith only [hd.1.2],hd.2.1,by linarith only [hd.2.2]⟩
  intro x _ y _
  linarith only [(abs_le.mp (wall_dist ha s p b x y)).2,affine_slack hm x y]

theorem grad_wall (ha : |a| ≤ 2*D) (s : ℕ) (p : Plane) (b : ℝ) (z : Lattice) :
    ‖grad (wall s p b a) z - p‖ ≤ 16*D/s := by
  have hx := wall_dist ha s p b (z+ex) z
  have hy := wall_dist ha s p b (z+ey) z
  have e₁ : planeAt p.1 p.2 (z+ex) - planeAt p.1 p.2 z = p.1 := by
    simp [planeAt,ex]; ring
  have e₂ : planeAt p.1 p.2 (z+ey) - planeAt p.1 p.2 z = p.2 := by
    simp [planeAt,ey]; ring
  rw [e₁,show taxicab (z+ex) z = 1 by simp [taxicab,ex],mul_one] at hx
  rw [e₂,show taxicab (z+ey) z = 1 by simp [taxicab,ey],mul_one] at hy
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨hx,hy⟩

end Interior
end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.SmoothGrid
open Moves Contour Embed

section
/-! Picking one threshold that rarely cuts a cell. -/

variable {s m : ℕ} {u v : Lattice → ℝ} {d : Lattice}

theorem Valid.meet (hu : Valid Set.univ u) (hv : Valid Set.univ v) :
    Valid Set.univ (fun p => min (u p) (v p)) := by
  intro p hp q hq
  rw [← min_add_add_right]
  exact min_le_min (hu p hp q hq) (hv p hp q hq)

theorem Valid.join (hu : Valid Set.univ u) (hv : Valid Set.univ v) :
    Valid Set.univ (fun p => max (u p) (v p)) := by
  intro p hp q hq
  rw [← max_add_add_right]
  exact max_le_max (hu p hp q hq) (hv p hp q hq)

theorem Valid.difference (hu : Valid Set.univ u) (hv : Valid Set.univ v)
    (hd : d = ex ∨ d = ey) (p : Lattice) : |SmoothGrid.diff u d p - SmoothGrid.diff v d p| ≤ 1 := by
  have a := hu.diff hd p
  have b := hv.diff hd p
  rw [abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

private theorem one_level (m : ℕ) (a : ℝ) :
    #{i ∈ range m | |a - 4*↑(i:ℕ)| ≤ 1} ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp (mem_filter.mp hi).2
  obtain ⟨h₃,h₄⟩ := abs_le.mp (mem_filter.mp hj).2
  rcases lt_trichotomy i j with h|h|h
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · exact h
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

theorem good_level (hm : 0 < m) (X Y : Lattice → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 4*m ∧
      (↑(#{p ∈ cells s | |X p - t| ≤ 1 ∨ |Y p - t| ≤ 1}) : ℝ) ≤ 2*(s:ℝ)^2/m := by
  let b (p : Lattice) (i : ℕ) := |X p - 4*(i:ℝ)| ≤ 1 ∨ |Y p - 4*(i:ℝ)| ≤ 1
  have hc (p : Lattice) : #{i ∈ range m | b p i} ≤ 2 := by
    unfold b
    rw [filter_or]
    exact (card_union_le _ _).trans (add_le_add (one_level m _) (one_level m _))
  have h : ∑ i ∈ range m, #{p ∈ cells s | b p i} ≤ 2*s^2 := by
    simp_rw [show ∀ i, #{p ∈ cells s | b p i} = ∑ p ∈ cells s, if b p i then 1 else 0 from
      fun i => by rw [sum_ite]; simp]
    rw [sum_comm]
    have hh (p : Lattice) : ∑ i ∈ range m, (if b p i then 1 else 0 : ℕ) = #{i ∈ range m | b p i} := by
      rw [sum_ite]; simp
    simp_rw [hh]
    exact (sum_le_sum (fun p _ => hc p)).trans_eq (by simp [cells_card,mul_comm])
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range m)
    (fun i => #{p ∈ cells s | b p i}) (nonempty_range_iff.mpr hm.ne')
  have hl := (sum_le_sum hmin).trans h
  rw [sum_const,card_range,smul_eq_mul,mul_comm m] at hl
  refine ⟨4*(i:ℝ),by positivity,by gcongr; exact (mem_range.mp hi).le,?_⟩
  rw [le_div_iff₀ (by positivity)]
  change (↑(#{p ∈ cells s | b p i}):ℝ) * m ≤ 2*(s:ℝ)^2
  exact_mod_cast hl
end

section
/-! Discrete barrier comparison. In a crossing cell one forward difference
can change while the other stays fixed. Count such cells by level selection. -/

variable {s m : ℕ} {u v w : Lattice → ℝ} {r t E c C : ℝ} {A : Lattice → Flux}

def cut (u v : Lattice → ℝ) (r t : ℝ) (p : Lattice) :=
  if r = 1 then min (u p) (v p + t) else max (u p) (v p - t)

theorem Valid.offset (hu : Valid Set.univ u) (a : ℝ) :
    Valid Set.univ (fun p => u p + a) := by
  intro p hp q hq
  linarith [hu p hp q hq]

theorem valid_cut (hu : Valid Set.univ u) (hv : Valid Set.univ v) (r t : ℝ) :
    Valid Set.univ (cut u v r t) := by
  unfold cut
  by_cases h : r = 1
  · simpa only [ite_eq_left h] using hu.meet (hv.offset t)
  · simpa only [ite_eq_right h,sub_eq_add_neg] using hu.join (hv.offset (-t))

theorem cut_eq (hr : r = 1 ∨ r = -1) {p : Lattice} (h : r*(u p - v p) ≤ t) :
    cut u v r t p = u p := by
  rcases hr with rfl|rfl
  · simp only [cut,ite_true]
    exact min_eq_left (by linarith)
  · simp only [cut,show (-1:ℝ) ≠ 1 by norm_num,ite_false]
    exact max_eq_left (by linarith)

theorem cut_near (hr : r = 1 ∨ r = -1) {p : Lattice} (h : t ≤ r*(u p - v p)) :
    cut u v r t p = v p + r*t := by
  rcases hr with rfl|rfl
  · simp only [cut,ite_true,one_mul]
    exact min_eq_right (by linarith)
  · simp only [cut,show (-1:ℝ) ≠ 1 by norm_num,ite_false,neg_mul,one_mul,← sub_eq_add_neg]
    exact max_eq_right (by linarith)

theorem cut_excess (hr : r = 1 ∨ r = -1) (u v : Lattice → ℝ) (t : ℝ) (p : Lattice) :
    r*(u p - cut u v r t p) = max 0 (r*(u p - v p) - t) := by
  rcases le_total (r*(u p - v p)) t with h|h
  · rw [cut_eq hr h,max_eq_left (by linarith),sub_self,mul_zero]
  · rw [cut_near hr h,max_eq_right (by linarith)]
    rcases hr with rfl|rfl <;> ring

theorem clean_cut (hu : Valid Set.univ u) (hv : Valid Set.univ v) (hr : r = 1 ∨ r = -1)
    {p : Lattice} (h : ¬ |r*(u p - v p) - t| ≤ 1) :
    grad (cut u v r t) p = grad u p ∨ grad (cut u v r t) p = grad v p := by
  have hd (d) (hd : d = ex ∨ d = ey) :
      |r*(u (p+d) - v (p+d)) - r*(u p - v p)| ≤ 1 := by
    have a := hu.difference hv hd p
    unfold diff at a
    rcases hr with rfl|rfl <;> rw [abs_le] <;> constructor <;>
      linarith [(abs_le.mp a).1,(abs_le.mp a).2]
  obtain ⟨ax,bx⟩ := abs_le.mp (hd ex (Or.inl rfl))
  obtain ⟨ay,by'⟩ := abs_le.mp (hd ey (Or.inr rfl))
  rw [abs_le,not_and_or] at h
  rcases h with h|h
  · left
    unfold grad diff
    rw [cut_eq hr (by linarith : r*(u (p+ex) - v (p+ex)) ≤ t),
      cut_eq hr (by linarith : r*(u (p+ey) - v (p+ey)) ≤ t),
      cut_eq hr (by linarith : r*(u p - v p) ≤ t)]
  · right
    unfold grad diff
    rw [cut_near hr (by linarith : t ≤ r*(u (p+ex) - v (p+ex))),
      cut_near hr (by linarith : t ≤ r*(u (p+ey) - v (p+ey))),
      cut_near hr (by linarith : t ≤ r*(u p - v p))]
    simp

theorem grad_sub (u w : Lattice → ℝ) (p : Lattice) :
    grad (u-w) p = grad u p - grad w p := by
  ext <;> simp [grad,diff] <;> ring

theorem grad_sub_le (hu : Valid Set.univ u) (hw : Valid Set.univ w) (p : Lattice) :
    ‖grad (u-w) p‖ ≤ 1 := by
  rw [grad_sub,Prod.norm_def]
  exact max_le (hu.difference hw (Or.inl rfl) p) (hu.difference hw (Or.inr rfl) p)

theorem cell_cost (hu : Valid Set.univ u) (hv : Valid Set.univ v) (hr : r = 1 ∨ r = -1)
    (hc : 0 < c) (hC : 0 ≤ C) {p : Lattice} {L : Flux}
    (hs : Tension.Support (grad v p) L c C) (t : ℝ) :
    let w := cut u v r t
    c * ‖grad (u-w) p‖^2 + L (grad (u-w) p) ≤
      entropy (grad w p) - entropy (grad u p) +
        if |r*(u p - v p) - t| ≤ 1 then c+C else 0 := by
  let w := cut u v r t
  have hw : Valid Set.univ w := valid_cut hu hv r t
  have mem {f} (hf : Valid Set.univ f) : grad f p ∈ AlternatingHeight.square := by
    have hg := hf.grad p
    exact ⟨⟨hg.1.1,hg.2.1⟩,hg.1.2,hg.2.2⟩
  have hl := (hs _ (mem hu)).1
  have hh := (hs _ (mem hw)).2
  simp only [tension,Pi.neg_apply,map_sub] at hl hh
  dsimp only
  split
  next =>
    have bound (f g) (hf : Valid Set.univ f) (hg : Valid Set.univ g) :
        ‖grad f p - grad g p‖^2 ≤ 1 := by
      rw [← grad_sub]
      exact pow_le_one₀ (norm_nonneg _) (grad_sub_le hf hg p)
    rw [grad_sub,map_sub]
    unfold w at *
    linarith only [hl,hh,mul_nonneg hc.le (sq_nonneg ‖grad u p - grad v p‖),
      mul_le_mul_of_nonneg_left (bound _ _ hu hw) hc.le,
      mul_le_mul_of_nonneg_left (bound _ _ hw hv) hC]
  next h =>
    rw [grad_sub]
    rcases clean_cut hu hv hr h with ha|ha
    · simp [ha]
    · rw [ha,map_sub]
      linarith only [hl]
end

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators
namespace AlternatingHeight.Heat.SmoothGrid.Interior
open Moves

section
/-! Clipping between two moving levels changes the gradient to a barrier
gradient, except possibly at the crossings of the two levels. -/

variable {s : ℕ} {u v w : Lattice → ℝ} {z : Lattice} {p : Plane} {t b D : ℝ}

def clip (u v w : Lattice → ℝ) (t : ℝ) (z : Lattice) :=
  max (w z+t) (min (u z) (v z+t))

theorem clip_valid (hu : Valid Set.univ u) (hv : Valid Set.univ v) (hw : Valid Set.univ w)
    (t : ℝ) : Valid Set.univ (clip u v w t) := by
  have h {f} (hf : Valid Set.univ f) : Valid Set.univ (fun z => f z+t) := by
    intro x hx y hy
    rw [add_right_comm (f y)]
    exact add_le_add (hf x hx y hy) le_rfl
  exact (h hw).join (hu.meet (h hv))

private def Corner (d : Lattice) := d = 0 ∨ d = ex ∨ d = ey

private theorem sides (hu : Valid Set.univ u) (hv : Valid Set.univ v)
    (h : ¬ |u z - v z - t| ≤ 1) :
    (∀ d, Corner d → u (z+d) ≤ v (z+d)+t) ∨
    (∀ d, Corner d → v (z+d)+t ≤ u (z+d)) := by
  have ht (d) (hd : Corner d) : |diff u d z - diff v d z| ≤ 1 := by
    rcases hd with rfl|hx
    · simp [diff]
    exact hu.difference hv hx z
  rw [abs_le] at h
  rcases le_total (u z) (v z+t) with h₀|h₀
  · left
    intro d hd
    have := abs_le.mp (ht d hd)
    unfold diff at this
    by_contra hh
    exact h ⟨by linarith,by linarith⟩
  right
  intro d hd
  have := abs_le.mp (ht d hd)
  unfold diff at this
  by_contra hh
  exact h ⟨by linarith,by linarith⟩

private theorem same_grad (h : ∀ d, Corner d → u (z+d) = v (z+d) + t) :
    grad u z = grad v z := by
  have h₀ := h 0 (Or.inl rfl)
  rw [add_zero] at h₀
  simp only [grad,diff,h₀,h ex (Or.inr (Or.inl rfl)),h ey (Or.inr (Or.inr rfl)),
    add_sub_add_right_eq_sub]

theorem clip_grad (hu : Valid Set.univ u) (hv : Valid Set.univ v) (hw : Valid Set.univ w)
    (hvw : ∀ x, w x ≤ v x) (h : ¬ (|u z - v z - t| ≤ 1 ∨ |u z - w z - t| ≤ 1)) :
    grad (clip u v w t) z = grad u z ∨ grad (clip u v w t) z = grad v z ∨
      grad (clip u v w t) z = grad w z := by
  rcases sides hu hv (not_or.mp h).1 with h₁ | h₁
  · rcases sides hu hw (not_or.mp h).2 with h₂ | h₂
    · right; right
      apply same_grad (t := t)
      intro d hd
      rw [clip,min_eq_left (h₁ d hd),max_eq_left (h₂ d hd)]
    left
    apply same_grad (t := 0)
    intro d hd
    rw [clip,min_eq_left (h₁ d hd),max_eq_right (h₂ d hd),add_zero]
  right; left
  apply same_grad (t := t)
  intro d hd
  rw [clip,min_eq_right (h₁ d hd),max_eq_right (add_le_add (hvw _) le_rfl)]

theorem clip_boundary (ht : 0 ≤ t) (ht' : t ≤ D)
    (he : ∀ z ∈ latticeBoundary s s, |u z - (planeAt p.1 p.2 z + b)| ≤ D) :
    Set.EqOn (clip u (wall s p b (2*D)) (wall s p b (-(2*D))) t) u (latticeBoundary s s) := by
  intro z hz
  have := abs_le.mp (he z hz)
  simp only [clip,wall,on_boundary hz,mul_one]
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]

theorem clip_inner (hs : 8 ≤ s) (hz : z ∈ inner s) :
    grad (clip u (wall s p b (2*D)) (wall s p b (-(2*D))) t) z = p := by
  have h : grad (planeAt p.1 p.2) z = p := by
    ext <;> simp [grad,diff,planeAt,ex,ey] <;> ring
  refine Eq.trans ?_ h
  apply same_grad (t := b+t)
  intro d hd
  simp only [clip,wall,on_inner hs hz hd,mul_zero,add_zero,add_assoc]
  exact max_eq_left (min_le_right ..)
end

section
/-! Interior energy after a replacement supported off the perimeter.
The linear part of any fixed supporting functional cancels exactly. -/

variable {s : ℕ} {u v : Lattice → ℝ} {p : Plane} {c C E H : ℝ} {L : Flux}

def excess (p : Plane) (L : Flux) (q : Plane) :=
  tension q - tension p - L (q-p)

theorem excess_change (hu : NearMax s u E) (hv : Valid Set.univ v)
    (he : Set.EqOn v u (latticeBoundary s s)) (p : Plane) (L : Flux) :
    ∑ z ∈ cells s, (excess p L (grad u z) - excess p L (grad v z)) ≤ E := by
  have h₀ : ∀ z ∈ latticeBoundary s s, u z - v z = 0 := fun _ hz => sub_eq_zero.mpr (he hz).symm
  have hsum := parts (F := fun z => u z - v z) h₀ (fun _ => L)
  have hg (z : Lattice) : grad (fun z => u z - v z) z = grad u z - grad v z := by
    ext <;> simp only [grad,diff,Prod.fst_sub,Prod.snd_sub] <;> ring
  simp only [hg,map_sub,sum_sub_distrib,divFlux,sub_self,zero_apply,
    zero_add,zero_mul,sum_const_zero,neg_zero] at hsum
  simp only [excess,tension,Pi.neg_apply,map_sub,sum_sub_distrib,sum_neg_distrib]
  linarith only [hsum,hu v (hv.box s) he]

private theorem square_diam {p q : Plane} (hp : p ∈ ASM.Paper.square)
    (hq : q ∈ ASM.Paper.square) : ‖q-p‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
    Prod.fst_sub,Prod.snd_sub,abs_le,abs_le]
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hp
  obtain ⟨⟨k₁,k₂⟩,k₃,k₄⟩ := hq
  simp only at h₁ h₂ h₃ h₄ k₁ k₂ k₃ k₄
  constructor <;> constructor <;> linarith

theorem replacement (hu : Valid Set.univ u) (hn : NearMax s u E) (hv : Valid Set.univ v)
    (he : Set.EqOn v u (latticeBoundary s s)) (hp : p ∈ ASM.Paper.square)
    (hc : 0 < c) (hC : 0 ≤ C) (ht : Tension.Support p L c C)
    (hi : ∀ z ∈ inner s, grad v z = p) (B : Lattice → Prop)
    (hb : ∀ z, ¬ B z → grad v z = grad u z ∨ ‖grad v z - p‖ ≤ H) :
    c * (∑ z ∈ inner s, ‖grad u z - p‖^2) ≤
      E + (s:ℝ)^2 * (C * H^2) + (↑(#{z ∈ cells s | B z}):ℝ)*C := by
  have ha (z : Lattice) (_ : z ∈ cells s) :
      (if z ∈ inner s then c * ‖grad u z - p‖^2 else 0) ≤
      (excess p L (grad u z) - excess p L (grad v z)) + C*H^2 +
        (if B z then C else 0) := by
    have hu' := hu.grad z
    have hv' := hv.grad z
    have hx : c * ‖grad u z - p‖^2 ≤ excess p L (grad u z) :=
      (ht _ ⟨⟨hu'.1.1,hu'.2.1⟩,hu'.1.2,hu'.2.2⟩).1
    have hy : excess p L (grad v z) ≤ C * ‖grad v z - p‖^2 :=
      (ht _ ⟨⟨hv'.1.1,hv'.2.1⟩,hv'.1.2,hv'.2.2⟩).2
    have h₁ : 0 ≤ excess p L (grad u z) := le_trans (by positivity) hx
    have h₂ : 0 ≤ C*H^2 := by positivity
    split
    · next hz =>
      have h₃ : excess p L (grad v z) = 0 := by simp [hi z hz, excess]
      split <;> linarith
    by_cases h : B z
    · rw [ite_eq_left h]
      have h₃ := hy.trans (mul_le_of_le_one_right hC
        (pow_le_one₀ (norm_nonneg _) (square_diam hp (hv.grad z))))
      linarith
    rw [ite_eq_right h]
    rcases hb z h with hg | hg
    · rw [hg,sub_self,zero_add,add_zero]
      exact h₂
    have h₃ := hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) hC)
    linarith
  have h := sum_le_sum ha
  have hs : inner s ⊆ cells s := filter_subset _ _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    ← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow,
    ← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h.trans (add_le_add (add_le_add (excess_change hn hv he p L) le_rfl) le_rfl)
end

end AlternatingHeight.Heat.SmoothGrid.Interior

end

noncomputable section
/-! Caccioppoli estimate for an approximate entropy maximizer.
Only the boundary values must be close to the comparison plane. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Interior

variable {s m : ℕ} {u : Lattice → ℝ} {p : Plane} {L : Flux} {b D E c C : ℝ}

theorem interior_energy (hu : Valid Set.univ u) (hn : NearMax s u E) (hs : 8 ≤ s)
    (hm : 0 < m) (hD : 4*(m:ℝ) ≤ D) (hd : 16*D/s ≤ depth p)
    (hc : 0 < c) (hC : 0 ≤ C) (ht : Tension.Support p L c C)
    (he : ∀ z ∈ latticeBoundary s s, |u z - (planeAt p.1 p.2 z + b)| ≤ D) :
    ∑ z ∈ inner s, ‖grad u z - p‖^2 ≤
      (E + C*16^2*D^2 + 2*(s:ℝ)^2/m*C)/c := by
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hp := Tension.mem_square (Tension.depth_iff.mp (lt_of_lt_of_le (by positivity) hd))
  have hp' : p ∈ ASM.Paper.square := ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2,hp.2.2⟩
  let v := Interior.wall s p b (2*D)
  let w := Interior.wall s p b (-(2*D))
  have ha : |2*D| ≤ 2*D := (abs_of_pos (by positivity)).le
  have hb : |-(2*D)| ≤ 2*D := by rw [abs_neg]; exact ha
  have hv : Valid Set.univ v := valid_wall ha hd b
  have hw : Valid Set.univ w := valid_wall hb hd b
  have hl (z : Lattice) : w z ≤ v z := by
    unfold w v Interior.wall
    have : 0 ≤ cutoff s z := le_max_left ..
    gcongr
    linarith
  obtain ⟨t,h₁,h₂,h₃⟩ := good_level (s := s) hm (fun z => u z-v z) (fun z => u z-w z)
  let B (z : Lattice) := |u z-v z-t| ≤ 1 ∨ |u z-w z-t| ≤ 1
  have hg (z) (hz : ¬ B z) :
      grad (Interior.clip u v w t) z = grad u z ∨ ‖grad (Interior.clip u v w t) z - p‖ ≤ 16*D/s := by
    rcases clip_grad hu hv hw hl hz with h|h|h
    · exact Or.inl h
    · rw [h]
      exact Or.inr (grad_wall ha s p b z)
    rw [h]
    exact Or.inr (grad_wall hb s p b z)
  rw [le_div_iff₀ hc,mul_comm]
  apply (replacement hu hn (clip_valid hu hv hw t) (clip_boundary h₁ (h₂.trans hD) he)
    hp' hc hC ht (fun _ hz => clip_inner hs hz) B hg).trans
  refine add_le_add (add_le_add le_rfl (le_of_eq (by field_simp))) ?_
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) h₃) hC
  congr 2
  ext z
  simp [B]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Geometric and energy inputs for propagating small oscillation
from a perimeter into a smaller square. -/

open ASM.Paper ASM.Paper.Surface Finset
open scoped Classical BigOperators

namespace AlternatingHeight.Heat.SmoothGrid
open Moves Embed

variable {s t m r : ℕ} {u : Lattice → ℝ} {p : Plane} {a z x y : Lattice}
  {D E c C : ℝ}

theorem valid_affine (hp : 0 ≤ depth p) (b : ℝ) :
    Valid Set.univ (fun z => planeAt p.1 p.2 z + b) := by
  have hm : interiorMargin p.1 p.2 0 := by
    simp only [depth,fold,le_min_iff] at hp
    exact ⟨hp.1.1,by linarith only [hp.1.2],hp.2.1,by linarith only [hp.2.2]⟩
  intro x _ y _
  linarith only [affine_slack hm x y]

theorem grad_affine (p : Plane) (b : ℝ) (z : Lattice) :
    grad (fun q => planeAt p.1 p.2 q + b) z = p := by
  ext <;> simp [grad,diff,ex,ey,planeAt] <;> ring

theorem grad_sub_fun (u v : Lattice → ℝ) (z : Lattice) :
    grad (fun q => u q - v q) z = grad u z - grad v z := by
  ext <;> simp only [grad,diff,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem subsquare_of_inner (hz : Sweep.square z t ⊆ inner s) :
    ∀ p ∈ latticeBox (2*t) (2*t), lowerCorner z t+p ∈ latticeBox s s := by
  intro p hp
  have := mem_cells.mp (mem_inner.mp (hz (corner_box.mpr hp))).1
  exact box_membership.mpr ⟨this.1,this.2.1.le,this.2.2.1,this.2.2.2.le⟩

theorem smaller_square (h : r ≤ t) : Sweep.square z r ⊆ Sweep.square z t := by
  intro p hp
  have := Sweep.mem_square.mp hp
  rw [Sweep.mem_square]
  omega

theorem to_local (hx : x ∈ Sweep.square z r) (h : r ≤ t) :
    x-lowerCorner z t ∈ latticeBox (2*t) (2*t) := by
  rw [← corner_box (c := z),add_sub_cancel]
  exact smaller_square h hx

theorem boundary_max (F : Lattice → ℝ) (s : ℕ) :
    ∃ z ∈ latticeBoundary s s, ∀ q ∈ latticeBoundary s s, F q ≤ F z := by
  let B := Moves.box s \ sites s
  have hb (q) : q ∈ B ↔ q ∈ latticeBoundary s s := mem_sdiff.trans boundary_iff.symm
  have hn : B.Nonempty := ⟨0,(hb _).mpr ⟨box_origin ..,Or.inl rfl⟩⟩
  obtain ⟨z,hz,hm⟩ := exists_max_image B F hn
  exact ⟨z,(hb _).mp hz,fun q hq => hm q ((hb _).mpr hq)⟩

theorem NearMax.zero_le (hn : NearMax s u E) (hu : Valid Set.univ u) : 0 ≤ E :=
  (le_add_iff_nonneg_right _).mp (hn u (hu.box s) (fun _ _ => rfl))

def barrierCost (s m : ℕ) (E c C : ℝ) :=
  16*(s:ℝ)^2 * ((E + (c+C)*(2*(s:ℝ)^2/m))/c)

theorem barrierCost_mono (h : t ≤ s) (he : 0 ≤ E) (hc : 0 < c) (hC : 0 ≤ C) :
    barrierCost t m E c C ≤ barrierCost s m E c C := by
  unfold barrierCost
  gcongr

theorem inside_perimeter {L : Flux} {k : ℕ} {b : ℝ}
    (hu : Valid Set.univ u) (hn : NearMax s u E) (hs : 8 ≤ s)
    (hm : 0 < m) (hD : 4*(m:ℝ) ≤ D) (hd : 16*D/s ≤ depth p)
    (hc : 0 < c) (hC : 0 ≤ C) (ht : Tension.Support p L c C)
    (he : ∀ z ∈ latticeBoundary s s, |u z - (planeAt p.1 p.2 z + b)| ≤ D)
    (hr : 0 < r) (hk : 0 < k) (hz : Sweep.square z (2^k*r) ⊆ inner s) :
    ∃ t, r ≤ t ∧ t < 2^k*r ∧
      ∀ x ∈ latticeBoundary (2*t) (2*t), ∀ y ∈ latticeBoundary (2*t) (2*t),
        let F := fun q => u q - (planeAt p.1 p.2 q + b)
        |F (lowerCorner z t+x) - F (lowerCorner z t+y)|^2 ≤
          64 * ((E + C*16^2*D^2 + 2*(s:ℝ)^2/m*C)/c)/k := by
  let v := fun q => planeAt p.1 p.2 q + b
  obtain ⟨t,hl,hh,ho⟩ := perimeter_pigeonhole (fun q => u q-v q) hr hk hz
  have h := interior_energy hu hn hs hm hD hd hc hC ht he
  refine ⟨t,hl,hh,fun x hx y hy => (ho x hx y hy).trans ?_⟩
  simp only [v,grad_sub_fun,grad_affine]
  gcongr

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! Rescaled comparison errors tend to zero, while the bound on the
energy divided by the squared height scale has a finite limit. -/

open ASM.Paper ASM.Paper.Surface Filter
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {ι : Type*} {l : Filter ι} {X : ι → Scene} {p₀ : Plane} {c C : ℝ}

private theorem scaled_barrier {Y : Scene} (h : Y.Good) (hc : 0 < c) (C : ℝ) :
    barrierCost Y.s Y.m Y.E c C / Y.D^4 =
      16*((Y.E / (Y.δ^4 * (Y.s:ℝ)^2) + (c+C)*(2*(1 / (Y.δ^4 * Y.m)))) / c) := by
  have hs := h.side
  have hm := h.levels
  have hd := h.pos
  unfold barrierCost Scene.D
  field_simp

theorem Scale.cost (h : Scale l X p₀) (hc : 0 < c) (_hC : 0 < C) :
    Tendsto (fun i => (4*(X i).m + √(√(barrierCost (X i).s (X i).m (X i).E c C))) /
      (X i).D) l (𝓝 0) := by
  have hb : Tendsto (fun i => barrierCost (X i).s (X i).m (X i).E c C / (X i).D^4)
      l (𝓝 0) := by
    have ht := ((h.err.add ((h.cut.const_mul 2).const_mul (c+C))).div_const c).const_mul 16
    simp only [mul_zero,add_zero,zero_div] at ht
    exact ht.congr' (h.good.mono fun i hi => (scaled_barrier hi hc C).symm)
  have ht := (h.levels.const_mul 4).add hb.sqrt.sqrt
  simp only [Real.sqrt_zero,mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [h.good] with i hi
  rw [show (X i).D^4 = ((X i).D^2)^2 by ring,
    Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hi.D_pos.le,add_div,mul_div_assoc]

end AlternatingHeight.Heat.SmoothGrid

end

noncomputable section
/-! A grid square enclosing a strict local maximum. Rounding both
the radius and the center leaves the boundary inside a fixed compact
annulus where the drop from the maximum is uniform. -/

open ASM.Paper ASM.Paper.Surface Filter Metric
open scoped Topology

namespace AlternatingHeight.Heat.SmoothGrid

variable {x : Plane} {H : Plane → ℝ} {ε ρ : ℝ} {s r : ℕ} {p q : Lattice}

private theorem drop_ring (hx : x ∈ ball 0 (1/8)) (hc : ContinuousOn H (closedBall 0 (1/8)))
    (hmax : ∀ᶠ y in 𝓝[≠] x, H y < H x) (hε : 0 < ε) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧
      (∀ y ∈ closedBall x (2*ρ), y ∈ closedBall 0 (1/8) ∧ dist y x < ε) ∧
      (∀ y ∈ closedBall x (2*ρ) \ ball x (ρ/2), H y + 2*d ≤ H x) := by
  have h : ∀ᶠ y in 𝓝 x,
      (y ∈ closedBall 0 (1/8) ∧ dist y x < ε) ∧ (y ≠ x → H y < H x) := by
    filter_upwards [closedBall_mem_nhds_of_mem hx,ball_mem_nhds x hε,
      eventually_nhdsWithin_iff.mp hmax] with y hy hv hm
    exact ⟨⟨hy,mem_ball.mp hv⟩,hm⟩
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp h
  let ρ := R/4
  have hp : 0 < ρ := by unfold ρ; positivity
  have hh (y) (hy : y ∈ closedBall x (2*ρ)) := h (y := y)
    (lt_of_le_of_lt (mem_closedBall.mp hy) (by unfold ρ; linarith : 2*ρ < R))
  let K := closedBall x (2*ρ) \ ball x (ρ/2)
  have hk : IsCompact K := (isCompact_closedBall ..).diff isOpen_ball
  by_cases hn : K.Nonempty
  · obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn hn (hc.mono fun z hz => (hh z hz.1).1.1)
    have he : y ≠ x := fun e => hy.2 (e.symm ▸ mem_ball_self (half_pos hp))
    have hl := (hh y hy.1).2 he
    refine ⟨ρ,(H x-H y)/2,hp,by linarith,fun z hz => (hh z hz).1,?_⟩
    intro z hz
    linarith only [show H z ≤ H y from hm hz]
  exact ⟨ρ,1,hp,one_pos,fun z hz => (hh z hz).1,fun z hz => (hn ⟨z,hz⟩).elim⟩

private theorem norm_vec_sub (p q : Lattice) :
    ‖vec p - vec q‖ = ((max |p.1-q.1| |p.2-q.2| : ℤ) : ℝ) := by
  simp [Prod.norm_def,vec]

private theorem radius_at (hs : 0 < s) (hρ : 0 < ρ) (he : 1/(s:ℝ) < ρ/2) :
    ρ ≤ (↑⌈ρ*s⌉₊ : ℝ)/s ∧ (↑⌈ρ*s⌉₊ : ℝ)/s < ρ+ρ/2 := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ hs',div_lt_iff₀ hs']
  have hi := (div_lt_iff₀ hs').mp he
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).trans (by nlinarith)⟩

private theorem rounded_in (hs : 0 < s) (hρ : 0 < ρ) (he : 1/(s:ℝ) < ρ/2)
    (hp : p ∈ Sweep.square (snap s x) ⌈ρ*s⌉₊) : loc s p ∈ closedBall x (2*ρ) := by
  have hn : ‖vec p - vec (snap s x)‖ ≤ (↑⌈ρ*s⌉₊ : ℝ) := by
    rw [norm_vec_sub]
    exact_mod_cast (max_le_iff.mpr (Sweep.mem_square.mp hp))
  rw [mem_closedBall]
  refine (dist_triangle _ (loc s (snap s x)) _).trans ?_
  rw [loc_dist]
  refine (add_le_add (div_le_div_of_nonneg_right hn (by positivity)) (loc_snap_dist hs x)).trans ?_
  linarith only [he,(radius_at hs hρ he).2]

private theorem rounded_out (hs : 0 < s) (hρ : 0 < ρ) (he : 1/(s:ℝ) < ρ/2)
    (hp : p ∈ rim (snap s x) ⌈ρ*s⌉₊) : loc s p ∉ ball x (ρ/2) := by
  have hn : (↑⌈ρ*s⌉₊ : ℝ) ≤ ‖vec p - vec (snap s x)‖ := by
    rw [norm_vec_sub]
    exact_mod_cast not_lt.mp (mt max_lt_iff.mp (mem_rim.mp hp).2)
  intro hm
  have hh := dist_triangle (loc s p) x (loc s (snap s x))
  rw [loc_dist,dist_comm x] at hh
  linarith only [hh,mem_ball.mp hm,he,loc_snap_dist hs x,(radius_at hs hρ he).1,
    div_le_div_of_nonneg_right hn (Nat.cast_nonneg s)]

theorem contact (hx : x ∈ ball 0 (1/8)) (hc : ContinuousOn H (closedBall 0 (1/8)))
    (hmax : ∀ᶠ y in 𝓝[≠] x, H y < H x) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s : ℕ in atTop, ∃ a : Lattice, ∃ t : ℕ,
      t ≤ s ∧ snap s x - a ∈ latticeBox t t ∧
      (∀ z ∈ latticeBox t t, a+z ∈ latticeBox s s ∧ loc s (a+z) ∈ closedBall 0 (1/8) ∧
        dist (loc s (a+z)) x < ε) ∧
      (∀ z ∈ latticeBoundary t t, H (loc s (a+z)) + d ≤ H (loc s (snap s x))) := by
  obtain ⟨ρ,d,hρ,hd,hb,hm⟩ := drop_ring hx hc hmax hε
  refine ⟨d,hd,?_⟩
  have ht : Tendsto (fun s => H (loc s (snap s x))) atTop (𝓝 (H x)) :=
    (hc.continuousAt (closedBall_mem_nhds_of_mem hx)).tendsto.comp (tendsto_loc_snap tendsto_id x)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const (half_pos hρ),
    ht.eventually (lt_mem_nhds (sub_lt_self _ hd))] with s hs he hh
  let r := ⌈ρ*s⌉₊
  let a := lowerCorner (snap s x) r
  have hi (p) (hp : p ∈ latticeBox (2*r) (2*r)) :=
    hb _ (rounded_in hs hρ he ((corner_box (c := snap s x)).mpr hp))
  have hg (p) (hp : p ∈ latticeBox (2*r) (2*r)) :
      a+p ∈ latticeBox s s := loc_box hs (hi p hp).1
  have hl := subsquare_bounds hg
  refine ⟨a,2*r,by omega,to_local (by simp [Sweep.mem_square]) le_rfl,
    fun p hp => ⟨hg p hp,hi p hp⟩,?_⟩
  intro p hp
  have hm' := hm (loc s (a+p))
    ⟨rounded_in hs hρ he (corner_box.mpr hp.1),rounded_out hs hρ he (corner_rim.mpr hp)⟩
  linarith only [hm',hh]

end AlternatingHeight.Heat.SmoothGrid
