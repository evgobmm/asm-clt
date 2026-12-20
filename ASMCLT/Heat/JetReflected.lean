module

public import ASMCLT.Heat.JetTurn

@[expose] public section

noncomputable section
/-! Four connected sectors away from the two diagonals. -/

open ASM.Paper ASM.Paper.Surface ASM.Paper.Calibration Set Filter MeasureTheory

namespace AlternatingHeight.Heat.Radial

def region (R : Reflection) :=
  {z | z ∈ punctured ∧ (R.place z).1 < (R.place z).2 ∧ (R.place z).1+(R.place z).2 < 1}

theorem place_punctured (R : Reflection) {z : Plane} (hz : z ∈ punctured) :
    R.place z ∈ punctured := by
  refine ⟨R.place_liquid hz.1,?_⟩
  have h : R.place (1/2,1/2) = (1/2,1/2) := by
    cases R <;> norm_num [Reflection.place,flipPoint]
  intro he
  exact hz.2 ((R.place_twice z).symm.trans ((congrArg R.place
    (show R.place z = (1/2,1/2) from he)).trans h))

theorem open_region (R : Reflection) : IsOpen (region R) := by
  have h := R.place_smooth.continuous
  exact (show IsOpen punctured from open_liquid.sdiff isClosed_singleton).inter
    ((isOpen_lt h.fst h.snd).inter (isOpen_lt (h.fst.add h.snd) continuous_const))

private theorem base_iff (z : Plane) : z ∈ region .id ↔
    z ∈ openSquare ∧ z.1 < z.2 ∧ z.1 + z.2 < 1 ∧
      arctic z < 0 ∧ arctic (z.1,1-z.2) < 0 := by
  change (z ∈ punctured ∧ z.1 < z.2 ∧ z.1 + z.2 < 1) ↔ _
  have h (ho : z ∈ openSquare) (h₁ : z.1 < z.2) (h₂ : z.1+z.2 < 1) :
      arctic (fold z) < 0 ↔ arctic z < 0 ∧ arctic (z.1,1-z.2) < 0 := by
    rw [fold,min_eq_left (by linarith : z.1 ≤ 1-z.1)]
    rcases le_total z.2 (1-z.2) with hy|hy
    · rw [min_eq_left hy]
      refine ⟨fun ht => ⟨ht,?_⟩,fun ht => ht.1⟩
      simp only [arctic] at *
      nlinarith only [ht,mul_le_mul_of_nonneg_left hy ho.1.1.le]
    rw [min_eq_right hy]
    refine ⟨fun ht => ⟨?_,ht⟩,fun ht => ht.2⟩
    simp only [arctic] at *
    nlinarith only [ht,mul_le_mul_of_nonneg_left hy ho.1.1.le]
  constructor
  · rintro ⟨⟨⟨ho,ha⟩,_⟩,h₁,h₂⟩
    exact ⟨ho,h₁,h₂,(h ho h₁ h₂).mp ha⟩
  rintro ⟨ho,h₁,h₂,ha⟩
  refine ⟨⟨⟨ho,(h ho h₁ h₂).mpr ha⟩,?_⟩,h₁,h₂⟩
  rintro (rfl : z = (1/2,1/2))
  exact lt_irrefl _ h₁

private theorem convex_arc : Convex ℝ {x : Plane | arctic x < 0} := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb hab
  have hl : a * arctic (x,y) + b * arctic (u,v) < 0 :=
    ((convex_Iio 0) hx hu ha hb hab : a • arctic (x,y) + b • arctic (u,v) ∈ Iio (0:ℝ))
  have hp : 0 ≤ (x-u)^2+(y-v)^2-(x-u)*(y-v) := by
    nlinarith [sq_nonneg ((x-u)-(y-v)),sq_nonneg (x-u),sq_nonneg (y-v)]
  have he : arctic (a • (x,y)+b • (u,v)) = a*arctic (x,y)+b*arctic (u,v) -
      a*b*((x-u)^2+(y-v)^2-(x-u)*(y-v)) := by
    simp only [arctic,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [show b=1-a by linarith]
    ring
  rw [Set.mem_ofPred,he]
  exact sub_neg_of_lt (hl.trans_le (mul_nonneg (mul_nonneg ha hb) hp))

private theorem convex_base : Convex ℝ (region .id) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (base_iff x).mp hx
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := (base_iff y).mp hy
  have ho : Convex ℝ openSquare := (convex_Ioo ..).prod (convex_Ioo ..)
  refine (base_iff _).mpr ⟨ho h₁ k₁ ha hb hab,?_,?_,convex_arc h₄ k₄ ha hb hab,?_⟩
  · change a*x.1+b*y.1 < a*x.2+b*y.2
    rcases ha.eq_or_lt with rfl|ha
    · simpa [show b=1 by linarith] using k₂
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₂ ha)
      (mul_le_mul_of_nonneg_left k₂.le hb)
  · change a*x.1+b*y.1+(a*x.2+b*y.2) < 1
    have h : a*(x.1+x.2)+b*(y.1+y.2) < 1 :=
      (convex_Iio (1:ℝ)) h₃ k₃ ha hb hab
    linarith only [h]
  have he : ((a • x+b • y).1,1-(a • x+b • y).2) =
      a • (x.1,1-x.2) + b • (y.1,1-y.2) := by
    ext <;> simp
    linarith
  rw [he]
  exact convex_arc h₅ k₅ ha hb hab

theorem connected_region (R : Reflection) (_hR : R.neg = false) : IsConnected (region R) := by
  have he : region R = R.place '' region .id := by
    ext z
    constructor
    · intro h
      exact ⟨R.place z,⟨place_punctured R h.1,h.2⟩,R.place_twice z⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨place_punctured R hz.1,by rw [R.place_twice]; exact hz.2⟩
  have hn : (region .id).Nonempty :=
    ⟨(1/4,1/2),(base_iff _).mpr (by norm_num [openSquare,arctic])⟩
  rw [he]
  exact (convex_base.isConnected hn).image _ R.place_smooth.continuous.continuousOn

theorem cover_region : ∀ᵐ x, x ∈ punctured →
    ∃ R : {R : Reflection // R.neg = false}, x ∈ region R.val := by
  have hn : ∀ᵐ x : Plane, x.1 ≠ x.2 ∧ x.1+x.2 ≠ 1 := by
    have hm : MeasurableSet {x : Plane | x.1 ≠ x.2 ∧ x.1+x.2 ≠ 1} :=
      ((isOpen_ne_fun continuous_fst continuous_snd).inter
        (isOpen_ne_fun (continuous_fst.add continuous_snd) continuous_const)).measurableSet
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards with x
    have he (a : ℝ) : ∀ᵐ y : ℝ, y ≠ a := by rw [ae_iff]; simp
    filter_upwards [he x,he (1-x)] with y h h'
    exact ⟨Ne.symm h,fun e => h' (by change x+y=1 at e; linarith)⟩
  filter_upwards [hn] with x hx hz
  rcases lt_or_gt_of_ne hx.1 with h|h <;> rcases lt_or_gt_of_ne hx.2 with k|k
  · exact ⟨⟨.id,rfl⟩,hz,h,k⟩
  · refine ⟨⟨.anti,rfl⟩,hz,?_⟩
    change 1-x.2 < 1-x.1 ∧ 1-x.2 + (1-x.1) < 1
    constructor <;> linarith
  · exact ⟨⟨.transpose,rfl⟩,hz,h,by change x.2+x.1 < 1; linarith⟩
  refine ⟨⟨.half,rfl⟩,hz,?_⟩
  change 1-x.1 < 1-x.2 ∧ 1-x.1 + (1-x.2) < 1
  constructor <;> linarith

end AlternatingHeight.Heat.Radial

end

noncomputable section
/-! Independence under changes of sector. Each adjacent sum goes
either to itself or to its complement in the total. -/

open ASM.Paper ASM.Paper.Surface Set Filter
open scoped Topology

namespace AlternatingHeight.Heat.Radial
open Effective.Rigid Effective.Rigid.Jet

variable {z : Plane} (R : Reflection) (hr : R.neg = false)
include hr

private theorem rotated_linear (a b c : ℝ) :
    ∃ d e f : ℝ, ∀ z ∈ liquid,
      a*firstPair (R.place z) + b*secondPair (R.place z) + c*full (R.place z) =
        d*firstPair z + e*secondPair z + f*full z := by
  refine ⟨if across R then -a else a,if across' R then -b else b,
    c+(if across R then a else 0)+(if across' R then b else 0),fun z hz => ?_⟩
  obtain ⟨hu,hv⟩ := switch_pair R hr hz
  rw [hu,hv,full_invariant R hr hz]
  unfold switch
  split_ifs <;> ring

theorem free_turn :
    FreeRatios punctured full firstPair secondPair (Heat.Side.B ∘ R.place)
      (vertical ∘ R.place) := by
  constructor
  · intro a b c he
    obtain ⟨d,e,f,hf⟩ := rotated_linear R hr a b c
    apply atlas.free.1 d e f
    intro z hz
    have hc := he _ (place_punctured R hz)
    rw [Function.comp_apply,R.place_twice,hf _ hz.1] at hc
    exact hc
  intro r a b c he
  obtain ⟨d,e,f,hf⟩ := rotated_linear R hr a b c
  apply atlas.free.2 r d e f
  intro z hz
  have hc := he _ (place_punctured R hz)
  simp only [Function.comp_apply,R.place_twice] at hc
  linarith only [hc,hf _ hz.1]

local notation "P₀" => (8*ASM.Paper.alpha)

theorem field_turn : Field axes punctured (matrix stiffness) (Heat.Side.B ∘ R.place) := by
  obtain ⟨_,h⟩ := square_fields
  have hs : Streamed (selected R ∘ physical) rho P₀ := by
    cases R
    · exact h.bottom.stream
    · exact h.bottom.stream
    · exact h.bottom.stream
    · exact h.top.stream
    · exact h.right.stream
    · exact h.left.stream
  apply physical_field (L := P₀)
  apply hs.congr
  exact fun _ hq => (selected_value R hr (physical_maps hq).1).symm

omit hr in
private theorem stream_one : Streamed (fun _ => 1) rho P₀ := by
  have h : Jet.Harmonic rho (fun _ => 1) := by
    intro z _
    have hx : dx (fun _ => 1) = 0 := by funext p; simp [dx]
    have hy : dy (fun _ => 1) = 0 := by funext p; simp [dy]
    rw [hx,hy,mul_zero]
    simp [dx,dy]
  refine h.stream conductivity analyticOnNhd_const (fun _ _ => rfl)
    contacts.pos ⟨1,fun ε he => ?_⟩
  exact Eventually.of_forall fun _ _ => by simpa using he.le

omit hr in
theorem slope_turn : Field axes punctured (matrix stiffness) (vertical ∘ R.place) := by
  have hs : Streamed (fun q => (R.slope (sigma q)).2) rho P₀ := by
    cases R
    · exact slope_second
    · exact slope_second
    · exact stream_one.minus slope_second
    · exact stream_one.minus slope_second
    · exact slope_first
    · exact stream_one.minus slope_first
  apply physical_field (L := P₀)
  apply hs.congr
  intro q hq
  simp only [Function.comp_apply,vertical,R.grad_place
    (SmoothGrid.liquid_regular (physical_maps hq).1),physical_grad hq]

end AlternatingHeight.Heat.Radial
