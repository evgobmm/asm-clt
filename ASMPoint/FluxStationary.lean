module

public import ASMPoint.Constitutive

/-! Near-minimizers of the quadratic cell problem. We take the infimum of
eventual upper bounds. In this form the argument needs no boundedness of
arbitrary correctors, only of the uncorrected affine test. -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Classical
namespace AlternatingHeight.Point.Cell

theorem quadratic_test {ι Γ : Type*} {ω : Ultrafilter ι}
    (S : Γ → Prop) (E : Γ → ι → ℝ) (f : ι → ℝ)
    (hpos : ∀ v, S v → ∀ᶠ n in (ω : Filter ι), 0 ≤ E v n)
    (hbase : ∃ v, S v ∧ ∃ D, ∀ᶠ n in (ω : Filter ι), E v n ≤ D)
    (htest : ∃ C > (0:ℝ), ∀ v, S v → ∀ ε > (0:ℝ),
      ∃ g : ι → ℝ, (∀ᶠ n in (ω : Filter ι), |g n - f n| ≤ ε) ∧
        ∀ t : ℝ, ∃ w, S w ∧ (∀ᶠ n in (ω : Filter ι),
          E w n ≤ E v n + 2*t*g n + t^2*C)) :
    Tendsto f (ω : Filter ι) (𝓝 0) := by
  let A := {D : ℝ | ∃ v, S v ∧ ∀ᶠ n in (ω : Filter ι), E v n ≤ D}
  have ha : A.Nonempty := by
    obtain ⟨v,hv,D,hd⟩ := hbase
    exact ⟨D,v,hv,hd⟩
  have hb : BddBelow A := by
    refine ⟨0,?_⟩
    rintro D ⟨v,hv,hd⟩
    obtain ⟨n,hn,hc⟩ := ((hpos v hv).and hd).exists
    exact hn.trans hc
  let m := sInf A
  obtain ⟨C,hC,hs⟩ := htest
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/(2*C)
  have ht : 0 < t := by unfold t; positivity
  have he : t^2*C = t*ε/2 := by
    unfold t
    field_simp
  let δ := t*ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have hmin (w) (hw : S w) : ∀ᶠ n in (ω : Filter ι), m-δ < E w n := by
    simp only [← not_le,Ultrafilter.eventually_not]
    intro h
    exact (sub_lt_self m hδ).not_ge (csInf_le hb (show m-δ ∈ A from ⟨w,hw,h⟩))
  obtain ⟨D,⟨v,hv,hd⟩,hD⟩ := exists_lt_of_csInf_lt ha (lt_add_of_pos_right m hδ)
  obtain ⟨g,hg,hu⟩ := hs v hv (ε/4) (by positivity)
  obtain ⟨p,hp,hP⟩ := hu t
  obtain ⟨q,hq,hQ⟩ := hu (-t)
  filter_upwards [hd,hg,hP,hQ,hmin p hp,hmin q hq] with n hn hf h₁ h₂ h₃ h₄
  have hx : |g n| < ε/2 := by
    unfold δ at *
    apply abs_lt.mpr
    constructor <;> apply lt_of_mul_lt_mul_left _ ht.le
    · linarith only [h₁,h₃,hn,hD,he]
    · linarith only [h₂,h₄,hn,hD,he]
  rw [Real.dist_eq,sub_zero]
  have hh := abs_sub_abs_le_abs_sub (f n) (g n)
  rw [abs_sub_comm] at hh
  linarith only [hx,hf,hε,hh]

end AlternatingHeight.Point.Cell
