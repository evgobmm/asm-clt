module

public import ASMPoint.FluxLinear

/-! The three calibrations determine the symmetric part by polarization.
For the two location weights the off-diagonal mean increments have the
same limit, so only this part is needed. -/

@[expose] public section
noncomputable section

open Filter ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point.Cell
open Heat Contour Moves Green

variable {ω : Ultrafilter ℕ} {B : Background} {z : Plane}
    {M : Matrix2} {r s t : ℝ}

theorem calibrators (h : Calibrated ω B z M) :
    ∃ (X : Directional ω B z 1 0) (Y : Directional ω B z 0 1)
      (Z : Directional ω B z 1 1),
      Tendsto (X.read ex) (ω : Filter ℕ) (𝓝 M.a) ∧
      Tendsto (Y.read ey) (ω : Filter ℕ) (𝓝 M.d) ∧
      Tendsto (Z.read (ex+ey)) (ω : Filter ℕ) (𝓝 (M.a + 2*M.b + M.d)) := by
  obtain ⟨x,Q,hQ,qx,qy,hx⟩ := h ex (.inl rfl)
  obtain ⟨y,R,hR,rx,ry,hy⟩ := h ey (.inr (.inl rfl))
  obtain ⟨d,S,hS,sx,sy,hd⟩ := h (ex+ey) (.inr (.inr rfl))
  refine ⟨⟨x,Q,hQ,by simpa [ex] using qx,by simpa [ex] using qy⟩,
    ⟨y,R,hR,by simpa [ey] using rx,by simpa [ey] using ry⟩,
    ⟨d,S,hS,by simpa [ex,ey] using sx,by simpa [ex,ey] using sy⟩,?_,?_,?_⟩
  · simpa [Directional.read,ex] using hx
  · simpa [Directional.read,ey] using hy
  simpa [Directional.read,ex,ey] using hd

theorem mixed_calibration (h : Universal ω B z)
    (X : Directional ω B z 1 0) (Y : Directional ω B z 0 1)
    (Z : Directional ω B z 1 1)
    (hx : Tendsto (X.read ex) (ω : Filter ℕ) (𝓝 M.a))
    (hy : Tendsto (Y.read ey) (ω : Filter ℕ) (𝓝 M.d))
    (hd : Tendsto (Z.read (ex+ey)) (ω : Filter ℕ) (𝓝 (M.a + 2*M.b + M.d))) :
    Tendsto (fun n => Y.read ex n + X.read ey n) (ω : Filter ℕ) (𝓝 (2*M.b)) := by
  have he := Z.compare h X Y (t:=ex) (.inl rfl)
  have hf := Z.compare h X Y (t:=ey) (.inr rfl)
  have hh := (hd.sub (he.add hf)).sub (hx.add hy)
  rw [show M.a + 2*M.b + M.d - (0+0) - (M.a+M.d) = 2*M.b by ring] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Directional.read,flux_diag]
  ring

theorem symmetric_limit (hu : Universal ω B z) (hc : Calibrated ω B z M)
    (P : Directional ω B z r s) (T : Directional ω B z s t) :
    Tendsto (fun n => P.read ex n + T.read ey n) (ω : Filter ℕ)
      (𝓝 (M.a*r + 2*M.b*s + M.d*t)) := by
  obtain ⟨X,Y,Z,hx,hy,hd⟩ := calibrators hc
  have hm := mixed_calibration hu X Y Z hx hy hd
  have he := P.compare hu X Y (t:=ex) (.inl rfl)
  have hf := T.compare hu X Y (t:=ey) (.inr rfl)
  have hh := (he.add hf).add (((hx.mul_const r).add (hm.mul_const s)).add (hy.mul_const t))
  rw [add_zero,zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun n => by ring)

end AlternatingHeight.Point.Cell
