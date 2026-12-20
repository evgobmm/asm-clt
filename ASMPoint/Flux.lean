module

public import ASMPoint.Cutoff
public import ASMPoint.Circulation

/-! Summation by parts for a truncated angular current. Its lost divergence has total mass exactly 2π and is confined to the cutoff annulus. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ASM.Paper.Surface Finset
open scoped Topology Classical BigOperators
namespace AlternatingHeight.Point
open Heat Contour Moves

namespace Green
open scoped Real

variable {p v t : Lattice} {r d : ℕ} {w : ℂ}

def ringSource (w : ℂ) (v : Lattice) (r : ℕ) (p : Lattice) :=
  (disc v r (p-ex)-disc v r p) * fluxX w (p-ex-v) +
  (disc v r (p-ey)-disc v r p) * fluxY w (p-ey-v)

def field (w : ℂ) (v : Lattice) (f : Lattice → ℝ) (p : Lattice) :=
  fluxX w (p-v) * (f (p+ex) - f p) + fluxY w (p-v) * (f (p+ey) - f p)

theorem weighted_div (w : ℂ) (v : Lattice) (hr : 0 < r) (p : Lattice) :
    disc v r (p-ex) * fluxX w (p-ex-v) - disc v r p * fluxX w (p-v) +
    (disc v r (p-ey) * fluxY w (p-ey-v) - disc v r p * fluxY w (p-v)) =
    ringSource w v r p - (if p = v then 2*π else 0) := by
  have he := congrArg (fun x => disc v r p * x) (divergence w (p-v))
  rw [sub_right_comm p v ex,sub_right_comm p v ey] at he
  simp only [sub_eq_zero] at he
  have hh : disc v r p * (if p = v then 2*π else 0) = if p = v then 2*π else 0 := by
    split
    · subst p; rw [disc_base v hr,one_mul]
    rw [mul_zero]
  rw [hh] at he
  unfold ringSource
  linarith only [he]

theorem disc_identity (w : ℂ) (v : Lattice) (hr : 0 < r) (hd : 2*r+1 ≤ d)
    (f : Lattice → ℝ) :
    (∑ p ∈ Sweep.square v d, disc v r p * field w v f p) =
      (∑ p ∈ Sweep.square v d, ringSource w v r p * f p) - 2*π * f v := by
  let x := fun p => disc v r p * fluxX w (p-v)
  let y := fun p => disc v r p * fluxY w (p-v)
  have hx : CompactAt x v (2*r) := fun p hp => by
    simp only [x,disc_compact v r p hp,zero_mul]
  have hy : CompactAt y v (2*r) := fun p hp => by
    simp only [y,disc_compact v r p hp,zero_mul]
  simp only [field,mul_add,← mul_assoc]
  rw [sum_add_distrib,parts hx (t:=ex) (by rwa [rad_x]),
    parts hy (t:=ey) (by rwa [rad_y]),← sum_add_distrib]
  simp only [x,y,← add_mul,weighted_div w v hr]
  simp only [sub_mul,ite_mul,zero_mul]
  rw [sum_sub_distrib,sum_ite_eq' _ v,ite_eq_left (square_center v _)]

theorem source_mass (w : ℂ) (v : Lattice) (hr : 0 < r) (hd : 2*r+1 ≤ d) :
    (∑ p ∈ Sweep.square v d, ringSource w v r p) = 2*π := by
  have h := disc_identity w v hr hd (fun _ => 1)
  simp only [field,sub_self,mul_zero,add_zero,sum_const_zero,mul_one] at h
  exact sub_eq_zero.mp h.symm

theorem source_compact (w : ℂ) (v : Lattice) (hr : 0 < r) :
    CompactAt (ringSource w v r) v (2*r) := by
  intro p hp
  have hx := not_ne_iff.mp (fun h => hp.not_ge (active_disc (v:=v) (p:=p) hr rad_x h).2.2)
  have hy := not_ne_iff.mp (fun h => hp.not_ge (active_disc (v:=v) (p:=p) hr rad_y h).2.2)
  simp only [ringSource,← hx,← hy,sub_self,zero_mul,add_zero]

theorem source_sum (w : ℂ) (v : Lattice) (hr : 0 < r) (hd : 2*r ≤ d)
    (f : Lattice → ℝ) :
    (∑ p ∈ Sweep.square v d, ringSource w v r p * f p) =
      ∑ p ∈ Sweep.square v (2*r), ringSource w v r p * f p := by
  apply sum_inside _ (square_sub v hd)
  intro p hp
  simp only [source_compact w v hr p hp,zero_mul]

end Green
end AlternatingHeight.Point
