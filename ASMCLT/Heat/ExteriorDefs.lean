module

public import ASMCLT.Heat.RunMomentLength
public import ASMLimitShape.DiscreteCubes

@[expose] public section

noncomputable section
/-! A mark is read at a site determined by its support alone. -/

open ASM.Paper.Surface Finset

namespace AlternatingHeight.Heat.Edge

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {e f : Edge (Board S W)}

def anchor (e : Edge (Board S W)) : Lattice :=
  (card_pos.mp e.support_pos).choose

theorem anchor_mem (e : Edge (Board S W)) : e.anchor ∈ e.support :=
  (card_pos.mp e.support_pos).choose_spec

theorem anchor_eq (h : e.support = f.support) : e.anchor = f.anchor := by
  have pick (u v : Finset Lattice) (a : u.Nonempty) (b : v.Nonempty) (h : u = v) :
      a.choose = b.choose := by subst v; rfl
  exact pick _ _ _ _ h

def sitePoint (e : Edge (Board S W)) := meshPoint n e.anchor

theorem sitePoint_eq (h : e.support = f.support) : e.sitePoint = f.sitePoint :=
  congrArg (meshPoint n) (anchor_eq h)

theorem mesh_range {p q : Lattice} {r : ℕ} (hn : 0 < n) (h : q ∈ Sweep.square p r) :
    dist (meshPoint n p) (meshPoint n q) * n ≤ r := by
  have hh : |(q.1:ℝ)-p.1| ≤ (r:ℝ) ∧ |(q.2:ℝ)-p.2| ≤ (r:ℝ) := by
    exact_mod_cast Sweep.mem_square.mp h
  rw [dist_comm,← le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  simp only [meshPoint,Prod.dist_eq,Real.dist_eq,← sub_div,abs_div,Nat.abs_cast,max_le_iff]
  exact ⟨div_le_div_of_nonneg_right hh.1 (by positivity),
    div_le_div_of_nonneg_right hh.2 (by positivity)⟩

end AlternatingHeight.Heat.Edge

end

noncomputable section
/-! Exterior board observables are eventually unchanged by moves
supported on any fixed compact subset of the open set. -/

open ASM.Paper.Surface Filter
open scoped Classical

namespace AlternatingHeight.Heat.Edge
open Moves

def Exterior {W : ∀ n, ASM n} (l : Filter ℕ) (O : Set Plane)
    (Y : ∀ n, Board (sites n) (W n) → ℝ) : Prop :=
  ∀ K : Set Plane, IsCompact K → K ⊆ O → ∀ᶠ n in l,
    ∀ e : Edge (Board (sites n) (W n)), (∀ p ∈ e.support, meshPoint n p ∈ K) →
      Y n e.hi = Y n e.lo

end AlternatingHeight.Heat.Edge
