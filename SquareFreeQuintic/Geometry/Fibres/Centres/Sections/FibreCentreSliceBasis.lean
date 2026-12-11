/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreTransversePlane
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentrePlaneSlice
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreTransversePlane
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import Mathlib.Tactic

/-! The projective plane used simultaneously for local lengths
and for restriction of the ambient Plücker coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

local notation "A₃" => MvPolynomial (Fin 3) ℂ

/-- First affine slicing equation, with arbitrary slope and prescribed
point c on the coordinate line. -/
def fibreCentreAffineCut (c : ℂ) (b : Fin 3 → ℂ) : A₃ := C c + ∑ a, C (b a)*X a

/-- Homogeneous parametrization of the actual slicing plane. Its
affine point z has homogeneous coordinates (1,-z₀,-z₁), compatible
with the sign convention of the point factor of the Chow form. -/
def fibreCentrePlaneEmbedding (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
  let a : (l : Fin 3) → ((Fin 3 → ℂ) →ₗ[ℂ] ℂ) := fun l => LinearMap.proj l
  let free := fun v : Fin 2 => -a v.succ
  let normal := h.insertNth (∑ v, d v • free v) free
  LinearMap.pi (i.insertNth (a 0) (k.insertNth (c • a 0 + ∑ v,b v • normal v) normal))

/-- The homogeneous parametrization has rank three in every pivot chart. -/
theorem fibreCentrePlaneEmbeddingInjective (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) : Function.Injective (fibreCentrePlaneEmbedding i k h c b d) := by
  intro x y eqn
  funext v
  cases v using Fin.cases with
  | zero => simpa [fibreCentrePlaneEmbedding] using congrFun eqn i
  | succ v => simpa [fibreCentrePlaneEmbedding] using congrFun eqn (i.succAbove (k.succAbove (h.succAbove v)))

/-- The three vectors used to restrict the Plücker variables of the
ambient form to lines in this specific complementary plane. -/
def fibreCentreSliceBasis (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) (l : Fin 3) : Fin 5 → ℂ :=
  fibreCentrePlaneEmbedding i k h c b d (Pi.single l 1)

/-- Evaluating each old homogeneous coordinate after the two affine
cuts gives exactly its value in the stated projective basis. -/
theorem fibreCentreSliceBasisCoordinates (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ)
    (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) (z : Fin 2 → ℂ) (s : Fin 5) :
    let u := Fin.cons 1 (-z)
    eval z (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d (X s)) =
      ∑ l, u l * fibreCentreSliceBasis i k h c b d l s := by
  intro u
  let E := fibreCentrePlaneEmbedding i k h c b d
  have basis : E u s=∑ l,u l * E (Pi.single l 1) s := by
    have decomp : ∑ l, u l • (Pi.single l 1 : Fin 3 → ℂ) = u := by
      funext j
      simp [Pi.single_apply,Finset.sum_apply]
    calc
      E u s = E (∑ l, u l • (Pi.single l 1 : Fin 3 → ℂ)) s := congrArg (fun t => E t s) decomp.symm
      _ = _ := by simp [Finset.sum_apply]
  rw [←show E u s=∑ l,u l * fibreCentreSliceBasis i k h c b d l s from basis]
  let D := fibreCentreLinearNormal d
  let N : Fin 3 → ℂ := h.insertNth (∑ v, d v*z v) z
  have normal (a : Fin 3) : eval z (fibreCentrePivotSection h D (X a))=N a := by
    cases a using Fin.succAboveCases h with
    | x => simp [N,D,section_free,fibreCentreLinearNormal]
    | p a => simp [N,section_normal]
  have en (a : Fin 3) :
      E u (i.succAbove (k.succAbove a)) = N a := by
    cases a using Fin.succAboveCases h with
    | x =>
      simp [E,u,fibreCentrePlaneEmbedding,N]
      change -(d 1 * -z 1) + d 0*z 0 = d 0*z 0 + d 1*z 1
      ring
    | p a => simp [E,u,fibreCentrePlaneEmbedding,N]
  have axis := section_axis i k h (fibreCentreAffineCut c b) d
  cases s using Fin.succAboveCases i with
  | x => rw [axis.1]; simp [E,u,fibreCentrePlaneEmbedding]
  | p j =>
    cases j using Fin.succAboveCases k with
    | x =>
      rw [axis.2.1]
      have val : eval z (fibreCentrePivotSection h D (fibreCentreAffineCut c b))=c+∑ a,b a*N a := by
        simp [fibreCentreAffineCut,show ∀ t : ℂ,fibreCentrePivotSection h D (C t)=C t from
          (fibreCentrePivotSection h D).commutes,normal]
      rw [val]
      simp only [E,fibreCentrePlaneEmbedding,LinearMap.pi_apply,Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,
        LinearMap.sum_apply,smul_eq_mul,show u 0=1 from rfl,mul_one]
      congr 1
      apply sum_congr rfl
      intro a _
      simpa only [E,fibreCentrePlaneEmbedding,LinearMap.pi_apply,Fin.insertNth_apply_succAbove] using congrArg (b a * ·) (en a).symm
    | p a => rw [axis.2.2]; exact (normal a).trans (en a).symm

end
end SquareFreeQuintic
