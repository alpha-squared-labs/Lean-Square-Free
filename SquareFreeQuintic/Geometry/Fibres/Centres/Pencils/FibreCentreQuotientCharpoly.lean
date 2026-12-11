/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreQuotientCoordinates
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-! Characteristic coefficients of operators on moving finite quotients. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix
open scoped Topology
noncomputable section

/-- Fixed representatives for the images of basis vectors compute the full
characteristic polynomial on varying quotient spaces, including multiple roots. -/
theorem fibreCentreQuotientCharpoly {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (V : ℕ → Type) [∀ n,AddCommGroup (V n)] [∀ n,Module ℂ (V n)] [∀ n,Module.Finite ℂ (V n)]
    (f : ∀ n,(ι → ℂ) →ₗ[ℂ] V n) (onto : ∀ n,Function.Surjective (f n))
    (size : ∀ n,Module.finrank ℂ (V n)=Fintype.card κ)
    (q : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (s : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (sectionQ : ∀ v,q (s v)=v)
    (approx : ∀ z,q z=0 → ∃ u : ℕ → (ι → ℂ),(∀ n,f n (u n)=0) ∧ Tendsto u atTop (𝓝 z))
    (g : ∀ n,V n →ₗ[ℂ] V n) (col : κ → (ι → ℂ))
    (action : ∀ n j,g n (f n (s (Pi.basisFun ℂ κ j)))=f n (col j)) (k : ℕ) :
    Tendsto (fun n => (g n).charpoly.coeff k) atTop (𝓝 ((Matrix.of fun i j => q (col j) i).charpoly.coeff k)) := by
  classical
  obtain ⟨C,lim,good⟩ := fibreCentreQuotientCoordinates V f q s sectionQ approx
  let N (n : ℕ) := Matrix.of fun i j => C n (col j) i
  have conv : Tendsto N atTop (𝓝 (Matrix.of fun i j => q (col j) i)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (lim (col j)) i
  have cc : Continuous (fun A : Matrix κ κ ℂ => A.charpoly.coeff k) := by
    have hc := (MvPolynomial.continuous_eval (p := (Matrix.charpoly.univ ℂ κ).coeff k)).comp
      (show Continuous (fun A : Matrix κ κ ℂ => Function.uncurry A) from continuous_pi fun ij => continuous_id.matrix_elem ij.1 ij.2)
    simpa only [Function.comp_def,MvPolynomial.eval,Matrix.charpoly.univ_coeff_eval₂Hom,show ∀ A : Matrix κ κ ℂ,
      Matrix.of (Function.curry (Function.uncurry A))=A from fun A => rfl] using hc
  apply ((cc.tendsto _).comp conv).congr'
  filter_upwards [good] with n hn
  let lift := (f n).comp s
  have su : Function.Surjective lift := by
    intro x
    obtain ⟨z,rfl⟩ := onto n x
    exact ⟨C n z,(hn z).symm⟩
  have rank : Module.finrank ℂ (κ → ℂ)=Module.finrank ℂ (V n) := by rw [Module.finrank_fintype_fun_eq_card,size]
  let L := LinearEquiv.ofBijective lift ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr su,su⟩
  let B := (Pi.basisFun ℂ κ).map L
  have matrix : LinearMap.toMatrix B B (g n)=N n := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (g n (f n (s (Pi.basisFun ℂ κ j)))) i=C n (col j) i
    rw [action,hn]
    change B.repr (L (C n (col j))) i=_
    simp [B,Pi.basisFun_repr]
  rw [←LinearMap.charpoly_toMatrix (g n) B,matrix]
  rfl

end
end SquareFreeQuintic
