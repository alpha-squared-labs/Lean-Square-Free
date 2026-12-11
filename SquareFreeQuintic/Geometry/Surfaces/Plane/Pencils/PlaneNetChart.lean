/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneProjectiveBezout
public import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Submodule
noncomputable section
variable {k : Type*} [Field k]

/-- Restriction in the chosen Bézout chart identifies a homogeneous degree-n
piece on the plane with all affine polynomials of degree at most n. -/
theorem planeBezoutChartPiece (a b : k) (n : ℕ) :
    let φ := planeBezoutChart a b
    let H := homogeneousSubmodule (Fin 3) k n
    H.map φ.toLinearMap = restrictTotalDegree (Fin 2) k n ∧ Set.InjOn φ (H : Set _) := by
  classical
  intro φ H
  let A := restrictTotalDegree (Fin 2) k n
  let T : Fin 3 → MvPolynomial (Fin 3) k := ![X 0+C a*X 1+C b*X 2,X 1,X 2]
  have homogeneous (i) : (T i).IsHomogeneous 1 := by
    fin_cases i
    · exact ((isHomogeneous_X k 0).add ((isHomogeneous_X k 1).C_mul a)).add ((isHomogeneous_X k 2).C_mul b)
    · exact isHomogeneous_X k 1
    · exact isHomogeneous_X k 2
  have same : φ.comp (aeval T)=TauCeti.dehomogenize (0:Fin 3) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [φ,planeBezoutChart,T,Fin.cons] <;> first | rfl | ring
  have image : H.map φ.toLinearMap=A := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact (mem_restrictTotalDegree _ _ _).mpr (planeBezoutChartDegreeLe hp a b)
    · intro p hp
      obtain ⟨P,deg,eqn⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0:Fin 3)
        ((mem_restrictTotalDegree _ _ _).mp hp)
      refine ⟨aeval T P,by change (aeval T P).IsHomogeneous n; simpa only [one_mul] using deg.aeval T homogeneous,?_⟩
      exact (DFunLike.congr_fun same P).trans eqn
  refine ⟨image,?_⟩
  let f := φ.toLinearMap.comp H.subtype
  have onto : f.range=A := by rw [LinearMap.range_comp,Submodule.range_subtype,image]
  have hdim : Module.finrank k H=Module.finrank k A := by
    dsimp only [H,A]
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,TauCeti.finrank_restrictTotalDegree,
      Nat.multichoose_eq,Fintype.card_fin,Fintype.card_fin,show 3+n-1=n+2 by omega,Nat.choose_symm_of_eq_add rfl]
  have dim := f.finrank_range_add_finrank_ker
  rw [onto,hdim] at dim
  have zero : Module.finrank k f.ker=0 := by omega
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  exact fun p hp q hq eqn => congrArg Subtype.val (inj (show f ⟨p,hp⟩=f ⟨q,hq⟩ from eqn))

end
end SquareFreeQuintic
