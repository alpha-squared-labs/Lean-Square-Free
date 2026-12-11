/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryZeroStrata
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySurfaceOmitted

/-! The full affine prime ideal of a top-dimensional coordinate boundary. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

/-- Affine coordinates after dropping each of the two unit pivots. -/
def fibreBoundaryPairChart {E : Type} (y z : Fin 5 → E) (p q : Fin 5) : Fin 4 ⊕ Fin 4 → E :=
  Sum.elim (y ∘ p.succAbove) (z ∘ q.succAbove)

/-- Joint independence of the three surviving ratios identifies the
entire prime of the boundary product. Its projection in the base chart
is exactly the coordinate vertex or line, hence is contained in the base. -/
theorem fibreBoundaryStratumKernels {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (p : Fin 5) (y z : Fin 5 → E) (q : Fin 5)
    (spec : fibreBoundaryBaseSpecialization x p y) (ind : AlgebraicIndependent ℂ (fibreBoundaryLivePair y z p q)) :
    let v := fibreBoundaryPairChart y z p q
    let s := {i : Fin 4 | y (p.succAbove i)=0}
    fibreBoundaryContainsAt x p s ∧
      RingHom.ker (aeval (R := ℂ) v).toRingHom = Ideal.span (X '' {i | v i=0}) := by
  classical
  intro v s
  let S := fibreBoundaryLiveSupport y
  let T := fibreBoundaryLiveSupport z
  let I := (S.erase p : Type) ⊕ (T.erase q : Type)
  let live (k : {i : Fin 4 ⊕ Fin 4 // v i≠0}) : I :=
    match k with
    | ⟨.inl i,hi⟩ => .inl ⟨p.succAbove i,mem_erase.mpr ⟨Fin.succAbove_ne p i,by simpa [S,fibreBoundaryLiveSupport] using (show y (p.succAbove i)≠0 from hi)⟩⟩
    | ⟨.inr i,hi⟩ => .inr ⟨q.succAbove i,mem_erase.mpr ⟨Fin.succAbove_ne q i,by simpa [T,fibreBoundaryLiveSupport] using (show z (q.succAbove i)≠0 from hi)⟩⟩
  let back : I → Fin 5 ⊕ Fin 5 := Sum.map Subtype.val Subtype.val
  have index (k) : back (live k)=Sum.map p.succAbove q.succAbove k.val := by
    obtain ⟨i|i,_⟩ := k <;> rfl
  have inj : Function.Injective live := by
    intro k l eqn
    exact Subtype.ext ((p.succAbove_right_injective.sumMap q.succAbove_right_injective)
      ((index k).symm.trans ((congrArg back eqn).trans (index l))))
  have vals (k) : fibreBoundaryLivePair y z p q (live k)=v k.val := by
    obtain ⟨i|i,_⟩ := k <;> rfl
  have all : AlgebraicIndependent ℂ (fun k : {i : Fin 4 ⊕ Fin 4 // v i≠0} => v k.val) := by
    simpa only [Function.comp_def,vals] using ind.comp live inj
  let left (k : {i : Fin 4 // i∉s}) : {i : Fin 4 ⊕ Fin 4 // v i≠0} := ⟨.inl k.val,k.property⟩
  have li : Function.Injective left := fun _ _ eqn => Subtype.ext (Sum.inl.inj (congrArg Subtype.val eqn))
  have base := fibreBoundaryCoordinateKernel (y ∘ p.succAbove) s (fun _ h => h) (all.comp left li)
  exact ⟨spec.2.trans base.le,fibreBoundaryCoordinateKernel v {i | v i=0} (fun _ h => h) all⟩

end
end SquareFreeQuintic
