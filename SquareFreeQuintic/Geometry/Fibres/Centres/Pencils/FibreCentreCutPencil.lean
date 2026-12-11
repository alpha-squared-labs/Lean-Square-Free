/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSlopeChoice
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryProperQuadric
public import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! Proper cuts in pencils of affine equations on a surface or on a
finite algebra. The nonempty opens are given by scalar polynomials. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

private theorem pencilOutside {r : ℕ} {H : Type} [CommRing H] [Algebra ℂ H]
    (S : Set (Ideal H)) (fin : S.Finite) (a : H) (y : Fin r → H)
    (live : ∀ J∈S, a ∉ J ∨ ∃ i,y i ∉ J) :
    ∃ P : MvPolynomial (Fin r) ℂ, P ≠ 0 ∧ ∀ u, eval u P ≠ 0 →
      ∀ J∈S, a - ∑ i, u i • y i ∉ J := by
  classical
  let _ := fin.fintype
  let q (J : S) := Ideal.Quotient.mkₐ ℂ J.val
  have nonzero (J : S) : q J a ≠ 0 ∨ ∃ i,q J (y i) ≠ 0 := by
    simpa only [q,Ideal.Quotient.mkₐ_eq_mk,ne_eq,Ideal.Quotient.eq_zero_iff_mem] using live J.val J.property
  choose F nz good using fun J : S => fibreCentreSlopePolynomial (q J a) (fun i => q J (y i)) (nonzero J)
  refine ⟨∏ J,F J,Finset.prod_ne_zero_iff.mpr (fun J _ => nz J),?_⟩
  intro u hu J hJ mem
  let j : S := ⟨J,hJ⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at hu
  apply good j u (hu j (Finset.mem_univ _))
  have zero : q j (a - ∑ i,u i • y i)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  simpa only [map_sub,map_sum,map_smul] using zero

/-- After a nonzero first cut on an integral affine surface, a pencil
which moves on each positive-dimensional component of that cut has a
nonempty polynomial open of finite-dimensional double sections. -/
theorem fibreCentreFiniteCutPencil {r : ℕ} {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (dim : Algebra.trdeg ℂ A ≤ 2) (t : A) (nt : t ≠ 0) :
    let H := A ⧸ Ideal.span {t}
    ∀ (a : H) (y : Fin r → H),
      (∀ J ∈ minimalPrimes H, ¬J.IsMaximal → a ∉ J ∨ ∃ i,y i ∉ J) →
      ∃ P : MvPolynomial (Fin r) ℂ, P ≠ 0 ∧ ∀ u, eval u P ≠ 0 →
        Module.Finite ℂ (H ⧸ Ideal.span {a - ∑ i,u i • y i}) := by
  intro H a y live
  let S := {J : Ideal H | J ∈ minimalPrimes H ∧ ¬J.IsMaximal}
  have fin : S.Finite := (minimalPrimes.finite_of_isNoetherianRing H).subset fun _ h => h.1
  obtain ⟨P,nz,good⟩ := pencilOutside S fin a y (fun J h => live J h.1 h.2)
  refine ⟨P,nz,fun u hu => (Module.finite_iff_isArtinianRing ℂ _).mpr ?_⟩
  exact fibreBoundaryArtinianSection dim t nt _ (fun J h n => good u hu J ⟨h,n⟩)

/-- On a finite affine scheme a pencil avoiding identically zero
conditions at its closed points has a nonempty open of unit sections. -/
theorem fibreCentreUnitCutPencil {r : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    (a : A) (y : Fin r → A) (live : ∀ J : Ideal A, J.IsMaximal → a ∉ J ∨ ∃ i,y i ∉ J) :
    ∃ P : MvPolynomial (Fin r) ℂ, P ≠ 0 ∧ ∀ u, eval u P ≠ 0 → IsUnit (a - ∑ i,u i • y i) := by
  have : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  let S := {J : Ideal A | J.IsMaximal}
  have fin : S.Finite := by
    have eqn : S = Set.range (MaximalSpectrum.asIdeal : MaximalSpectrum A → Ideal A) := by
      ext J
      exact ⟨fun h => ⟨⟨J,h⟩,rfl⟩,fun ⟨p,h⟩ => h ▸ p.isMaximal⟩
    rw [eqn]
    exact Set.finite_range _
  obtain ⟨P,nz,good⟩ := pencilOutside S fin a y live
  refine ⟨P,nz,fun u hu => ?_⟩
  by_contra n
  obtain ⟨J,hJ,mem⟩ := exists_max_ideal_of_mem_nonunits (α := A) (a := a - ∑ i,u i • y i) n
  exact good u hu J hJ mem

end
end SquareFreeQuintic
