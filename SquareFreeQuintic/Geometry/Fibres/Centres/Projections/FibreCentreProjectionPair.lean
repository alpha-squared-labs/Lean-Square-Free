/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreCommonSectionCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreFreeProjection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreFreeProjection
import Mathlib.Tactic

/-! Regularity and freeness for an arbitrary pair of affine intercepts. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial RingTheory.Sequence
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ

private theorem colonImage {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (onto : Function.Surjective f)
    (x : R) (reg : (RingHom.ker f).colon {x}=RingHom.ker f) : f x∈nonZeroDivisors S := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro t ht
  obtain ⟨a,rfl⟩ := onto t
  have m : a∈(RingHom.ker f).colon {x} := Submodule.mem_colon_singleton.mpr (by
    change f (a*x)=0; simpa only [map_mul,mul_comm] using ht)
  rwa [reg] at m

/-- A regular pair defined by colon ideals in any quotient presentation
is a weakly regular pair on the actual affine coordinate algebra. -/
theorem fibreCentreProjectionWeakPair {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (onto : Function.Surjective f) (x y : R) (reg : fibreCentreCutsRegular (RingHom.ker f) [x,y]) :
    IsWeaklyRegular S [f x,f y] := by
  let K := Ideal.span {f x}
  let g := (Ideal.Quotient.mk K).comp f
  have ker : RingHom.ker g=RingHom.ker f⊔Ideal.span {x} := by
    rw [show RingHom.ker g=(RingHom.ker (Ideal.Quotient.mk K)).comap f from (RingHom.comap_ker _ _).symm,Ideal.mk_ker]
    change (Ideal.span {f x}).comap f=_
    rw [←Set.image_singleton,←Ideal.map_span,Ideal.comap_map_of_surjective f onto,sup_comm,←RingHom.ker_eq_comap_bot]
  exact weakPair _ _ (colonImage f onto x reg.1) (colonImage g (Ideal.Quotient.mk_surjective.comp onto) y (ker ▸ reg.2.1))

/-- A finite affine family over two intercepts is free near their common
zero when their images in the original algebra are a weakly regular pair. -/
theorem fibreCentreProjectionPairFree {S : Type} [CommRing S] [Algebra A₂ S] [Module.Finite A₂ S]
    (reg : IsWeaklyRegular S [algebraMap A₂ S (X 1),algebraMap A₂ S (X 0)]) : fibreCentreFreeInterceptChart S := by
  apply freeNear
  apply (isWeaklyRegular_map_algebraMap_iff S S _).mp
  exact reg

/-- Transport a regular pair through a surjection with the dehomogenizing
equation in its kernel. This retains its original order. -/
theorem fibreCentreRegularPairMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (onto : Function.Surjective f) (I : Ideal R) (x y : R)
    (reg : fibreCentreCutsRegular (I⊔RingHom.ker f) [x,y]) :
    IsWeaklyRegular (S ⧸ I.map f) [Ideal.Quotient.mk (I.map f) (f x),Ideal.Quotient.mk (I.map f) (f y)] := by
  let J := I.map f
  let g := (Ideal.Quotient.mk J).comp f
  have ker : RingHom.ker g=I⊔RingHom.ker f := by
    rw [show RingHom.ker g=(RingHom.ker (Ideal.Quotient.mk J)).comap f from (RingHom.comap_ker _ _).symm,Ideal.mk_ker]
    exact Ideal.comap_map_of_surjective f onto I
  exact fibreCentreProjectionWeakPair g (Ideal.Quotient.mk_surjective.comp onto) x y (ker ▸ reg)

end
end SquareFreeQuintic
