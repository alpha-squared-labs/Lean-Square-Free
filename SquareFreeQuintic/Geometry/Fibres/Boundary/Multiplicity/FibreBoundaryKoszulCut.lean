/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulCoordinates
import Mathlib.Tactic

/-! Homology of the parameter functional in the coordinates of the three incidence rows. -/

@[expose] public section
namespace SquareFreeQuintic
open LinearMap Submodule TauCeti
noncomputable section
variable {R : Type} [CommRing R]
variable {A B C A' B' C' : Type}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

private theorem homologyCongr (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C')
    (first : ∀ t,f' (a t)=b (f t)) (second : ∀ t,g' (b t)=c (g t)) :
    Module.length R (g.ker ⧸ f.range.comap g.ker.subtype) =
      Module.length R (g'.ker ⧸ f'.range.comap g'.ker.subtype) := by
  let cycles := (b.toLinearMap.comp g.ker.subtype).codRestrict g'.ker (fun z => by
    change g' (b z.val)=0
    rw [second,LinearMap.mem_ker.mp z.property,map_zero])
  have onto : Function.Surjective cycles := by
    rintro ⟨z,hz⟩
    obtain ⟨t,rfl⟩ := b.surjective z
    have ht : g t=0 := c.injective ((second t).symm.trans ((LinearMap.mem_ker.mp hz).trans (map_zero c).symm))
    exact ⟨⟨t,ht⟩,rfl⟩
  let L := f'.range.comap g'.ker.subtype
  let π := L.mkQ.comp cycles
  have kernel : π.ker=f.range.comap g.ker.subtype := by
    ext z
    change L.mkQ (cycles z)=0 ↔ z.val∈f.range
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change b z.val∈f'.range ↔ _
    constructor
    · rintro ⟨s,hs⟩
      obtain ⟨t,rfl⟩ := a.surjective s
      exact ⟨t,b.injective ((first t).symm.trans hs)⟩
    · rintro ⟨s,hs⟩
      exact ⟨a s,(first s).trans (congrArg b hs)⟩
  have eqn := (π.quotKerEquivOfSurjective (L.mkQ_surjective.comp onto)).length_eq
  rwa [kernel] at eqn

private theorem zeroOutgoing (f : A →ₗ[R] B) :
    let g : B →ₗ[R] B := 0
    Module.length R (g.ker ⧸ f.range.comap g.ker.subtype)=Module.length R (B ⧸ f.range) := by
  intro g
  let π := f.range.mkQ.comp g.ker.subtype
  have sur : Function.Surjective π := by
    intro z
    obtain ⟨t,rfl⟩ := f.range.mkQ_surjective z
    exact ⟨⟨t,rfl⟩,rfl⟩
  have ker : π.ker=f.range.comap g.ker.subtype := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  exact ((Submodule.quotEquivOfEq _ _ ker.symm).trans (π.quotKerEquivOfSurjective sur)).length_eq

/-- The four lengths of exterior Koszul homology agree degree by degree with
the explicit complex, including its unaugmented end terms. -/
theorem fibreBoundaryKoszulCoordinateLengths (v : Fin 3 → R) (i : Fin 4) :
    fibreBoundaryKoszulHomologyLength (Fintype.linearCombination R v) i =
      fibreBoundaryTripleHomology R (v 0) (v 1) (v 2) i := by
  let φ := Fintype.linearCombination R v
  let ds := fibreBoundaryTripleDifferentials R (v 0) (v 1) (v 2)
  obtain ⟨e₀,e₁,e₂,e₃,h₁,h₂,h₃⟩ := fibreBoundaryKoszulCoordinateEquivs R v
  let d := koszulDifferential φ
  have endZero : Subsingleton (⋀[R]^4 (Fin 3 → R)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 3)).span_eq 4 (by simp)
  fin_cases i
  · exact (homologyCongr ds.1 0 (d 0) 0 e₁ e₀ e₀ h₁ (fun _ => (map_zero e₀).symm)).symm.trans (zeroOutgoing ds.1)
  · exact (homologyCongr ds.2.1 ds.1 (d 1) (d 0) e₂ e₁ e₀ h₂ h₁).symm
  · exact (homologyCongr ds.2.2 ds.2.1 (d 2) (d 1) e₃ e₂ e₁ h₃ h₂).symm
  · let f : (⋀[R]^4 (Fin 3 → R)) →ₗ[R] R := 0
    have comm (t : ⋀[R]^4 (Fin 3 → R)) : d 3 t=e₃ (f t) := by
      rw [Subsingleton.elim t 0,map_zero,map_zero,map_zero]
    have eqn := (homologyCongr f ds.2.2 (d 3) (d 2) (LinearEquiv.refl R _) e₃ e₂ comm h₃).symm
    apply eqn.trans
    apply LinearEquiv.length_eq
    apply Submodule.quotEquivOfEqBot
    ext t
    change t.val∈f.range ↔ t=0
    simp [f]


/-- Restricting scalars along the quotient by the base ideal preserves the
lengths of this complex with the same three parameters. -/
theorem fibreBoundaryQuotientKoszulLengths (I : Ideal R) (x g f : R) (i : Fin 4) :
    let q := Ideal.Quotient.mk I
    fibreBoundaryTripleHomology (R ⧸ I) (q x) (q g) (q f) i =
      fibreBoundaryTripleHomology (R ⧸ I) x g f i := by
  intro q
  let T := R ⧸ I
  let d := fibreBoundaryTripleDifferentials T x g f
  let D := fibreBoundaryTripleDifferentials T (q x) (q g) (q f)
  have first : d.1=D.1.restrictScalars R := by
    apply LinearMap.ext
    intro z
    rfl
  have second : d.2.1=D.2.1.restrictScalars R := by
    apply LinearMap.ext
    intro z
    change ((-g) • z.2.1 - f • z.2.2,_,_) = ((-q g) * z.2.1 - q f * z.2.2,_,_)
    rw [←map_neg]; rfl
  have third : d.2.2=D.2.2.restrictScalars R := by
    apply LinearMap.ext
    intro z
    change (_,_,(-g) • z) = (_,_,(-q g) * z)
    rw [←map_neg]; rfl
  have len (V : Type) [AddCommGroup V] [Module T V] [Module R V]
      (compat : ∀ (r : R) (z : V),algebraMap R T r • z=r • z) :
      Module.length T V=Module.length R V := by
    let : IsScalarTower R T V := IsScalarTower.of_algebraMap_smul compat
    exact (Module.length_eq_of_surjective (S := R) (R := T) Ideal.Quotient.mk_surjective).symm
  fin_cases i
  · change Module.length T (T ⧸ D.1.range)=Module.length R (T ⧸ d.1.range)
    rw [first]; exact len _ (fun _ _ => rfl)
  · change Module.length T (D.1.ker ⧸ D.2.1.range.comap D.1.ker.subtype) =
      Module.length R (d.1.ker ⧸ d.2.1.range.comap d.1.ker.subtype)
    rw [first,second]; exact len _ (fun _ _ => rfl)
  · change Module.length T (D.2.1.ker ⧸ D.2.2.range.comap D.2.1.ker.subtype) =
      Module.length R (d.2.1.ker ⧸ d.2.2.range.comap d.2.1.ker.subtype)
    rw [second,third]; exact len _ (fun _ _ => rfl)
  · change Module.length T D.2.2.ker=Module.length R d.2.2.ker
    rw [third]; exact len _ (fun _ _ => rfl)

end
end SquareFreeQuintic
