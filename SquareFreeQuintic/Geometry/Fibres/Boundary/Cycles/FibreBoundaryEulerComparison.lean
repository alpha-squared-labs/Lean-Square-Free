/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulCut
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySupportChartWeights
public import SquareFreeQuintic.Geometry.Cones.Sections.ConePairParameterPowers
import all SquareFreeQuintic.Geometry.Cones.Sections.ConePairParameterPowers
import Mathlib.Tactic

/-! The four localized subquotients in the signed cone coefficient as Koszul homology lengths. -/

@[expose] public section
namespace SquareFreeQuintic
open LinearMap Submodule
noncomputable section
variable {R : Type} [CommRing R]

private theorem scalarKernel (I : Ideal R) (x : R) :
    (Algebra.lsmul R R (R ⧸ I) x).ker=Submodule.map I.mkQ (I.colon {x}) := by
  ext y
  obtain ⟨a,rfl⟩ := I.mkQ_surjective y
  change I.mkQ (x*a)=0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro mem
    exact ⟨a,Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul,mul_comm a x] using mem),rfl⟩
  · rintro ⟨b,hb,eqn⟩
    have diff := (Submodule.Quotient.eq I).mp eqn
    have h : x*b∈I := by simpa only [smul_eq_mul,mul_comm b x] using Submodule.mem_colon_singleton.mp hb
    simpa [mul_sub] using I.sub_mem h (I.mul_mem_left x diff)

private theorem scalarQuotient (I : Ideal R) (x : R) :
    let J := I⊔Ideal.span {x}
    let π := Submodule.factor (show I≤J from le_sup_left)
    π.ker=(Algebra.lsmul R R (R ⧸ I) x).range := by
  intro J π
  ext y
  obtain ⟨a,rfl⟩ := I.mkQ_surjective y
  change J.mkQ a=0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro mem
    obtain ⟨b,hb,c,hc,eqn⟩ := Submodule.mem_sup.mp mem
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hc
    refine ⟨I.mkQ t,(Submodule.Quotient.eq I).mpr ?_⟩
    change x*t-a∈I
    rw [←eqn]; simpa using I.neg_mem hb
  · rintro ⟨t,eqn⟩
    obtain ⟨b,rfl⟩ := I.mkQ_surjective t
    have diff : x*b-a∈I := (Submodule.Quotient.eq I).mp eqn
    have inside : x*b∈J := Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b,rfl⟩)
    simpa using J.sub_mem inside (Ideal.mem_sup_left diff)

private theorem scalarCokernel (I : Ideal R) (x : R) :
    Module.length R ((R ⧸ I) ⧸ (Algebra.lsmul R R (R ⧸ I) x).range)=
      Module.length R (R ⧸ (I⊔Ideal.span {x})) := by
  let h : I≤I⊔Ideal.span {x} := le_sup_left
  have eqn := ((Submodule.factor h).quotKerEquivOfSurjective (Submodule.factor_surjective h)).length_eq
  rwa [scalarQuotient I x] at eqn

private theorem pairIdealLengths (J : Ideal R) (g f : R) :
    let M := J⊔Ideal.span {g}
    let C := J.colon {g}
    let H := fibreBoundaryPairHomology (R ⧸ J) g f
    H 0=Module.length R (R ⧸ (M⊔Ideal.span {f})) ∧
    H 1=Module.length R (Submodule.map (J⊔Ideal.span {f}*C).mkQ C)+
      Module.length R (Submodule.map M.mkQ (M.colon {f})) ∧
    H 2=Module.length R (Submodule.map J.mkQ ((J.colon {f})⊓C)) := by
  intro M C H
  let leJM : J≤M := le_sup_left
  obtain ⟨h₀,h₁,h₂⟩ := fibreBoundaryPairHomologyLengths g f (Submodule.factor leJM)
    (Submodule.factor_surjective leJM) (scalarQuotient J g)
  rw [scalarKernel J g,scalarKernel M f] at h₁
  rw [scalarKernel J g] at h₂
  have sub := subquotientScalarLengths J C f
  exact ⟨h₀.trans (scalarCokernel M f),h₁.trans (congrArg₂ (·+·) sub.2 rfl),h₂.trans sub.1⟩

private theorem localColon (I : Ideal R) (x : R) (p : PrimeSpectrum R) :
    let S := Localization.AtPrime p.asIdeal
    let ρ := algebraMap R S
    (I.colon {x}).map ρ=(I.map ρ).colon {ρ x} := by
  intro S ρ
  rw [←Ideal.colon_span,IsLocalization.map_colon p.asIdeal.primeCompl S I _ (Submodule.fg_span_singleton x),
    Ideal.map_span,Set.image_singleton,Ideal.colon_span]

/-- At a localization the two-row homology counts precisely the four terms
in the signed coefficient, even when one of the last rows is a zero divisor. -/
theorem fibreBoundaryLocalPairLengths (J : Ideal R) (g f : R) (p : PrimeSpectrum R) :
    let S := Localization.AtPrime p.asIdeal
    let ρ := algebraMap R S
    let M := J⊔Ideal.span {g}
    let C := J.colon {g}
    let H := fibreBoundaryPairHomology (S ⧸ J.map ρ) (ρ g) (ρ f)
    H 0=coneLocalQuotientLength (M⊔Ideal.span {f}) p ∧
    H 1=coneLocalSubquotientLength (J⊔Ideal.span {f}*C) C p + coneLocalSubquotientLength M (M.colon {f}) p ∧
    H 2=coneLocalSubquotientLength J ((J.colon {f})⊓C) p := by
  intro S ρ M C H
  have lens := pairIdealLengths (J.map ρ) (ρ g) (ρ f)
  let L (A : Ideal S) := Module.length S (S ⧸ A)
  let U (A B : Ideal S) := Module.length S (Submodule.map A.mkQ B)
  change H 0=L ((M⊔Ideal.span {f}).map ρ) ∧
    H 1=U ((J⊔Ideal.span {f}*C).map ρ) (C.map ρ)+U (M.map ρ) ((M.colon {f}).map ρ) ∧
    H 2=U (J.map ρ) (((J.colon {f})⊓C).map ρ)
  have mapM : M.map ρ=J.map ρ⊔Ideal.span {ρ g} := by
    rw [show M=J⊔Ideal.span {g} from rfl,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  have mapC : C.map ρ=(J.map ρ).colon {ρ g} := localColon J g p
  have mapN : (M⊔Ideal.span {f}).map ρ=M.map ρ⊔Ideal.span {ρ f} := by
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  have mapT : (J⊔Ideal.span {f}*C).map ρ=J.map ρ⊔Ideal.span {ρ f}*C.map ρ := by
    rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_span,Set.image_singleton]
  rw [IsLocalization.map_inf p.asIdeal.primeCompl S,localColon J f p,localColon M f p,mapN,mapT,mapM,mapC]
  exact lens

/-- For a regular first row, the signed cone coefficient equals the local
three-generator Koszul Euler characteristic whenever the two middle lengths are finite. -/
theorem fibreBoundaryLocalEulerComparison (I : Ideal R) (x g f : R) (p : PrimeSpectrum R)
    (regular : I.colon {x}=I) :
    let J := I⊔Ideal.span {x}
    let M := J⊔Ideal.span {g}
    let C := J.colon {g}
    coneLocalSubquotientLength M (M.colon {f}) p≠⊤ →
    coneLocalSubquotientLength (J⊔Ideal.span {f}*C) C p≠⊤ →
    conePairLocalEuler J g f p = fibreBoundaryLocalKoszulEuler I ![x,g,f] p := by
  intro J M C finK finB
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  let B := I.map ρ
  let T := S ⧸ B
  let q := Ideal.Quotient.mk B
  let v : Fin 3 → T := ![q (ρ x),q (ρ g),q (ρ f)]
  let H := fibreBoundaryKoszulHomologyLength (Fintype.linearCombination T v)
  have localized : B.colon {ρ x}=B := (localColon I x p).symm.trans (congrArg (Ideal.map ρ) regular)
  have regular' : IsSMulRegular T (ρ x) := by
    apply (LinearMap.ker_eq_bot (f := Algebra.lsmul S S T (ρ x))).mp
    rw [scalarKernel B,localized,eq_bot_iff]
    rintro _ ⟨a,ha,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero B).mpr ha
  have row : J.map ρ=B⊔Ideal.span {ρ x} := by rw [show J=I⊔Ideal.span {x} from rfl,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  let π := Submodule.factor (show B≤B⊔Ideal.span {ρ x} from le_sup_left)
  obtain ⟨e₀,e₁,e₂,e₃⟩ := fibreBoundaryRegularKoszulDescent (ρ x) (ρ g) (ρ f) π (Submodule.factor_surjective _) regular' (scalarQuotient B _)
  obtain ⟨h₀,h₁,h₂⟩ := fibreBoundaryLocalPairLengths J g f p
  rw [row] at h₀ h₁ h₂
  have lengths (i : Fin 4) : H i=fibreBoundaryTripleHomology T (ρ x) (ρ g) (ρ f) i :=
    (fibreBoundaryKoszulCoordinateLengths v i).trans (fibreBoundaryQuotientKoszulLengths B (ρ x) (ρ g) (ρ f) i)
  have vec : (fun i => q (ρ (![x,g,f] i)))=v := by funext i; fin_cases i <;> rfl
  dsimp only [fibreBoundaryLocalKoszulEuler]
  rw [show (fun i => Ideal.Quotient.mk (I.map ρ) (ρ (![x,g,f] i)))=v from vec]
  change conePairLocalEuler J g f p=(H 0).toNat-(↑(H 1).toNat:ℤ)+(H 2).toNat-(H 3).toNat
  have z₀ : H 0=_ := (lengths 0).trans (e₀.trans h₀)
  have z₁ : H 1=_ := (lengths 1).trans (e₁.trans h₁)
  have z₂ : H 2=_ := (lengths 2).trans (e₂.trans h₂)
  have z₃ : H 3=0 := (lengths 3).trans e₃
  rw [z₀,z₁,z₂,z₃,ENat.toNat_add finB finK]
  simp only [conePairLocalEuler,ENat.toNat_zero,Nat.cast_zero,sub_zero,Nat.cast_add,M,C]
  ring

end
end SquareFreeQuintic
