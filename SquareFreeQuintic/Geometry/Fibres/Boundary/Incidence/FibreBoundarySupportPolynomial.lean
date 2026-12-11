/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryQuotientChart
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryChartParameters
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySupportWeights
public import Mathlib.RingTheory.MvPolynomial.Localization
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySupportChartWeights
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic

/-! The actual boundary stalk after localizing the coefficient ring at the base stratum. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem stalkLength {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (Q : PrimeSpectrum B) (J : Ideal A) :
    coneLocalQuotientLength J (PrimeSpectrum.comap (algebraMap A B) Q) =
      coneLocalQuotientLength (J.map (algebraMap A B)) Q := by
  let P := Q.asIdeal.comap (algebraMap A B)
  let T := Localization.AtPrime Q.asIdeal
  let S := Localization.AtPrime P
  let _ : IsLocalization.AtPrime T P := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T Q.asIdeal
  let E := IsLocalization.algEquiv P.primeCompl S T
  have square : E.toRingHom.comp (algebraMap A S)=(algebraMap B T).comp (algebraMap A B) :=
    RingHom.ext fun a => (E.commutes a).trans (IsScalarTower.algebraMap_apply A B T a)
  have image : (J.map (algebraMap A S)).map E.toRingHom=(J.map (algebraMap A B)).map (algebraMap B T) := by
    rw [Ideal.map_map,Ideal.map_map,square]
  change Module.length S (S ⧸ J.map (algebraMap A S))=Module.length T (T ⧸ (J.map _).map _)
  rw [Module.length_quotient,Module.length_quotient,←image,←Ideal.coheight_comap_of_surjective E.toRingHom E.surjective,
    Ideal.comap_map_of_surjective E.toRingHom E.surjective,←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot E.toRingHom).mp E.injective,sup_bot_eq]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- Splitting off one supported opposite variable produces exactly the local
extension used in the monic multiplicity calculation. This holds for every
ideal, so the same comparison can be iterated at the generic point of a line. -/
theorem fibreBoundarySupportVariableStalk {A : Type} [CommRing A] (p : PrimeSpectrum A) :
    let L := Localization.AtPrime p.asIdeal
    let T := fibreBoundarySupportLocalRing L
    let g := Polynomial.mapRingHom (algebraMap A L)
    let j := (algebraMap (Polynomial L) T).comp g
    ∃ P : PrimeSpectrum (Polynomial A), P.asIdeal=p.asIdeal.map Polynomial.C ⊔ Ideal.span {Polynomial.X} ∧
      ∀ J : Ideal (Polynomial A),coneLocalQuotientLength J P=Module.length T (T ⧸ J.map j) := by
  intro L T g j
  let z : PrimeSpectrum (Polynomial L) := ⟨fibreBoundarySupportCentre L,inferInstance⟩
  let P := PrimeSpectrum.comap g z
  let c := (Polynomial.constantCoeff : Polynomial A →+* A)
  have contraction : P.asIdeal=p.asIdeal.comap c := by
    ext a
    change residue L (Polynomial.constantCoeff (Polynomial.map (algebraMap A L) a))=0 ↔ c a∈p.asIdeal
    rw [Polynomial.constantCoeff_apply,Polynomial.coeff_map]
    exact (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff L p.asIdeal (a.coeff 0))
  have onto : Function.Surjective c := fun a => ⟨Polynomial.C a,by simp [c]⟩
  have retract : c.comp Polynomial.C=RingHom.id A := RingHom.ext fun a => by simp [c]
  have base : (p.asIdeal.map Polynomial.C).map c=p.asIdeal := by rw [Ideal.map_map,retract,Ideal.map_id]
  refine ⟨P,?_,fun J => ?_⟩
  · calc
      P.asIdeal = ((p.asIdeal.map Polynomial.C).map c).comap c := by rw [base,contraction]
      _ = _ := by rw [Ideal.comap_map_of_surjective c onto,←RingHom.ker_eq_comap_bot,show RingHom.ker c=_ from Polynomial.ker_constantCoeff]
  · let M := p.asIdeal.primeCompl.map (Polynomial.C : A →+* Polynomial A)
    have h := stalkLength M z J
    change coneLocalQuotientLength J P=Module.length T (T ⧸ (J.map g).map (algebraMap (Polynomial L) T)) at h
    rwa [Ideal.map_map] at h

/-- Localizing the coefficients of an opposite polynomial chart at the base
stratum preserves all its stalk colengths. The new centre is the maximal
ideal of the base extended by exactly the supported opposite coordinates. -/
theorem fibreBoundaryPolynomialLocalLengths {A σ : Type} [CommRing A] (p : PrimeSpectrum A)
    (s : Set σ) (Q : PrimeSpectrum (MvPolynomial σ A))
    (centre : Q.asIdeal=p.asIdeal.map C ⊔ Ideal.span (X '' s)) :
    let L := Localization.AtPrime p.asIdeal
    let f := MvPolynomial.map (σ := σ) (algebraMap A L)
    ∃ q : PrimeSpectrum (MvPolynomial σ L), q.asIdeal=(maximalIdeal L).map C ⊔ Ideal.span (X '' s) ∧
      ∀ J : Ideal (MvPolynomial σ A),coneLocalQuotientLength J Q=coneLocalQuotientLength (J.map f) q := by
  intro L f
  let V := MvPolynomial σ A
  let W := MvPolynomial σ L
  let M := p.asIdeal.primeCompl.map (C : A →+* V)
  have eval : Q.asIdeal ≤ p.asIdeal.comap constantCoeff := by
    rw [centre]
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro a ha
      simpa using ha
    · rintro _ ⟨j,_,rfl⟩
      simp
  have dis : Disjoint (M : Set V) (Q.asIdeal : Set V) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ h
    exact ha (by simpa [Ideal.mem_comap] using eval h)
  let g := algebraMap V W
  have hg : g=f := rfl
  let q : PrimeSpectrum W := ⟨Q.asIdeal.map g,IsLocalization.isPrime_of_isPrime_disjoint M W _ Q.isPrime dis⟩
  have back : PrimeSpectrum.comap g q=Q := PrimeSpectrum.ext
    (IsLocalization.under_map_of_isPrime_disjoint M W Q.isPrime dis)
  have cf : f.comp C=(C : L →+* W).comp (algebraMap A L) := RingHom.ext fun _ => map_C ..
  refine ⟨q,?_,fun J => back ▸ stalkLength M q J⟩
  change Q.asIdeal.map f=_
  rw [centre,Ideal.map_sup,Ideal.map_map,cf,←Ideal.map_map,IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal L,
    Ideal.map_span,Set.image_image]
  simp [f]

set_option backward.isDefEq.respectTransparency.types false in
/-- The full incidence ideal on the polynomial chart over the local base.
The base pivot and the opposite pivot are both set to one. -/
def fibreBoundarySupportPolynomialIdeal {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (θ : Fin 5 → ℂ) (p q : Fin 5) (s : Set (Fin 4))
    (contains : fibreBoundaryContainsAt x p s) (d : ℕ) :
    Ideal (MvPolynomial (Fin 4) (fibreBoundaryBaseLocalRing x p s contains)) := by
  classical
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal
  let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
  exact fibreBoundaryIncidenceAt (T := MvPolynomial (Fin 4) L) θ (p.insertNth 1 (fun i => C (algebraMap (MvPolynomial (Fin 4) ℂ ⧸ I) L (Ideal.Quotient.mk I (X i))))) (q.insertNth 1 X) d

set_option backward.isDefEq.respectTransparency.types false in
/-- At the generic point of a contained coordinate product, all power
colengths of the original incidence ideal agree with the corresponding
colengths over the localized base, with the support prime specified explicitly. -/
theorem fibreBoundarySupportPolynomialPowers {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (θ : Fin 5 → ℂ) (d : ℕ) (S : Finset (Fin 5))
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (hp : p∈S) (hq : q∉S)
    (contains : fibreBoundaryContainsAt x p {i : Fin 4 | p.succAbove i∉S}) :
    let s := {i : Fin 4 | p.succAbove i∉S}
    let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal
    letI : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
    let B := (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map (rename (idx ∘ Sum.inl)).toRingHom
    let F := fibreBoundaryIncidenceAt θ (fibreBoundaryAffineBlock p (idx ∘ Sum.inl)) (fibreBoundaryAffineBlock q (idx ∘ Sum.inr)) d
    let P : PrimeSpectrum (MvPolynomial (Fin 8) ℂ) := ⟨fibreBoundaryCoordinateProductPrime S p q idx,span_X_image_isPrime _⟩
    ∃ Q : PrimeSpectrum (MvPolynomial (Fin 4) L), Q.asIdeal=(maximalIdeal L).map C ⊔ Ideal.span (X '' {i : Fin 4 | q.succAbove i∈S}) ∧
      ∀ n : ℕ,coneLocalQuotientLength (B⊔F^n) P=coneLocalQuotientLength (R := MvPolynomial (Fin 4) L) (fibreBoundarySupportPolynomialIdeal x θ p q s contains d ^ n) Q := by
  intro s L B F P
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let A := MvPolynomial (Fin 4) ℂ ⧸ I
  let _ : CommRing A := inferInstanceAs (CommRing (MvPolynomial (Fin 4) ℂ ⧸ I))
  let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
  let _ : P.asIdeal.IsPrime := P.isPrime
  let z := fibreBoundaryBaseStratumPoint x p s contains
  let π := fibreBoundaryQuotientChart x p idx
  obtain ⟨sur,ker,left,right⟩ := fibreBoundaryQuotientChartPresentation x p q idx
  have leP : RingHom.ker π.toRingHom≤P.asIdeal := ker ▸ le_trans (le_sup_left (b := F))
    (fibreBoundaryCoordinateProductOccurs x θ p q idx S hp hq contains d).2.2
  let Q₀ : PrimeSpectrum (MvPolynomial (Fin 4) A) := ⟨P.asIdeal.map π.toRingHom,Ideal.map_isPrime_of_surjective sur leP⟩
  have back : PrimeSpectrum.comap π.toRingHom Q₀=P := PrimeSpectrum.ext (by
    change (P.asIdeal.map π.toRingHom).comap π.toRingHom=P.asIdeal
    rw [Ideal.comap_map_of_surjective π.toRingHom sur,←RingHom.ker_eq_comap_bot,sup_of_le_left leP])
  obtain ⟨Q,centre,lengths⟩ := fibreBoundaryPolynomialLocalLengths z {i : Fin 4 | q.succAbove i∈S} Q₀
    (fibreBoundaryQuotientChartPrime x S p q idx contains)
  let g := MvPolynomial.mapAlgHom (σ := Fin 4) (IsScalarTower.toAlgHom ℂ A L)
  have coords : g ∘ p.insertNth 1 (fun i => C (Ideal.Quotient.mk I (X i))) =
      p.insertNth 1 (fun i => C (algebraMap A L (Ideal.Quotient.mk I (X i)))) := by
    funext i
    cases i using Fin.succAboveCases p with
    | x => simp
    | p j =>
      simp [g]
      rfl
  have opp : g ∘ q.insertNth 1 X=q.insertNth 1 X := by
    funext i
    cases i using Fin.succAboveCases q with
    | x => simp
    | p j => simp [g]
  have image : (F.map π.toRingHom).map g.toRingHom=fibreBoundarySupportPolynomialIdeal x θ p q s contains d := by
    dsimp only [F]
    rw [fibreBoundaryIncidenceAtMap π θ _ _ d,left,right,fibreBoundaryIncidenceAtMap g θ _ _ d,coords,opp]
    rfl
  refine ⟨Q,centre,fun n => ?_⟩
  have quot := fibreBoundaryQuotientLocalLength (A := MvPolynomial (Fin 8) ℂ) (B := MvPolynomial (Fin 4) A) π.toRingHom sur Q₀ (F^n)
  rw [back,ker,Ideal.map_pow] at quot
  refine quot.trans ((lengths _).trans ?_)
  change coneLocalQuotientLength (((F.map π.toRingHom)^n).map g.toRingHom) Q=_
  rw [Ideal.map_pow,image]

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency.types false in
/-- For either surface projection, the signed component coefficient divided by
six is the cubic colength limit on the polynomial chart over the actual base
local ring. The prime specifies which opposite coordinates are supported. -/
theorem fibreBoundarySupportPolynomialLimit {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (size : S.card=1 ∨ S.card=2)
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (hp : p∈S) (hq : q∉S)
    (contains : fibreBoundaryContainsAt x p {i : Fin 4 | p.succAbove i∉S}) :
    let s := {i : Fin 4 | p.succAbove i∉S}
    let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal
    letI : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
    let G := fibreBoundarySupportPolynomialIdeal x D.θ p q s contains d
    ∃ Q : PrimeSpectrum (MvPolynomial (Fin 4) L), Q.asIdeal=(maximalIdeal L).map C ⊔ Ideal.span (X '' {i : Fin 4 | q.succAbove i∈S}) ∧
      (∀ n : ℕ,coneLocalQuotientLength (R := MvPolynomial (Fin 4) L) (G^n) Q≠⊤) ∧
      Tendsto (fun n : ℕ => ((coneLocalQuotientLength (R := MvPolynomial (Fin 4) L) (G^n) Q).toNat:ℝ)/(n:ℝ)^3)
        atTop (𝓝 ((fibreBoundarySignedWeight x D.θ d h S:ℝ)/6)) := by
  classical
  intro s L G
  let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
  have mem : S∈fibreBoundaryConeSupports x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,p,hp,q,hq,contains⟩
  let I := fibreBoundaryProductCone x
  let f := fibreBoundaryConeRelation D.θ d h
  let v : Fin 3 → BiPoly 5 := ![f 2,f 3,f 4]
  let F := fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
  let δ := coneAffineDehom p q idx
  let B := (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map (rename (idx ∘ Sum.inl)).toRingHom
  let P : PrimeSpectrum (MvPolynomial (Fin 8) ℂ) := ⟨fibreBoundaryCoordinateProductPrime S p q idx,span_X_image_isPrime _⟩
  have rel : F=Ideal.span (Set.range v) := threeRowSpan D.θ (D.distinct.ne (by decide)) d h (side.imp And.right And.right)
  have image : Ideal.span (Set.range (δ ∘ v))=
      fibreBoundaryIncidenceAt D.θ (fibreBoundaryAffineBlock p (idx ∘ Sum.inl)) (fibreBoundaryAffineBlock q (idx ∘ Sum.inr)) d := by
    have mapRows : (Ideal.span (Set.range v)).map δ.toRingHom=Ideal.span (Set.range (δ ∘ v)) := by
      rw [Ideal.map_span,Set.range_comp]
      rfl
    rw [←mapRows,←rel]
    dsimp only [F]
    rw [fibreBoundaryIncidenceAtMap δ D.θ _ _ d]
    simp [δ,coneAffineDehom,Function.comp_def]
  obtain ⟨Q,centre,lens⟩ := fibreBoundarySupportPolynomialPowers x D.θ d S p q idx hp hq contains
  obtain ⟨old,eqEuler⟩ := fibreBoundarySupportChartKoszul D x d h e side surface S p q idx hp hq contains
  have lengths (n : ℕ) : coneLocalQuotientLength (I⊔F^n) (fibreBoundarySupportPoint S)=coneLocalQuotientLength (R := MvPolynomial (Fin 4) L) (G^n) Q := by
    rw [rel,old n]
    change coneLocalQuotientLength (B⊔(Ideal.span (Set.range (δ ∘ v)))^n) P=_
    rw [image]
    exact lens n
  have eqn := fibreBoundaryCoordinateChartEuler D x d h e side surface S p q idx hp hq contains
  have weight : fibreBoundarySignedWeight x D.θ d h S=fibreBoundaryLocalKoszulEuler I v (fibreBoundarySupportPoint S) := by
    rw [fibreBoundarySignedWeight,ite_eq_left mem]
    exact eqn.trans eqEuler.symm
  obtain ⟨fin,limit⟩ := fibreBoundaryCoordinateKoszulPowers D x d h e side surface S mem
  refine ⟨Q,centre,fun n => lengths n ▸ fin n,?_⟩
  rw [weight]
  exact limit.congr' (Eventually.of_forall fun n => by rw [lengths n])

end
end SquareFreeQuintic
