/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryOpenRegular
import Mathlib.Tactic

/-! The signed weight of the original branch on the open part of the incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₈" => MvPolynomial (Fin 8) ℂ

private theorem regularPairEuler {R : Type*} [CommRing R] (J : Ideal R) (g f : R) (p : PrimeSpectrum R)
    (regG : (J.colon {g}).map (algebraMap R (Localization.AtPrime p.asIdeal))=J.map (algebraMap R (Localization.AtPrime p.asIdeal)))
    (regF : let M := J⊔Ideal.span {g}; (M.colon {f}).map (algebraMap R (Localization.AtPrime p.asIdeal))=
      M.map (algebraMap R (Localization.AtPrime p.asIdeal))) :
    conePairLocalEuler J g f p=(coneLocalQuotientLength ((J⊔Ideal.span {g})⊔Ideal.span {f}) p).toNat := by
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  have zero (A B : Ideal R) (sub : B.map ρ≤A.map ρ) : coneLocalSubquotientLength A B p=0 := by
    change Module.length S (Submodule.map (A.map ρ).mkQ (B.map ρ))=0
    have eqn : Submodule.map (A.map ρ).mkQ (B.map ρ)=⊥ :=
      bot_unique ((Submodule.map_mono (f := (A.map ρ).mkQ) sub).trans_eq (Submodule.mkQ_map_self _))
    rw [eqn]; exact Module.length_eq_zero
  let M := J⊔Ideal.span {g}
  let C := J.colon {g}
  have gzero : C.map ρ=J.map ρ := regG
  have z₁ := zero M (M.colon {f}) regF.le
  have z₂ := zero (J⊔Ideal.span {f}*C) C (gzero.le.trans (Ideal.map_mono le_sup_left))
  have z₃ := zero J ((J.colon {f})⊓C) ((Ideal.map_mono inf_le_right).trans gzero.le)
  simp only [conePairLocalEuler,show J⊔Ideal.span {g}=M from rfl,show J.colon {g}=C from rfl,z₁,z₂,z₃,
    ENat.toNat_zero,Nat.cast_zero,sub_zero,add_zero]

/-- In the zeroth opposite chart a nonvanishing third and fourth base coordinate
makes all three signed corrections vanish, even for a singular base. -/
theorem fibreBoundaryOpenEuler (p : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (θ : Fin 5 → ℂ)
    (d h : ℕ) (pos : 0<h) (B : Ideal (MvPolynomial (Fin 4) ℂ)) (P : PrimeSpectrum A₈)
    (live : ∀ i∈({3,4} : Set (Fin 5)), fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i∉P.asIdeal) :
    let f (i : Fin 5) := coneAffineDehom p 0 idx (fibreBoundaryConeRelation θ d h i)
    let J := B.map (rename (idx ∘ Sum.inl)).toRingHom ⊔ Ideal.span {f 2}
    let M := J⊔Ideal.span {f 3}
    conePairLocalEuler J (f 3) (f 4) P=(coneLocalQuotientLength (M⊔Ideal.span {f 4}) P).toNat := by
  intro f J M
  apply regularPairEuler
  · simpa only [Set.image_singleton,show (2:Fin 4).succ=(3:Fin 5) from rfl,J,f] using fibreBoundaryOpenRowColon p idx θ d h pos B (2:Fin 4)
      (by decide) {2} (by decide) P (live 3 (by simp))
  · simpa only [Set.image_insert_eq,Set.image_singleton,Ideal.span_insert,sup_assoc,show (3:Fin 4).succ=(4:Fin 5) from rfl,J,M,f]
      using fibreBoundaryOpenRowColon p idx θ d h pos B (3:Fin 4) (by decide) {2,3} (by decide) P (live 4 (by simp))

/-- The signed coefficient at the original branch is one in both orientations,
including the projection with square roots in its generic fibre. -/
theorem fibreBoundaryInteriorEuler {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x z : Fin 5 → K) (d h : ℕ) (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) :
    let f := fibreBoundaryConeRelation D.θ d h
    let J := fibreBoundaryProductCone x⊔Ideal.span {f 2}
    let P : PrimeSpectrum (BiPoly 5) := ⟨RingHom.ker (coneScaleEval x z),RingHom.ker_isPrime _⟩
    conePairLocalEuler J (f 3) (f 4) P=1 := by
  intro f J P
  let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let δ := (coneAffineDehom 0 0 idx).toRingHom
  let B := RingHom.ker (fibreBoundaryBaseEvaluation x 0).toRingHom
  let base := B.map (rename (idx ∘ Sum.inl)).toRingHom
  let E := fibreBoundaryBranchAffineEvaluation x z idx
  let Q : PrimeSpectrum A₈ := ⟨RingHom.ker E.toRingHom,RingHom.ker_isPrime _⟩
  have spec : x 0=1 ∧ z 0=1 := by
    rcases side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩; exact D.normalized; exact D.normalized.symm
  have units (i) : x i≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords i).1; exact (D.unitCoords i).2
  have pointX (i) : E (fibreBoundaryAffineBlock 0 (idx ∘ Sum.inl) i)=x i := by
    induction i using Fin.cases <;> simp [E,fibreBoundaryAffineBlock,fibreBoundaryBranchAffineEvaluation,spec.1]
  have pointZ (i) : E (fibreBoundaryAffineBlock 0 (idx ∘ Sum.inr) i)=z i := by
    induction i using Fin.cases <;> simp [E,fibreBoundaryAffineBlock,fibreBoundaryBranchAffineEvaluation,spec.2]
  let _ : Q.asIdeal.IsPrime := Q.isPrime
  have eqP : (⟨coneAffineClosure 0 0 idx Q.asIdeal,coneAffineClosurePrime 0 0 idx Q.asIdeal⟩ : PrimeSpectrum (BiPoly 5))=P :=
    PrimeSpectrum.ext (coneAffineScaledPoint x z 0 0 idx E 1 1 one_ne_zero one_ne_zero
      (fun i => by rw [pointX,one_mul]) (fun i => by rw [pointZ,one_mul]))
  have side' := side.imp (fun s => s.2.2) (fun s => s.2.2)
  have pos : 0<h := by rcases side' with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have chart := fibreBoundaryChartEuler x D.θ d h 0 0 idx (units 0) Q
  dsimp only at chart
  rw [eqP] at chart
  have corr := fibreBoundaryOpenEuler 0 idx D.θ d h pos B Q (fun i _ => by
    change E _≠0; rw [pointX]; exact units i)
  have image := fibreBoundaryIncidenceConeChart x 0 0 idx (units 0) D.θ d
  dsimp only at image
  rw [fibreBoundaryConeRelationIdeal D.θ (D.distinct.ne (by decide)) d h side'] at image
  simp only [Ideal.map_sup,Ideal.map_span,Set.image_singleton,fibreBoundaryProductConeChart x 0 0 idx (units 0)] at image
  have ideals : ((base⊔Ideal.span {δ (f 2)})⊔Ideal.span {δ (f 3)})⊔Ideal.span {δ (f 4)}=
      fibreBoundaryAffineIncidenceIdeal x D.θ 0 0 d idx := by
    simpa only [sup_assoc] using image
  have length := (fibreBoundaryInteriorMultiplicity D x z d h idx side dim).2.2.2
  calc
    _ = _ := chart
    _ = _ := corr
    _ = 1 := by
      change ((coneLocalQuotientLength (((base⊔Ideal.span {δ (f 2)})⊔Ideal.span {δ (f 3)})⊔Ideal.span {δ (f 4)}) Q).toNat : ℤ)=1
      rw [ideals,show coneLocalQuotientLength _ Q=1 from length]
      rfl

end
end SquareFreeQuintic
