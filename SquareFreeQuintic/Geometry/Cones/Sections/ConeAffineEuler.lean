/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeAffineColon
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeAffineLengths
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration

/-! The signed generic coefficient of the cone computed entirely on the affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Dehomogenization preserves all four terms of the signed local Euler coefficient
for a homogeneous ideal and two bihomogeneous equations, over either base. -/
theorem coneAffineLocalEuler (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (Q : PrimeSpectrum (MvPolynomial (Fin 8) ℂ)) (J : Ideal (BiPoly 5))
    (hj : J.IsHomogeneous (coneDegreeSpace 5)) {a b c d : ℕ} {g f : BiPoly 5}
    (dg : bidegree g a b) (df : bidegree f c d) :
    let δ := (coneAffineDehom p q idx).toRingHom
    let P : PrimeSpectrum (BiPoly 5) := ⟨coneAffineClosure p q idx Q.asIdeal,coneAffineClosurePrime p q idx Q.asIdeal⟩
    conePairLocalEuler J g f P=conePairLocalEuler (J.map δ) (δ g) (δ f) Q := by
  intro δ P
  let M := J⊔Ideal.span {g}
  let C := J.colon {g}
  let T := J⊔Ideal.span {f}*C
  let E := (J.colon {f})⊓C
  have hg := (bidegree_iff_coneWeight g).mp dg
  have hf := (bidegree_iff_coneWeight f).mp df
  have spanHom {t : BiPoly 5} {u : ℤ × ℤ} (ht : t∈coneDegreeSpace 5 u) : (Ideal.span {t}).IsHomogeneous (coneDegreeSpace 5) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨u,ht⟩)
  have hm : M.IsHomogeneous (coneDegreeSpace 5) := hj.sup (spanHom hg)
  have hc : C.IsHomogeneous (coneDegreeSpace 5) := colonHomogeneous hj hg
  have first := coneAffineQuotientLength p q idx Q (M⊔Ideal.span {f}) (hm.sup (spanHom hf))
  have second := coneAffineSubquotientLength p q idx Q M (M.colon {f}) hm (colonHomogeneous hm hf)
  have third := coneAffineSubquotientLength p q idx Q T C (hj.sup ((spanHom hf).mul hc)) hc
  have last := coneAffineSubquotientLength p q idx Q J E hj ((colonHomogeneous hj hf).inf hc)
  change ((coneLocalQuotientLength (M⊔Ideal.span {f}) P).toNat : ℤ)-
    (coneLocalSubquotientLength M (M.colon {f}) P).toNat-(coneLocalSubquotientLength T C P).toNat+
    (coneLocalSubquotientLength J E P).toNat=_
  rw [first,second,third,last]
  simp only [E,coneAffineIdealInf p q idx _ _ (colonHomogeneous hj hf) hc,T,C,
    coneAffineIdealColon p q idx M hm df,coneAffineIdealColon p q idx J hj dg,coneAffineIdealColon p q idx J hj df,
    M,Ideal.map_mul,Ideal.map_sup,Ideal.map_span,Set.image_singleton,conePairLocalEuler,δ]

end
end SquareFreeQuintic
