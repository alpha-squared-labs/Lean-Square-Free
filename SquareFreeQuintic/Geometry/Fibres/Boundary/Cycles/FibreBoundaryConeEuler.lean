/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryIncidenceEuler
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportTransport
public import SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import Mathlib.Tactic

/-! The three incidence cuts on the actual base-product cone, with the zero-divisor terms. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The base-first cone of the projected image times the full opposite projective space. -/
def fibreBoundaryProductCone {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) : Ideal (BiPoly 5) :=
  RingHom.ker (coneScaleEval (C ∘ x) (fibreBoundaryCoordinateBlock K (Function.Embedding.refl _)))

/-- The shifted product is the indicated piece of this one homogeneous prime
quotient, including all shifts past the edge of the positive quadrant. -/
theorem fibreBoundaryProductConePieces {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) :
    (fibreBoundaryProductCone x).IsPrime ∧ (fibreBoundaryProductCone x).IsHomogeneous (coneDegreeSpace 5) ∧
    ∀ a b i j : ℕ, fibreBoundaryShiftedProduct x a b i j =
      conePieceDimension (fibreBoundaryProductCone x) ((a:ℤ)-i,(b:ℤ)-j) := by
  refine ⟨RingHom.ker_isPrime _,coneScaleKernelHomogeneous _ _,fun a b i j => ?_⟩
  unfold fibreBoundaryShiftedProduct
  split_ifs with inside
  · rw [←Nat.cast_sub inside.1,←Nat.cast_sub inside.2]
    exact (coneScaleKernelDimension _ _ _ _).symm
  · have neg : (a:ℤ)-i<0 ∨ (b:ℤ)-j<0 := by omega
    unfold conePieceDimension coneQuotientPiece
    rw [piece_negative (h := 5) (d := ((a:ℤ)-i,(b:ℤ)-j)) neg]
    have bot : (⊥ : Submodule ℂ (BiPoly 5)).map (Ideal.Quotient.mkₐ ℂ (fibreBoundaryProductCone x)).toLinearMap = ⊥ :=
      Submodule.map_bot _
    rw [bot,finrank_bot,Nat.cast_zero]

/-- Interpolation between pivots 0 and 1, in base-first coordinates for either projection. -/
def fibreBoundaryConeRelation (θ : Fin 5 → ℂ) (d h : ℕ) (i : Fin 5) : BiPoly 5 :=
  let v (k : Fin 5) : BiPoly 5 := X (.inl k)^d*X (.inr k)^h
  v i - C (1-incidenceWeight θ 0 1 i)*v 0 - C (incidenceWeight θ 0 1 i)*v 1

private theorem relationDegree (θ : Fin 5 → ℂ) (d h : ℕ) (i : Fin 5) :
    fibreBoundaryConeRelation θ d h i ∈ coneDegreeSpace 5 (d,h) := by
  let v (k : Fin 5) : BiPoly 5 := X (.inl k)^d*X (.inr k)^h
  have deg (k) : v k ∈ coneDegreeSpace 5 (d,h) := by
    simpa [v,coneBlockWeight,Prod.smul_mk] using
      (((isWeightedHomogeneous_X ℂ (coneBlockWeight (h := 5)) (.inl k)).pow d).mul
        ((isWeightedHomogeneous_X ℂ (coneBlockWeight (h := 5)) (.inr k)).pow h))
  have scale (c : ℂ) (k) : C c*v k ∈ coneDegreeSpace 5 (d,h) := by
    rw [← smul_eq_C_mul]
    exact (coneDegreeSpace 5 (d,h)).smul_mem c (deg k)
  exact ((coneDegreeSpace 5 (d,h)).sub_mem ((coneDegreeSpace 5 (d,h)).sub_mem (deg i) (scale _ 0)) (scale _ 1))

/-- The three equations used successively on the cone generate precisely the incidence
ideal evaluated in the two original coordinate blocks. -/
theorem fibreBoundaryConeRelationIdeal (θ : Fin 5 → ℂ) (distinct : θ 1≠θ 0) (d h : ℕ)
    (side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    fibreBoundaryIncidenceAt θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d =
      Ideal.span {fibreBoundaryConeRelation θ d h 2} ⊔ Ideal.span {fibreBoundaryConeRelation θ d h 3} ⊔
      Ideal.span {fibreBoundaryConeRelation θ d h 4} := by
  classical
  let e := aeval (R := ℂ) (if d=2 then Sum.elim (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i))
    else Sum.elim (fun i => X (.inr i)) (fun i => X (.inl i)))
  have val (i : Fin 5) : e (incidenceRelation θ 0 1 i)=fibreBoundaryConeRelation θ d h i := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [e,incidenceRelation,productCoordinate,fibreBoundaryConeRelation,mul_comm]
  change (ambientIdeal θ (Function.Embedding.refl _)).map e.toRingHom=_
  rw [ambientIdeal_pivots θ _ 0 1 distinct,partialIncidenceIdeal,Ideal.map_span,Set.image_image]
  have indices : ((univ.erase (0:Fin 5)).erase 1) = {2,3,4} := by decide
  rw [indices]
  simp [show θ ∘ (Function.Embedding.refl (Fin 5)) = θ from rfl,val,Ideal.span_insert,sup_assoc]

/-- Dimension in degree t of the kernel of multiplication by the class of f. -/
def coneAnnihilatorPiece {h : ℕ} (I : Ideal (BiPoly h)) (f : BiPoly h) (t : ℤ × ℤ) : ℝ :=
  Module.finrank ℂ (LinearMap.ker ((LinearMap.mulLeft ℂ (Ideal.Quotient.mk I f)).domRestrict (coneQuotientPiece I t)))

/-- The annihilator piece can be computed as the loss of rank on passing to
the colon quotient, without any regularity or homogeneity hypothesis on f. -/
theorem coneAnnihilatorPieceDimension {h : ℕ} (I : Ideal (BiPoly h)) (f : BiPoly h) (t : ℤ × ℤ) :
    coneAnnihilatorPiece I f t = conePieceDimension I t - conePieceDimension (I.colon {f}) t := by
  let J := I.colon {f}
  let q := Ideal.Quotient.mk I
  let φ := Ideal.Quotient.factorₐ ℂ (show I ≤ J from Ideal.le_colon)
  let g := φ.toLinearMap.domRestrict (coneQuotientPiece I t)
  have range_g : LinearMap.range g = coneQuotientPiece J t := by
    rw [LinearMap.range_domRestrict,coneQuotientPiece,← Submodule.map_comp]
    rfl
  have ker : LinearMap.ker ((LinearMap.mulLeft ℂ (q f)).domRestrict (coneQuotientPiece I t)) = g.ker := by
    ext z
    obtain ⟨r,_,er⟩ := z.property
    change q f*z.val=0 ↔ φ z.val=0
    rw [←show q r=z.val from er]
    change q f*q r=0 ↔ Ideal.Quotient.mk J r=0
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,Submodule.mem_colon_singleton,
      smul_eq_mul,mul_comm]
  have dims := LinearMap.finrank_range_add_finrank_ker g
  rw [range_g] at dims
  unfold coneAnnihilatorPiece conePieceDimension
  rw [ker]
  exact eq_sub_of_add_eq' (by exact_mod_cast dims)

private theorem firstRegular {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (nx : x 2≠0)
    (θ : Fin 5 → ℂ) (d h : ℕ) (side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    fibreBoundaryConeRelation θ d h 2 ∉ fibreBoundaryProductCone x := by
  classical
  let y := fibreBoundaryCoordinateBlock K (Function.Embedding.refl (Fin 5))
  let F := fibreBoundaryConeRelation θ d h 2
  intro killed
  have zero : coneScaleEval (C ∘ x) y F = 0 := killed
  have unscaled := scale_at_one (C ∘ x) y F
  rw [zero,map_zero] at unscaled
  let v : Fin 5 → K := fun i => if i=2 then 1 else 0
  have block (i : Fin 5) : y i=X i := (Function.Embedding.refl (Fin 5)).injective.extend_apply ..
  have eqn := congrArg (eval v) unscaled
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [F,fibreBoundaryConeRelation,block,v] at eqn
  · exact (pow_ne_zero 2 nx) eqn.symm
  · exact nx eqn.symm

/-- Exact three-cut Euler identity on the base-product cone in either orientation.
The first equation is regular. The second and third annihilators give the two corrections. -/
theorem fibreBoundaryThreeCutEuler {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (nx : x 2≠0) (θ : Fin 5 → ℂ) (distinct : θ 1≠θ 0) (d h : ℕ) (side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) (a b : ℕ) :
    let I := fibreBoundaryProductCone x
    let f := fibreBoundaryConeRelation θ d h
    let J := I ⊔ Ideal.span {f 2}
    let M := J ⊔ Ideal.span {f 3}
    let t (k : ℕ) : ℤ × ℤ := ((a:ℤ)-(k*d:ℕ),(b:ℤ)-(k*h:ℕ))
    let B (k : ℕ) := coneAnnihilatorPiece J (f 3) (t k)
    let C' (k : ℕ) := coneAnnihilatorPiece M (f 4) (t k)
    coneCutDifference (fibreBoundaryShiftedProduct x a b) [(d,h),(d,h),(d,h)] 0 0 =
      conePieceDimension (I ⊔ fibreBoundaryIncidenceAt θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d)
        (t 0) - C' 1 - (B 1-B 2) := by
  intro I f J M t B C'
  have ⟨prime,hom,values⟩ := fibreBoundaryProductConePieces x
  have spanHom (i) : (Ideal.span {f i}).IsHomogeneous (coneDegreeSpace 5) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,relationDegree θ d h i⟩)
  have hj : J.IsHomogeneous (coneDegreeSpace 5) := hom.sup (spanHom 2)
  have hm : M.IsHomogeneous (coneDegreeSpace 5) := hj.sup (spanHom 3)
  have step (P : Ideal (BiPoly 5)) (hp : P.IsHomogeneous (coneDegreeSpace 5)) (i : Fin 5) (k : ℕ) :
      conePieceDimension P (t k) - conePieceDimension P (t (k+1)) =
        conePieceDimension (P ⊔ Ideal.span {f i}) (t k) - coneAnnihilatorPiece P (f i) (t (k+1)) := by
    have eqn := conePieceColonCut P hp (relationDegree θ d h i) (t k)
    have diff : t k - ((d:ℤ),(h:ℤ)) = t (k+1) := by ext <;> simp [t,add_mul] <;> ring
    rw [diff] at eqn
    rw [coneAnnihilatorPieceDimension]
    linarith only [eqn]
  have last : I ⊔ fibreBoundaryIncidenceAt θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d =
      M ⊔ Ideal.span {f 4} := by rw [fibreBoundaryConeRelationIdeal θ distinct d h side]; simp [M,J,f,sup_assoc]
  rw [last]
  have value (k : ℕ) : fibreBoundaryShiftedProduct x a b (k*d) (k*h) = conePieceDimension I (t k) :=
    values _ _ _ _
  have triple : coneCutDifference (fibreBoundaryShiftedProduct x a b) [(d,h),(d,h),(d,h)] 0 0 =
      conePieceDimension I (t 0) - 3*conePieceDimension I (t 1) + 3*conePieceDimension I (t 2) -
      conePieceDimension I (t 3) := by
    simp only [←value,coneCutDifference,zero_mul,one_mul,zero_add,two_mul,show ∀ n : ℕ, 3*n=n+n+n by omega]
    ring_nf
  have colon : I.colon {f 2}=I := le_antisymm (fun z hz =>
    (prime.mem_or_mem (Submodule.mem_colon_singleton.mp hz)).resolve_right (firstRegular x nx θ d h side)) Ideal.le_colon
  have first (k : ℕ) := step I hom 2 k
  simp only [coneAnnihilatorPieceDimension,colon,sub_self,sub_zero] at first
  rw [triple]
  linear_combination step M hm 4 0 + step J hj 3 0 - step J hj 3 1 +
    first 0 - 2*first 1 + first 2

end
end SquareFreeQuintic
