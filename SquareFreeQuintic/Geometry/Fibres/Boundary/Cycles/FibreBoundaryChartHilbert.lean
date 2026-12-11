/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryConeChart
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryAffineDegrees
public import SquareFreeQuintic.Geometry.Hilbert.SegreHilbertNormalization
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import Mathlib.Tactic

/-! Actual Hilbert pieces and ray polynomials of the projective closure of an affine prime. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology Pointwise
noncomputable section
local notation "A₈" => MvPolynomial (Fin 8) ℂ

/-- Every bihomogeneous piece of a chart prime equals the corresponding
monomial span at its affine generic point, even with different pivots. -/
theorem coneAffineClosureHilbert (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime] (a b : ℕ) :
    let e := aeval (R := ℂ) (genericPoint Q)
    conePieceDimension (coneAffineClosure p q idx Q) (a,b)=
      (biHilbert (e ∘ fibreBoundaryAffineBlock p (idx ∘ Sum.inl)) (e ∘ fibreBoundaryAffineBlock q (idx ∘ Sum.inr)) a b : ℝ) := by
  intro e
  have eqn := coneAffineScaledPoint (e ∘ fibreBoundaryAffineBlock p (idx ∘ Sum.inl))
    (e ∘ fibreBoundaryAffineBlock q (idx ∘ Sum.inr)) p q idx e 1 1 one_ne_zero one_ne_zero
    (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm)
  rw [←(gridParentGeneric Q).1] at eqn
  rw [eqn,coneScaleKernelDimension]

private theorem rayPolynomial {K : Type} [Field K] [Algebra ℂ K] (x y : Fin 5 → K) (p q : Fin 5)
    (xp : x p=1) (yq : y q=1) (gen : IntermediateField.adjoin ℂ (Set.range x ∪ Set.range y)=⊤)
    (r : ℕ) (dim : Algebra.trdeg ℂ K=r) (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    ∃ P : Polynomial ℚ, P.natDegree=r ∧ 0<P.leadingCoeff ∧
      ∀ᶠ n : ℕ in atTop, (biHilbert x y (n*A) (n*B) : ℚ)=P.eval (n:ℚ) := by
  classical
  let E := (Fintype.equivFin ((Fin A → Fin 5) × (Fin B → Fin 5))).symm
  let z := segreRayCoordinates x y A B ∘ E
  let o := E.symm (fun _ => p,fun _ => q)
  have unit : z o=1 := by simp [z,o,segreRayCoordinates,xp,yq]
  have top : IntermediateField.adjoin ℂ (Set.range z)=⊤ := by
    apply top_unique
    rw [←gen,IntermediateField.adjoin_le_iff]
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩) <;> apply IntermediateField.subset_adjoin
    · refine ⟨E.symm (fun k => if k=⟨0,ha⟩ then i else p, fun _ => q),?_⟩
      simp [z,segreRayCoordinates,apply_ite x,xp,yq]
    · refine ⟨E.symm (fun _ => p,fun k => if k=⟨0,hb⟩ then j else q),?_⟩
      simp [z,segreRayCoordinates,apply_ite y,xp,yq]
  obtain ⟨P,deg,pos,pol⟩ := affine_words_polynomial z o unit top dim
  refine ⟨P,deg,pos,?_⟩
  filter_upwards [pol] with n eqn
  rw [Nat.mul_comm n A,Nat.mul_comm n B,segreRayHilbert,Submodule.span_pow]
  have sets : (Set.range (segreRayCoordinates x y A B))^n=productsOfLength z n := by
    have range : Set.range z=Set.range (segreRayCoordinates x y A B) := E.surjective.range_comp _
    rw [←range]
    ext w; rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨f,hf,rfl⟩
      choose i val using hf
      exact ⟨i,prod_congr rfl (fun j _ => val j)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,fun j => ⟨i j,rfl⟩,rfl⟩
  rwa [sets]

/-- On any positive integral ray the eventual polynomial of a chart component
has degree equal to its affine dimension. In dimensions below three its cubic
coefficient is zero. -/
theorem fibreBoundaryChartRayPolynomial {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (θ : Fin 5 → ℂ)
    (d : ℕ) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime]
    (lies : fibreBoundaryAffineIncidenceIdeal x θ p q d idx≤Q) (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    let T := coneAffineClosure p q idx Q
    ∃ H : Polynomial ℚ, H.natDegree=affineDimension Q ∧ 0<H.leadingCoeff ∧
      (∀ᶠ n : ℕ in atTop, conePieceDimension T ((n:ℤ)*A,(n:ℤ)*B)=((H.eval (n:ℚ) : ℚ) : ℝ)) ∧
      (affineDimension Q≤3 → Tendsto (fun n : ℕ => conePieceDimension T ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3)
        atTop (𝓝 ((H.coeff 3 : ℚ):ℝ))) := by
  intro T
  obtain ⟨spec,unit,gen,_⟩ := fibreBoundaryAffineGenericCoordinates x θ d p q idx Q lies
  obtain ⟨H,deg,pos,equal⟩ := rayPolynomial _ _ p q spec.1 unit gen _ (gridParentDimension Q) A B ha hb
  have values : ∀ᶠ n : ℕ in atTop, conePieceDimension T ((n:ℤ)*A,(n:ℤ)*B)=((H.eval (n:ℚ) : ℚ) : ℝ) := by
    filter_upwards [equal] with n eqn
    rw [←Nat.cast_mul,←Nat.cast_mul,coneAffineClosureHilbert]
    exact_mod_cast eqn
  refine ⟨H,deg,pos,values,fun dim => ?_⟩
  have pol := polynomial_coefficient_limit H 3 (deg.le.trans dim)
  have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  apply (cont.continuousAt.tendsto.comp pol).congr'
  filter_upwards [values] with n eqn
  simp [eqn]

/-- For the two types of three-dimensional boundary prime, the cubic ray
coefficient on the actual cone is B³/6 or AB²/2 in base-first order. -/
theorem fibreBoundaryConeStratumDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (x : Fin 5 → K)
    (d : ℕ) (side : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1)) (e : ℕ) (surface : projectedDegree x 2 e)
    (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime]
    (lies : fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx≤Q) (high : 3≤affineDimension Q) :
    let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
    let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
    let S := fibreBoundaryLiveSupport (aeval (genericPoint Q) ∘ Y)
    let T := coneAffineClosure p q idx Q
    (∃ i,Y i∈Q ∨ Z i∈Q) → ∀ A B : ℕ,
      Tendsto (fun n : ℕ => 6*conePieceDimension T ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3) atTop
        (𝓝 (if S.card=1 then (B:ℝ)^3 else 3*(A:ℝ)*B^2)) := by
  intro Y Z S T dead A B
  have lim := (fibreBoundaryAffinePrimeDegrees D x d side e surface p q idx Q lies high dead A B).2
  simpa only [←Nat.cast_mul,coneAffineClosureHilbert,T] using lim

end
end SquareFreeQuintic
