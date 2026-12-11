/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterPieces
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! Taylor coefficients in homogeneous parameter rectangles, including points at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "w" => diagonalParameterWeights

private def rectangleExponent (p q a b : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a,p-a,b,q-b]

private theorem reconstruct (p q : ℕ) (d : Fin 4 →₀ ℕ) (wt : Finsupp.weight w d=(p,q)) :
    rectangleExponent p q (d 0) (d 2)=d := by
  rw [diagonalParameterMonomialWeight,Prod.mk.injEq] at wt
  ext i
  fin_cases i <;> simp [rectangleExponent] <;> omega

/-- The parameter rectangle of bidegree (p,q) has precisely (p+1)(q+1) coordinates. -/
theorem diagonalParameterBoxRank (p q : ℕ) :
    Module.finrank ℂ (diagonalParameterBox ℂ p q)=(p+1)*(q+1) := by
  classical
  let S := {d : Fin 4 →₀ ℕ | Finsupp.weight w d=(p,q)}
  have bounds (d : S) : d.val 0 + d.val 1=p ∧ d.val 2+d.val 3=q := by
    simpa only [diagonalParameterMonomialWeight,Prod.mk.injEq] using (show Finsupp.weight w d.val=(p,q) from d.property)
  let e : S ≃ Fin (p+1) × Fin (q+1) := {
    toFun := fun d => (⟨d.val 0,by have := (bounds d).1; omega⟩,⟨d.val 2,by have := (bounds d).2; omega⟩)
    invFun := fun z => ⟨rectangleExponent p q z.1 z.2, by
      change Finsupp.weight w _=_
      rw [diagonalParameterMonomialWeight]
      ext <;> simp [rectangleExponent] <;> omega⟩
    left_inv := fun d => Subtype.ext (reconstruct p q _ d.property)
    right_inv := fun z => by ext <;> simp [rectangleExponent] }
  rw [diagonalParameterBox,weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (restrictSupport ℂ S)=_
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ S),Nat.card_congr e]
  simp

private theorem adaptedForms (θ A B : ℂ) (live : A≠0 ∨ B≠0) :
    ∃ (g h : Fin 4 → R₄), g 0=X 0-C θ*X 1 ∧ g 2=C A*X 2+C B*X 3 ∧
      (∀ i,(h i).IsWeightedHomogeneous w (w i)) ∧
      (aeval g).comp (aeval h)=AlgHom.id ℂ R₄ := by
  let q : R₄ := X 0-C θ*X 1
  let u : R₄ := C A*X 2+C B*X 3
  have xn := isWeightedHomogeneous_X (R := ℂ) w
  have left : (X 0+C θ*X 1 : R₄).IsWeightedHomogeneous w (1,0) := (xn 0).add ((xn 1).C_mul θ)
  by_cases ha : A=0
  · have hb : B≠0 := live.resolve_left (not_not_intro ha)
    subst A
    refine ⟨![q,X 1,u,X 2],![X 0+C θ*X 1,X 1,X 3,C B⁻¹*X 2],rfl,rfl,?_,?_⟩
    · intro i
      fin_cases i
      exact left
      exact xn 1
      exact xn 3
      exact (xn 2).C_mul _
    · apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [q,u,←mul_assoc,←C_mul,hb]
  · refine ⟨![q,X 1,u,X 3],![X 0+C θ*X 1,X 1,C A⁻¹*(X 2-C B*X 3),X 3],rfl,rfl,?_,?_⟩
    · intro i
      fin_cases i
      exact left
      exact xn 1
      exact ((xn 2).sub ((xn 3).C_mul B)).C_mul _
      exact xn 3
    · apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [q,u,←mul_assoc,←C_mul,ha]

private theorem powersInCondition (x y : R₄) (l s a b : ℕ) (bound : diagonalBaseThreshold l s a≤b) :
    x^a*y^b∈(Ideal.span {x,y})^l*(Ideal.span {x,y^2})^s := by
  let X₀ := (X 0 : MvPolynomial (Fin 2) ℂ)
  let X₁ := (X 1 : MvPolynomial (Fin 2) ℂ)
  let f := (aeval (R := ℂ) ![x,y]).toRingHom
  have mem : X₀^a*X₁^b∈(Ideal.span {X₀,X₁})^l*(Ideal.span {X₀,X₁^2})^s := by
    apply (diagonalBaseIdealMembership l s _).mpr
    intro d hd
    simp only [X₀,X₁,X_pow_eq_monomial,monomial_mul_monomial,one_mul,support_monomial,
      one_ne_zero,ite_false,mem_singleton] at hd
    subst d
    simpa using bound
  have image := Ideal.mem_map_of_mem f mem
  simpa [f,X₀,X₁,Ideal.map_mul,Ideal.map_pow,Ideal.map_span] using image

private abbrev staircase (l s : ℕ) := (a : Fin (l+s)) × Fin (diagonalBaseThreshold l s a)

private theorem localConditions (θ A B : ℂ) (live : A≠0 ∨ B≠0) (l s p q : ℕ) :
    ∃ F : diagonalParameterBox ℂ p q →ₗ[ℂ] (staircase l s → ℂ),
      ∀ z∈F.ker, z.val∈(Ideal.span {X 0-C θ*X 1,C A*X 2+C B*X 3})^l*
        (Ideal.span {X 0-C θ*X 1,(C A*X 2+C B*X 3)^2})^s := by
  classical
  obtain ⟨g,h,g0,g2,hdeg,inv⟩ := adaptedForms θ A B live
  let S := diagonalParameterBox ℂ p q
  let F := (LinearMap.pi (fun t : staircase l s => (lcoeff ℂ (rectangleExponent p q t.1 t.2)).comp
    (aeval h).toLinearMap)).domRestrict S
  refine ⟨F,?_⟩
  intro z hz
  let f := aeval h z.val
  have hom : f.IsWeightedHomogeneous w (p,q) :=
    (show z.val.IsWeightedHomogeneous w (p,q) from z.property).aeval hdeg
  have rep : aeval g f=z.val := AlgHom.congr_fun inv z.val
  rw [←rep,f.as_sum,map_sum]
  apply Ideal.sum_mem
  intro d hd
  have wt := hom (mem_support_iff.mp hd)
  have bound : diagonalBaseThreshold l s (d 0)≤d 2 := by
    by_contra! small
    have lt : d 0 < l+s := by unfold diagonalBaseThreshold at small; omega
    let t : staircase l s := ⟨⟨d 0,lt⟩,⟨d 2,small⟩⟩
    have zero := congrFun (LinearMap.mem_ker.mp hz) t
    change f.coeff (rectangleExponent p q (d 0) (d 2))=0 at zero
    exact (mem_support_iff.mp hd) ((reconstruct p q d wt) ▸ zero)
  have mem := powersInCondition (g 0) (g 2) l s _ _ bound
  rw [←g0,←g2,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
  convert Ideal.mul_mem_left _ (algebraMap ℂ R₄ (f.coeff d)*g 1^(d 1)*g 3^(d 3)) mem using 1
  ring

/-- At every bidegree the five local conditions together cost at most five
copies of the staircase length. The bound includes both projective charts. -/
theorem diagonalParameterConditionRank (θ A B : Fin 5 → ℂ)
    (live : ∀ i,A i≠0 ∨ B i≠0) (l s p q : ℕ) :
    let P := diagonalParameterForms θ A B
    let S := diagonalParameterBox ℂ p q
    let T := S ⊓ (diagonalParameterConditions P.1 P.2 l s).restrictScalars ℂ
    (p+1)*(q+1) ≤ Module.finrank ℂ T + 5*(∑ a ∈ range (l+s),diagonalBaseThreshold l s a) := by
  classical
  intro P S T
  choose f test using fun i => localConditions (θ i) (A i) (B i) (live i) l s p q
  let F := LinearMap.pi f
  have incl : F.ker.map S.subtype ≤ T := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.property,?_⟩
    change z.val∈⨅ i,_
    apply Ideal.mem_iInf.mpr
    intro i
    apply test i z
    exact congrFun (LinearMap.mem_ker.mp hz) i
  let : Module.Finite ℂ T := Module.Finite.of_injective (Submodule.inclusion (show T≤S from inf_le_left))
    (Submodule.inclusion_injective _)
  have ker := Submodule.finrank_mono incl
  rw [←(Submodule.equivMapOfInjective S.subtype S.subtype_injective F.ker).finrank_eq] at ker
  have rank := F.finrank_range_add_finrank_ker
  have image := Submodule.finrank_le F.range
  have length : Fintype.card (staircase l s)=∑ a ∈ range (l+s),diagonalBaseThreshold l s a := by
    simp only [staircase,Fintype.card_sigma,Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range _ _
  rw [Module.finrank_pi_fintype] at image
  simp only [Module.finrank_fintype_fun_eq_card,length,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at image
  change _ = Module.finrank ℂ (diagonalParameterBox ℂ p q) at rank
  rw [diagonalParameterBoxRank] at rank
  rw [←rank,add_comm]
  exact add_le_add ker image

end
end SquareFreeQuintic
