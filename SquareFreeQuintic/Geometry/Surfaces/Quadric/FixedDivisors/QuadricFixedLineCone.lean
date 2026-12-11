/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricSingleFixed
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic

/-! The line cut out by the actual generic coordinates of a fixed component. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

private theorem binaryHomogeneousOfIndependentPair {E : Type*} [Field E] [Algebra ℂ E]
    {x y : E} (hy : y ≠ 0) (tr : Transcendental ℂ (x/y))
    {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hom : G.IsHomogeneous n)
    (vanishes : aeval (![x,y] : Fin 2 → E) G = 0) : G = 0 := by
  let P : Polynomial ℂ := aeval ![Polynomial.X,1] G
  have norm : (![x/y,1] : Fin 2 → E) = y⁻¹ • ![x,y] := by
    funext k
    fin_cases k
    · exact div_eq_inv_mul _ _
    · change 1 = y⁻¹ * y
      exact (inv_mul_cancel₀ hy).symm
  have atNorm : aeval (![x/y,1] : Fin 2 → E) G = 0 := by
    rw [norm,hom.aeval_smul_of_algebra,vanishes,smul_zero]
  have coeffs : (Polynomial.aeval (x/y)) ∘ (![Polynomial.X,1] : Fin 2 → Polynomial ℂ) =
      (![x/y,1] : Fin 2 → E) := by
    funext k
    fin_cases k <;> simp
  have hp : Polynomial.aeval (x/y) P = 0 := by
    change Polynomial.aeval (x/y) (aeval ![Polynomial.X,1] G) = 0
    rw [comp_aeval_apply]
    exact (congrArg (fun z : Fin 2 → E => aeval z G) coeffs).trans atNorm
  have zero : P = 0 := (transcendental_iff_injective.mp tr) (hp.trans (map_zero _).symm)
  calc
    G = P.homogenize n := (Polynomial.homogenize_eq_of_isHomogeneous hom rfl).symm
    _ = 0 := by rw [zero,Polynomial.homogenize_zero]

private theorem lineCoefficientsUnique {E : Type*} [Field E] [Algebra ℂ E] {x y : E}
    (ind : LinearIndependent ℂ (![x,y] : Fin 2 → E)) {a b c d : ℂ}
    (eqn : a • x + b • y = c • x + d • y) : a = c ∧ b = d := by
  let f : Fin 2 → ℂ := ![a-c,b-d]
  have zero : ∑ k, f k • (![x,y] : Fin 2 → E) k = 0 := by
    rw [Fin.sum_univ_two]
    change (a-c) • x+(b-d) • y=0
    rw [sub_smul,sub_smul]
    rw [← sub_eq_zero] at eqn
    abel_nf at eqn ⊢
    exact eqn
  have h := Fintype.linearIndependent_iff.mp ind f zero
  exact ⟨sub_eq_zero.mp (h 0),sub_eq_zero.mp (h 1)⟩

set_option maxHeartbeats 1500000 in
open Classical in
/-- A rank-two left block at a prime of the paired cone determines its
actual left line. The two pivot coordinates give the two coefficients,
and the same parameterization tests every left homogeneous equation. -/
theorem branchLeftLineAtPrime {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (P : Ideal (BiPoly 5)) [P.IsPrime]
    (contains : RingHom.ker (coneScaleEval D.a D.b) ≤ P) :
    let E := FractionRing (BiPoly 5 ⧸ P)
    let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ P) E).comp
      (Ideal.Quotient.mkₐ ℂ P)
    let x (k : Fin 5) := ev (X (.inl k))
    finrank ℂ (Submodule.span ℂ (Set.range x)) = 2 →
    ∃ (i j : Fin 5) (u v : Fin 5 → ℂ), i ≠ j ∧
      u i = 1 ∧ v i = 0 ∧ u j = 0 ∧ v j = 1 ∧
      (∀ k, x k = u k • x i + v k • x j) ∧
      (∀ k, X (.inl k) ∈ P ↔ u k = 0 ∧ v k = 0) ∧
      (∀ (G : MvPolynomial (Fin 5) ℂ) (n : ℕ), G.IsHomogeneous n →
        (aeval x G = 0 ↔ ∀ s t : ℂ, aeval (s • u + t • v) G = 0)) ∧
      ∀ s t : ℂ, fibreCentreOnProjectedSurface D.a (s • u + t • v) := by
  intro E ev x rank
  obtain ⟨S,linearlyIndependent,card⟩ := (finiteLinearCoordinateRank (F := ℂ) x).1
  rw [rank] at card
  obtain ⟨i,j,apart,rfl⟩ := card_eq_two.mp card
  let I : Fin 2 → ({i,j} : Finset (Fin 5)) := ![⟨i,by simp⟩,⟨j,by simp⟩]
  have inj : Function.Injective I := by
    intro p q eq
    have equal := congrArg Subtype.val eq
    fin_cases p <;> fin_cases q <;> simp_all [I]
  let b : Fin 2 → E := ![x i,x j]
  have ind : LinearIndependent ℂ b := by
    have eq : (fun k => x (I k).val) = b := by funext k; fin_cases k <;> rfl
    exact eq ▸ linearlyIndependent.comp I inj
  have range : Set.range b = {x i,x j} := by
    exact Matrix.range_cons_cons_empty _ _ _
  have same : Submodule.span ℂ (Set.range b) = Submodule.span ℂ (Set.range x) := by
    let _ : Module.Finite ℂ (Submodule.span ℂ (Set.range x)) := Module.Finite.span_of_finite _ (Set.finite_range x)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [range]
      exact Submodule.span_mono (by rintro y (rfl|rfl) <;> exact Set.mem_range_self _)
    · rw [finrank_span_eq_card ind,Fintype.card_fin,rank]
  have coefficients (k : Fin 5) : ∃ a b : ℂ, x k = a • x i + b • x j := by
    have mem : x k ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span (Set.mem_range_self k)
    rw [←same,range] at mem
    obtain ⟨s,t,eq⟩ := Submodule.mem_span_pair.mp mem
    exact ⟨s,t,eq.symm⟩
  choose u v hu using coefficients
  have atI : u i = 1 ∧ v i = 0 := lineCoefficientsUnique ind (by simpa using (hu i).symm)
  have atJ : u j = 0 ∧ v j = 1 := lineCoefficientsUnique ind (by simpa using (hu j).symm)
  have ny : x j ≠ 0 := (linearIndependent_fin2.mp ind).1
  have transcendental : Transcendental ℂ (x i / x j) := by
    intro alg
    obtain ⟨a,ha⟩ := algebraicComplexScalar alg
    apply (linearIndependent_fin2.mp ind).2 a
    simp only [b,Matrix.cons_val_zero,Matrix.cons_val_one,Algebra.smul_def]
    change algebraMap ℂ E a * x j = x i
    rw [ha,div_mul_cancel₀ _ ny]
  have vanish (k : Fin 5) : x k = 0 ↔ X (.inl k) ∈ P := by
    change algebraMap (BiPoly 5 ⧸ P) E (Ideal.Quotient.mk P _) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (BiPoly 5 ⧸ P) E),Ideal.Quotient.eq_zero_iff_mem]
  let a (k : Fin 5) : MvPolynomial (Fin 2) ℂ := C (u k)*X 0+C (v k)*X 1
  have homA (k : Fin 5) : (a k).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  have values : (⇑(aeval (![x i,x j] : Fin 2 → E))) ∘ a = x := by
    funext k
    simp only [Function.comp_apply,a,map_add,map_mul,aeval_C,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
    simpa only [Algebra.smul_def] using (hu k).symm
  have valuesAt (s t : ℂ) : (⇑(aeval (![s,t] : Fin 2 → ℂ))) ∘ a = s • u + t • v := by
    funext k
    simp [a,smul_eq_mul,mul_comm]
  have equations (G : MvPolynomial (Fin 5) ℂ) (n : ℕ) (hom : G.IsHomogeneous n) :
      aeval x G = 0 ↔ ∀ s t : ℂ, aeval (s • u + t • v) G = 0 := by
    let W := aeval a G
    have homW : W.IsHomogeneous n := by simpa only [one_mul] using hom.aeval a homA
    have evalW : aeval (![x i,x j] : Fin 2 → E) W = aeval x G := by
      dsimp only [W]
      rw [comp_aeval_apply]
      exact congrArg (fun z : Fin 5 → E => aeval z G) values
    have evalAt (s t : ℂ) : aeval (![s,t] : Fin 2 → ℂ) W = aeval (s • u+t • v) G := by
      dsimp only [W]
      rw [comp_aeval_apply]
      exact congrArg (fun z : Fin 5 → ℂ => aeval z G) (valuesAt s t)
    constructor
    · intro hp s t
      have zero := binaryHomogeneousOfIndependentPair ny transcendental homW (evalW.trans hp)
      rw [←evalAt,zero,map_zero]
    · intro all
      have zero : W = 0 := by
        apply MvPolynomial.funext
        intro z
        have form : (![z 0,z 1] : Fin 2 → ℂ) = z := by funext k; fin_cases k <;> rfl
        simpa only [map_zero,← aeval_eq_eval,form] using (evalAt (z 0) (z 1)).trans (all (z 0) (z 1))
      rw [←evalW,zero,map_zero]
  refine ⟨i,j,u,v,apart,atI.1,atI.2,atJ.1,atJ.2,hu,fun k => ?_,equations,fun s t G n hom hz => ?_⟩
  · rw [← vanish]
    constructor
    · intro hk
      exact lineCoefficientsUnique ind (show u k • x i + v k • x j = (0 : ℂ) • x i + (0 : ℂ) • x j by
        rw [←hu k,hk,zero_smul,zero_smul,add_zero])
    · rintro ⟨uk,vk⟩
      simp [hu k,uk,vk]
  · have incl := branchLeftEquationsAtConePrime D P contains j ny
    have atNorm := (fibreCentreSurfaceEquation _ G hom).mp (incl ((fibreCentreSurfaceEquation _ G hom).mpr hz))
    have scale : (fun k => x k/x j) = (x j)⁻¹ • x := funext fun _ => div_eq_inv_mul _ _
    rw [scale,hom.aeval_smul_of_algebra,smul_eq_mul] at atNorm
    exact (equations G n hom).mp ((mul_eq_zero.mp atNorm).resolve_left (pow_ne_zero _ (inv_ne_zero ny))) s t

end
end SquareFreeQuintic
