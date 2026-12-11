/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonHyperplaneLine
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicThreeSpaceEquation
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCycleSurface
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

/-! Consecutive common coordinate lines and the residual
linear factor on a coordinate plane of the actual cubic. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial OAI.QuarticPowerFree Fin.NatCast
noncomputable section

local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

/-- A numbering of the five common pairs in which every translation has
an actual semilinear action on the branch. -/
theorem cubicCommonLineOrbitDescents (D : Branch K) (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    ∃ e : Equiv.Perm (Fin 5),
      (∀ p : Fin 5, 1 < affineDimension
        (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e p), X (e (p+1))})) ∧
      ∀ t : Fin 5, ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)),
        (∀ p, π (e p) = e (p+t)) ∧
        (∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
        ∀ k, σ (D.θ k) = D.θ (π k) ∧ τ (D.a k) = D.a (π k)/D.a (π 0) ∧
          τ (D.b k) = D.b (π k)/D.b (π 0) := by
  obtain ⟨ρ,σ,τ,π,shift,coeff,_,action⟩ := branchFiveCycle D
  let x := ρ.symm i
  let y := ρ.symm j
  let d := y-x
  have xy : x+d = y := by simp [d]
  have dn : d ≠ 0 := by
    intro zero
    exact ne (ρ.symm.injective (show x = y by simpa only [zero,add_zero] using xy))
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun p => ρ (x+p*d))
    (Finite.injective_iff_bijective.mp
      (ρ.injective.comp ((add_right_injective x).comp (fiveMultiplicationInjective d dn))))
  have next (p : Fin 5) : e (p+1) = ρ (y+p*d) := by
    change ρ (x+(p+1)*d) = _
    rw [add_mul,one_mul,←add_assoc,add_right_comm x (p*d) d,xy]
  have rotated (n : ℕ) : 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span
        {X (ρ (x+(n : Fin 5))),X (ρ (y+(n : Fin 5)))}) := by
    induction n with
    | zero => simpa [x,y] using curve
    | succ n ih =>
      have eq := cubicCommonPairConjugate D σ.toRingEquiv τ π coeff
        (fun k => (action k).2.1) (ρ (x+(n : Fin 5))) (ρ (y+(n : Fin 5)))
      have dim := congrArg Polynomial.natDegree eq
      simp only [shift,←add_assoc,Nat.cast_succ] at dim ⊢
      exact lt_of_lt_of_eq ih dim.symm
  refine ⟨e,fun p => ?_,fun t => ?_⟩
  · rw [next]
    change 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span
      {X (ρ (x+p*d)), X (ρ (y+p*d))})
    simpa only [Fin.cast_val_eq_self] using rotated (p*d).val
  · have roots (n : ℕ) (k : Fin 5) : (σ^n) (D.θ (ρ k)) = D.θ (ρ (k+(n : Fin 5))) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, (action _).1, shift, Nat.cast_succ, add_assoc]
    obtain ⟨π',τ',coef',n',actions⟩ := D.descent (σ^(t*d).val)
    refine ⟨_,τ',π',fun p => ?_,coef',n',actions⟩
    apply D.distinct
    rw [←(actions (e p)).1]
    change (σ^(t*d).val) (D.θ (ρ (x+p*d))) = D.θ (ρ (x+(p+t)*d))
    rw [roots, Fin.cast_val_eq_self, add_mul, add_assoc]

/-- The five conjugates of one common pair can be numbered as
consecutive edges, including the closing edge, in the original coordinates. -/
theorem cubicCommonLineOrbit (D : Branch K) (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    ∃ e : Equiv.Perm (Fin 5), ∀ p : Fin 5,
      1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e p), X (e (p+1))}) := by
  obtain ⟨e,lines,_⟩ := cubicCommonLineOrbitDescents D i j ne curve
  exact ⟨e,lines⟩

private theorem coordinateDvdOfPlaneVanishing {n : ℕ} (F : MvPolynomial (Fin n) ℂ) (i : Fin n)
    (vanish : ∀ z : Fin n → ℂ, z i = 0 → aeval z F = 0) : X i ∣ F := by
  rw [X_dvd_iff_modMonomial_eq_zero,←aeval_update_X_zero_eq_modMonomial]
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  change aeval z (aeval (Function.update X i 0) F) = aeval z 0
  rw [comp_aeval_apply,map_zero]
  exact vanish _ (by simp)

private theorem irreducibleCubicNotDvdByCoordinate (F : P₄)
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (i : Fin 4) : ¬ X i ∣ F := by
  rintro ⟨G,eq⟩
  have gn : G ≠ 0 := fun zero => irr.ne_zero (by rw [eq,zero,mul_zero])
  have h := congrArg totalDegree eq
  rw [hom.totalDegree irr.ne_zero,totalDegree_mul_of_isDomain (X_ne_zero i) gn,totalDegree_X] at h
  have notUnit : ¬ IsUnit (X (R := ℂ) i) := by
    intro unit
    have zero := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp unit).2
    simp at zero
  have lu : IsUnit G := (irr.isUnit_or_isUnit eq).resolve_left notUnit
  have zero := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp lu).2
  omega

private theorem twoCoordinateFactors (F : P₃) (hom : F.IsHomogeneous 3) (nz : F ≠ 0)
    (first : ∀ z : Fin 3 → ℂ, z 0 = 0 → aeval z F = 0)
    (last : ∀ z : Fin 3 → ℂ, z 2 = 0 → aeval z F = 0) :
    ∃ L : P₃, L.IsHomogeneous 1 ∧ L ≠ 0 ∧ F = X 0*X 2*L := by
  obtain ⟨G,eq⟩ := coordinateDvdOfPlaneVanishing F 0 first
  have factor : Prime (X (R := ℂ) (2 : Fin 3)) := prime_X
  have ndiv : ¬ (X (R := ℂ) (2 : Fin 3)) ∣ X 0 := by
    rintro ⟨T,hT⟩
    have h := congrArg (aeval (Pi.single (0 : Fin 3) (1 : ℂ) : Fin 3 → ℂ)) hT
    simp at h
  have divides : (X (R := ℂ) (2 : Fin 3)) ∣ X 0*G := eq ▸ coordinateDvdOfPlaneVanishing F 2 last
  obtain ⟨L,hL⟩ := (factor.dvd_mul.mp divides).resolve_left ndiv
  have eq' : F = X 0*X 2*L := by rw [eq,hL,mul_assoc]
  have nzL : L ≠ 0 := fun zero => nz (by rw [eq',zero,mul_zero])
  have prodNz : ((X (R := ℂ) (0 : Fin 3))*X 2) ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  have degree := congrArg totalDegree eq'
  rw [hom.totalDegree nz,totalDegree_mul_of_isDomain prodNz nzL,
    totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _),totalDegree_X,totalDegree_X] at degree
  have linear : L.IsHomogeneous L.totalDegree :=
    IsHomogeneous.of_mul_right (eq' ▸ hom) prodNz
  exact ⟨L,(show L.totalDegree = 1 by omega) ▸ linear,nzL,eq'⟩

/-- The four independent coordinates used for the plane `e 0 = 0`.
The coordinate `e 3` is reconstructed from the hyperplane equation. -/
def cubicCommonPlaneCoordinates (e : Equiv.Perm (Fin 5)) : Fin 4 ↪ Fin 5 :=
  (3 : Fin 5).succAboveEmb.trans e.toEmbedding

/-- The normalized hyperplane relation recovers the omitted coordinate
of a point in the coordinate plane. -/
def cubicCommonPlaneLift (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (z : Fin 3 → ℂ) :
    Fin 5 → ℂ :=
  (![0,z 0,z 1,-(c (e 1)*z 0+c (e 2)*z 1+c (e 4)*z 2)/c (e 3),z 2] : Fin 5 → ℂ) ∘ e.symm

set_option maxHeartbeats 1300000 in
/-- The section `e 0 = 0` is the product of the two common coordinate
lines and one residual line. The residual line passes through the
centre supported at `e 1,e 4` and therefore has equation
`A x₂ + B x₃ = 0` in the original coordinates. -/
theorem cubicCommonPlaneResidual (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (relation : ∑ i, c i • D.a i = 0)
    (e : Equiv.Perm (Fin 5))
    (curves : ∀ p : Fin 5, 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e p),X (e (p+1))}))
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2) :
    ∃ F : P₄, F.IsHomogeneous 3 ∧ Irreducible F ∧
      (∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P) ∧
      ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ z : Fin 3 → ℂ,
        aeval ((cubicCommonPlaneLift e c z) ∘ cubicCommonPlaneCoordinates e) F =
          z 0*z 2*(A*z 1+B*(cubicCommonPlaneLift e c z) (e 3)) := by
  classical
  let I₂ := (univ : Finset (Fin 5)) \ {e 1,e 4}
  have different : e 1 ≠ e 4 := e.injective.ne (by decide)
  have card : I₂.card = 3 := by simp [I₂,card_sdiff_of_subset (subset_univ _),different]
  obtain ⟨I,used⟩ := enumerateAxes I₂ card
  have missOne : e 1 ∉ Set.range I := by simp [used,I₂]
  have missFour : e 4 ∉ Set.range I := by simp [used,I₂]
  obtain ⟨l,s,P,cut,small⟩ := rows I
  have firstCurve : 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e 0),X (e 1)}) := curves 0
  have lastCurve : 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e 0),X (e 4)}) := by
    have h := curves 4
    rw [show (4:Fin 5)+1=0 from rfl, Set.pair_comm] at h
    exact h
  have apart₁ : e 0 ≠ e 1 := e.injective.ne (by decide)
  have apart₄ : e 0 ≠ e 4 := e.injective.ne (by decide)
  have rank := (cubicCommonPairSpan D full mixed three I cut small _ _ apart₁ firstCurve).1
  have degree := (cubicLeftProjectionImage D full mixed three I cut small).2
  let U := cubicCommonPlaneCoordinates e
  obtain ⟨F,hom,irr,kernel⟩ := cubicThreeSpaceEquation D full degree rank U
  let g : Fin 4 → P₃ := Fin.cases 0 X
  let G := aeval g F
  have homog : G.IsHomogeneous 3 := hom.aeval g (n := 1) (fun i =>
    Fin.cases (isHomogeneous_zero (Fin 3) ℂ 1) (fun j => isHomogeneous_X _ j) i)
  have nz : G ≠ 0 := by
    intro zero
    apply irreducibleCubicNotDvdByCoordinate F hom irr 0
    rw [X_dvd_iff_modMonomial_eq_zero,←aeval_update_X_zero_eq_modMonomial]
    let r : P₃ →ₐ[ℂ] P₄ := rename Fin.succ
    have same : r.comp (aeval g) = aeval (Function.update X 0 0) := by
      apply algHom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [g]
      · simp [g,r,Fin.succ_ne_zero]
    rw [←same,AlgHom.comp_apply,show aeval g F = 0 from zero,map_zero]
  let w := cubicCommonPlaneLift e c
  have at0 (z : Fin 3 → ℂ) : w z (e 0) = 0 := by simp [w,cubicCommonPlaneLift]
  have at1 (z : Fin 3 → ℂ) : w z (e 1) = z 0 := by simp [w,cubicCommonPlaneLift]
  have at2 (z : Fin 3 → ℂ) : w z (e 2) = z 1 := by simp [w,cubicCommonPlaneLift]
  have at4 (z : Fin 3 → ℂ) : w z (e 4) = z 2 := by simp [w,cubicCommonPlaneLift]
  have plane (z : Fin 3 → ℂ) : ∑ k, c k*w z k = 0 := by
    rw [←Equiv.sum_comp e (fun k => c k*w z k),Fin.sum_univ_castSucc,Fin.sum_univ_four]
    simp [w,cubicCommonPlaneLift]
    field_simp [live (e 3)]
    ring
  have value (z : Fin 3 → ℂ) : aeval (w z ∘ U) F = aeval z G := by
    change aeval (w z ∘ U) F = aeval z (aeval g F)
    have same : w z ∘ U = fun j => aeval z (g j) := by
      funext j
      fin_cases j
      · change w z (e 0) = aeval z (0 : P₃)
        rw [at0,map_zero]
      · change w z (e 1) = aeval z (X (0 : Fin 3))
        rw [at1,aeval_X]
      · change w z (e 2) = aeval z (X (1 : Fin 3))
        rw [at2,aeval_X]
      · change w z (e 4) = aeval z (X (2 : Fin 3))
        rw [at4,aeval_X]
    rw [comp_aeval_apply,same]
  have onImage (z : Fin 5 → ℂ) (on : fibreCentreOnProjectedSurface D.a z) :
      aeval (z ∘ U) F = 0 := by
    have van := (kernel F).mpr dvd_rfl
    rw [fibreCentreRayHomogeneous _ _ _ hom,mul_eq_zero] at van
    have zero := Polynomial.C_eq_zero.mp (van.resolve_right (pow_ne_zero _ Polynomial.X_ne_zero))
    exact (aeval_rename U z F).symm.trans
      (on (rename U F) 3 hom.rename_isHomogeneous ((aeval_rename U D.a F).trans zero))
  have first (z : Fin 3 → ℂ) (zero : z 0 = 0) : aeval z G = 0 := by
    rw [←value]
    exact onImage _ (cubicCommonPairContainsHyperplaneLine D c live relation _ _ apart₁
      firstCurve _ (at0 z) ((at1 z).trans zero) (plane z))
  have last (z : Fin 3 → ℂ) (zero : z 2 = 0) : aeval z G = 0 := by
    rw [←value]
    exact onImage _ (cubicCommonPairContainsHyperplaneLine D c live relation _ _ apart₄
      lastCurve _ (at0 z) ((at4 z).trans zero) (plane z))
  obtain ⟨L,linear,lnz,factor⟩ := twoCoordinateFactors G homog nz first last
  have mem : L ∈ Submodule.span ℂ (Set.range (X : Fin 3 → P₃)) := by
    rw [←homogeneousSubmodule_one_eq_span_X]
    exact linear
  obtain ⟨coeff,formula⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp mem
  have read (z : Fin 3 → ℂ) : aeval z L = ∑ j, coeff j*z j := by
    rw [←formula]
    simp [smul_eq_C_mul]
  let z : Fin 3 → ℂ := ![c (e 4),0,-c (e 1)]
  have atCentre : w z = Pi.single (e 1) (c (e 4)) - Pi.single (e 4) (c (e 1)) := by
    funext k
    obtain ⟨j,rfl⟩ := e.surjective k
    fin_cases j <;> simp [w,cubicCommonPlaneLift,z,e.injective.eq_iff,mul_comm]
  have here := (cubicTripleCentreInThreeSpace D full mixed three c live relation I cut small
    (e 1) (e 4) different missOne missFour).2.1
  have van : aeval z G = 0 := (value z).symm.trans (onImage (w z) (atCentre.symm ▸ here))
  rw [factor,map_mul,map_mul,aeval_X,aeval_X] at van
  have smallL : aeval z L = 0 :=
    (mul_eq_zero.mp van).resolve_left (mul_ne_zero (live _) (neg_ne_zero.mpr (live _)))
  have rat : coeff 0*c (e 4)-coeff 2*c (e 1) = 0 := by
    rw [read,Fin.sum_univ_three] at smallL
    simpa [z,mul_neg,sub_eq_add_neg] using smallL
  let b := coeff 0/c (e 1)
  have b0 : b*c (e 1) = coeff 0 := div_mul_cancel₀ _ (live _)
  have b2 : b*c (e 4) = coeff 2 := by
    apply mul_right_cancel₀ (live (e 1))
    rw [mul_right_comm,b0]
    exact sub_eq_zero.mp rat
  let A := coeff 1-b*c (e 2)
  let B := -b*c (e 3)
  have residual (z : Fin 3 → ℂ) : aeval z L = A*z 1+B*w z (e 3) := by
    rw [read,Fin.sum_univ_three,←b0,←b2]
    dsimp [A,B,w,cubicCommonPlaneLift]
    simp
    field_simp [live (e 3)]
    ring
  have ab : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! zero
    apply lnz
    let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply MvPolynomial.funext
    intro z
    simpa [aeval_eq_eval,zero.1,zero.2] using residual z
  refine ⟨F,hom,irr,kernel,A,B,ab,fun z => ?_⟩
  rw [value,factor,map_mul,map_mul,aeval_X,aeval_X,residual]

end
end SquareFreeQuintic
