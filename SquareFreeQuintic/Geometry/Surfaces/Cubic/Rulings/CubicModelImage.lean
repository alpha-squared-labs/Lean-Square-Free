/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelPoints
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicRulingChart
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicRulingChart
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicHyperplanes
import Mathlib.Tactic

/-! Transport the standard cubic equations to and from the actual projected surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix
noncomputable section
local notation "A" n => MvPolynomial (Fin n) ℂ
variable {K : Type} [Field K] [Algebra ℂ K]

/-- A choice of standard coordinates and independent parameters for the
generic point of the actual cubic surface. -/
structure CubicModelFrame (x : Fin 5 → K) where
  cone : Bool
  matrix : Matrix (Fin 5) (Fin 5) ℂ
  det_ne : matrix.det≠0
  t : K
  u : K
  z : K
  scale_ne : z≠0
  independent : AlgebraicIndependent ℂ (![t,u] : Fin 2 → K)
  coordinates : (matrix.map (algebraMap ℂ K)).mulVec x=z • cubicModelPoint cone 1 t 1 u

/-- Recover the independent parameters and the standard matrix from the
cubic classification and birational left projection. -/
theorem minimalCubicModelFrame (x : Fin 5 → K) (one : x 0=1) (gen : blockField x=⊤)
    (dim : Algebra.trdeg ℂ K=2) (model : minimalCubicChart x) : Nonempty (CubicModelFrame x) := by
  obtain ⟨M,det,t,u,z,hz,scroll|cone⟩ := model
  · let p : Fin 5 → Polynomial ℂ := ![1,Polynomial.X,0,0,0]
    let q : Fin 5 → Polynomial ℂ := ![0,0,1,Polynomial.X,Polynomial.X^2]
    have value : (M.map (algebraMap ℂ K)).mulVec x=fun i => z*(Polynomial.aeval t (p i)+u*Polynomial.aeval t (q i)) := by
      rw [show (M.map (algebraMap ℂ K)).mulVec x=fun i => z*![1,t,u,u*t,u*t^2] i from scroll]
      funext i; fin_cases i <;> simp [p,q]
    have ind := rulingParametersIndependent x one gen dim t u z _ _
      (rulingRowsCoordinates x M det t u z p q value)
    refine ⟨⟨false,M,det,t,u,z,hz,ind,?_⟩⟩
    rw [show (M.map (algebraMap ℂ K)).mulVec x=fun i => z*![1,t,u,u*t,u*t^2] i from scroll]
    funext i; fin_cases i <;> simp [cubicModelPoint,Pi.smul_apply,smul_eq_mul]
  · let p : Fin 5 → Polynomial ℂ := ![1,Polynomial.X,Polynomial.X^2,Polynomial.X^3,0]
    let q : Fin 5 → Polynomial ℂ := ![0,0,0,0,1]
    have value : (M.map (algebraMap ℂ K)).mulVec x=fun i => z*(Polynomial.aeval t (p i)+u*Polynomial.aeval t (q i)) := by
      rw [show (M.map (algebraMap ℂ K)).mulVec x=fun i => z*![1,t,t^2,t^3,u] i from cone]
      funext i; fin_cases i <;> simp [p,q]
    have ind := rulingParametersIndependent x one gen dim t u z _ _
      (rulingRowsCoordinates x M det t u z p q value)
    refine ⟨⟨true,M,det,t,u,z,hz,ind,?_⟩⟩
    rw [show (M.map (algebraMap ℂ K)).mulVec x=fun i => z*![1,t,t^2,t^3,u] i from cone]
    funext i; fin_cases i <;> simp [cubicModelPoint,Pi.smul_apply,smul_eq_mul]

private theorem invertLeft {R : Type} [CommRing R] [Algebra ℂ R]
    (M : Matrix (Fin 5) (Fin 5) ℂ) (det : M.det≠0) (y : Fin 5 → R) :
    (M⁻¹.map (algebraMap ℂ R)).mulVec ((M.map (algebraMap ℂ R)).mulVec y)=y := by
  rw [Matrix.mulVec_mulVec,←Matrix.map_mul,Matrix.nonsing_inv_mul M det.isUnit]
  simp

private theorem invertRight {R : Type} [CommRing R] [Algebra ℂ R]
    (M : Matrix (Fin 5) (Fin 5) ℂ) (det : M.det≠0) (y : Fin 5 → R) :
    (M.map (algebraMap ℂ R)).mulVec ((M⁻¹.map (algebraMap ℂ R)).mulVec y)=y := by
  rw [Matrix.mulVec_mulVec,←Matrix.map_mul,Matrix.mul_nonsing_inv M det.isUnit]
  simp

private theorem mapPoint {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (cone : Bool) (a b s u : R) :
    f ∘ cubicModelPoint cone a b s u=cubicModelPoint cone (f a) (f b) (f s) (f u) := by
  cases cone <;> funext i <;> fin_cases i <;> simp [cubicModelPoint]

private theorem mapCoordinates {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (M : Matrix (Fin 5) (Fin 5) ℂ) (y : Fin 5 → R) :
    f ∘ (M.map (algebraMap ℂ R)).mulVec y=(M.map (algebraMap ℂ S)).mulVec (f ∘ y) := by
  funext i
  simp [Matrix.mulVec,dotProduct]

private theorem zeroAfterVaryingCoordinate {m : ℕ} (F : A m) (i : Fin m) (v : Fin m → ℂ)
    (van : ∀ w : ℂ,w≠0 → aeval (Function.update v i w) F=0) : aeval v F=0 := by
  let p : Polynomial ℂ := aeval (fun j => if j=i then Polynomial.X else Polynomial.C (v j)) F
  have val (w : ℂ) : p.eval w=aeval (Function.update v i w) F := by
    change Polynomial.aeval w (aeval _ F)=_
    rw [comp_aeval_apply]
    apply congrArg (fun y : Fin m → ℂ => aeval y F)
    funext j
    by_cases h : j=i <;> simp [h,Function.update]
  have zero : p=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot p
    apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
    intro w hw
    change p.eval w=0
    exact (val w).trans (van w hw)
  simpa [zero] using (val (v i)).symm

/-- A polynomial vanishing homogeneously on the generic point vanishes on
the homogeneous ruling parametrization over every complex coefficient ring.
This polynomial identity includes its specialization to dual numbers. -/
theorem cubicModelParametricVanishing {x : Fin 5 → K} (frame : CubicModelFrame x)
    (F : A 5) {n : ℕ} (hom : F.IsHomogeneous n) (zero : aeval x F=0)
    {R : Type} [CommRing R] [Algebra ℂ R] (a b s u : R) :
    aeval ((frame.matrix⁻¹.map (algebraMap ℂ R)).mulVec (cubicModelPoint frame.cone a b s u)) F=0 := by
  let c := frame.cone
  let U := frame.matrix⁻¹
  let q : A 2 := aeval ((U.map (algebraMap ℂ (A 2))).mulVec
    (cubicModelPoint c 1 (X 0) 1 (X 1))) F
  have qEval {S : Type} [CommRing S] [Algebra ℂ S] (v w : S) :
      aeval (![v,w] : Fin 2 → S) q=
        aeval ((U.map (algebraMap ℂ S)).mulVec (cubicModelPoint c 1 v 1 w)) F := by
    let f : (A 2) →ₐ[ℂ] S := aeval ![v,w]
    let y := (U.map (algebraMap ℂ (A 2))).mulVec (cubicModelPoint c 1 (X 0) 1 (X 1))
    change f (aeval y F)=_
    rw [comp_aeval_apply]
    change aeval (⇑f ∘ y) F=_
    dsimp only [y]
    rw [mapCoordinates,mapPoint]
    simp [f]
  have atGeneric : aeval (![frame.t,frame.u] : Fin 2 → K) q=0 := by
    rw [qEval]
    have value := invertLeft frame.matrix frame.det_ne x
    rw [frame.coordinates,Matrix.mulVec_smul] at value
    rw [←value,hom.aeval_smul_of_algebra,smul_eq_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ frame.scale_ne)
  have ident : q=0 := frame.independent (atGeneric.trans (map_zero _).symm)
  let Q : A 4 := aeval ((U.map (algebraMap ℂ (A 4))).mulVec
    (cubicModelPoint c (X 0) (X 1) (X 2) (X 3))) F
  have Qeval {S : Type} [CommRing S] [Algebra ℂ S] (v : Fin 4 → S) :
      aeval v Q=aeval ((U.map (algebraMap ℂ S)).mulVec (cubicModelPoint c (v 0) (v 1) (v 2) (v 3))) F := by
    let f : (A 4) →ₐ[ℂ] S := aeval v
    let y := (U.map (algebraMap ℂ (A 4))).mulVec (cubicModelPoint c (X 0) (X 1) (X 2) (X 3))
    change f (aeval y F)=_
    rw [comp_aeval_apply]
    change aeval (⇑f ∘ y) F=_
    dsimp only [y]
    rw [mapCoordinates,mapPoint]
    simp [f]
  have dense (v : Fin 4 → ℂ) (av : v 0≠0) (sv : v 2≠0) : aeval v Q=0 := by
    let a := v 0
    let b := v 1
    let s := v 2
    let u := v 3
    let scale := if c then s*a^3 else s*a
    let fiber := if c then u/scale else u*a^2/scale
    have rescale : cubicModelPoint c a b s u=scale • cubicModelPoint c 1 (b/a) 1 fiber := by
      cases eqn : c <;> funext i <;> fin_cases i <;>
        simp [cubicModelPoint,Pi.smul_apply,smul_eq_mul,scale,fiber,eqn] <;>
        field_simp [show a≠0 from av,show s≠0 from sv]
    have eqn := qEval (b/a) fiber
    rw [ident,map_zero] at eqn
    rw [Qeval,show cubicModelPoint c (v 0) (v 1) (v 2) (v 3)=_ from rescale,
      Matrix.mulVec_smul,hom.aeval_smul_of_algebra,←eqn,smul_zero]
  have identQ : Q=0 := by
    apply MvPolynomial.funext
    intro v
    change aeval v Q=0
    apply zeroAfterVaryingCoordinate Q 0 v
    intro a av
    apply zeroAfterVaryingCoordinate Q 2 (Function.update v 0 a)
    intro s sv
    exact dense _ (by simpa using av) (by simpa using sv)
  have h := Qeval (![a,b,s,u] : Fin 4 → R)
  rw [identQ,map_zero] at h
  exact h.symm

/-- The standard quadratic equations follow from the original homogeneous
vanishing equations over any complex coefficient ring. -/
theorem cubicModelEquationsOfImage {x : Fin 5 → K} (frame : CubicModelFrame x)
    {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin 5 → R)
    (atY : ∀ (F : A 5) (n : ℕ),F.IsHomogeneous n → aeval x F=0 → aeval y F=0) :
    cubicModelEquations frame.cone ((frame.matrix.map (algebraMap ℂ R)).mulVec y) := by
  let z := (frame.matrix.map (algebraMap ℂ K)).mulVec x
  have hz := cubicModelPoint_equations frame.cone (1:K) frame.t frame.z (frame.z*frame.u)
  have scale : z=cubicModelPoint frame.cone 1 frame.t frame.z (frame.z*frame.u) := by
    rw [show z=frame.z • cubicModelPoint frame.cone 1 frame.t 1 frame.u from frame.coordinates]
    cases frame.cone <;> funext i <;> fin_cases i <;>
      simp [cubicModelPoint,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [←scale] at hz
  generalize eqn : frame.cone = c at hz ⊢
  cases c
  · change _=_ ∧ _=_ ∧ _=_
    refine ⟨?_,quadraticAtRing x y atY frame.matrix 2 1 3 0 hz.2.1,
      quadraticAtRing x y atY frame.matrix 0 4 1 3 hz.2.2⟩
    simpa only [sq] using quadraticAtRing x y atY frame.matrix 2 4 3 3 (by simpa only [sq] using hz.1)
  · change _=_ ∧ _=_ ∧ _=_
    refine ⟨?_,quadraticAtRing x y atY frame.matrix 0 3 1 2 hz.2.1,?_⟩
    · simpa only [sq] using quadraticAtRing x y atY frame.matrix 0 2 1 1 (by simpa only [sq] using hz.1)
    · simpa only [sq] using quadraticAtRing x y atY frame.matrix 1 3 2 2 (by simpa only [sq] using hz.2.2)

/-- The three quadratic minors cut out the entire actual projected surface
in the standard coordinates, also on the boundary of the affine chart. -/
theorem cubicModelClosedImage {x : Fin 5 → K} (frame : CubicModelFrame x) (y : Fin 5 → ℂ) :
    fibreCentreOnProjectedSurface x y ↔ cubicModelEquations frame.cone (frame.matrix.mulVec y) := by
  constructor
  · intro h
    simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using cubicModelEquationsOfImage frame y h
  · intro h F n hom zero
    obtain ⟨a,b,s,u,_,rep⟩ := cubicModelPoint_of_equations frame.cone _ h
    have z := cubicModelParametricVanishing frame F hom zero a b s u
    rw [rep] at z
    simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id,
      show frame.matrix⁻¹.mulVec (frame.matrix.mulVec y)=y by
        simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using invertLeft frame.matrix frame.det_ne y] using z

end
end SquareFreeQuintic
