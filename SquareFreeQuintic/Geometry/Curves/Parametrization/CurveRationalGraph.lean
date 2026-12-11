/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveParameterHilbert
import all SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearImage

/-! The second block over the entire projective line, including its points at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix
noncomputable section

private theorem evaluateScaled {R S : Type*} [CommSemiring R] [CommSemiring S] {F : MvPolynomial (Fin 2) R}
    {d : ℕ} (hom : F.IsHomogeneous d) (φ : R →+* S) (a : S) (w : Fin 2 → S) :
    eval₂Hom φ (fun i => a*w i) F = a^d*eval₂Hom φ w F := by
  change eval₂ φ _ F = a^d*eval₂ φ w F
  simp only [eval₂_eq,Finset.mul_sum,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  congr! 1 with x hx
  rw [hom.degree_eq_sum_deg_support hx,mul_left_comm]

private theorem genericForm {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (right : Bool)
    (U : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5) (F : MvPolynomial (Fin 2) ℂ) {d} (hom : F.IsHomogeneous d) :
    let z := (U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
    coneScaleEval D.a D.b (aeval ![curveRowForm U right i,curveRowForm U right j] F) =
      X right^d*C (aeval ![z i,z j] F) := by
  intro z
  let φ := algebraMap ℂ K
  let ψ := (C : K →+* MvPolynomial Bool K).comp φ
  have row (k : Fin 2) : coneScaleEval D.a D.b (![curveRowForm U right i,curveRowForm U right j] k)=
      X right*(C (![z i,z j] k))  := by
    fin_cases k
    · change coneScaleEval D.a D.b (curveRowForm U right i)=X right*C (z i)
      rw [rowAtGeneric,mul_comm]
    · change coneScaleEval D.a D.b (curveRowForm U right j)=X right*C (z j)
      rw [rowAtGeneric,mul_comm]
  rw [map_aeval]
  have coeffs : (coneScaleEval D.a D.b).comp (algebraMap ℂ (BiPoly 5))=ψ := by
    ext1 c
    change coneScaleEval D.a D.b (C c)=C (algebraMap ℂ K c)
    simp [coneScaleEval]
  rw [coeffs]
  simp_rw [row]
  rw [evaluateScaled hom]
  congr 1
  rw [map_aeval]

private theorem invertibleBlock {F : Type*} [Field F] (U : Matrix (Fin 5) (Fin 5) F) (unit : IsUnit U.det)
    (v : Fin 5 → F) (live : v≠0) : U.mulVec v≠0 := by
  intro h
  have back := congrArg (fun w => U⁻¹.mulVec w) h
  exact live (by simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,one_mulVec,mulVec_zero] using back)

/-- A pair of linear rows in either projective block specializes a generic
binary model at every point where that row pair is defined. The target
can be the same block or the other block. -/
theorem curvePencilSpecialization {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (right target : Bool) (U V : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5)
    (h : ℕ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ) (hom : ∀ k,(F k).IsHomogeneous h)
    (free : ∀ v : Fin 2 → ℂ,v≠0 → ∃ k,eval v (F k)≠0) (s : K)
    (gen : let z := (U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
      let oth := (V.map (algebraMap ℂ K)).mulVec (if target then D.b else D.a)
      ∀ k,aeval ![z i,z j] (F k)=s*oth k)
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) :
    let w := U.mulVec (if right then y else x)
    let v := V.mulVec (if target then y else x)
    (![w i,w j] : Fin 2 → ℂ)≠0 → v≠0 →
      ∃ a : ℂ,a≠0 ∧ ∀ k,v k=a*eval ![w i,w j] (F k) := by
  intro w v pair vn
  let z := (U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
  let oth := (V.map (algebraMap ℂ K)).mulVec (if target then D.b else D.a)
  change ∀ k,aeval ![z i,z j] (F k)=s*oth k at gen
  have cross (k l) : v k*eval ![w i,w j] (F l)=v l*eval ![w i,w j] (F k) := by
    let form (m) := aeval ![curveRowForm U right i,curveRowForm U right j] (F m)
    let Q := curveRowForm V target k*form l-curveRowForm V target l*form k
    have ker : Q∈imageIdeal D (Function.Embedding.refl _) := by
      change coneScaleEval D.a D.b Q=0
      simp only [Q,form,map_sub,map_mul,rowAtGeneric]
      rw [genericForm D right U i j (F l) (hom l),genericForm D right U i j (F k) (hom k)]
      change C (oth k)*X target*(X right^h*C (aeval ![z i,z j] (F l)))-
        C (oth l)*X target*(X right^h*C (aeval ![z i,z j] (F k)))=0
      rw [gen,gen]
      simp only [map_mul]; ring
    have value (m) : eval (Sum.elim x y) (form m)=eval ![w i,w j] (F m) := by
      change aeval (Sum.elim x y) (aeval ![curveRowForm U right i,curveRowForm U right j] (F m))=_
      rw [comp_aeval_apply]
      have inputs : (fun k => aeval (Sum.elim x y) (![curveRowForm U right i,curveRowForm U right j] k))=![w i,w j] := by
        funext k
        fin_cases k <;> exact rowAtPoint x y U right _
      rw [inputs]; rfl
    have vanish := pt.2.2 _ ker
    exact sub_eq_zero.mp (by simpa only [Q,map_sub,map_mul,rowAtPoint,value] using vanish)
  obtain ⟨l,hit⟩ := free _ pair
  change eval ![w i,w j] (F l)≠0 at hit
  have eqn (k) : v k=(v l/eval ![w i,w j] (F l))*eval ![w i,w j] (F k) := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hit).mpr (cross k l)
  refine ⟨_,?_,eqn⟩
  intro zero
  exact vn (funext fun k => by simpa only [zero,zero_mul,Pi.zero_apply] using eqn k)

/-- Once either degree is one, every complex point of the branch lies on
the graph of the base-point-free blocks in the original coordinate parameter.
The second system has exactly the other mixed degree. -/
theorem curveRationalGraphGeneric {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (right : Bool) (deg : (if right then d 1 else d 0)=1)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (unitU : IsUnit U.det) (unitV : IsUnit V.det) :
    let z := (U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
    ∃ (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K) (c b : Fin 5 → ℂ) (h : ℕ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ),
      e RatFunc.X=z i/z j ∧ (c i=1 ∧ b i=0 ∧ c j=0 ∧ b j=1) ∧ h=(if right then d 0 else d 1) ∧ (∀ k,(F k).IsHomogeneous h) ∧
      (∀ q : Fin 2 → ℂ,q≠0 → ∃ k,eval q (F k)≠0) ∧
      (∀ k,z k=c k • z i+b k • z j) ∧
      (∃ u : K,u≠0 ∧ ∀ k,aeval ![z i,z j] (F k)=
        u*(V.map (algebraMap ℂ K)).mulVec (if !right then D.b else D.a) k) ∧
      ∀ x y : Fin 5 → ℂ,onBranch D x y →
        let w := U.mulVec (if right then y else x)
        let v := V.mulVec (if !right then y else x)
        (w i≠0 ∨ w j≠0) ∧ (∀ k,w k=c k*w i+b k*w j) ∧
          ∃ a : ℂ,a≠0 ∧ ∀ k,v k=a*eval ![w i,w j] (F k) := by
  classical
  intro z
  obtain ⟨i,j,e,c,b,param,linearGen,points⟩ := curveLinearImagePoints D d mixed right deg U unitU
  change e RatFunc.X=z i/z j at param
  have nz : z j≠0 := fun zero => RatFunc.X_ne_zero (e.injective (by rw [param,zero,div_zero,map_zero]))
  let oth := (V.map (algebraMap ℂ K)).mulVec (if !right then D.b else D.a)
  have unit : IsUnit ((algebraMap ℂ K).mapMatrix V).det := by rw [←RingHom.map_det]; exact unitV.map _
  have nonzero : oth≠0 := by
    apply invertibleBlock _ unit
    intro dead
    have h := congrFun dead 0
    cases right <;> simp [D.normalized] at h
  obtain ⟨p,h,g,ng,rep,dp,full,hom,free⟩ := curveRationalBlock (fun k => e.symm (oth k)) (by
    by_contra! fail
    exact nonzero (funext fun k => e.symm.injective (by simpa only [Pi.zero_apply,map_zero] using fail k)))
  let F (k : Fin 5) := (p k).homogenize h
  have evalPoly (q : (Polynomial ℂ)) : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) q)=Polynomial.aeval (z i/z j) q := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,hf,hg]
    | monomial n a =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,RatFunc.algebraMap_X,
        RatFunc.algebraMap_C,param,show e (RatFunc.C a)=algebraMap ℂ K a from e.commutes _,map_mul,
        map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
  have gen (k) : aeval ![z i,z j] (F k)=(e g*oth k)*(z j)^h := by
    have row := congrArg e (rep k)
    rw [evalPoly,map_mul,AlgEquiv.apply_symm_apply] at row
    rw [show F k=(p k).homogenize h from rfl,Polynomial.aeval_homogenize (dp k) _ nz]
    exact congrArg (· * z j^h) row
  let t := z i/z j
  let phi := Polynomial.aeval (R := ℂ) t
  let a (k) := Polynomial.C (c k)*Polynomial.X+Polynomial.C (b k)
  have tr : Transcendental ℂ t := by
    change Transcendental ℂ (z i/z j)
    rw [←param]
    exact fun alg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp alg)
  have first (k) : phi (a k)=(z j)⁻¹*z k := by
    have rel : z k=c k • z i+b k • z j := linearGen k
    simp only [Algebra.smul_def] at rel
    rw [rel]
    simp only [phi,a,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,t]
    field_simp [nz]
  have xi : a i=Polynomial.X := (transcendental_iff_injective.mp tr) (by
    change phi (a i)=phi Polynomial.X
    rw [first,Polynomial.aeval_X]; dsimp [t]; rw [div_eq_inv_mul])
  have one : a j=1 := (transcendental_iff_injective.mp tr) (by
    change phi (a j)=phi 1
    rw [first,inv_mul_cancel₀ nz,map_one])
  have span : Submodule.span ℂ (Set.range a)=Polynomial.degreeLE ℂ 1 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k,rfl⟩
      apply Polynomial.mem_degreeLE.mpr
      apply Polynomial.degree_le_of_natDegree_le
      change (Polynomial.C (c k)*Polynomial.X+Polynomial.C (b k)).natDegree≤1
      apply (Polynomial.natDegree_add_le ..).trans
      apply max_le
      · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)
      · simp
    change Polynomial.degreeLE ℂ ((1:ℕ):WithBot ℕ)≤_
    rw [Polynomial.degreeLE_eq_span_X_pow (n := 1)]
    apply Submodule.span_le.mpr
    intro q hq
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
    have le : k≤1 := by simpa using hk
    interval_cases k
    · rw [pow_zero,←one]; exact Submodule.subset_span (Set.mem_range_self j)
    · rw [pow_one,←xi]; exact Submodule.subset_span (Set.mem_range_self i)
  have affine (x : ℂ) : ∃ k,(p k).eval x≠0 := by
    obtain ⟨k,hit⟩ := free ![x,1] (fun zero => one_ne_zero (congrFun zero 1))
    change aeval (![x,1] : Fin 2 → ℂ) ((p k).homogenize h)≠0 at hit
    rw [Polynomial.aeval_homogenize_of_eq_one (dp k) _ rfl] at hit
    exact ⟨k,hit⟩
  have sum := curveGraphDegree D d mixed right U V unitU unitV t tr a p h span dp full affine
    _ _ (inv_ne_zero nz) (fun zero => ng (e.injective (zero.trans e.map_zero.symm))) first (fun k => by
      have row := congrArg e (rep k)
      simpa only [evalPoly,map_mul,AlgEquiv.apply_symm_apply] using row)
  have degree : h=(if right then d 0 else d 1) := by cases right <;> simp_all; omega
  have axes : c i=1 ∧ b i=0 ∧ c j=0 ∧ b j=1 := by
    have ci := congrArg (fun p : Polynomial ℂ => p.coeff 1) xi
    have bi := congrArg (fun p : Polynomial ℂ => p.coeff 0) xi
    have cj := congrArg (fun p : Polynomial ℂ => p.coeff 1) one
    have bj := congrArg (fun p : Polynomial ℂ => p.coeff 0) one
    simpa [a,Polynomial.coeff_C_mul,Polynomial.coeff_one] using And.intro ci (And.intro bi (And.intro cj bj))
  refine ⟨i,j,e,c,b,h,F,param,axes,degree,hom,free,linearGen,
    ⟨e g*z j^h,mul_ne_zero (fun dead => ng (e.injective (dead.trans e.map_zero.symm))) (pow_ne_zero _ nz),?_⟩,?_⟩
  · intro k
    change _=(e g*z j^h)*oth k
    rw [gen]; ring
  intro x y pt w v
  obtain ⟨live,linear⟩ := points x y pt
  have vn : v≠0 := by apply invertibleBlock V unitV; cases right; exact pt.2.1; exact pt.1
  have pair : (![w i,w j] : Fin 2 → ℂ)≠0 := by
    intro zero
    rcases live with left | right
    · exact left (congrFun zero 0)
    · exact right (congrFun zero 1)
  refine ⟨live,linear,?_⟩
  exact curvePencilSpecialization D right (!right) U V i j h F hom free (e g*(z j)^h)
    (fun k => by rw [gen]; ring) x y pt pair vn

/-- Projective coverage in the original coordinate bases and exact mixed degree. -/
theorem curveRationalGraph {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (right : Bool) (deg : (if right then d 1 else d 0)=1)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (unitU : IsUnit U.det) (unitV : IsUnit V.det) :
    let z := (U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
    ∃ (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K) (c b : Fin 5 → ℂ) (h : ℕ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ),
      e RatFunc.X=z i/z j ∧ (c i=1 ∧ b i=0 ∧ c j=0 ∧ b j=1) ∧ h=(if right then d 0 else d 1) ∧ (∀ k,(F k).IsHomogeneous h) ∧
      (∀ q : Fin 2 → ℂ,q≠0 → ∃ k,eval q (F k)≠0) ∧
      ∀ x y : Fin 5 → ℂ,onBranch D x y →
        let w := U.mulVec (if right then y else x)
        let v := V.mulVec (if !right then y else x)
        (w i≠0 ∨ w j≠0) ∧ (∀ k,w k=c k*w i+b k*w j) ∧
          ∃ a : ℂ,a≠0 ∧ ∀ k,v k=a*eval ![w i,w j] (F k) := by
  intro z
  obtain ⟨i,j,e,c,b,h,F,param,axes,degree,hom,free,_,_,points⟩ :=
    curveRationalGraphGeneric D d mixed right deg U V unitU unitV
  exact ⟨i,j,e,c,b,h,F,param,axes,degree,hom,free,points⟩

end
end SquareFreeQuintic
