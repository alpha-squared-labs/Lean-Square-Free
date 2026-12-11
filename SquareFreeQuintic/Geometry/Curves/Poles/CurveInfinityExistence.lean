/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalGraph
public import Mathlib.Algebra.Polynomial.Reverse

/-! The infinity divisor meets an actual curve with linear left projection. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix
noncomputable section

/-- A polynomial model proportional to the branch at the transcendental
parameter specializes to the original two-scale ideal at every finite point. -/
theorem curvePolynomialSpecialization {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (t : K) (tr : Transcendental ℂ t) (A B : Fin 5 → Polynomial ℂ) (l r : K)
    (left : ∀ i,Polynomial.aeval t (A i)=l*D.a i) (right : ∀ i,Polynomial.aeval t (B i)=r*D.b i)
    (v : ℂ) (al : ∃ i,(A i).eval v≠0) (bl : ∃ i,(B i).eval v≠0) :
    onBranch D (fun i => (A i).eval v) (fun i => (B i).eval v) := by
  obtain ⟨i,ai⟩ := al
  obtain ⟨j,bj⟩ := bl
  refine ⟨fun h => ai (congrFun h i),fun h => bj (congrFun h j),?_⟩
  intro p mem
  let φ := MvPolynomial.aeval (R := ℂ) (Sum.elim A B)
  let s (b : Bool) := if b then r else l
  have generic : (Polynomial.aeval t).toRingHom.comp φ.toRingHom=(eval s).comp (coneScaleEval D.a D.b) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ,coneScaleEval]
    · rintro (i|i) <;> simp [φ,coneScaleEval,s,left,right,mul_comm]
  have hp : coneScaleEval D.a D.b p=0 := mem
  have vanished : φ p=0 := (transcendental_iff_injective.mp tr) (by
    have e := DFunLike.congr_fun generic p
    simpa only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hp,map_zero] using e)
  have actual : (Polynomial.evalRingHom v).comp φ.toRingHom=
      eval (Sum.elim (fun i => (A i).eval v) (fun i => (B i).eval v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ]
    · rintro (i|i) <;> simp [φ]
  exact (DFunLike.congr_fun actual p).symm.trans (by simp [vanished])

private theorem atBoundary {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (A B : Fin 5 → Polynomial ℂ) (t : K) (tr : Transcendental ℂ t)
    (l r : K) (left : ∀ i,Polynomial.aeval t (A i)=l*D.a i) (right : ∀ i,Polynomial.aeval t (B i)=r*D.b i)
    (v : ℂ) (root : ((A 1).eval v)^2*(B 1).eval v=((A 0).eval v)^2*(B 0).eval v) :
    ∀ i,((A i).eval v)^2*(B i).eval v=((A 0).eval v)^2*(B 0).eval v := by
  let H (i) := (A i)^2*B i
  have diff (i) : (D.n-algebraMap ℂ K (D.θ 0))*((D.a i)^2*D.b i-1)=algebraMap ℂ K (D.θ 0-D.θ i) := by
    rw [map_sub]; linear_combination D.incidence i
  have eqn (i) : Polynomial.C (D.θ 0-D.θ 1)*(H i-H 0)=Polynomial.C (D.θ 0-D.θ i)*(H 1-H 0) := by
    apply transcendental_iff_injective.mp tr
    simp only [H,map_mul,map_sub,map_pow,Polynomial.aeval_C,left,right,D.normalized, mul_one]
    have d0 := diff i
    have d1 := diff 1
    simp only [map_sub] at d0 d1
    rw [←d0,←d1]
    ring
  intro i
  have e := congrArg (Polynomial.eval v) (eqn i)
  simp only [H,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_pow,root,sub_self,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (D.distinct.ne (by decide))))

/-- The projective curve with linear left projection meets the boundary.
A nonconstant affine pivot difference has a complex root. A constant one
vanishes in top total degree, so the reverse chart supplies the point. -/
theorem curveInfinityExists {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (linear : d 0=1) :
    ∃ x y : Fin 5 → ℂ,onBranch D x y ∧ ∀ i,x i^2*y i=x 0^2*y 0 := by
  classical
  let I : Matrix (Fin 5) (Fin 5) ℂ := 1
  obtain ⟨i,j,e,_,_,param,_,_⟩ := curveLinearImagePoints D d mixed false linear I (by simp [I])
  let t := e RatFunc.X
  have tr : Transcendental ℂ t := fun alg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp alg)
  have ratio : t=D.a i/D.a j := by simpa [t,I] using param
  have gen (q : Polynomial ℂ) : e (algebraMap (Polynomial ℂ) (RatFunc ℂ) q)=Polynomial.aeval t q := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,hf,hg]
    | monomial n a =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,RatFunc.algebraMap_X,
        RatFunc.algebraMap_C,show e (RatFunc.C a)=algebraMap ℂ K a from e.commutes _,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
  obtain ⟨A,a,l,nl,LA,da,fa,_,freeA⟩ := curveRationalBlock (fun i => e.symm (D.a i))
    ⟨0,by simp [D.normalized.1]⟩
  obtain ⟨B,b,r,nr,RB,db,fb,_,freeB⟩ := curveRationalBlock (fun i => e.symm (D.b i))
    ⟨0,by simp [D.normalized.2]⟩
  have la (k) : Polynomial.aeval t (A k)=e l*D.a k := by simpa only [gen,map_mul,AlgEquiv.apply_symm_apply] using congrArg e (LA k)
  have rb (k) : Polynomial.aeval t (B k)=e r*D.b k := by simpa only [gen,map_mul,AlgEquiv.apply_symm_apply] using congrArg e (RB k)
  have apos : 0<a := by
    by_contra! zero
    have cv (k) : e l*D.a k=algebraMap ℂ K ((A k).coeff 0) := by
      rw [←la,Polynomial.eq_C_of_natDegree_eq_zero ((da k).trans zero |> Nat.eq_zero_of_le_zero),Polynomial.aeval_C,Polynomial.coeff_C_zero]
    apply tr
    rw [ratio]
    have eqn : D.a i/D.a j=algebraMap ℂ K (((A i).coeff 0)/((A j).coeff 0)) := by
      rw [map_div₀,←cv,←cv,mul_div_mul_left _ _ (by simpa using nl : e l≠0)]
    rw [eqn]
    exact isAlgebraic_algebraMap _
  let H := (A 1)^2*B 1-(A 0)^2*B 0
  by_cases small : H.natDegree=0
  · have tn : t≠0 := fun h => RatFunc.X_ne_zero (e.injective (by simpa only [map_zero] using h))
    let : Invertible t := invertibleOfNonzero tn
    have revTr : Transcendental ℂ t⁻¹ := fun h => tr (IsAlgebraic.inv_iff.mp h)
    have reflected (f : Polynomial ℂ) (u : ℕ) (du : f.natDegree≤u) :
        Polynomial.aeval t⁻¹ (Polynomial.reflect u f)=Polynomial.aeval t f/t^u := by
      apply (eq_div_iff (pow_ne_zero _ tn)).mpr
      simpa only [Polynomial.aeval_def,invOf_eq_inv] using Polynomial.eval₂_reflect_mul_pow (algebraMap ℂ K) t u f du
    let Ar (i) := Polynomial.reflect a (A i)
    let Br (i) := Polynomial.reflect b (B i)
    have left (i) : Polynomial.aeval t⁻¹ (Ar i)=(e l/t^a)*D.a i := by dsimp only [Ar]; rw [reflected _ _ (da i),la]; ring
    have right (i) : Polynomial.aeval t⁻¹ (Br i)=(e r/t^b)*D.b i := by dsimp only [Br]; rw [reflected _ _ (db i),rb]; ring
    have coeff (i) : ((A i)^2*B i).coeff ((a+a)+b)=((A i).coeff a)^2*(B i).coeff b := by
      rw [pow_two,Polynomial.coeff_mul_add_eq_of_natDegree_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (da i) (da i))) (db i),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (da i) (da i),pow_two]
    have root : ((Ar 1).eval 0)^2*(Br 1).eval 0=((Ar 0).eval 0)^2*(Br 0).eval 0 := by
      have zero := Polynomial.coeff_eq_zero_of_natDegree_lt (p := H) (show H.natDegree<(a+a)+b by omega)
      simpa only [H,Polynomial.coeff_sub,coeff,sub_eq_zero,Ar,Br,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,Polynomial.revAt_zero] using zero
    have live (p : Fin 5 → Polynomial ℂ) (d : ℕ) (full : ∃ i,(p i).natDegree=d ∧ p i≠0) : ∃ i,(Polynomial.reflect d (p i)).eval 0≠0 := by
      obtain ⟨i,hi,hp⟩ := full
      exact ⟨i,by rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,Polynomial.revAt_zero,←hi,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp⟩
    exact ⟨_,_,curvePolynomialSpecialization D _ revTr Ar Br _ _ left right 0 (live A a fa) (live B b fb),atBoundary D Ar Br _ revTr _ _ left right 0 root⟩
  · obtain ⟨v,hv⟩ := IsAlgClosed.exists_root H (fun z => small (Polynomial.natDegree_eq_of_degree_eq_some z))
    have live (p : Fin 5 → Polynomial ℂ) (d : ℕ) (bound : ∀ i,(p i).natDegree≤d)
        (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z ((p i).homogenize d)≠0) : ∃ i,(p i).eval v≠0 := by
      obtain ⟨i,hi⟩ := free ![v,1] (fun z => one_ne_zero (congrFun z 1))
      change MvPolynomial.aeval (![v,1] : Fin 2 → ℂ) ((p i).homogenize d)≠0 at hi
      rw [Polynomial.aeval_homogenize_of_eq_one (bound i) _ rfl] at hi
      exact ⟨i,hi⟩
    have root : ((A 1).eval v)^2*(B 1).eval v=((A 0).eval v)^2*(B 0).eval v := by
      simpa only [Polynomial.IsRoot,H,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,sub_eq_zero] using hv
    exact ⟨_,_,curvePolynomialSpecialization D t tr A B _ _ la rb v (live A a da freeA) (live B b db freeB),atBoundary D A B t tr _ _ la rb v root⟩

end
end SquareFreeQuintic
