/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCommonCurves
import Mathlib.Tactic

/-! Polynomial ruling coordinates on the two cubic models. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Matrix IntermediateField
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The two polynomial rows of a cubic scroll or cone in the original coordinates. -/
structure CubicRulingChart (x : Fin 5 → K) where
  A : Fin 5 → ℂ[X]
  B : Fin 5 → ℂ[X]
  t : K
  u : K
  z : K
  scale_ne : z ≠ 0
  independent : AlgebraicIndependent ℂ (![t,u] : Fin 2 → K)
  coordinates : ∀ i,x i=z*(aeval t (A i)+u*aeval t (B i))
  ruling_ne_zero : ∀ r s v : ℂ,
    (fun i => s*(A i).eval r+v*(B i).eval r)=0 → s=0 ∧ v=0
  degree_three : ∃ i j : Fin 5, (A i*B j-A j*B i).natDegree=3

private def rulingRows (U : Matrix (Fin 5) (Fin 5) ℂ) (p : Fin 5 → ℂ[X]) (i : Fin 5) :=
  ∑ j,C (U i j)*p j

private theorem rulingRows_eval {E : Type*} [CommRing E] [Algebra ℂ E]
    (U : Matrix (Fin 5) (Fin 5) ℂ) (p : Fin 5 → ℂ[X]) (r : E) :
    (fun i => aeval r (rulingRows U p i))=(U.map (algebraMap ℂ E)).mulVec (fun i => aeval r (p i)) := by
  funext i
  simp [rulingRows,Matrix.mulVec,dotProduct]

private theorem rulingRows_coeff (U : Matrix (Fin 5) (Fin 5) ℂ) (p : Fin 5 → ℂ[X]) (n : ℕ) :
    (fun i => (rulingRows U p i).coeff n)=U.mulVec (fun i => (p i).coeff n) := by
  funext i
  simp [rulingRows,Matrix.mulVec,dotProduct,coeff_C_mul]

private theorem rulingRows_degree (U : Matrix (Fin 5) (Fin 5) ℂ) (p : Fin 5 → ℂ[X]) (d : ℕ)
    (bound : ∀ j,(p j).natDegree≤d) (i : Fin 5) : (rulingRows U p i).natDegree≤d :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (bound j)

private theorem coeffAtDegreeSum {p q : ℂ[X]} {a b : ℕ} (hp : p.natDegree≤a) (hq : q.natDegree≤b) :
    (p*q).coeff (a+b)=p.coeff a*q.coeff b := by
  rcases hp.eq_or_lt with hp|hp
  · rcases hq.eq_or_lt with hq|hq
    · rw [←hp,←hq,coeff_mul_degree_add_degree,coeff_natDegree,coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt hq,mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt hp,zero_mul]
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))

private theorem someMinor (a b : Fin 5 → ℂ)
    (rank : ∀ s v : ℂ,(fun i => s*a i+v*b i)=0 → s=0 ∧ v=0) :
    ∃ i j,a i*b j-a j*b i≠0 := by
  by_contra! zero
  obtain ⟨i,hi⟩ : ∃ i,a i≠0 := by
    by_contra! h
    exact one_ne_zero (rank 1 0 (funext fun j => by simp [h])).1
  have z : (fun j => b i*a j+(-a i)*b j)=0 := by
    funext j
    change b i*a j+(-a i)*b j=0
    linear_combination -(zero i j)
  exact hi (neg_eq_zero.mp (rank _ _ z).2)

private theorem mixedRowsRank (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U)
    (a b : Fin 5 → ℂ) (i j : Fin 5) (ai : a i=1) (bi : b i=0) (aj : a j=0) (bj : b j=1) :
    ∀ s v : ℂ, (fun k => s*(U.mulVec a) k+v*(U.mulVec b) k)=0 → s=0 ∧ v=0 := by
  intro s v eqn
  have h : U.mulVec (fun k => s*a k+v*b k)=U.mulVec 0 := by
    rw [Matrix.mulVec_zero,←eqn]
    funext k
    simp only [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have z := Matrix.mulVec_injective_of_isUnit unit h
  exact ⟨by simpa [ai,bi] using congrFun z i,by simpa [aj,bj] using congrFun z j⟩

private theorem rulingRowsCoordinates (x : Fin 5 → K)
    (M : Matrix (Fin 5) (Fin 5) ℂ) (det : M.det≠0) (t u z : K)
    (p q : Fin 5 → ℂ[X])
    (coord : (M.map (algebraMap ℂ K)).mulVec x=fun i => z*(aeval t (p i)+u*aeval t (q i))) :
    let U := M⁻¹
    let A := rulingRows U p
    let B := rulingRows U q
    ∀ i : Fin 5, x i=z*(aeval t (A i)+u*aeval t (B i)) := by
  intro U A B
  have unit := det.isUnit
  have back : (U.map (algebraMap ℂ K)).mulVec ((M.map (algebraMap ℂ K)).mulVec x)=x := by
    rw [Matrix.mulVec_mulVec,←Matrix.map_mul,Matrix.nonsing_inv_mul M unit]
    simp
  intro i
  have h := congrFun back i
  rw [coord] at h
  rw [show aeval t (A i)=(U.map (algebraMap ℂ K)).mulVec (fun j => aeval t (p j)) i from
    congrFun (rulingRows_eval U p t) i,
    show aeval t (B i)=(U.map (algebraMap ℂ K)).mulVec (fun j => aeval t (q j)) i from
    congrFun (rulingRows_eval U q t) i]
  rw [←h]
  simp only [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rulingParametersIndependent (x : Fin 5 → K) (one : x 0=1)
    (gen : blockField x=⊤) (dim : Algebra.trdeg ℂ K=2) (t u z : K) (A B : Fin 5 → ℂ[X])
    (value : ∀ i : Fin 5, x i=z*(aeval t (A i)+u*aeval t (B i))) :
    AlgebraicIndependent ℂ (![t,u] : Fin 2 → K) := by
  let E := IntermediateField.adjoin ℂ (Set.range (![t,u] : Fin 2 → K))
  have tm : t∈E := subset_adjoin ℂ _ ⟨0,rfl⟩
  have um : u∈E := subset_adjoin ℂ _ ⟨1,rfl⟩
  have ev (R : ℂ[X]) : aeval t R∈E := by
    exact (Polynomial.aeval_algHom_apply E.val ⟨t,tm⟩ R) ▸ (aeval (⟨t,tm⟩ : E) R).property
  have zm : z∈E := by
    have h := value 0
    rw [one] at h
    rw [show z=(aeval t (A 0)+u*aeval t (B 0))⁻¹ from
      eq_inv_of_mul_eq_one_right (by rw [mul_comm,←h])]
    exact E.inv_mem (E.add_mem (ev _) (E.mul_mem um (ev _)))
  have top : E=⊤ := by
    apply top_unique
    rw [←gen]
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact value i ▸ E.mul_mem zm (E.add_mem (ev _) (E.mul_mem um (ev _)))
  have alg : Algebra.IsAlgebraic E K := by rw [top]; infer_instance
  exact ((IntermediateField.isAlgebraic_adjoin_iff_top.mp alg).isTranscendenceBasis_of_lift_le_trdeg_of_finite
    ℂ (![t,u] : Fin 2 → K) (by simp [dim])).1

private theorem chartFromRows (x : Fin 5 → K) (one : x 0=1)
    (gen : blockField x=⊤) (dim : Algebra.trdeg ℂ K=2)
    (M : Matrix (Fin 5) (Fin 5) ℂ) (det : M.det≠0) (t u z : K) (nz : z≠0)
    (p q : Fin 5 → ℂ[X]) (d e : ℕ) (sum : d+e=3)
    (dp : ∀ i,(p i).natDegree≤d) (dq : ∀ i,(q i).natDegree≤e)
    (base fibre topBase topFibre : Fin 5)
    (pbase : p base=1) (qbase : q base=0) (pfibre : p fibre=0) (qfibre : q fibre=1)
    (pTop : (p topBase).coeff d=1) (qTop₁ : (q topBase).coeff e=0)
    (pTop₂ : (p topFibre).coeff d=0) (qTop : (q topFibre).coeff e=1)
    (coord : (M.map (algebraMap ℂ K)).mulVec x=fun i => z*(aeval t (p i)+u*aeval t (q i))) :
    Nonempty (CubicRulingChart x) := by
  let U := M⁻¹
  let A := rulingRows U p
  let B := rulingRows U q
  have unit := det.isUnit
  have unitU : IsUnit U := Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr unit)
  have value : ∀ i : Fin 5, x i=z*(aeval t (A i)+u*aeval t (B i)) :=
    rulingRowsCoordinates x M det t u z p q coord
  have ind := rulingParametersIndependent x one gen dim t u z A B value
  refine ⟨⟨A,B,t,u,z,nz,ind,value,?_,?_⟩⟩
  · intro r
    have ea : (fun i => (A i).eval r)=U.mulVec (fun i => (p i).eval r) := by
      simpa [A,Polynomial.aeval_def,Matrix.map_id] using rulingRows_eval U p r
    have eb : (fun i => (B i).eval r)=U.mulVec (fun i => (q i).eval r) := by
      simpa [B,Polynomial.aeval_def,Matrix.map_id] using rulingRows_eval U q r
    have h := mixedRowsRank U unitU (fun i => (p i).eval r) (fun i => (q i).eval r)
      base fibre (by simp [pbase]) (by simp [qbase]) (by simp [pfibre]) (by simp [qfibre])
    simpa only [←ea,←eb] using h
  · have rank := mixedRowsRank U unitU (fun i => (p i).coeff d) (fun i => (q i).coeff e)
      topBase topFibre pTop qTop₁ pTop₂ qTop
    rw [←rulingRows_coeff U p d,←rulingRows_coeff U q e] at rank
    obtain ⟨i,j,h⟩ := someMinor _ _ rank
    have da := rulingRows_degree U p d dp
    have db := rulingRows_degree U q e dq
    have upper : (A i*B j-A j*B i).natDegree≤3 := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [←sum]
      exact max_le (natDegree_mul_le.trans (Nat.add_le_add (da i) (db j)))
        (natDegree_mul_le.trans (Nat.add_le_add (da j) (db i)))
    have coeff : (A i*B j-A j*B i).coeff 3≠0 := by
      rw [←sum,coeff_sub,coeffAtDegreeSum (da i) (db j),coeffAtDegreeSum (da j) (db i)]
      exact h
    exact ⟨i,j,upper.antisymm (le_natDegree_of_ne_zero coeff)⟩

/-- The cubic classification supplies two polynomial rows in the original
coordinates. Some coordinate minor has degree exactly three. -/
theorem minimalCubicRulingChart (x : Fin 5 → K) (one : x 0=1)
    (gen : blockField x=⊤) (dim : Algebra.trdeg ℂ K=2) (chart : minimalCubicChart x) :
    Nonempty (CubicRulingChart x) := by
  obtain ⟨M,det,t,u,z,nz,scroll|cone⟩ := chart
  · refine chartFromRows x one gen dim M det t u z nz ![1,X,0,0,0] ![0,0,1,X,X^2]
      1 2 (by decide) ?_ ?_ 0 2 1 4 (by rfl) (by rfl) (by rfl) (by rfl)
      (by simp) (by simp) (by simp) (by norm_num) ?_
    · intro j; fin_cases j <;> simp
    · intro j; fin_cases j <;> simp
    · rw [show (M.map (algebraMap ℂ K)).mulVec x=fun i => z*![1,t,u,u*t,u*t^2] i from scroll]
      funext i
      fin_cases i <;> simp
  · refine chartFromRows x one gen dim M det t u z nz ![1,X,X^2,X^3,0] ![0,0,0,0,1]
      3 0 (by decide) ?_ ?_ 0 4 3 4 (by rfl) (by rfl) (by rfl) (by rfl)
      (by norm_num) (by simp) (by simp) (by simp) ?_
    · intro j; fin_cases j <;> simp
    · intro j; fin_cases j <;> simp
    · rw [show (M.map (algebraMap ℂ K)).mulVec x=fun i => z*![1,t,t^2,t^3,u] i from cone]
      funext i
      fin_cases i <;> simp

end
end SquareFreeQuintic
