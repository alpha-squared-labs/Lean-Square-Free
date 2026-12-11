/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveResultantChoice
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.IntegralKernels
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic

/-! Recovering the five degree-d coordinate forms, with one
common scale, from the original bounded integral rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset Matrix OAI.QuarticPowerFree
noncomputable section

private theorem parameterBezout (p : Fin 5 → ℂ[X]) (free : ∀ z : ℂ,∃ i,(p i).eval z≠0) :
    ∃ b : Fin 5 → ℂ[X],(∑ i,p i*b i)=1 := by
  classical
  let g := univ.gcd p
  have divides (i) : g∣p i := Finset.gcd_dvd (mem_univ i)
  have nz : g≠0 := by
    obtain ⟨i,hi⟩ := free 0
    intro h
    exact hi (by simp [(zero_dvd_iff.mp (h ▸ divides i))])
  have deg : g.natDegree=0 := by
    by_contra h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g (fun he => h (natDegree_eq_of_degree_eq_some he))
    obtain ⟨i,hi⟩ := free z
    obtain ⟨u,eqn⟩ := divides i
    exact hi (by rw [eqn,eval_mul,hz.eq_zero,zero_mul])
  obtain ⟨b,eqn⟩ := univ.gcd_eq_sum_mul p
  have const := eq_C_of_natDegree_eq_zero deg
  have value : g.coeff 0≠0 := fun h => nz (by rw [const,h,C_0])
  refine ⟨fun i => b i*C (g.coeff 0)⁻¹,?_⟩
  simp only [←mul_assoc,←sum_mul,←eqn]
  change g*C (g.coeff 0)⁻¹=1
  conv_lhs => lhs; rw [const]
  rw [←C_mul,mul_inv_cancel₀ value,C_1]

/-- More than 2d distinct affine parameters determine a base-point-free
five-coordinate system, up to one scalar. At least one coordinate has full
degree d, equivalently the homogeneous system has no base point at infinity. -/
theorem curveParameterInterpolationUnique {ι : Type*} [Fintype ι] (d : ℕ)
    (p q : Fin 5 → ℂ[X]) (dp : ∀ i,(p i).natDegree≤d) (dq : ∀ i,(q i).natDegree≤d)
    (full : ∃ i,(p i).natDegree=d ∧ p i≠0) (free : ∀ z : ℂ,∃ i,(p i).eval z≠0)
    (z : ι → ℂ) (inj : Function.Injective z) (many : 2*d<Fintype.card ι)
    (same : ∀ r i j,(p i).eval (z r)*(q j).eval (z r)=(p j).eval (z r)*(q i).eval (z r)) :
    ∃ c : ℂ,∀ i,q i=C c*p i := by
  have cross (i j) : p i*q j=p j*q i := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj (fun r => by simpa only [eval_mul] using same r i j)
    exact lt_of_le_of_lt (max_le ((natDegree_mul_le.trans (add_le_add (dp i) (dq j))).trans_eq (two_mul d).symm)
      ((natDegree_mul_le.trans (add_le_add (dp j) (dq i))).trans_eq (two_mul d).symm)) many
  obtain ⟨b,bez⟩ := parameterBezout p free
  let h := ∑ i,q i*b i
  have factor (j) : q j=h*p j := by
    calc
      q j = (∑ i,p i*b i)*q j := by rw [bez,one_mul]
      _ = h*p j := by
        simp only [h,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        calc
          p i*b i*q j = (p i*q j)*b i := by ring
          _ = _ := by rw [cross]; ring
  have degree : h.natDegree=0 := by
    by_cases zero : h=0
    · simp [zero]
    obtain ⟨i,deg,nz⟩ := full
    have le := dq i
    rw [factor,natDegree_mul zero nz,deg] at le
    omega
  exact ⟨h.coeff 0,fun i => (factor i).trans (congrArg (· * p i) (eq_C_of_natDegree_eq_zero degree))⟩

private def sampleCoefficient {d : ℕ} (s t : ℤ) (r : Fin (d+1)) : ℤ := s^r.val*t^(d-r.val)

private def sampleMatrix {ι : Type*} (d : ℕ) (s t : ι → ℤ) (v : ι → Fin 5 → ℤ) :
    Matrix (ι × Fin 5 × Fin 5) (Fin 5 × Fin (d+1)) ℤ := fun row col =>
  (if row.2.1=col.1 then v row.1 row.2.2*sampleCoefficient (s row.1) (t row.1) col.2 else 0) -
  (if row.2.2=col.1 then v row.1 row.2.1*sampleCoefficient (s row.1) (t row.1) col.2 else 0)

private theorem sampleDot {ι : Type*} (d : ℕ) (s t : ι → ℤ) (v : ι → Fin 5 → ℤ)
    (u : Fin 5 × Fin (d+1) → ℂ) (r : ι) (nt : t r≠0) (i j : Fin 5) :
    let z : ℂ := (s r:ℂ)/(t r:ℂ)
    let P (a : Fin 5) := ofFn (d+1) (fun k => u (a,k))
    ((sampleMatrix d s t v).map (Int.castRingHom ℂ) *ᵥ u) (r,i,j)=
      (t r:ℂ)^d*((v r j:ℂ)*(P i).eval z-(v r i:ℂ)*(P j).eval z) := by
  classical
  intro z P
  have mon (k : Fin (d+1)) : ((sampleCoefficient (s r) (t r) k : ℤ):ℂ)=(t r:ℂ)^d*z^k.val := by
    change ((s r^k.val*t r^(d-k.val):ℤ):ℂ)=_
    push_cast
    have split : (t r:ℂ)^d=(t r:ℂ)^k.val*(t r:ℂ)^(d-k.val) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    dsimp [z]
    rw [split,div_pow]
    field_simp [show (t r:ℂ)≠0 by exact_mod_cast nt]
  have block (a : Fin 5) : (P a).eval z=∑ k : Fin (d+1),u (a,k)*z^k.val := by
    simp [P,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial]
  simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,sampleMatrix,Fintype.sum_prod_type,
    Int.cast_sub,Int.cast_ite,Int.cast_mul,Int.cast_zero,ite_mul,zero_mul,sub_mul,Finset.sum_sub_distrib,mon]
  simp only [←Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [block,block,mul_sub,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

/-- With more than 2d distinct affine parameters, the original integral
coordinates supply a single integral lift of all five forms. The coefficient
bound uses only d and the input height, even when the sample is much larger. -/
theorem curveBoundedIntegralParameters {ι : Type*} [Fintype ι] (d : ℕ)
    (p : Fin 5 → ℂ[X]) (degree : ∀ i,(p i).natDegree≤d) (full : ∃ i,(p i).natDegree=d ∧ p i≠0)
    (free : ∀ z : ℂ,∃ i,(p i).eval z≠0) (s t : ι → ℤ) (nt : ∀ r,t r≠0)
    (v : ι → Fin 5 → ℤ) (H : ℝ) (one : 1≤H)
    (hs : ∀ r,|(s r:ℝ)|≤H) (ht : ∀ r,|(t r:ℝ)|≤H) (hv : ∀ r i,|(v r i:ℝ)|≤H)
    (distinct : Function.Injective (fun r => (s r:ℂ)/(t r:ℂ))) (many : 2*d<Fintype.card ι)
    (sample : ∀ r,∃ c : ℂ,c≠0 ∧ ∀ i,(p i).eval ((s r:ℂ)/(t r:ℂ))=c*(v r i:ℂ)) :
    ∃ (Q : Fin 5 → ℤ[X]) (c : ℂ),c≠0 ∧ (∀ i,(Q i).map (Int.castRingHom ℂ)=C c*p i) ∧
      (∀ i,(Q i).natDegree≤d) ∧
      ∀ i k, abs ((Q i).coeff k:ℝ) ≤ integralKernelHeight (5*(d+1)) (2*H^(d+1)) := by
  classical
  let M := sampleMatrix d s t v
  let u : Fin 5 × Fin (d+1) → ℂ := fun a => (p a.1).coeff a.2.val
  have original (i : Fin 5) : ofFn (d+1) (fun j => u (i,j))=p i :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (degree i))
  have kernel : (M.map (Int.castRingHom ℂ)) *ᵥ u=0 := by
    funext ⟨r,i,j⟩
    rw [show M=sampleMatrix d s t v from rfl,sampleDot _ _ _ _ _ _ (nt r)]
    simp only [original,Pi.zero_apply]
    obtain ⟨c,_,row⟩ := sample r
    rw [row,row]; change _=0; ring
  have term (r i) (k : Fin (d+1)) : |((v r i*sampleCoefficient (s r) (t r) k:ℤ):ℝ)|≤H^(d+1) := by
    simp only [sampleCoefficient,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
    calc
      _ ≤ H*(H^k.val*H^(d-k.val)) := by gcongr; exacts [hv r i,hs r,ht r]
      _ = H^(d+1) := by rw [←pow_add,Nat.add_sub_of_le (by omega),pow_succ,mul_comm]
  have bound (a b) : |(M a b:ℝ)|≤2*H^(d+1) := by
    dsimp only [M,sampleMatrix]
    rw [Int.cast_sub]
    apply (abs_sub _ _).trans
    have h0 : (0:ℝ)≤H^(d+1) := pow_nonneg (zero_le_one.trans one) _
    apply (add_le_add _ _).trans_eq (two_mul _).symm
    all_goals split_ifs
    all_goals first | exact term .. | simpa using h0
  have hH : 1≤2*H^(d+1) := by linarith [one_le_pow₀ (n := d+1) one]
  obtain ⟨N,ann,height,spans⟩ := exists_bounded_integral_kernel_spanning (F := ℂ) M _ hH bound
  have nonzero : u≠0 := by
    intro zero
    obtain ⟨i,_,live⟩ := full
    apply live
    rw [←original,zero]; exact ofFn_zero _
  obtain ⟨col,row,live⟩ : ∃ col row,N row col≠0 := by
    by_contra! zero
    have mem := spans u kernel
    have trivial : Submodule.span ℂ (Set.range (fun col row => (N row col:ℂ)))≤⊥ :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; change (fun k => (N k j:ℂ)) = 0; funext k; simp [zero])
    have bottom := trivial mem
    rw [Submodule.mem_bot] at bottom
    exact nonzero bottom
  let w (k) := (N k col:ℂ)
  let Q (i : Fin 5) := ofFn (d+1) (fun k => N (i,k) col)
  let q (i : Fin 5) := ofFn (d+1) (fun k => w (i,k))
  have mapped (i) : (Q i).map (Int.castRingHom ℂ)=q i := by
    ext k
    by_cases hk : k<d+1
    · simp [Q,q,w,coeff_map,ofFn_coeff_eq_val_of_lt _ hk]
    · simp [Q,q,coeff_map,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
  have ker : M.map (Int.castRingHom ℂ) *ᵥ w=0 := by
    funext i
    have h := congrArg (fun m => (m : Matrix _ _ ℤ) i col) ann
    change (∑ j, (M i j:ℂ)*(N j col:ℂ))=0
    simpa only [Matrix.mul_apply,Matrix.zero_apply,Int.cast_sum,Int.cast_mul,Int.cast_zero] using congrArg (fun n : ℤ => (n:ℂ)) h
  have dq (i) : (q i).natDegree≤d := Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _)
  have same (r i j) :
      (p i).eval ((s r:ℂ)/(t r:ℂ))*(q j).eval ((s r:ℂ)/(t r:ℂ))=
      (p j).eval ((s r:ℂ)/(t r:ℂ))*(q i).eval ((s r:ℂ)/(t r:ℂ)) := by
    obtain ⟨c,_,truth⟩ := sample r
    have eqn := congrFun ker (r,i,j)
    rw [show M=sampleMatrix d s t v from rfl,sampleDot _ _ _ _ _ _ (nt r)] at eqn
    have h := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ (by exact_mod_cast nt r)))
    rw [truth,truth,mul_assoc,mul_assoc]; exact congrArg (c*·) h.symm
  obtain ⟨c,eqn⟩ := curveParameterInterpolationUnique d p q degree dq full free _ distinct many same
  have nc : c≠0 := by
    intro zero
    have hz := congrArg (fun P : ℂ[X] => P.coeff row.2.val) (eqn row.1)
    apply live
    exact_mod_cast (by simpa [q,w,zero,ofFn_coeff_eq_val_of_lt _ row.2.isLt] using hz : (N row col:ℂ)=0)
  refine ⟨Q,c,nc,fun i => (mapped i).trans (eqn i),fun i => Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _),?_⟩
  intro i k
  have size (j) := height j col
  simp only [Fintype.card_prod,Fintype.card_fin] at size
  by_cases hk : k<d+1
  · simpa [Q,ofFn_coeff_eq_val_of_lt _ hk] using size (i,⟨k,hk⟩)
  · rw [show (Q i).coeff k=0 from ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    simpa using (abs_nonneg _).trans (size row)

/-- Recover the homogeneous integral block from its original bounded
rows. Its common scale agrees on the entire projective line. -/
theorem curveIntegralParameterForms {ι : Type*} [Fintype ι] (d : ℕ)
    (F : Fin 5 → MvPolynomial (Fin 2) ℂ) (hom : ∀ i,(F i).IsHomogeneous d)
    (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z (F i)≠0)
    (s t : ι → ℤ) (nt : ∀ r,t r≠0) (v : ι → Fin 5 → ℤ) (H : ℝ) (one : 1≤H)
    (hs : ∀ r,|(s r:ℝ)|≤H) (ht : ∀ r,|(t r:ℝ)|≤H) (hv : ∀ r i,|(v r i:ℝ)|≤H)
    (distinct : Function.Injective (fun r => (s r:ℂ)/(t r:ℂ))) (many : 2*d<Fintype.card ι)
    (sample : ∀ r,∃ c : ℂ,c≠0 ∧ ∀ i,MvPolynomial.eval ![(s r:ℂ),(t r:ℂ)] (F i)=c*(v r i:ℂ)) :
    ∃ (A : Fin 5 → MvPolynomial (Fin 2) ℤ) (c : ℂ),c≠0 ∧
      (∀ i,MvPolynomial.map (Int.castRingHom ℂ) (A i)=MvPolynomial.C c*F i) ∧
      (∀ i,(A i).IsHomogeneous d) ∧ (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.aeval z (A i)≠0) ∧
      ∀ i k, abs (((MvPolynomial.aeval ![X,1] (A i) : ℤ[X]).coeff k):ℝ) ≤
        integralKernelHeight (5*(d+1)) (2*H^(d+1)) := by
  let p (i) : ℂ[X] := MvPolynomial.aeval ![X,1] (F i)
  have degree (i) : (p i).natDegree≤d := (hom i).natDegree_aeval_X_one_le
  have recover (i) : (p i).homogenize d=F i := homogenize_eq_of_isHomogeneous (hom i) rfl
  have full : ∃ i,(p i).natDegree=d ∧ p i≠0 := by
    obtain ⟨i,live⟩ := free ![1,0] (fun h => one_ne_zero (congrFun h 0))
    change MvPolynomial.aeval (![1,0] : Fin 2 → ℂ) (F i)≠0 at live
    rw [←recover,aeval_homogenize_one_zero,Algebra.algebraMap_self_apply] at live
    exact ⟨i,le_antisymm (degree i) (le_natDegree_of_ne_zero live),fun zero => live (by simp [zero])⟩
  have affine (z : ℂ) : ∃ i,(p i).eval z≠0 := by
    obtain ⟨i,live⟩ := free ![z,1] (fun h => one_ne_zero (congrFun h 1))
    change MvPolynomial.aeval (![z,1] : Fin 2 → ℂ) (F i)≠0 at live
    rw [←recover,aeval_homogenize_of_eq_one (degree i) _ rfl] at live
    exact ⟨i,live⟩
  have rows (r) : ∃ c : ℂ,c≠0 ∧ ∀ i,(p i).eval ((s r:ℂ)/(t r:ℂ))=c*(v r i:ℂ) := by
    obtain ⟨c,nc,values⟩ := sample r
    have nz : (t r:ℂ)≠0 := by exact_mod_cast nt r
    refine ⟨c/(t r:ℂ)^d,div_ne_zero nc (pow_ne_zero _ nz),fun i => ?_⟩
    have row := values i
    change MvPolynomial.aeval (![(s r:ℂ),(t r:ℂ)] : Fin 2 → ℂ) (F i)=_ at row
    rw [←recover,aeval_homogenize (degree i) _ nz] at row
    change (p i).eval ((s r:ℂ)/(t r:ℂ))*(t r:ℂ)^d=c*(v r i:ℂ) at row
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (pow_ne_zero _ nz)).mpr row
  obtain ⟨Q,c,nc,eqn,dQ,height⟩ := curveBoundedIntegralParameters d p degree full affine s t nt v H one hs ht hv distinct many rows
  let A (i : Fin 5) := (Q i).homogenize d
  have lift (i) : MvPolynomial.map (Int.castRingHom ℂ) (A i)=MvPolynomial.C c*F i := by
    dsimp only [A]
    rw [←homogenize_map,eqn,homogenize_C_mul,recover]
  refine ⟨A,c,nc,lift,fun i => isHomogeneous_homogenize _,?_,?_⟩
  · intro z nz
    obtain ⟨i,live⟩ := free z nz
    refine ⟨i,?_⟩
    change MvPolynomial.eval₂ (Int.castRingHom ℂ) z (A i)≠0
    rw [←MvPolynomial.eval_map,lift,map_mul,MvPolynomial.eval_C]
    exact mul_ne_zero nc live
  · intro i k
    dsimp only [A]
    rw [aeval_homogenize_X_one _ (dQ i)]
    exact height i k

end
end SquareFreeQuintic
