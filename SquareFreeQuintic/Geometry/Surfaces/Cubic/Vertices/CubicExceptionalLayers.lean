/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalHilbert
import all SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
import Mathlib.Tactic

/-! Independent layers of sections along the exceptional line. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset Submodule
open scoped Pointwise
noncomputable section
local notation "E" => RatFunc ℂ
local notation "F" => RatFunc (RatFunc ℂ)
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem triangularCoefficients {L : Type*} [Field L] [Algebra ℂ L] {ι : Type*} [Fintype ι]
    {m : ℕ} (P : Fin m → ι → L[X])
    (independent : ∀ k,LinearIndependent ℂ (fun i => (P k i).coeff 0))
    (c : Fin m → ι → ℂ)
    (order : X^m ∣ ∑ k : Fin m,∑ i,c k i • (X^k.val*P k i)) :
    ∀ k i,c k i=0 := by
  classical
  have zeroAt (k : ℕ) : ∀ hk : k < m,∀ i,c ⟨k,hk⟩ i=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk i
      let j : Fin m := ⟨k,hk⟩
      have low := X_pow_dvd_iff.mp order j.val j.isLt
      rw [finsetSum_coeff,Finset.sum_eq_single j] at low
      · rw [finsetSum_coeff] at low
        have first (t : ι) : (X^j.val*P j t).coeff j.val=(P j t).coeff 0 := by
          simpa only [zero_add] using coeff_X_pow_mul (P j t) j.val 0
        simp only [AddMonoidAlgebra.coeff_smul_apply,first] at low
        exact Fintype.linearIndependent_iff.mp (independent j) (c j) low i
      · intro l _ apart
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro t _
        by_cases earlier : l.val<k
        · rw [show c l t=0 from ih l.val earlier l.isLt t,zero_smul,coeff_zero]
        · have later : j.val<l.val := by
            have diff : j.val≠l.val := fun h => apart (Fin.ext h.symm)
            change k≠l.val at diff
            change k<l.val
            omega
          rw [AddMonoidAlgebra.coeff_smul_apply,X_pow_dvd_iff.mp (dvd_mul_right _ _) j.val later,smul_zero]
      · simp
  exact fun k i => zeroAt k.val k.isLt i

/-- The left linear system with only the coordinates in `S` retained. -/
def cubicRetainedLeft (a : Fin 5 → K) (S : Finset (Fin 5)) (i : Fin 5) : K :=
  if i∈S then a i else 0

private def scaleRestriction {D : Branch K} {p : Fin 5} (Q : CubicExceptionalArc D p) (m n : ℕ) :
    K →ₗ[ℂ] F :=
  (LinearMap.mulLeft ℂ (Q.leftScale^m*Q.rightScale^n)⁻¹).comp Q.fieldEquiv.toLinearMap

private abbrev polynomialInclusion : E[X] →ₐ[ℂ] F := IsScalarTower.toAlgHom ℂ E[X] F

private theorem vanishesAtVertex {D : Branch K} {p : Fin 5} (Q : CubicExceptionalArc D p)
    (i : Fin 5) (notPivot : i≠p) : X ∣ Q.left i := by
  apply X_dvd_iff.mpr
  rw [Q.leftConstant,Pi.single_eq_of_ne notPivot,map_zero]

private theorem restrictionOfRetained {D : Branch K} {p : Fin 5} (Q : CubicExceptionalArc D p)
    (S : Finset (Fin 5)) (omitted : p∉S) (m n : ℕ) :
    (span ℂ (biMonomialValues (cubicRetainedLeft D.a S) D.b m n)).map (scaleRestriction Q m n) ≤
      ((Ideal.span ({X^m} : Set E[X])).restrictScalars ℂ).map polynomialInclusion.toLinearMap := by
  let : Field F := inferInstance
  rw [Submodule.map_le_iff_le_comap]
  apply span_le.mpr
  rintro y ⟨I,J,hI,hJ,rfl⟩
  let a (i : Fin 5) : E[X] := if i∈S then Q.left i else 0
  have pows (i : Fin 5) : Q.fieldEquiv (cubicRetainedLeft D.a S i)=Q.leftScale*(polynomialInclusion (a i)) := by
    by_cases kept : i∈S <;> simp [cubicRetainedLeft,a,kept,Q.leftImage]
  have div (i : Fin 5) : X∣a i := by
    by_cases kept : i∈S
    · simp only [a,kept,ite_true]
      exact vanishesAtVertex Q i (fun eqn => omitted (eqn ▸ kept))
    · simp [a,kept]
  let P := ∏ i : Fin 5,a i^I i*(Q.right i)^J i
  have ident : scaleRestriction Q m n (∏ i : Fin 5,(cubicRetainedLeft D.a S i)^I i*D.b i^J i)=
      polynomialInclusion P := by
    have nz := mul_ne_zero (pow_ne_zero m Q.leftScale_ne) (pow_ne_zero n Q.rightScale_ne)
    change (Q.leftScale^m*Q.rightScale^n)⁻¹ * Q.fieldEquiv _ = _
    simp only [P,map_prod,map_mul,map_pow,pows,Q.rightImage,mul_pow]
    simp_rw [mul_mul_mul_comm (Q.leftScale^_) _ (Q.rightScale^_) _]
    simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hI,hJ]
    rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
    rfl
  have inIdeal : P∈Ideal.span ({X^m} : Set E[X]) := by
    apply Ideal.mem_span_singleton.mpr
    dsimp only [P]
    rw [Finset.prod_mul_distrib,←hI,←Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (div i) _).mul_right _
  exact (Submodule.mem_comap (f := scaleRestriction Q m n)).mpr ⟨P,inIdeal,ident.symm⟩

private theorem retainedSpanLe (a : Fin 5 → K) (S : Finset (Fin 5)) :
    span ℂ (Set.range (cubicRetainedLeft a S)) ≤ span ℂ (Set.range a) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i∈S
  · simpa only [cubicRetainedLeft,hi,ite_true] using
      (subset_span (Set.mem_range_self i) : a i∈span ℂ (Set.range a))
  · simp [cubicRetainedLeft,hi]

private theorem chooseLayerMonomials (a b : Fin 5 → E) (k n R : ℕ)
    (enough : R≤biHilbert a b k n) :
    ∃ I J : Fin R → Fin 5 → ℕ, (∀ t,∑ i,I t i=k) ∧ (∀ t,∑ i,J t i=n) ∧
      LinearIndependent ℂ (fun t : Fin R => ∏ i,a i^(I t i)*b i^(J t i)) := by
  let S := biMonomialValues a b k n
  have : Module.Finite ℂ (span ℂ S) := Module.Finite.of_fg (fg_span (finiteBiMonomials _ _ _ _))
  obtain ⟨f,mem,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let e : Fin R ↪ Fin (Module.finrank ℂ (span ℂ S)) := Fin.castLEEmb enough
  choose I J ha hb val using fun t : Fin R => (show f (e t)∈biMonomialValues a b k n from mem (e t))
  exact ⟨I,J,ha,hb,(funext val : f ∘ e = _) ▸ ind.comp e e.injective⟩

set_option maxHeartbeats 1000000 in
/-- A lower bound for the residue space in each transverse order gives
independent columns in the actual bidegree. The first `M` orders may be
discarded, and all other omitted vertices have full order on each column. -/
theorem cubicExceptionalHilbertAugmentationOfRows (D : Branch K) (S : Finset (Fin 5))
    {ι : Type} [Fintype ι] (p : ι ↪ Fin 5) (omitted : ∀ u,p u∉S)
    (Q : ∀ u,CubicExceptionalArc D (p u)) (M m n R : ℕ)
    (enough : ∀ u k,M≤k → R≤biHilbert
      (cubicRetainedLeft (fun i => ((Q u).left i).coeff 1) S) (fun i => ((Q u).right i).coeff 0) k n) :
    biHilbert (cubicRetainedLeft D.a S) D.b (M+m) n+Fintype.card ι*(m*R)≤
      biHilbert D.a D.b (M+m) n := by
  classical
  let : Field E := inferInstance
  let : Field F := inferInstance
  let a := cubicRetainedLeft D.a S
  let W := span ℂ (biMonomialValues a D.b (M+m) n)
  let V := span ℂ (biMonomialValues D.a D.b (M+m) n)
  have included (k : ℕ) : span ℂ (biMonomialValues a D.b k n) ≤ span ℂ (biMonomialValues D.a D.b k n) := by
    rw [biMonomialSpanPowers,biMonomialSpanPowers]
    exact mul_le_mul_left (pow_le_pow_left' (retainedSpanLe D.a S) k) _
  have WV : W≤V := included _
  have finite : Module.Finite ℂ V := Module.Finite.of_fg (fg_span (finiteBiMonomials _ _ _ _))
  let ρ := ι × Fin m × Fin R
  let k (j : Fin m) := M+j.val
  let l (u : ι) (i : Fin 5) := cubicRetainedLeft (fun i => ((Q u).left i).coeff 1) S i
  let b (u : ι) (i : Fin 5) := ((Q u).right i).coeff 0
  choose I J ht hu ind using fun u (j : Fin m) =>
    chooseLayerMonomials (l u) (b u) (k j) n R (enough u _ (Nat.le_add_right ..))
  let monomial (z : ρ) := ∏ i,a i^(I z.1 z.2.1 z.2.2 i)*D.b i^(J z.1 z.2.1 z.2.2 i)
  let column (z : ρ) := (D.a (p z.1))^(m-z.2.1.val)*monomial z
  have degrees (j : Fin m) : m-j.val+k j=M+m := by dsimp [k]; omega
  have inV (z : ρ) : column z∈V := by
    let A := span ℂ (Set.range D.a)
    let B := span ℂ (Set.range D.b)
    have data : monomial z∈biMonomialValues a D.b (k z.2.1) n :=
      ⟨I z.1 z.2.1 z.2.2,J z.1 z.2.1 z.2.2,ht z.1 z.2.1 z.2.2,hu z.1 z.2.1 z.2.2,rfl⟩
    have h : monomial z∈span ℂ (biMonomialValues D.a D.b (k z.2.1) n) :=
      included _ (subset_span data)
    rw [biMonomialSpanPowers] at h
    change monomial z∈A^(k z.2.1)*B^n at h
    have val := Submodule.mul_mem_mul (A.pow_mem_pow (subset_span (Set.mem_range_self (p z.1))) (m-z.2.1.val)) h
    rw [←mul_assoc,←pow_add,degrees] at val
    simpa only [V,biMonomialSpanPowers] using val
  let f := W.mkQ.comp V.subtype
  let cols (z : ρ) : f.range := ⟨W.mkQ (column z),⟨⟨column z,inV z⟩,rfl⟩⟩
  have independence : LinearIndependent ℂ cols := by
    apply LinearIndependent.of_comp f.range.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro c h z
    have rel : (∑ t : ρ,c t • column t)∈W := by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ (∑ t : ρ,c t • column t)=0
      change (∑ t : ρ,c t • W.mkQ (column t))=0 at h
      simpa only [map_sum,map_smul] using h
    let u := z.1
    let A := (Q u).left
    let B := (Q u).right
    let ψ := scaleRestriction (Q u) (M+m) n
    let Ar (i : Fin 5) : E[X] := if i∈S then A i else 0
    let L (i : Fin 5) := (Ar i).divX
    have ar0 (i : Fin 5) : (Ar i).coeff 0=0 := by
      by_cases hi : i∈S
      · have np : i≠p u := fun eq => omitted u (eq ▸ hi)
        simp only [Ar,hi,ite_true,A,(Q u).leftConstant,Pi.single_eq_of_ne np,map_zero]
      · simp [Ar,hi]
    have factored (i : Fin 5) : Ar i=X*L i := by simpa only [ar0,C_0,add_zero] using (X_mul_divX_add (Ar i)).symm
    have tangent (i : Fin 5) : (L i).coeff 0=l u i := by
      by_cases hi : i∈S <;> simp [L,Ar,l,cubicRetainedLeft,hi,A]
    let row (t : ρ) := ∏ i,L i^(I t.1 t.2.1 t.2.2 i)*B i^(J t.1 t.2.1 t.2.2 i)
    let P (t : ρ) : E[X] := (A (p t.1))^(m-t.2.1.val)*(X^(k t.2.1)*row t)
    have evalLeft (i : Fin 5) : (Q u).fieldEquiv (a i)=(Q u).leftScale*polynomialInclusion (Ar i) := by
      by_cases hi : i∈S <;> simp [a,cubicRetainedLeft,Ar,A,hi,(Q u).leftImage]
    have evalMonomial (t : ρ) :
        (Q u).fieldEquiv (monomial t)=((Q u).leftScale^(k t.2.1)*(Q u).rightScale^n)*
          polynomialInclusion (X^(k t.2.1)*row t) := by
      have product : (∏ i,Ar i^(I t.1 t.2.1 t.2.2 i)*B i^(J t.1 t.2.1 t.2.2 i)) = X^(k t.2.1)*row t := by
        simp_rw [factored,mul_pow,mul_assoc]
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ht]
      have mapped := congrArg polynomialInclusion product
      simp only [map_prod,map_mul,map_pow] at mapped
      simp only [monomial,map_prod,map_mul,map_pow,evalLeft,(Q u).rightImage,mul_pow]
      simp_rw [mul_mul_mul_comm ((Q u).leftScale^_) _ ((Q u).rightScale^_) _]
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum,ht,hu]
      exact congrArg (fun v : F => ((Q u).leftScale^(k t.2.1)*(Q u).rightScale^n)*v) mapped
    have eval (t : ρ) : ψ (column t)=polynomialInclusion (P t) := by
      have good := mul_ne_zero (pow_ne_zero (M+m) (Q u).leftScale_ne) (pow_ne_zero n (Q u).rightScale_ne)
      change ((Q u).leftScale^(M+m)*(Q u).rightScale^n)⁻¹ * (Q u).fieldEquiv (column t)=_
      simp only [column,map_mul,map_pow,(Q u).leftImage,evalMonomial,mul_pow,P]
      calc
        _ = ((Q u).leftScale^(M+m)*(Q u).rightScale^n)⁻¹ *
            ((((Q u).leftScale^(m-t.2.1.val)*(Q u).leftScale^(k t.2.1))*(Q u).rightScale^n) *
              (polynomialInclusion (A (p t.1))^(m-t.2.1.val)*
                (polynomialInclusion X ^ k t.2.1 * polynomialInclusion (row t)))) := by
          simp only [A,polynomialInclusion,IsScalarTower.coe_toAlgHom']
          ring
        _ = _ := by rw [←pow_add,degrees,←mul_assoc,inv_mul_cancel₀ good,one_mul]
    obtain ⟨T,hT,eqn⟩ := restrictionOfRetained (Q u) S (omitted u) (M+m) n
      (Submodule.mem_map_of_mem rel : ψ (∑ t : ρ,c t • column t)∈W.map ψ)
    have eqn' : T=∑ t : ρ,c t • P t := by
      apply (IsFractionRing.injective E[X] F)
      have val : polynomialInclusion T=ψ (∑ t : ρ,c t • column t) := eqn
      change polynomialInclusion T=polynomialInclusion _
      rw [val,map_sum,map_sum]
      simp only [map_smul,eval]
    have order : X^(M+m)∣∑ t : ρ,c t • P t := eqn' ▸ (Ideal.mem_span_singleton.mp hT)
    have other (u' : ι) (apart : u'≠u) (j : Fin m) (t : Fin R) : X^(M+m)∣P (u',j,t) := by
      have h := pow_dvd_pow_of_dvd (vanishesAtVertex (Q u) (p u') (p.injective.ne apart)) (m-j.val)
      have combined := mul_dvd_mul h (dvd_mul_right (X^(k j)) (row (u',j,t)))
      rwa [←pow_add,degrees] at combined
    rw [Fintype.sum_prod_type] at order
    have removed : X^(M+m)∣∑ u' ∈ univ.erase u,∑ t : Fin m × Fin R,c (u',t.1,t.2) • P (u',t.1,t.2) := by
      refine Finset.dvd_sum fun u' h => Finset.dvd_sum fun t _ => ?_
      rw [Algebra.smul_def]
      exact dvd_mul_of_dvd_right (other u' (Finset.mem_erase.mp h).1 t.1 t.2) _
    rw [←Finset.add_sum_erase _ _ (mem_univ u)] at order
    have own := (dvd_add_left removed).mp order
    rw [Fintype.sum_prod_type] at own
    let G (j : Fin m) (t : Fin R) : E[X] := (A (p u))^(m-j.val)*row (u,j,t)
    have eqG (j : Fin m) (t : Fin R) : P (u,j,t)=X^M*(X^j.val*G j t) := by
      simp only [P,G,k,pow_add]
      ring
    have first : (∑ j : Fin m,∑ t : Fin R,c (u,j,t) • P (u,j,t)) =
        X^M*(∑ j : Fin m,∑ t : Fin R,c (u,j,t) • (X^j.val*G j t)) := by
      simp only [eqG,Finset.mul_sum,Algebra.smul_def]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [first,pow_add] at own
    have enoughOrder := (mul_dvd_mul_iff_left (pow_ne_zero M (X_ne_zero : (X:E[X])≠0))).mp own
    have atP : (A (p u)).coeff 0=1 := by rw [(Q u).leftConstant,Pi.single_eq_same,map_one]
    have rows (j : Fin m) : LinearIndependent ℂ (fun t => (G j t).coeff 0) := by
      have vals (t : Fin R) : (G j t).coeff 0=∏ i,l u i^(I u j t i)*b u i^(J u j t i) := by
        change constantCoeff (G j t)=_
        simp only [G,row,map_mul,map_pow,map_prod,constantCoeff_apply,tangent,atP,one_pow,one_mul]
        rfl
      exact (funext vals).symm ▸ ind u j
    exact triangularCoefficients G rows (fun j t => c (u,j,t)) enoughOrder z.2.1 z.2.2
  have dim := f.finrank_range_add_finrank_ker
  have ker : f.ker=W.comap V.subtype := by
    ext x
    exact Submodule.Quotient.mk_eq_zero W
  rw [ker,(Submodule.comapSubtypeEquivOfLe WV).finrank_eq] at dim
  have count := independence.fintype_card_le_finrank
  simp only [ρ,Fintype.card_prod,Fintype.card_fin] at count
  change Module.finrank ℂ W+_≤Module.finrank ℂ V
  omega

/-- At each omitted vertex there are `m` successive independent layers,
each containing `n+1` independent cofactor sections. -/
theorem cubicExceptionalHilbertAugmentation (D : Branch K) (S : Finset (Fin 5)) (v : Fin 5)
    (kept : v∈S) {ι : Type} [Fintype ι] (p : ι ↪ Fin 5) (omitted : ∀ u,p u∉S)
    (Q : ∀ u,CubicExceptionalArc D (p u)) (m n : ℕ) :
    biHilbert (cubicRetainedLeft D.a S) D.b m n+Fintype.card ι*(m*(n+1))≤biHilbert D.a D.b m n := by
  classical
  let : Field E := inferInstance
  simpa only [Nat.zero_add] using cubicExceptionalHilbertAugmentationOfRows D S p omitted Q 0 m n (n+1)
    (fun u k _ => by
      obtain ⟨i,j,_,_,jn,tr⟩ := (Q u).rightNonconstant
      let l := cubicRetainedLeft (fun i => ((Q u).left i).coeff 1) S
      let b (i : Fin 5) := ((Q u).right i).coeff 0
      let A := span ℂ (Set.range l)
      let B := span ℂ (Set.range b)
      let V := span ℂ (biMonomialValues l b k n)
      have fin : Module.Finite ℂ V := Module.Finite.of_fg (fg_span (finiteBiMonomials _ _ _ _))
      have ln : l v≠0 := by
        simp only [l,cubicRetainedLeft,kept,ite_true]
        exact (Q u).leftLinear_ne v (fun e => omitted u (e ▸ kept))
      let g := LinearMap.mulLeft ℂ ((l v)^k)
      have gi : Function.Injective g := mul_right_injective₀ (pow_ne_zero _ ln)
      let cols (t : Fin (n+1)) : V := ⟨g (b i^t.val*b j^(n-t.val)),by
        change l v^k*(b i^t.val*b j^(n-t.val))∈span ℂ (biMonomialValues l b k n)
        rw [biMonomialSpanPowers]
        have prod := mul_mem_mul (B.pow_mem_pow (subset_span (Set.mem_range_self i)) t.val)
          (B.pow_mem_pow (subset_span (Set.mem_range_self j)) (n-t.val))
        rw [←pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp t.isLt)] at prod
        exact mul_mem_mul (A.pow_mem_pow (subset_span (Set.mem_range_self v)) k) prod⟩
      have ind : LinearIndependent ℂ cols := LinearIndependent.of_comp V.subtype
        ((cofactorPowersIndependent jn tr n).map' g (LinearMap.ker_eq_bot.mpr gi))
      simpa only [Fintype.card_fin,biHilbert] using ind.fintype_card_le_finrank)

end
end SquareFreeQuintic
