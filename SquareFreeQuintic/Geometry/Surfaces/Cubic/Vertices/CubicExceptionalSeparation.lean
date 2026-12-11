/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalDirection
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalDirection
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! The degree-one right systems on a vertex line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
open scoped Polynomial
noncomputable section

local notation "S" => MvPolynomial (Fin 2) ℂ

private theorem linearIrreducible {P : S} (deg : P.IsHomogeneous 1) (nz : P≠0) :
    Irreducible P := by
  apply irreducible_of_totalDegree_eq_one (deg.totalDegree nz)
  intro c cd
  by_cases cn : c=0
  · exfalso
    apply nz
    ext m
    exact zero_dvd_iff.mp (cn ▸ cd m)
  · exact isUnit_iff_ne_zero.mpr cn

private theorem linearScale {G B : S} (h : Associated G B) :
    ∃ b : ℂ,b≠0 ∧ B=C b*G := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,bu,eq⟩ := isUnit_iff_eq_C_of_isReduced.mp (Units.isUnit u)
  exact ⟨b,bu.ne_zero,by rw [←hu,eq,mul_comm]⟩

private theorem twoLinearRows (P : S) (h : P.IsHomogeneous 1) :
    P=C (P.coeff (Finsupp.single 0 1))*X 0+C (P.coeff (Finsupp.single 1 1))*X 1 := by
  have e := (homogeneousComponent_of_mem h).symm.trans (homogeneousComponent_one_eq_sum P)
  simpa only [ite_true,Fin.sum_univ_two,Algebra.smul_def,MvPolynomial.algebraMap_eq] using e

private theorem binaryDeterminant {P Q : S} (hp : P.IsHomogeneous 1) (hq : Q.IsHomogeneous 1)
    (pn : P≠0) (qn : Q≠0) (notAssoc : ¬Associated P Q) :
    P.coeff (Finsupp.single 0 1)*Q.coeff (Finsupp.single 1 1)-
      P.coeff (Finsupp.single 1 1)*Q.coeff (Finsupp.single 0 1)≠0 := by
  intro zero
  let a := P.coeff (Finsupp.single 0 1)
  let b := P.coeff (Finsupp.single 1 1)
  let c := Q.coeff (Finsupp.single 0 1)
  let d := Q.coeff (Finsupp.single 1 1)
  change a*d-b*c=0 at zero
  have p : P=C a*X 0+C b*X 1 := twoLinearRows P hp
  have q : Q=C c*X 0+C d*X 1 := twoLinearRows Q hq
  have en : a≠0 ∨ b≠0 := by
    by_contra! h
    exact pn (by rw [p,h.1,h.2]; simp)
  have prop : ∃ u : ℂ,c=a*u ∧ d=b*u := by
    rcases en with an | bn
    · refine ⟨c/a,by field_simp,?_⟩
      field_simp
      linear_combination zero
    · refine ⟨d/b,?_,by field_simp⟩
      field_simp
      linear_combination -zero
  obtain ⟨u,cu,du⟩ := prop
  apply notAssoc
  apply (linearIrreducible hp pn).associated_of_dvd (linearIrreducible hq qn)
  refine ⟨C u,?_⟩
  rw [p,q,cu,du,map_mul,map_mul]
  ring

private theorem threeBinarySquares (P Q R : S)
    (hp : P.IsHomogeneous 1) (hq : Q.IsHomogeneous 1) (hr : R.IsHomogeneous 1)
    (pn : P≠0) (qn : Q≠0) (sep : ¬Associated P Q)
    (a b c : ℂ) (an : a≠0) (bn : b≠0)
    (eq : C a*P^2+C b*Q^2+C c*R^2=0) : False := by
  let i := (Finsupp.single 0 1 : Fin 2 →₀ ℕ)
  let j := (Finsupp.single 1 1 : Fin 2 →₀ ℕ)
  let f : S →ₐ[ℂ] ℂ[X] := aeval ![(1:ℂ[X]),Polynomial.X]
  have val (T : S) (h : T.IsHomogeneous 1) :
      f T=Polynomial.C (T.coeff i)+Polynomial.C (T.coeff j)*Polynomial.X := by
    rw [twoLinearRows T h]
    simp [f,i,j]
  have h := congrArg f eq
  have scalar (x : ℂ) : f (C x)=Polynomial.C x := aeval_C _ _
  simp only [map_add,map_mul,map_pow,map_zero,scalar,val P hp,val Q hq,val R hr] at h
  change Polynomial.C a*(Polynomial.C (P.coeff i)+Polynomial.C (P.coeff j)*Polynomial.X)^2+
    Polynomial.C b*(Polynomial.C (Q.coeff i)+Polynomial.C (Q.coeff j)*Polynomial.X)^2+
    Polynomial.C c*(Polynomial.C (R.coeff i)+Polynomial.C (R.coeff j)*Polynomial.X)^2=0 at h
  exact binarySquares an bn (binaryDeterminant hp hq pn qn sep) h

private theorem thirdIndex : ∀ i j : Fin 4,∃ k : Fin 4,k≠i ∧ k≠j := by decide

private theorem threeOtherIndices : ∀ i : Fin 4,∃ j k l : Fin 4,
    j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l := by decide

/-- At a vertex with a degree-one right system, the left linear forms, the
right linear forms, and the pairs with different indices have disjoint
roots in the respective comparisons. The cubic products are in the
original pencil with distinct root values. -/
theorem exceptionalLinearBlockSeparation (θ : Fin 4 → ℂ) (distinct : Function.Injective θ)
    (A B : Fin 4 → S) (aHom : ∀ i,(A i).IsHomogeneous 1) (bHom : ∀ i,(B i).IsHomogeneous 1)
    (aNe : ∀ i,A i≠0)
    (three : ∀ i j k,i≠j → i≠k → j≠k →
      ¬Associated (A i) (A j) ∨ ¬Associated (A i) (A k))
    (varies : ∃ i j,B i≠0 ∧ B j≠0 ∧ ¬Associated (B i) (B j))
    (pencil : ∀ i j k,
      C (θ j-θ k)*(A i)^2*B i+C (θ k-θ i)*(A j)^2*B j+C (θ i-θ j)*(A k)^2*B k=0) :
    (∀ i,B i≠0) ∧
      (∀ i j,i≠j → ¬Associated (A i) (A j) ∧ ¬Associated (B i) (B j) ∧
        ¬Associated (B i) (A j)) := by
  let R (i : Fin 4) := (A i)^2*B i
  have aPrime (i) : Prime (A i) := (linearIrreducible (aHom i) (aNe i)).prime
  have allDvd (G : S) (i j : Fin 4) (ne : i≠j) (hi : G∣R i) (hj : G∣R j) (k : Fin 4) :
      G∣R k := by
    have h := pencil i j k
    have eq : C (θ i-θ j)*R k= -(C (θ j-θ k)*R i+C (θ k-θ i)*R j) := by
      dsimp only [R]
      linear_combination h
    have div : G∣ C (θ i-θ j)*R k := by
      rw [eq]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hj _))
    have u := dvd_mul_of_dvd_right div (C ((θ i-θ j)⁻¹))
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr (distinct.ne ne)),map_one,one_mul] at u
  have noTwoZero (i j : Fin 4) (ne : i≠j) (bi : B i=0) (bj : B j=0) : False := by
    obtain ⟨k,l,hk,_,_⟩ := varies
    have hk' : (0:S)∣R k :=
      allDvd 0 i j ne (by simp [R,bi]) (by simp [R,bj]) k
    exact (mul_ne_zero (pow_ne_zero _ (aNe k)) hk) (zero_dvd_iff.mp hk')
  have noSquare (i j : Fin 4) (notSame : ¬Associated (A i) (A j))
      (bj : B j≠0) (h : (A i)^2∣R j) : False := by
    have no : ¬A i∣(A j)^2 := fun dv => notSame ((aPrime i).associated_of_dvd (aPrime j)
      ((aPrime i).dvd_of_dvd_pow dv))
    have div : (A i)^2∣B j := (aPrime i).pow_dvd_of_dvd_mul_left 2 no h
    have compare := totalDegree_le_of_dvd_of_isDomain div bj
    rw [pow_two,totalDegree_mul_of_isDomain (aNe i) (aNe i),(aHom i).totalDegree (aNe i),
      (bHom j).totalDegree bj] at compare
    omega
  have bNe (i : Fin 4) : B i≠0 := by
    intro bi
    obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := threeOtherIndices i
    have base : (A j)^2∣R i := by simp [R,bi]
    have atj : (A j)^2∣R j := dvd_mul_right _ _
    rcases three j k l jk jl kl with apart | apart
    · exact noSquare j k apart (fun bk => noTwoZero i k ki.symm bi bk)
        (allDvd _ i j ji.symm base atj k)
    · exact noSquare j l apart (fun bl => noTwoZero i l li.symm bi bl)
        (allDvd _ i j ji.symm base atj l)
  have aApart (i j : Fin 4) (ne : i≠j) : ¬Associated (A i) (A j) := by
    intro same
    obtain ⟨k,ki,kj⟩ := thirdIndex i j
    have apart := (three i j k ne ki.symm kj.symm).resolve_left (not_not_intro same)
    have fromJ : (A i)^2∣R j := (same.pow_pow (n := 2)).dvd.trans (dvd_mul_right _ _)
    exact noSquare i k apart (bNe k) (allDvd _ i j ne (dvd_mul_right _ _) fromJ k)
  have bPrime (i) : Prime (B i) := (linearIrreducible (bHom i) (bNe i)).prime
  have forced (i k : Fin 4) (d : B i∣R k) (apart : ¬Associated (B i) (A k)) :
      Associated (B i) (B k) := by
    apply (bPrime i).associated_of_dvd (bPrime k)
    rcases (bPrime i).dvd_or_dvd d with h | h
    · exact (apart ((bPrime i).associated_of_dvd (aPrime k) ((bPrime i).dvd_of_dvd_pow h))).elim
    · exact h
  have bApart (i j : Fin 4) (ne : i≠j) : ¬Associated (B i) (B j) := by
    intro same
    have common (k) : B i∣R k := allDvd _ i j ne (dvd_mul_left _ _)
      (same.dvd.trans (dvd_mul_left _ _)) k
    obtain ⟨u,v,_,_,uv⟩ := varies
    have find : ∃ k,¬Associated (B i) (B k) := by
      by_cases h : Associated (B i) (B u)
      · exact ⟨v,fun hv => uv (h.symm.trans hv)⟩
      · exact ⟨u,h⟩
    obtain ⟨k,ka⟩ := find
    have matchK : Associated (B i) (A k) := by
      by_contra apart
      exact ka (forced i k (common k) apart)
    have regular (l : Fin 4) (lk : l≠k) : Associated (B i) (B l) :=
      forced i l (common l) (fun eq => aApart l k lk (eq.symm.trans matchK))
    obtain ⟨l,m,n,lk,mk,nk,lm,ln,mn⟩ := threeOtherIndices k
    obtain ⟨a,an,ha⟩ := linearScale (regular l lk)
    obtain ⟨b,bn,hb⟩ := linearScale (regular m mk)
    obtain ⟨c,_,hc⟩ := linearScale (regular n nk)
    have h := pencil l m n
    rw [ha,hb,hc] at h
    have coeff :
        C ((θ m-θ n)*a)*(A l)^2+C ((θ n-θ l)*b)*(A m)^2+
          C ((θ l-θ m)*c)*(A n)^2=0 := by
      apply mul_right_cancel₀ (bNe i)
      simp only [map_mul]
      linear_combination h
    exact threeBinarySquares _ _ _ (aHom l) (aHom m) (aHom n) (aNe l) (aNe m) (aApart l m lm) _ _ _
      (mul_ne_zero (sub_ne_zero.mpr (distinct.ne mn)) an)
      (mul_ne_zero (sub_ne_zero.mpr (distinct.ne ln.symm)) bn) coeff
  refine ⟨bNe,fun i j ne => ⟨aApart i j ne,bApart i j ne,?_⟩⟩
  intro same
  obtain ⟨k,ki,kj⟩ := thirdIndex i j
  have jd : B i∣R j := by
    rw [show R j=(A j*A j)*B j by simp [R,pow_two]]
    exact same.dvd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have kd := allDvd _ i j ne (dvd_mul_left _ _) jd k
  exact bApart i k ki.symm (forced i k kd (fun eq => aApart j k kj.symm (same.symm.trans eq)))

private theorem scalarZeroOfDvd {p g : S} {c : ℂ}
    (no : ¬p∣g) (dv : p∣C c*g) : c=0 := by
  by_contra nz
  have h := dv.mul_right (C c⁻¹)
  rw [mul_right_comm,←map_mul,mul_inv_cancel₀ nz,map_one,one_mul] at h
  exact no h

/-- Disjoint roots give the two linear independence statements needed at
a vertex. Dividing a relation by the first left form forces the coefficient
of the only term without that form to vanish. -/
theorem exceptionalLinearBlockIndependence (A B C D : S)
    (ha : A.IsHomogeneous 1) (hb : B.IsHomogeneous 1)
    (hc : C.IsHomogeneous 1) (hd : D.IsHomogeneous 1)
    (an : A≠0) (bn : B≠0) (cn : C≠0) (dn : D≠0)
    (ab : ¬Associated A B) (cd : ¬Associated C D) (ad : ¬Associated A D) :
    LinearIndependent ℂ (![C,D] : Fin 2 → S) ∧
      LinearIndependent ℂ (![C*A,D*B,D*A] : Fin 3 → S) := by
  have Cprime := (linearIrreducible hc cn).prime
  have Dprime := (linearIrreducible hd dn).prime
  have Aprime := (linearIrreducible ha an).prime
  have Bprime := (linearIrreducible hb bn).prime
  have pair {x y : ℂ} (eq : MvPolynomial.C x*C+MvPolynomial.C y*D=0) : x=0 ∧ y=0 := by
    have h : C∣MvPolynomial.C y*D := by
      rw [eq_neg_of_add_eq_zero_right eq]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have hy := scalarZeroOfDvd (cd ∘ Cprime.associated_of_dvd Dprime) h
    rw [hy,map_zero,zero_mul,add_zero] at eq
    refine ⟨MvPolynomial.C_injective (Fin 2) ℂ ?_,hy⟩
    simpa using (mul_eq_zero.mp eq).resolve_right cn
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Algebra.smul_def,MvPolynomial.algebraMap_eq] at rel
    obtain ⟨x,y⟩ := pair rel
    fin_cases i <;> assumption
  · apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    have eq : MvPolynomial.C (c 0)*(C*A)+MvPolynomial.C (c 1)*(D*B)+
        MvPolynomial.C (c 2)*(D*A)=0 := by
      simpa [Fin.sum_univ_three,Algebra.smul_def,MvPolynomial.algebraMap_eq] using rel
    have move : MvPolynomial.C (c 1)*(D*B)=
        -((MvPolynomial.C (c 0)*C+MvPolynomial.C (c 2)*D)*A) := by
      linear_combination eq
    have h : A∣MvPolynomial.C (c 1)*(D*B) := by
      rw [move]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have no : ¬A∣D*B := fun div =>
      (Aprime.dvd_or_dvd div).elim (ad ∘ Aprime.associated_of_dvd Dprime)
        (ab ∘ Aprime.associated_of_dvd Bprime)
    have y := scalarZeroOfDvd no h
    have val : MvPolynomial.C (c 0)*C+MvPolynomial.C (c 2)*D=0 := by
      apply mul_right_cancel₀ an
      rw [y,map_zero,zero_mul,add_zero] at eq
      rw [zero_mul]
      linear_combination eq
    obtain ⟨x,z⟩ := pair val
    fin_cases i <;> assumption

end
end SquareFreeQuintic
