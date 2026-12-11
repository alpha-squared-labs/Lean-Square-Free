/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneLineRestriction
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlanePencilLineDegree
import Mathlib.Tactic

/-! Reconstruction of the degree-eight pencil. After choosing its
five residues on the coordinate lines, the two remainders still
satisfy the root congruences. Cancelling one copy of every
line leaves a pencil of cubics with four zeros on each line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k]
private abbrev P (n : ℕ) := MvPolynomial (Fin n) k

private theorem prodDegree {n : ℕ} (f : Fin 5 → P (k := k) n) (s : Finset (Fin 5))
    (nz : ∀ i∈s,f i≠0) : (∏ i∈s,f i).totalDegree=∑ i∈s,(f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,totalDegree_mul_of_isDomain (nz j (mem_insert_self ..))
      (prod_ne_zero_iff.mpr (fun i hi => nz i (mem_insert_of_mem hi))),ih (fun i hi => nz i (mem_insert_of_mem hi))]

private theorem restrictionDivides (a : Fin 5 → P (k := k) 3) (θ : Fin 5 → k)
    (distinct : Function.Injective θ) (N L : P (k := k) 3) {m : ℕ} (positive : 0<m)
    (root : ∀ j, a j^m∣N-C (θ j)*L) (i : Fin 5)
    (φ : P (k := k) 3 →ₐ[k] P (k := k) 2) (kill : φ (a i)=0)
    (rel : ∀ j l, j≠i → l≠i → j≠l → IsRelPrime (φ (a j)) (φ (a l))) :
    (∏ j∈univ.erase i, φ (a j))^m ∣ φ L ∧ φ N=C (θ i)*φ L := by
  have roots (j) : φ (a j)^m ∣ φ N-C (θ j)*φ L := by simpa using map_dvd φ (root j)
  have eqn := roots i
  rw [kill,zero_pow positive.ne',zero_dvd_iff,sub_eq_zero] at eqn
  refine ⟨?_,eqn⟩
  rw [← prod_pow]
  apply prod_dvd_of_isRelPrime
  · intro j hj l hl jl
    exact (rel j l (ne_of_mem_erase hj) (ne_of_mem_erase hl) jl).pow_left.pow_right
  · intro j hj
    obtain ⟨r,hr⟩ := roots j
    have diff : θ i-θ j≠0 := sub_ne_zero.mpr (distinct.ne (ne_of_mem_erase hj).symm)
    have h : C (θ i-θ j)*φ L=φ (a j)^m*r := by rw [←hr,eqn,map_sub]; ring
    refine ⟨C (θ i-θ j)⁻¹*r,?_⟩
    calc
      φ L = C (θ i-θ j)⁻¹*(C (θ i-θ j)*φ L) := by rw [←mul_assoc,←map_mul,inv_mul_cancel₀ diff,map_one,one_mul]
      _ = _ := by rw [h]; ring

private theorem scalarMultiple {n : ℕ} {f g : P (k := k) n} (nz : f≠0)
    (dv : f∣g) (bound : g.totalDegree≤f.totalDegree) : ∃ c : k, g=C c*f := by
  obtain ⟨u,rfl⟩ := dv
  by_cases h : u=0
  · exact ⟨0,by simp [h]⟩
  rw [totalDegree_mul_of_isDomain nz h] at bound
  have const := totalDegree_eq_zero_iff_eq_C.mp (show u.totalDegree=0 by omega)
  exact ⟨u.coeff 0,by conv_lhs => rw [const]; rw [mul_comm]⟩

/-- The five pencil equations with g = 8 and v = 2 give the
same five coefficients in the expressions for L and N. -/
theorem planeQuarticPencilReconstruction [IsAlgClosed k] (a : Fin 5 → MvPolynomial (Fin 3) k)
    (θ : Fin 5 → k) (N L : MvPolynomial (Fin 3) k)
    (nDeg : N.IsHomogeneous 8) (lDeg : L.IsHomogeneous 8)
    (linear : ∀ i,(a i).IsHomogeneous 1) (prime : ∀ i, Prime (a i))
    (separate : Pairwise fun i j => ¬a i∣a j) (distinct : Function.Injective θ)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (root : ∀ i, a i^2∣N-C (θ i)*L) :
    let A := fun i => ∏ j∈univ.erase i,a j
    ∃ c : Fin 5 → k, L=∑ i,C (c i)*A i^2 ∧ N=∑ i,C (θ i*c i)*A i^2 := by
  classical
  intro A
  let T := ∏ j,a j
  obtain ⟨φ,res⟩ := planeFiveLineRestrictions a linear prime separate position
  have kill (i) := (res i).1 (a i) |>.2 dvd_rfl
  have nz (i j : Fin 5) (ji : j≠i) : φ i (a j)≠0 := mt ((res i).1 _).mp (separate ji.symm)
  have degA (i) : (φ i (A i)).totalDegree=4 := by
    change (φ i (∏ j∈univ.erase i,a j)).totalDegree=4
    rw [map_prod,prodDegree _ _ (fun j hj => nz i j (ne_of_mem_erase hj))]
    rw [sum_congr rfl (g := fun _ => 1) (fun j hj => (res i).2.2.1 j (ne_of_mem_erase hj))]
    simp
  have alive (i) : φ i (A i)≠0 := by intro z; have := degA i; simp [z] at this
  have restrictRoot (i) : φ i (A i)^2 ∣ φ i L ∧ φ i N=C (θ i)*φ i L := by
    simpa only [A,map_prod] using restrictionDivides a θ distinct N L (by decide : 0<2)
      root i (φ i) (kill i) (res i).2.2.2
  have multiple (i) : ∃ c : k, φ i L=C c * φ i (A i)^2 := by
    apply scalarMultiple (pow_ne_zero _ (alive i)) (restrictRoot i).1
    rw [sq,totalDegree_mul_of_isDomain (alive i) (alive i),degA]
    exact ((res i).2.1 L).trans lDeg.totalDegree_le
  choose c hc using multiple
  let sectionP (s : Fin 5 → k) := ∑ j,C (s j)*A j^2
  have vanishOther (i j : Fin 5) (ij : i≠j) : a i∣A j := dvd_prod_of_mem a (mem_erase_of_ne_of_mem ij (mem_univ i))
  have restrictSection (i) (s : Fin 5 → k) : φ i (sectionP s)=C (s i)*φ i (A i)^2 := by
    simp only [sectionP,map_sum,map_mul,map_pow,algHom_C]
    apply sum_eq_single i
    · intro j _ ji
      rw [((res i).1 _).2 (vanishOther i j (Ne.symm ji))]; simp
    · simp
  let t := fun i => θ i*c i
  have rel : Pairwise fun i j => IsRelPrime (a i) (a j) := fun _ _ ne =>
    (prime _).irreducible.isRelPrime_iff_not_dvd.mpr (separate ne)
  have totalDivides (F : P (k := k) 3) (zero : ∀ i, φ i F=0) : T∣F :=
    Fintype.prod_dvd_of_isRelPrime rel fun i => ((res i).1 F).mp (zero i)
  obtain ⟨U,hU⟩ := totalDivides (N-sectionP t) (fun i => by
    rw [map_sub,restrictSection,(restrictRoot i).2,hc]; dsimp only [t]; rw [map_mul]; ring)
  obtain ⟨V,hV⟩ := totalDivides (L-sectionP c) (fun i => by rw [map_sub,restrictSection,hc,sub_self])
  have prodEq (i) : a i*A i=T := mul_prod_erase _ _ (mem_univ i)
  have copA (i) : IsRelPrime (a i) (A i) := IsRelPrime.prod_right fun j hj => rel (ne_of_mem_erase hj).symm
  have residualRoot (i) : a i^1∣U-C (θ i)*V := by
    have sec : a i^2∣ sectionP t-C (θ i)*sectionP c := by
      simp only [sectionP,mul_sum,←sum_sub_distrib]
      apply dvd_sum
      intro j _
      by_cases ji : j=i
      · subst j; simp [t,map_mul,mul_assoc]
      · exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (vanishOther i j (Ne.symm ji)) 2) _)
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (vanishOther i j (Ne.symm ji)) 2) _) _)
    have div : a i^2∣T*(U-C (θ i)*V) := by
      have eqn : T*(U-C (θ i)*V)=(N-C (θ i)*L)-(sectionP t-C (θ i)*sectionP c) := by
        linear_combination -hU+C (θ i)*hV
      exact eqn ▸ dvd_sub (root i) sec
    rw [←prodEq i,mul_assoc,sq,mul_dvd_mul_iff_left (prime i).ne_zero] at div
    simpa using (copA i).dvd_of_dvd_mul_left div
  have degreeT : T.totalDegree=5 := by
    rw [show T=∏ j,a j from rfl,prodDegree _ _ (fun i _ => (prime i).ne_zero)]
    simp [fun i => (linear i).totalDegree (prime i).ne_zero]
  have tNZ : T≠0 := prod_ne_zero_iff.mpr fun j _ => (prime j).ne_zero
  have secDeg (s : Fin 5 → k) : (sectionP s).totalDegree≤8 := by
    apply totalDegree_finsetSum_le
    intro j _
    have deg := MvPolynomial.IsHomogeneous.prod (univ.erase j) a (fun _ => 1) (fun i _ => linear i)
    have hom : (A j).IsHomogeneous 4 := by simpa [A] using deg
    exact ((hom.pow 2).C_mul _).totalDegree_le
  have small (F W : P (k := k) 3) (s : Fin 5 → k) (degree : F.IsHomogeneous 8)
      (eqn : F-sectionP s=T*W) : W.totalDegree≤3 := by
    by_cases z : W=0
    · simp [z]
    have bound := (totalDegree_sub F (sectionP s)).trans (max_le degree.totalDegree_le (secDeg s))
    rw [eqn,totalDegree_mul_of_isDomain tNZ z,degreeT] at bound
    omega
  have du := small N U t nDeg hU
  have dv := small L V c lDeg hV
  have residualZero (i) : φ i V=0 ∧ φ i U=0 := by
    obtain ⟨d,e⟩ := restrictionDivides a θ distinct U V (by decide : 0<1) residualRoot i (φ i) (kill i) (res i).2.2.2
    have divides : φ i (A i)∣φ i V := by simpa only [pow_one,A,map_prod] using d
    have vz : φ i V=0 := by
      by_contra ne
      have lower := totalDegree_le_of_dvd_of_isDomain divides ne
      have upper := ((res i).2.1 V).trans dv
      rw [degA] at lower; omega
    exact ⟨vz,by rw [e,vz,mul_zero]⟩
  have zero (W : P (k := k) 3) (bound : W.totalDegree≤3) (van : ∀ i,φ i W=0) : W=0 := by
    by_contra ne
    have le := totalDegree_le_of_dvd_of_isDomain (totalDivides W van) ne
    rw [degreeT] at le; omega
  rw [zero U du (fun i => (residualZero i).2),mul_zero,sub_eq_zero] at hU
  rw [zero V dv (fun i => (residualZero i).1),mul_zero,sub_eq_zero] at hV
  exact ⟨c,hV,hU⟩

/-- On the open set where all five coordinates are nonzero,
the ratio N/L is expressed by inverse-square sums. The
equation in time remains valid at zeros of N or L. -/
theorem planeQuarticInverseSquarePencil [IsAlgClosed k] (a : Fin 5 → MvPolynomial (Fin 3) k)
    (θ : Fin 5 → k) (N L : MvPolynomial (Fin 3) k)
    (nDeg : N.IsHomogeneous 8) (lDeg : L.IsHomogeneous 8)
    (linear : ∀ i,(a i).IsHomogeneous 1) (prime : ∀ i, Prime (a i))
    (separate : Pairwise fun i j => ¬a i∣a j) (distinct : Function.Injective θ)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (root : ∀ i, a i^2∣N-C (θ i)*L) :
    ∃ c : Fin 5 → k, (L≠0 → c≠0) ∧ ∀ x : Fin 3 → k, (∀ i,eval x (a i)≠0) →
      let d := ∑ i,c i/(eval x (a i))^2
      let n := ∑ i,θ i*c i/(eval x (a i))^2
      (eval x L≠0 → d≠0 ∧ eval x N/eval x L=n/d) ∧
      ∀ z : k, eval x L=z*eval x N ↔ d-z*n=0 := by
  classical
  obtain ⟨c,hL,hN⟩ := planeQuarticPencilReconstruction a θ N L nDeg lDeg linear prime
    separate distinct position root
  refine ⟨c,?_,?_⟩
  · intro nz zero
    apply nz
    simpa [zero] using hL
  intro x live d n
  let A (j) := eval x (a j)
  let T := ∏ j,A j
  have nzT : T^2≠0 := pow_ne_zero _ (prod_ne_zero_iff.mpr (fun j _ => live j))
  have evalSum (s : Fin 5 → k) :
      eval x (∑ i,C (s i)*(∏ j∈univ.erase i,a j)^2)=T^2*∑ i,s i/A i^2 := by
    simp only [map_sum,map_mul,map_pow,map_prod,eval_C,mul_sum]
    apply sum_congr rfl
    intro i _
    change s i*(∏ j∈univ.erase i,A j)^2=T^2*(s i/A i^2)
    rw [show T=A i*(∏ j∈univ.erase i,A j) from (mul_prod_erase _ _ (mem_univ i)).symm]
    field_simp [show A i≠0 from live i]
  have den : eval x L=T^2*d := hL ▸ evalSum c
  have num : eval x N=T^2*n := hN ▸ evalSum (fun i => θ i*c i)
  rw [den,num]
  constructor
  · intro ne
    have hd : d≠0 := right_ne_zero_of_mul ne
    exact ⟨hd,(div_eq_div_iff ne hd).mpr (by ring)⟩
  · intro z
    rw [sub_eq_zero,show z*(T^2*n)=T^2*(z*n) by ring]
    exact mul_right_inj' nzT


/-- With the original unspecified pencil degree and common line order.
The net degree λ+2=6 on the retained triple forces g=8, v=2. The
coefficients work simultaneously at every point of the torus. -/
theorem planeExceptionalQuarticPencil [IsAlgClosed k] {g v : ℕ}
    (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k)
    (N L : MvPolynomial (Fin 3) k) (I : Fin 3 ↪ Fin 5)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g)
    (proper : IsRelPrime N L) (order : 2≤v)
    (linear : ∀ i,(a i).IsHomogeneous 1) (prime : ∀ i,Prime (a i))
    (separate : Pairwise fun i j => ¬a i∣a j) (distinct : Function.Injective θ)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (root : ∀ i, a i^v*Q i=N-C (θ i)*L)
    (projected : (a (I 0)^(v-2)*Q (I 0)).totalDegree=6) :
    g=8 ∧ v=2 ∧ ∃ c : Fin 5 → k, (L≠0 → c≠0) ∧ ∀ x : Fin 3 → k, (∀ i,eval x (a i)≠0) →
      let d := ∑ i,c i/(eval x (a i))^2
      let n := ∑ i,θ i*c i/(eval x (a i))^2
      (eval x L≠0 → d≠0 ∧ eval x N/eval x L=n/d) ∧
      ∀ z : k, eval x L=z*eval x N ↔ d-z*n=0 := by
  let i := I 0
  let B := a i^(v-2)*Q i
  have nz : B≠0 := by
    intro z
    have eqn : B.totalDegree=6 := projected
    simp [z] at eqn
  have member : a i^2*B=N-C (θ i)*L := by
    rw [← root,show v=2+(v-2) by omega,pow_add]
    dsimp only [B]
    rw [mul_assoc]
  have da := (linear i).totalDegree (prime i).ne_zero
  have degree := (nDeg.sub (lDeg.C_mul (θ i))).totalDegree
    (member ▸ mul_ne_zero (pow_ne_zero _ (prime i).ne_zero) nz)
  rw [← member,totalDegree_mul_of_isDomain (pow_ne_zero _ (prime i).ne_zero) nz,
    sq,totalDegree_mul_of_isDomain (prime i).ne_zero (prime i).ne_zero,da,
    show B.totalDegree=6 from projected] at degree
  have ge : g=8 := by omega
  have maxOrder := planePencilLineDegree N L a Q θ lDeg (by omega) proper distinct linear prime separate position root
  have ve : v=2 := by omega
  subst g
  subst v
  exact ⟨rfl,rfl,planeQuarticInverseSquarePencil a θ N L nDeg lDeg linear prime separate distinct
    position (fun j => ⟨Q j,(root j).symm⟩)⟩


end
end SquareFreeQuintic
