/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySupportCycle
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryBranchIncidence
import Mathlib.Tactic

/-! The two ray deductions from the individual vertex and line coefficients. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Fin.NatCast
noncomputable section

/-- A missing support contributes zero. For a contained support use the signed
coefficient of its unique cone prime, with base coordinates placed first. -/
def fibreBoundarySignedWeight {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (θ : Fin 5 → ℂ) (d h : ℕ) (S : Finset (Fin 5)) : ℤ := by
  classical
  let f := fibreBoundaryConeRelation θ d h
  exact if S∈fibreBoundaryConeSupports x then
    conePairLocalEuler (fibreBoundaryProductCone x⊔Ideal.span {f 2}) (f 3) (f 4) (fibreBoundarySupportPoint S) else 0

private def pairs (ρ : Equiv.Perm (Fin 5)) (k : Fin 2 × Fin 5) : Finset (Fin 5) :=
  {ρ k.2,ρ (k.2+((k.1.val+1 : ℕ):Fin 5))}

private theorem pairList (ρ : Equiv.Perm (Fin 5)) :
    Function.Injective (pairs ρ) ∧ univ.image (pairs ρ) = (univ : Finset (Finset (Fin 5))).filter (fun S => S.card=2) := by
  classical
  have distinct : ∀ (i : Fin 5) (j : Fin 2),i≠i+((j.val+1:ℕ):Fin 5) := by decide
  have mapPair (k : Fin 2 × Fin 5) : (pairs ρ k).map ρ.symm.toEmbedding=pairs (Equiv.refl _) k := by simp [pairs]
  have inj : Function.Injective (pairs (Equiv.refl _)) := by decide
  refine ⟨fun a b e => inj (by rw [←mapPair a,←mapPair b,e]),?_⟩
  ext S; simp only [mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨k,rfl⟩; exact card_pair (ρ.injective.ne (distinct k.2 k.1))
  · intro two
    obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp two
    obtain ⟨k,eqn,_⟩ := fibreBoundaryLineOrbits.1 (ρ.symm a) (ρ.symm b) (ρ.symm.injective.ne ab)
    refine ⟨(k.2,k.1),?_⟩
    simpa [pairs] using (congrArg (Finset.map ρ.toEmbedding) eqn).symm

private theorem weightSum (H : Finset (Finset (Fin 5))) (sizes : ∀ S∈H,S.card=1 ∨ S.card=2)
    (w : Finset (Fin 5) → ℝ) (ρ : Equiv.Perm (Fin 5)) (a b : ℝ) :
    let W (S : Finset (Fin 5)) := if S∈H then w S else 0
    (∑ S∈H, w S*(if S.card=1 then a else b)) =
      (∑ i : Fin 5,W {i})*a + (∑ j : Fin 2,∑ i : Fin 5,W (pairs ρ (j,i)))*b := by
  classical
  intro W
  let vertices := (univ : Finset (Fin 5)).image (fun i => ({i} : Finset (Fin 5)))
  let lines := univ.image (pairs ρ)
  have inj : Function.Injective (fun i : Fin 5 => ({i} : Finset (Fin 5))) := by intro i j eqn; simpa using eqn
  have vertex (S : Finset (Fin 5)) : S∈vertices ↔ S.card=1 := by
    rw [card_eq_one]
    simp only [vertices,mem_image,mem_univ,true_and]
    exact exists_congr fun i => eq_comm
  have line (S : Finset (Fin 5)) : S∈lines ↔ S.card=2 := by simp [lines,(pairList ρ).2]
  have dis : Disjoint vertices lines := disjoint_left.mpr fun h v l => by have := (vertex h).mp v; have := (line h).mp l; omega
  have incl : H⊆vertices∪lines := fun S h => mem_union.mpr ((sizes S h).imp (vertex S).mpr (line S).mpr)
  let value (S : Finset (Fin 5)) := W S*(if S.card=1 then a else b)
  calc
    _ = ∑ S∈H,value S := sum_congr rfl fun S h => by simp [value,W,h]
    _ = ∑ S∈vertices∪lines,value S := sum_subset incl (fun S _ outside => by simp [value,W,outside])
    _ = (∑ S∈vertices,W S*a)+(∑ S∈lines,W S*b) := by
      rw [sum_union dis]
      exact congrArg₂ (·+·) (sum_congr rfl fun S h => by simp [value,(vertex S).mp h])
        (sum_congr rfl fun S h => by simp [value,show S.card≠1 by have := (line S).mp h; omega])
    _ = _ := by
      rw [←sum_mul,←sum_mul,show vertices=_ from (rfl : vertices=univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5)))),
        show lines=_ from (rfl : lines=univ.image (pairs ρ)),sum_image (fun _ _ _ _ e => inj e),
        sum_image (fun _ _ _ _ e => (pairList ρ).1 e),Fintype.sum_prod_type]

/-- The global formula only needs the numerical signed weight of each of the five
vertices and ten unordered lines. Absent components use their zero extension. -/
theorem fibreBoundaryRayOfSupportWeights {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (degrees : ℕ → ℕ) (mixed : MixedDegrees D 3 degrees) (dim : Algebra.trdeg ℂ K=3) (left : Bool)
    (e μ : ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ) :
    let x := if left then D.a else D.b
    let d : ℕ := if left then 2 else 1
    let h : ℕ := if left then 1 else 2
    let W := fibreBoundarySignedWeight x D.θ d h
    projectedDegree x 2 e →
    (∀ p,W {p}=((if left then 4 else 2 : ℕ)*μ : ℕ)) →
    (∀ (i : Fin 5) (j : Fin 2),W {ρ i,ρ (i+((j.val+1:ℕ):Fin 5))}=((if left then 2 else 4 : ℕ)*m i j : ℕ)) →
    ∀ j : ℕ,0<j → fibreBoundaryRayContribution D left μ (∑ t : Fin 2,∑ i : Fin 5,m i t) j := by
  classical
  intro x d h W surface vertices lines j hj
  let z := if left then D.b else D.a
  let A : ℕ := if left then 1 else j
  let B : ℕ := if left then j else 1
  have ha : 0<A := by cases left <;> simp [A,hj]
  have hb : 0<B := by cases left <;> simp [B,hj]
  have side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2) := by cases left <;> simp [x,z,d,h]
  have rel : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K := by rw [surface.1,dim]; norm_num
  have cycle := fibreBoundarySupportCycle D x z d h e side rel surface degrees mixed A B ha hb
  let H := fibreBoundaryConeSupports x
  let f := fibreBoundaryConeRelation D.θ d h
  let J := fibreBoundaryProductCone x⊔Ideal.span {f 2}
  let w (S) := (conePairLocalEuler J (f 3) (f 4) (fibreBoundarySupportPoint S):ℝ)
  have sum := weightSum H (fun S hs => (mem_filter.mp hs).2.1) w ρ ((B:ℝ)^3) (3*(A:ℝ)*B^2)
  have extended (S) : (if S∈H then w S else 0)=(W S:ℝ) := by
    change (if S∈H then w S else 0)=((if S∈H then conePairLocalEuler J (f 3) (f 4) (fibreBoundarySupportPoint S) else 0 : ℤ):ℝ)
    by_cases hs : S∈H <;> simp [hs,w]
  have vertexVal (i : Fin 5) : (if {i}∈H then w {i} else 0)=((if left then 4 else 2:ℕ):ℝ)*μ := by
    rw [extended,vertices]; push_cast; rfl
  have lineVal (t : Fin 2) (i : Fin 5) :
      (if pairs ρ (t,i)∈H then w (pairs ρ (t,i)) else 0)=((if left then 2 else 4:ℕ):ℝ)*m i t := by
    rw [extended,show W (pairs ρ (t,i))=_ from lines i t]; push_cast; rfl
  apply fibreBoundaryRayOfLocalCycle D degrees mixed left μ _ j hj (fibreBoundaryConeRayDegree A B)
  · exact fibreBoundaryConeComponentLimits D x d h e (side.imp (fun s => ⟨s.1,s.2.2⟩) (fun s => ⟨s.1,s.2.2⟩)) surface A B ha hb
  · dsimp only at cycle sum
    rw [sum] at cycle
    simp only [vertexVal,lineVal,←Finset.mul_sum] at cycle
    cases left <;> simp [A,B,d,h,x,Nat.cast_sum] at cycle ⊢ <;> linarith only [cycle]

/-- Comparison with the parameter multiplicities gives the two
integral-ray identities and bounds on the vertex and line weights. -/
theorem fibreBoundaryRaysOfParameterComparison {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (degrees : ℕ → ℕ) (mixed : MixedDegrees D 3 degrees) (dim : Algebra.trdeg ℂ K=3) (left : Bool) (e : ℕ) :
    let x := if left then D.a else D.b
    let d : ℕ := if left then 2 else 1
    let h : ℕ := if left then 1 else 2
    let W := fibreBoundarySignedWeight x D.θ d h
    projectedDegree x 2 e →
    (∀ p N, fibreBoundaryVertexComponentWeight x D.θ p d N → W {p}=N) →
    (∀ p q : Fin 5, p≠q → ∀ N, fibreBoundaryLineComponentWeight x D.θ p q d N → W {p,q}=N) →
    ∃ μ L : ℕ, μ≤e/2 ∧ 3*L≤5*e ∧ fibreBoundaryRayContribution D left μ L 1 ∧ fibreBoundaryRayContribution D left μ L 2 := by
  intro x d h W surface vertex line
  have orient : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1) := by cases left <;> simp [x,d]
  obtain ⟨ρ,μ,m,v,l,_,bv,bl,_⟩ := fibreBoundaryBranchIncidenceWeights D x d orient e surface
  have sd : (if d=2 then 4 else 2 : ℕ)=(if left then 4 else 2) := by cases left <;> decide
  have sl : (if d=2 then 2 else 4 : ℕ)=(if left then 2 else 4) := by cases left <;> decide
  have diff : ∀ (i : Fin 5) (j : Fin 2),i≠i+((j.val+1:ℕ):Fin 5) := by decide
  have rays := fibreBoundaryRayOfSupportWeights D degrees mixed dim left e μ ρ m surface
    (fun p => sd ▸ vertex p _ (v p).2)
    (fun i j => sl ▸ line _ _ (ρ.injective.ne (diff i j)) _ (l i j).2)
  exact ⟨μ,_,bv,bl,rays 1 (by decide),rays 2 (by decide)⟩

end
end SquareFreeQuintic
