/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricPencilRoots
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- The normalized polar matrix on the five
generators pᵢ=eᵢ−eᵢ₊₁ at the tangent centers. -/
def quadricTangentGram : Matrix (Fin 5) (Fin 5) ℤ := fun i j =>
  if i=j then 0 else if i+1=j ∨ j+1=i then 1 else -1

/-- The tangencies and the relation ∑ pᵢ=0 determine the polar
matrix up to its common scale. Both possible non-diagonal distances are included. -/
theorem quadricTangentPolarForm (B : Matrix (Fin 5) (Fin 5) ℂ) (sym : B.IsSymm)
    (onQuadric : ∀ i, B i i=0)
    (tangent : ∀ i, B i (i+1)+B i (i+2)=0)
    (relation : ∀ i, ∑ j, B i j=0) :
    ∀ i j, B i j = B 0 1*(quadricTangentGram i j:ℂ) := by
  have symm (i j) : B i j = B j i := sym.apply j i
  let C := B 0 1
  have adjacent (i : Fin 5) : B i (i+1) = B (i+1) (i+2) := by
    have other (k : Fin 5) : B k (k+3)+B k (k+4)=0 := by
      have shifted : B k k+B k (k+1)+B k (k+2)+B k (k+3)+B k (k+4) = 0 := by
        have sum : (∑ j, B k (k+j))=0 := (Equiv.sum_comp (Equiv.addLeft k) (fun j => B k j)).trans (relation k)
        simpa only [Fin.sum_univ_five,add_zero,add_assoc] using sum
      linear_combination shifted - tangent k - onQuadric k
    have rel := other (i+2)
    have neg := tangent i
    rw [show i+2+3=i by fin_cases i <;> rfl,show i+2+4=i+1 by fin_cases i <;> rfl] at rel
    rw [symm (i+2) i,symm (i+2) (i+1)] at rel
    linear_combination neg-rel
  have const (i : Fin 5) : B i (i+1)=C := by
    have go (j : Fin 5) : B (j+1) (j+1+1) = B j (j+1) := by
      simpa only [add_assoc,show (1+1:Fin 5)=2 by decide] using (adjacent j).symm
    fin_cases i
    · rfl
    · exact go 0
    · exact (go 1).trans (go 0)
    · exact (go 2).trans ((go 1).trans (go 0))
    · exact (go 3).trans ((go 2).trans ((go 1).trans (go 0)))
  have far (i : Fin 5) : B i (i+2) = -C := by linear_combination tangent i - const i
  intro i j
  have options : ∀ i j : Fin 5, i=j ∨ j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 := by decide
  rcases options i j with rfl | rfl | rfl | rfl | rfl
  · simp [quadricTangentGram,onQuadric]
  · rw [const]; fin_cases i <;> norm_num [quadricTangentGram,C]
  · rw [symm,const]; fin_cases j <;> norm_num [quadricTangentGram,C]
  · rw [far]; fin_cases i <;> norm_num [quadricTangentGram,C]
  · rw [symm,far]; fin_cases j <;> norm_num [quadricTangentGram,C]

/-- The Gram square, the discriminant on p₀,…,p₃, and the five
coordinate covector evaluations of the inverse on the sum-zero space. -/
theorem quadricTangentGramCertificate :
    quadricTangentGram*quadricTangentGram = 5 • (1 : Matrix (Fin 5) (Fin 5) ℤ) - Matrix.of (fun _ _ => (1:ℤ)) ∧
    (quadricTangentGram.submatrix Fin.castSucc Fin.castSucc).det = 5 ∧
    ∀ i : Fin 5, ((quadricTangentGram i i - quadricTangentGram i (i-1) -
        quadricTangentGram (i-1) i + quadricTangentGram (i-1) (i-1):ℤ):ℚ)/5 = -2/5 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · norm_num [Matrix.det_fin_four,Matrix.submatrix_apply,quadricTangentGram,Fin.castSucc]
  · intro i; fin_cases i <;> norm_num [quadricTangentGram]

/-- At g=12 choose the omitted direction among the three tangent
sections. The sum of the local lengths on a single coordinate conic is
at most twelve, so the loss at each center is at most twelve. -/
theorem quadricTangentCenterMultiplicity (a b c Δ : ℤ) (_left : 4≤a) (_right : 4≤b) (_middle : 2≤c)
    (total : a+b+c ≤ 12) (ends : 2*a+2*b-8 ≤ Δ) (first : 2*a+2*c-4 ≤ Δ) (last : 2*b+2*c-4 ≤ Δ) :
    2*(a+b+c)-12 ≤ Δ := by omega

/-- Local Samuel multiplicity differences at the five centers and the
sum of all remaining contributions when HG=12 on the quadric. -/
structure QuadricTangentBaseLengths (d : ℕ) where
  a : Fin 5 → ℤ
  b : Fin 5 → ℤ
  c : Fin 5 → ℤ
  Δ : Fin 5 → ℤ
  outside : ℤ
  localData : ∀ i, 4≤a i ∧ 4≤b i ∧ 2≤c i ∧ a i+b i+c i≤12 ∧ 2*a i+2*b i-8≤Δ i ∧
    2*a i+2*c i-4≤Δ i ∧ 2*b i+2*c i-4≤Δ i
  degree : 120 ≤ outside + ∑ i, 2*(a i+b i+c i)
  self : (d:ℤ) = 8-4*12+outside+∑ i, Δ i

/-- The local estimates for (Iₙ,Iᵦ) yield J²≥20. The outside term
collects the remaining base points when summing the five conic degrees. -/
theorem quadricTangentSelfIntersection {d : ℕ} (lengths : QuadricTangentBaseLengths d) : 20≤d := by
  obtain ⟨a,b,c,Δ,outside,localData,degree,self⟩ := lengths
  have total : (∑ i, (2*(a i+b i+c i)-12)) ≤ ∑ i, Δ i := by
    apply sum_le_sum; intro i _
    obtain ⟨ha,hb,hc,all,ends,first,last⟩ := localData i
    exact quadricTangentCenterMultiplicity _ _ _ _ ha hb hc all ends first last
  rw [sum_sub_distrib] at total
  norm_num at total
  omega


/-- Assembly of the tangent case. The ruling parity, local
restrictions of the g=10 pencil, and Samuel multiplicities
at g=12 are explicit inputs from the surface. -/
theorem quadricTangentIntersectionModel (θ : Fin 5 → ℂ) (inj : Function.Injective θ)
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5), (∀ i, σ (θ i) = θ (π i)) ∧
      ∀ i, π (i+1) = π i+1 ∨ π (i+1) = π i-1)
    (g h d : ℕ) (degree : g=4+h) (base : 4≤d) (lower : 10≤g) (parity : Even g)
    (atTen : g=10 → ∃ (c : Fin 5 → ℂ) (A B : ℂ), (∀ i, c i ≠ 0) ∧
      (∀ i, c (i+2)/c (i+1) = A*(θ (i+1)-θ i)/(θ (i+2)-θ i)) ∧
      ∀ i, c (i+1)/c (i+2) = B*(θ (i+2)-θ (i+3))/(θ (i+1)-θ (i+3)))
    (atTwelve : g=12 → Nonempty (QuadricTangentBaseLengths d)) :
    (10≤h ∧ 4≤d) ∨ (8≤h ∧ 20≤d) := by
  have ten : g≠10 := by
    intro eqn
    obtain ⟨c,A,B,units,fwd,bwd⟩ := atTen eqn
    exact quadricTangentPencilObstruction θ inj orbit c units A B fwd bwd
  obtain ⟨k,hk⟩ := parity
  by_cases twelve : g=12
  · obtain ⟨lengths⟩ := atTwelve twelve
    exact Or.inr ⟨by omega,quadricTangentSelfIntersection lengths⟩
  · exact Or.inl ⟨by omega,base⟩

end
end SquareFreeQuintic
