/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexSectionOrders
import Mathlib.Tactic

/-! How the vertex equations force the crossed row shape. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

local notation "E" => RatFunc ℂ
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem independentProductEquation (b c x y : E) (l m d : ℂ)
    (ind : LinearIndependent ℂ (![b*x,c*y,c*x] : Fin 3 → E))
    (eq : b*(algebraMap ℂ E l*x)+c*(algebraMap ℂ E m*y+algebraMap ℂ E d*x)=0) :
    l=0 ∧ m=0 ∧ d=0 := by
  let : Field E := inferInstance
  let f : Fin 3 → ℂ := ![l,m,d]
  have val : ∑ i,f i • (![b*x,c*y,c*x] : Fin 3 → E) i=0 := by
    simp only [Fin.sum_univ_three,Algebra.smul_def]
    change (algebraMap ℂ E l)*(b*x)+(algebraMap ℂ E m)*(c*y)+(algebraMap ℂ E d)*(c*x)=0
    linear_combination eq
  have zero := Fintype.linearIndependent_iff.mp ind f val
  exact ⟨zero 0,zero 1,zero 2⟩

private theorem diagonalOnlyImpossible (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : sectionEquation D I P 2 1)
    (square : cubicCrossedNoSquares P)
    (mixed : ∀ i j : Fin 3,i≠j → cubicCrossedCoefficient P i i j=0)
    (pure : ∀ i,cubicCrossedPure P i=0) : False := by
  let A (w : Fin 3 → ℂ) := ∑ i,w i*cubicCrossedCoefficient P i i i
  let H : MvPolynomial (Fin 3) ℂ := ∏ j,X j
  have only (w : Fin 3 → ℂ) : cubicCrossedForm P w=C (A w)*H := by
    unfold cubicCrossedForm A
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have diff1 : i≠i+1 := by fin_cases i <;> decide
    have diff2 : i≠i+2 := by fin_cases i <;> decide
    rw [mixed i _ diff1,mixed i _ diff2,pure i]
    simp only [mul_zero,map_zero,zero_mul,add_zero]
    have cyc : H=X i*X (i+1)*X (i+2) := by
      dsimp only [H]
      rw [Fin.prod_univ_three]
      fin_cases i <;>
        norm_num [show (1+1 : Fin 3)=2 by decide,show (1+2 : Fin 3)=0 by decide,
          show (2+1 : Fin 3)=0 by decide,show (2+2 : Fin 3)=1 by decide] <;> ring
    rw [cyc]
    ring
  obtain ⟨live,eq⟩ := cubicCrossedTimePencil D full I hp square
  let u (i : Fin 3) := D.a (I 0)/D.a (I i)
  change aeval u (cubicCrossedForm P (fun _ => 1))≠0 at live
  change aeval u (cubicCrossedForm P (D.θ ∘ I))=D.n*aeval u (cubicCrossedForm P (fun _ => 1)) at eq
  rw [only,map_mul,aeval_C] at live
  simp only [only,map_mul,aeval_C] at eq
  have denom := left_ne_zero_of_mul live
  have same : algebraMap ℂ K (A (D.θ ∘ I))=D.n*algebraMap ℂ K (A (fun _ => 1)) := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul live)
    simpa only [mul_assoc] using eq
  have value : D.n=algebraMap ℂ K (A (D.θ ∘ I)/A (fun _ => 1)) := by
    rw [map_div₀]
    exact (eq_div_iff denom).mpr same.symm
  exact full.2.2.2 (value ▸ isAlgebraic_algebraMap _)

/-- The constant and linear vertex equations suffice to obtain all crossed
rows when the indicated right residues and their tangent products are
independent. The independence assertions refer to the same actual arcs. -/
theorem cubicCrossedShapeOfVertexProducts (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : sectionEquation D I P 2 1)
    (Q : ∀ v : Fin 3,CubicExceptionalArc D (I v))
    (right : ∀ v : Fin 3,LinearIndependent ℂ (fun i : {i : Fin 3 // i≠v} => ((Q v).right (I i)).coeff 0))
    (products : ∀ v : Fin 3,
      let j := v+1
      let k := v+2
      let b (i : Fin 3) := ((Q v).right (I i)).coeff 0
      let l (i : Fin 3) := ((Q v).left (I i)).coeff 1
      LinearIndependent ℂ (![b j*l j,b k*l k,b k*l j] : Fin 3 → E)) :
    cubicCrossedNoSquares P ∧ ∀ i,cubicCrossedPure P i≠0 := by
  let : Field E := inferInstance
  have square : cubicCrossedNoSquares P := fun i j ne =>
    cubicExceptionalNoSquaresAt D I j (Q j) P hp (right j) i ne
  refine ⟨square,?_⟩
  have link (v : Fin 3) (zero : cubicCrossedPure P (v+1)=0) :
      cubicCrossedPure P (v+2)=0 ∧
      cubicCrossedCoefficient P (v+1) (v+1) v=0 ∧ cubicCrossedCoefficient P (v+2) (v+2) v=0 := by
    let j := v+1
    let k := v+2
    let b (i : Fin 3) := ((Q v).right (I i)).coeff 0
    let l (i : Fin 3) := ((Q v).left (I i)).coeff 1
    have eq := cubicExceptionalSectionLinear D I v (Q v) P hp square
    change b j*(algebraMap ℂ E (cubicCrossedCoefficient P j j v)*l j+
      algebraMap ℂ E (cubicCrossedPure P j)*l k) +
      b k*(algebraMap ℂ E (cubicCrossedCoefficient P k k v)*l k+
      algebraMap ℂ E (cubicCrossedPure P k)*l j)=0 at eq
    rw [show cubicCrossedPure P j=0 from zero,map_zero,zero_mul,add_zero] at eq
    obtain ⟨z₁,z₂,z₃⟩ := independentProductEquation _ _ _ _ _ _ _ (products v) eq
    exact ⟨z₃,z₁,z₂⟩
  intro i bad
  have z0 : cubicCrossedPure P 0=0 := by
    fin_cases i
    · exact bad
    · exact (link 1 (link 0 bad).1).1
    · exact (link 1 bad).1
  have z1 : cubicCrossedPure P 1=0 := (link 2 z0).1
  have z2 : cubicCrossedPure P 2=0 := (link 0 z1).1
  have allPure (j : Fin 3) : cubicCrossedPure P j=0 := by fin_cases j <;> assumption
  have c0 := (link 0 z1).2
  have c1 := (link 1 z2).2
  have c2 := (link 2 z0).2
  have allMixed (j k : Fin 3) (ne : j≠k) : cubicCrossedCoefficient P j j k=0 := by
    fin_cases j <;> fin_cases k <;>
      first | contradiction | exact c0.1 | exact c0.2 | exact c1.1 | exact c1.2 | exact c2.1 | exact c2.2
  exact diagonalOnlyImpossible D full I P hp square allMixed allPure

end
end SquareFreeQuintic
