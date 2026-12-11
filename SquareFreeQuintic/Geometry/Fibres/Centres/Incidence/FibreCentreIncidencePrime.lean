/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidenceEquations
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! The prime ideal of the family of lines through the projected surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- Substitute the minors of a variable point and a variable direction,
keeping the point coordinates in the coefficient ring. -/
def fibreCentrePointDirection : Pl →+* MvPolynomial (Fin 5) A₅ :=
  eval₂Hom (C.comp (C : ℂ →+* A₅))
    (fun s => C (X s.val.1)*X s.val.2 - X s.val.1*C (X s.val.2))

/-- The generic incidence ideal, obtained by imposing I on the point.
Its target is a polynomial ring over the coordinate ring of the cone. -/
def fibreCentreIncidenceIdeal (I : Ideal A₅) : Ideal Pl :=
  RingHom.ker ((map (Ideal.Quotient.mk I) (σ := Fin 5)).comp fibreCentrePointDirection)

/-- The incidence ideal of an integral cone is prime. -/
theorem fibreCentreIncidencePrime (I : Ideal A₅) [I.IsPrime] : (fibreCentreIncidenceIdeal I).IsPrime :=
  RingHom.ker_isPrime _

private theorem specialize (y u : Fin 5 → ℂ) (P : Pl) :
    eval u (map (eval y) (fibreCentrePointDirection P)) = eval (fibreCentreMinors y u) P := by
  unfold fibreCentrePointDirection
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p s ih => simp only [map_mul,map_sub,eval₂Hom_X',map_C,map_X,eval_C,eval_X,ih,fibreCentreMinors]

/-- For a prime cone ideal, membership in the generic incidence kernel
is exactly vanishing at all pairs of a cone point and a direction. -/
theorem fibreCentreIncidenceIdealIff (I : Ideal A₅) [I.IsPrime] (P : Pl) :
    P∈fibreCentreIncidenceIdeal I ↔
      ∀ y ∈ zeroLocus ℂ I, ∀ u : Fin 5 → ℂ, eval (fibreCentreMinors y u) P=0 := by
  let Q := fibreCentrePointDirection P
  have criterion : P∈fibreCentreIncidenceIdeal I ↔ ∀ d, Q.coeff d ∈ I := by
    change map (Ideal.Quotient.mk I) Q=0 ↔ _
    simp only [MvPolynomial.ext_iff,coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Ideal.Quotient.eq_zero_iff_mem]
  rw [criterion]
  constructor
  · intro co y hy u
    rw [←specialize]
    have eqn : map (eval y) Q=0 := by
      ext d
      rw [coeff_map]
      change eval y (Q.coeff d)=0
      exact hy _ (co d)
    rw [show fibreCentrePointDirection P=Q from rfl,eqn,map_zero]
  · intro van d
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
    intro y hy
    have eqn : map (eval y) Q=0 := MvPolynomial.funext fun u => by
      rw [map_zero]
      exact (specialize y u P).trans (van y hy u)
    rw [aeval_eq_eval]
    simpa only [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using congrArg (fun f : A₅ => f.coeff d) eqn

/-- Scaling the direction scales every minor. Each homogeneous component
of an incidence relation therefore belongs to the same prime kernel. -/
theorem fibreCentreIncidenceIdealHomogeneous (I : Ideal A₅) [I.IsPrime] (P : Pl)
    (mem : P∈fibreCentreIncidenceIdeal I) (d : ℕ) : homogeneousComponent d P∈fibreCentreIncidenceIdeal I := by
  apply (fibreCentreIncidenceIdealIff I _).mpr
  intro y hy u
  let p := fibreCentreMinors y u
  have scaled (t : ℂ) : fibreCentreMinors y (t • u) = t • p := by
    funext s
    simp only [p,fibreCentreMinors,Pi.smul_apply,smul_eq_mul]
    ring
  have vanish (t : ℂ) : eval (t • p) P=0 := by
    rw [←scaled]
    exact (fibreCentreIncidenceIdealIff I P).mp mem y hy (t • u)
  have polynomial : aeval (fun s => Polynomial.C (p s)*Polynomial.X) P=0 := by
    apply Polynomial.funext
    intro t
    simpa only [Pi.zero_apply,map_zero,zero_add,vanish,Polynomial.eval_zero] using
      eval_aeval_C_add_C_mul_X P 0 p t
  change eval p (homogeneousComponent d P)=0
  rw [←coeff_aeval_C_mul_X,polynomial,Polynomial.coeff_zero]

/-- A live two-by-two minor detects linear independence of the two vectors. -/
theorem fibreCentreMinorIndependent (y u : Fin 5 → ℂ) (i j : Fin 5) (live : y i*u j-u i*y j≠0)
    (a b : ℂ) (h : a • y+b • u=0) : a=0 ∧ b=0 := by
  have eqn k : a*y k+b*u k=0 := congrFun h k
  constructor
  · apply (mul_eq_zero.mp (show a*(y i*u j-u i*y j)=0 by
      linear_combination u j*eqn i-u i*eqn j)).resolve_right live
  · apply (mul_eq_zero.mp (show b*(y i*u j-u i*y j)=0 by
      linear_combination y i*eqn j-y j*eqn i)).resolve_right live

/-- Every resultant test lies in the prime ideal of the point-direction
parametrization, including at dependent or zero parameter pairs. -/
theorem fibreCentreIncidenceTestsInIdeal (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F∈I, ∀ d, homogeneousComponent d F∈I) :
    fibreCentreIncidenceTests I ⊆ fibreCentreIncidenceIdeal I := by
  intro P hP
  apply (fibreCentreIncidenceIdealIff I P).mpr
  intro y hy u
  obtain ⟨i,j,m,n,hm,hn,F,hF,degF,G,hG,degG,eqn⟩ := (show P∈fibreCentreIncidenceTests I from hP)
  by_cases zero : y i*u j-u i*y j=0
  · rw [eqn,fibreCentreIncidenceResultant,map_mul,fibreCentreOrientedValue,zero,zero_mul]
  · have hit : ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈I, aeval (a • y+b • u) F=0 :=
      ⟨1,0,.inl one_ne_zero,by simpa only [one_smul,zero_smul,add_zero] using (mem_zeroLocus_iff.mp hy)⟩
    exact (fibreCentreIncidenceTestsIff I hom y u (fibreCentreMinorIndependent y u i j zero)).mpr hit P hP

private theorem changeEndpoint (v w : Fin 5 → ℂ) (a b : ℂ) (pos : a≠0 ∨ b≠0) :
    ∃ u : Fin 5 → ℂ, fibreCentreMinors (a • v+b • w) u = fibreCentreMinors v w := by
  rcases pos with ha | hb
  · refine ⟨a⁻¹ • w,?_⟩
    funext s
    simp only [fibreCentreMinors,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp [ha]
    ring
  · refine ⟨(-b⁻¹) • v,?_⟩
    funext s
    simp only [fibreCentreMinors,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp [hb]
    ring

/-- On genuine lines the zero locus of the prime incidence ideal is exactly
the incidence set of the actual projected surface. The endpoint can be chosen
at any intersection, with a second vector preserving the given minors. -/
theorem fibreCentreSurfaceIncidencePrimeLocus {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (v w : Fin 5 → ℂ) (ind : ∀ a b : ℂ, a • v+b • w=0 → a=0 ∧ b=0) :
    fibreCentreMinors v w ∈ zeroLocus ℂ (fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal x)) ↔
      ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ ∀ F∈fibreCentreSurfaceIdeal x, aeval (a • v+b • w) F=0 := by
  let I := fibreCentreSurfaceIdeal x
  constructor
  · intro van
    apply (fibreCentreIncidenceTestsIff I (fibreCentreSurfaceHomogeneous x) v w ind).mp
    exact fun P hp => van P (fibreCentreIncidenceTestsInIdeal I (fibreCentreSurfaceHomogeneous x) hp)
  · rintro ⟨a,b,pos,lies⟩ P hP
    obtain ⟨u,eqn⟩ := changeEndpoint v w a b pos
    rw [←eqn]
    exact (fibreCentreIncidenceIdealIff I P).mp hP _ lies u

end
end SquareFreeQuintic
