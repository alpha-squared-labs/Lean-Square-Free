/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreGlobalHypersurface
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Tactic

/-! A nonempty open of simple parallel pencils for the primitive incidence equation. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

/-- Fix all chart entries except the third intercept. This is a parallel
pencil in the affine plane swept out by that intercept and the common direction. -/
def fibreCentreInterceptPencil (q : A₆) (z : Fin 5 → ℂ) : Polynomial ℂ :=
  (MvPolynomial.finSuccEquiv ℂ 5 q).map (eval z)

theorem fibreCentreInterceptPencilValue (q : A₆) (z : Fin 5 → ℂ) (b : ℂ) :
    (fibreCentreInterceptPencil q z).eval b=eval (Fin.cons b z) q :=
  (eval_eq_eval_mv_eval' z b q).symm

/-- On a nonempty principal open in the other five chart coordinates,
all intersection parameters are simple. Their number is the degree in
the varying intercept. The open can also avoid any prescribed hypersurface. -/
theorem fibreCentreSimpleInterceptPencils (q : A₆) (irr : Irreducible q) :
    ∃ Δ : A₅, Δ≠0 ∧ (∀ E : A₅, E≠0 → ∃ z : Fin 5 → ℂ, eval z E≠0 ∧ eval z Δ≠0) ∧
      ∀ z : Fin 5 → ℂ, eval z Δ≠0 →
        (fibreCentreInterceptPencil q z).Separable ∧
        (fibreCentreInterceptPencil q z).natDegree=q.degreeOf 0 ∧
        Fintype.card ((fibreCentreInterceptPencil q z).rootSet ℂ)=q.degreeOf 0 := by
  let f := MvPolynomial.finSuccEquiv ℂ 5 q
  have hi : Irreducible f := (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 5).toMulEquiv).mpr irr
  let Δ := f.leadingCoeff*f.discr
  have live : Δ≠0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero) hi.squarefree.discr_ne_zero
  refine ⟨Δ,live,?_,?_⟩
  · intro E hE
    by_contra! all
    apply mul_ne_zero hE live
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero]
    by_cases ez : eval z E=0
    · rw [ez,zero_mul]
    · rw [all z ez,mul_zero]
  · intro z hz
    have pair : eval z f.leadingCoeff≠0 ∧ eval z f.discr≠0 := by
      simpa only [Δ,map_mul,mul_ne_zero_iff] using hz
    have sep := (f.separable_map_iff_map_discr_ne_zero (eval z) pair.1).mpr pair.2
    have deg := (Polynomial.natDegree_map_of_leadingCoeff_ne_zero (eval z) pair.1).trans (natDegree_finSuccEquiv q)
    exact ⟨sep,deg,(Polynomial.card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)).trans deg⟩

/-- In adapted coordinates these simple roots parametrize exactly the
members of the pencil hitting the projective surface, including hits at infinity. -/
theorem fibreCentreSurfaceInterceptPencils {K : Type} [Field K] [Algebra ℂ K]
    (rank : Algebra.trdeg ℂ K=2) (t : K) (u : Fin 3 → K) (ind : AlgebraicIndependent ℂ (u ∘ Fin.castSucc)) :
    let I := fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)
    ∃ (H : Pl) (h : ℕ) (Δ : A₅), H.IsHomogeneous h ∧ fibreCentreLineIncidence I H ∧ Δ≠0 ∧
      let q := fibreCentreAffinePluckerMap H
      q.degreeOf 0≠0 ∧ ∀ z : Fin 5 → ℂ, eval z Δ≠0 →
        (fibreCentreInterceptPencil q z).Separable ∧
        Fintype.card ((fibreCentreInterceptPencil q z).rootSet ℂ)=q.degreeOf 0 ∧
        ∀ b : ℂ,
          let v := fibreCentrePointFrame 0 ![z 3,z 4,b]
          let w := fibreCentreSlopeFrame ![z 2,z 1,z 0]
          ((fibreCentreInterceptPencil q z).eval b=0 ↔
            ∃ a d : ℂ, (a≠0 ∨ d≠0) ∧ ∀ F∈I, aeval (a • v+d • w) F=0) := by
  intro I
  obtain ⟨q,irr,pos,gen⟩ := fibreCentreAffineLinePrincipal rank t u ind
  obtain ⟨H,h,hom,lift,_,inc,_⟩ := fibreCentreGlobalFromChart t u q irr gen
  obtain ⟨Δ,nz,_,roots⟩ := fibreCentreSimpleInterceptPencils q irr
  refine ⟨H,h,Δ,hom,inc,nz,?_⟩
  change (fibreCentreAffinePluckerMap H).degreeOf 0≠0 ∧ _
  rw [lift]
  refine ⟨pos,?_⟩
  intro z hz
  obtain ⟨sep,_,card⟩ := roots z hz
  refine ⟨sep,card,?_⟩
  intro b v w
  have frame := fibreCentreMinorIndependent v w 0 1 (by change (1:ℂ)*1-0*0≠0; norm_num)
  rw [fibreCentreInterceptPencilValue,←lift]
  have atLine := fibreCentreChartAt (![z 3,z 4,b] : Fin 3 → ℂ) (![z 2,z 1,z 0] : Fin 3 → ℂ) H
  have params : (Fin.cons b z : Fin 6 → ℂ)=![b,z 0,z 1,z 2,z 3,z 4] := by funext j; fin_cases j <;> rfl
  rw [params]
  exact (congrArg (· = 0) atLine).to_iff.trans (inc v w frame)

end
end SquareFreeQuintic
