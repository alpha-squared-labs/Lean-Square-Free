/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportTransport
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupport

/-! Field-valued points of the original boundary incidence ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

/-- Vanishing of the three original equations on a field-valued chart
is equivalent to the whole product vector being affine-linear in the five roots. -/
theorem fibreBoundaryIncidencePencil {E : Type} [Field E] [Algebra ℂ E]
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) (y z : Fin 5 → E) (d h : ℕ)
    (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    fibreBoundaryIncidenceAt θ y z d=⊥ ↔
      ∃ a b : E,∀ i,y i^d*z i^h=a+algebraMap ℂ E (θ i)*b := by
  let c := algebraMap ℂ E
  let φ := aeval (R := ℂ) (if d=2 then Sum.elim y z else Sum.elim z y)
  let P (i : Fin 5) := y i^d*z i^h
  let w := incidenceWeight θ 0 1
  have prod (i) : φ (productCoordinate i)=P i := by
    rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [φ,P,productCoordinate,mul_comm]
  have ne : θ 1≠θ 0 := distinct.ne (by decide)
  have nz : c (θ 1)-c (θ 0)≠0 := sub_ne_zero.mpr (c.injective.ne ne)
  have wt (i) : c (w i)=(c (θ i)-c (θ 0))/(c (θ 1)-c (θ 0)) := by simp [w,incidenceWeight]
  have coeff (v : ℂ) : φ (C v)=c v := φ.commutes v
  have rel (i) : φ (incidenceRelation θ 0 1 i)=P i-(1-c (w i))*P 0-c (w i)*P 1 := by
    simp only [incidenceRelation,map_sub,map_mul,prod,coeff,w,map_one]
  rw [fibreBoundaryIncidenceAt,mappedPivotSpan θ 0 1 ne φ,eq_bot_iff,Ideal.span_le]
  constructor
  · intro vanish
    let b := (P 1-P 0)/(c (θ 1)-c (θ 0))
    refine ⟨P 0-c (θ 0)*b,b,fun i => ?_⟩
    have row : φ (incidenceRelation θ 0 1 i)=0 := vanish (Set.mem_range_self i)
    rw [rel,wt] at row
    change P i = P 0-c (θ 0)*b+c (θ i)*b
    dsimp only [b]
    field_simp [nz] at row ⊢
    linear_combination row
  · rintro ⟨a,b,rows⟩ _ ⟨i,rfl⟩
    change φ (incidenceRelation θ 0 1 i)=0
    rw [rel,wt]
    change ∀ i,P i=a+c (θ i)*b at rows
    rw [rows,rows,rows]
    field_simp [nz]
    ring

end
end SquareFreeQuintic
