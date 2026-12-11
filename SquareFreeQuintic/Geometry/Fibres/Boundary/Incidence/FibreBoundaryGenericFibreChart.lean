/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryGenericFibre
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportTransport
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupport

/-! Original incidence equations on the normalized generic fibre chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- Over a field-valued base with all five coordinates nonzero, the
actual three-equation ideal on the zeroth opposite chart equals the
pencil presentation. Both zeroth projective coordinates are one. -/
theorem fibreBoundaryGenericFibreChart {F : Type} [Field F] [Algebra ℂ F]
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) (y : Fin 5 → F) (unit : y 0=1) (ny : ∀ i,y i≠0)
    (d h : ℕ) (side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    let z : Fin 5 → MvPolynomial (Fin 4) F := Fin.cons 1 X
    fibreBoundaryIncidenceAt θ (C ∘ y) z d =
      fibreBoundaryGenericFibreIdeal (algebraMap ℂ F ∘ θ) (fun i => y i.succ^d) h := by
  intro z
  let R := MvPolynomial (Fin 4) F
  let c (i : Fin 4) := y i.succ^d
  let a := algebraMap ℂ F
  let roots := a ∘ θ
  let u (i : Fin 5) : R := C (y i^d)*z i^h
  let w := incidenceWeight θ 0 1
  let t := fibreBoundaryFibreParameter roots c h
  let f (i : Fin 4) : R := X i^h-C (c i)⁻¹*(1+C (roots 0-roots i.succ)*t)
  let φ := aeval (R := ℂ) (if d=2 then Sum.elim (C ∘ y) z else Sum.elim z (C ∘ y))
  have prod (i : Fin 5) : φ (productCoordinate i)=u i := by
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [φ,u,productCoordinate,mul_comm]
  have coeff (b : ℂ) : φ (C b)=C (a b) := φ.commutes b
  have ne : θ 1≠θ 0 := distinct.ne (by decide)
  have zero : u 0=1 := by simp [u,unit,z]
  have row (i : Fin 5) : φ (incidenceRelation θ 0 1 i)=u i-(1-C (a (w i)))*u 0-C (a (w i))*u 1 := by
    simp only [incidenceRelation,map_sub,map_mul,coeff,prod,w,map_one]
  have wt (i) : a (w i)=(roots 0-roots i)*(roots 0-roots 1)⁻¹ := by
    dsimp only [w,incidenceWeight,roots,Function.comp_apply]
    rw [map_div₀,map_sub,map_sub]
    field_simp [sub_ne_zero.mpr (a.injective.ne ne),sub_ne_zero.mpr (a.injective.ne ne.symm)]
    ring
  have reduced (i : Fin 4) : φ (incidenceRelation θ 0 1 i.succ)=C (c i)*f i := by
    rw [row,zero,wt]
    simp only [u,z,Fin.cons_succ,show (1 : Fin 5)=(0:Fin 4).succ from rfl,
      f,t,fibreBoundaryFibreParameter,map_mul,mul_one]
    change C (c i)*X i^h-(1-C (roots 0-roots i.succ)*C (roots 0-roots 1)⁻¹)-
      C (roots 0-roots i.succ)*C (roots 0-roots 1)⁻¹*(C (c 0)*X 0^h)=
      C (c i)*(X i^h-C (c i)⁻¹*(1+C (roots 0-roots i.succ)*(C (roots 0-roots 1)⁻¹*(C (c 0)*X 0^h-1))))
    have invert : C (c i)*C (c i)⁻¹=(1:R) := by rw [←map_mul,mul_inv_cancel₀ (pow_ne_zero _ (ny _)),map_one]
    linear_combination (1+C (roots 0-roots i.succ)*(C (roots 0-roots 1)⁻¹*(C (c 0)*X 0^h-1)))*invert
  rw [fibreBoundaryIncidenceAt,mappedPivotSpan θ 0 1 ne φ]
  change Ideal.span (Set.range fun i => φ (incidenceRelation θ 0 1 i))=Ideal.span (Set.range f)
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => simp [incidenceRelation,incidenceWeight]
    | succ i => change φ (incidenceRelation θ 0 1 i.succ) ∈ Ideal.span (Set.range f); rw [reduced]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i,rfl⟩
    have inside := Ideal.subset_span (s := Set.range fun j => φ (incidenceRelation θ 0 1 j)) (Set.mem_range_self i.succ)
    rw [reduced] at inside
    exact (Ideal.unit_mul_mem_iff_mem _ ((pow_ne_zero d (ny i.succ)).isUnit.map C)).mp inside

end
end SquareFreeQuintic
