/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryGenericFibre
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryProjective
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeDimension

/-! Generic fibre kernels in the four normalized opposite coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

private theorem quotientRank {F : Type} [Field F] (θ : Fin 5 → F) (c : Fin 4 → F) (h : ℕ) (hh : 0<h)
    [pr : (fibreBoundaryGenericFibreIdeal θ c h).IsPrime] :
    Algebra.trdeg F (MvPolynomial (Fin 4) F ⧸ fibreBoundaryGenericFibreIdeal θ c h)≤1 := by
  let I := fibreBoundaryGenericFibreIdeal θ c h
  let Q := MvPolynomial (Fin 4) F ⧸ I
  let L := FractionRing Q
  let j := IsScalarTower.toAlgHom F Q L
  let g := j.comp (Ideal.Quotient.mkₐ F I)
  let t := g (fibreBoundaryFibreParameter θ c h)
  let T := IntermediateField.adjoin F {t}
  let U := (algebraicClosure T L).restrictScalars F
  have tm : t∈T := IntermediateField.mem_adjoin_simple_self F t
  have vars (i : Fin 4) : g (X i)∈U := by
    have row : Ideal.Quotient.mk I (X i^h) = Ideal.Quotient.mk I
        (C (c i)⁻¹*(1+C (θ 0-θ i.succ)*fibreBoundaryFibreParameter θ c h)) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
    have eqn := congrArg j row
    change g (X i^h)=g (C (c i)⁻¹*(1+C (θ 0-θ i.succ)*fibreBoundaryFibreParameter θ c h)) at eqn
    simp only [map_pow,map_mul,map_add,map_one,show ∀ v : F,g (C v)=algebraMap F L v from g.commutes] at eqn
    have mem : g (X i)^h∈T := eqn ▸ T.mul_mem (T.algebraMap_mem _) (T.add_mem T.one_mem (T.mul_mem (T.algebraMap_mem _) tm))
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hh (isAlgebraic_algebraMap (⟨_,mem⟩:T)))
  have inQ (a : Q) : j a∈U := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F I a
    change g p∈U
    let v (i : Fin 4) : U := ⟨_,vars i⟩
    have lift : U.val.comp (aeval v)=g := algHom_ext (fun i => by simp [v])
    rw [←lift]
    exact (aeval v p).property
  have alg : Algebra.IsAlgebraic T L := by
    constructor
    intro a
    obtain ⟨r,s,_,rfl⟩ := IsFractionRing.div_surjective Q a
    exact mem_algebraicClosure_iff.mp (U.div_mem (inQ r) (inQ s))
  have : FaithfulSMul F T := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap F T).injective
  have le := trdeg_le_of_injective j (IsFractionRing.injective Q L)
  rw [←trdeg_add_eq F T (A := L),trdeg_eq_zero (R := T) (A := L),add_zero] at le
  exact le.trans (simpleTrdeg (F := F) t)

/-- Any solution with a transcendental opposite coordinate has exactly
the generic fibre ideal as its evaluation kernel. -/
theorem fibreBoundaryGenericFibreKernel {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    (θ : Fin 5 → F) (distinct : Function.Injective θ) (c : Fin 4 → F) (units : ∀ i,c i≠0)
    (h : ℕ) (degree : h=1 ∨ h=2) (v : Fin 4 → E) (generic : ∃ i,Transcendental F (v i))
    (liesOn : fibreBoundaryGenericFibreIdeal θ c h ≤ RingHom.ker (aeval (R := F) v).toRingHom) :
    fibreBoundaryGenericFibreIdeal θ c h = RingHom.ker (aeval (R := F) v).toRingHom := by
  let I := fibreBoundaryGenericFibreIdeal θ c h
  let ev := aeval (R := F) v
  let J := RingHom.ker ev.toRingHom
  have : I.IsPrime := fibreBoundaryGenericFibrePrime θ distinct c units h degree
  let Q := MvPolynomial (Fin 4) F ⧸ I
  let f : Q →ₐ[F] ev.range := Ideal.Quotient.liftₐ I ev.rangeRestrict (fun p hp => Subtype.ext (liesOn hp))
  have onto : Function.Surjective f := fun z => by
    obtain ⟨p,hp⟩ := ev.rangeRestrict_surjective z
    exact ⟨Ideal.Quotient.mk I p,hp⟩
  by_contra ne
  obtain ⟨p,killed,live⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne liesOn ne)
  have bound : Algebra.trdeg F Q ≤ 0+1 := by
    simpa using quotientRank θ c h (by rcases degree with rfl|rfl <;> decide)
  have small := specializationRank f onto (Ideal.Quotient.mk I p) (mt Ideal.Quotient.eq_zero_iff_mem.mp live)
    (Subtype.ext killed) 0 bound
  have alg := (trdeg_eq_zero_iff (R := F) (A := ev.range)).mp (nonpos_iff_eq_zero.mp small)
  obtain ⟨i,trans⟩ := generic
  have val : ev.range.val (ev.rangeRestrict (X i))=v i := aeval_X _ _
  exact trans (val ▸ ((alg.isAlgebraic (ev.rangeRestrict (X i))).algHom ev.range.val))

end
end SquareFreeQuintic
