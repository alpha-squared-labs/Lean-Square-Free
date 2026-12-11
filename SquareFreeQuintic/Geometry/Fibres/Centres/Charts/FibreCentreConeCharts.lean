/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreCommonPlane
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeDimension
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! Applying the common-plane construction to actual homogeneous
component ideals of the limiting top-dimensional cycle. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem originOnCone (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ P∈I, ∀ n, homogeneousComponent n P∈I) (P : A₅) (hp : P∈I) :
    aeval (0 : Fin 5 → ℂ) P=0 := by
  rw [aeval_eq_eval,eval_zero,constantCoeff_eq]
  by_contra nz
  have mem := hom P hp 0
  rw [homogeneousComponent_zero] at mem
  exact (inferInstance : I.IsPrime).ne_top (I.eq_top_of_isUnit_mem mem ((isUnit_iff_ne_zero.mpr nz).map C))

/-- For a homogeneous surface cone invariant under translation along
the centre, every coordinate nonzero at the centre is nonzero at its
generic point. This also covers an exceptional plane component. -/
theorem fibreCentreConeCoordinates (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ P∈I, ∀ n, homogeneousComponent n P∈I) (o : Fin 5 → ℂ) (unit : ∀ j,o j ≠ 0)
    (cone : ∀ z : Fin 5 → ℂ, (∀ P∈I,aeval z P=0) → ∀ t : ℂ, ∀ P∈I,aeval (fun j => t*o j+z j) P=0) :
    ∀ j,genericPoint I j ≠ 0 := by
  intro j zero
  have mem := (aeval_genericPoint_eq_zero_iff I (X j)).mp (by simpa using zero)
  exact unit j (by simpa using cone 0 (originOnCone I hom) 1 (X j) mem)

/-- The actual dehomogenized ideal, with its full scheme structure, is
the kernel of the normalized generic-point evaluation. -/
theorem fibreCentreConeChartIdeal (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ P∈I, ∀ n, homogeneousComponent n P∈I) (r : Fin 5) (live : genericPoint I r ≠ 0) :
    I.map (TauCeti.dehomogenize r).toRingHom = RingHom.ker (fibreBoundaryBaseEvaluation (genericPoint I) r).toRingHom := by
  let f := fibreBoundaryBaseEvaluation (genericPoint I) r
  let δ := TauCeti.dehomogenize (R := ℂ) r
  have iff (P : A₅) (n : ℕ) (hn : P.IsHomogeneous n) : f (δ P)=0 ↔ P ∈ I :=
    (fibreCentreChartHomogeneous _ r live P hn).trans (aeval_genericPoint_eq_zero_iff I P)
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro P hp
    change f (δ P)=0
    conv_lhs => rw [←sum_homogeneousComponent P,map_sum,map_sum]
    exact Finset.sum_eq_zero fun n _ => (iff _ n (homogeneousComponent_isHomogeneous n P)).mpr (hom P hp n)
  · intro p hp
    obtain ⟨P,hP,rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq r (p := p) le_rfl
    exact Ideal.mem_map_of_mem _ ((iff _ _ hP).mp hp)

/-- Normalizing a nonzero homogeneous coordinate lowers the cone
dimension by one, in each chart required by the two infinity tests. -/
theorem fibreCentreConeChartDimension (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I = 3)
    (hom : ∀ P∈I, ∀ n, homogeneousComponent n P∈I) (r : Fin 5) (live : genericPoint I r ≠ 0) :
    Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation (genericPoint I) r).toRingHom) ≤ 2 := by
  let δ := TauCeti.dehomogenize (R := ℂ) r
  let J := I.map δ.toRingHom
  rw [←fibreCentreConeChartIdeal I hom r live]
  let q := Ideal.Quotient.mkₐ ℂ J
  let e := q.comp δ
  let f := Ideal.Quotient.liftₐ I e (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let t := Ideal.Quotient.mk I (X r - 1)
  have nz : t ≠ 0 := by
    intro z
    have atZero := originOnCone I hom (X r - 1) (Ideal.Quotient.eq_zero_iff_mem.mp z)
    simp at atZero
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨v,rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective q) a
    refine ⟨Ideal.Quotient.mk I (rename r.succAbove v),?_⟩
    change q (δ (rename r.succAbove v)) = q v
    simp [δ]
  have vanish : f t=0 := by
    change q (δ (X r - 1))=0
    simp [δ]
  have rank : Algebra.trdeg ℂ (A₅ ⧸ I) = (affineDimension I : Cardinal) :=
    (hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)).symm
  exact specializationRank f onto t nz vanish 2 (by rw [rank,dim]; norm_num)

/-- The two orders of restriction give equal ideals in the same
affine plane coordinate ring. -/
theorem fibreCentreConePlaneIdeal (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ P∈I, ∀ n, homogeneousComponent n P∈I) (i : Fin 5) (live : genericPoint I i ≠ 0)
    (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    I.map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom =
      (RingHom.ker (fibreBoundaryBaseEvaluation (genericPoint I) i).toRingHom).map
        (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom := by
  let H := fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)
  have chart : (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom =
      H.toRingHom.comp (TauCeti.dehomogenize i).toRingHom := by
    apply RingHom.ext
    intro P
    change H (aeval (i.insertNth 1 X) P) = H (TauCeti.dehomogenize i P)
    rw [TauCeti.dehomogenize]
  rw [chart,←Ideal.map_map,fibreCentreConeChartIdeal I hom i live]

/-- Successive slope opens for the full scheme-theoretic section of a
homogeneous component ideal and exclusion of points at infinity on its
underlying projective surface. -/
theorem fibreCentreConeProper (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I = 3)
    (hom : ∀ P∈I, ∀ n, homogeneousComponent n P∈I) (live : ∀ r,genericPoint I r ≠ 0)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) :
    fibreCentreSlopeOpens fun d b =>
      Module.Finite ℂ (A₂ ⧸ I.map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom) ∧
      fibreCentreNoInfinity (genericPoint I) i k h d b := by
  have hp := fibreCentreProjectiveProper (genericPoint I) live (fun r => fibreCentreConeChartDimension I dim hom r (live r)) i k h c
  obtain ⟨D,nD,f⟩ := hp
  refine ⟨D,nD,fun d hd => ?_⟩
  obtain ⟨B,nB,g⟩ := f d hd
  refine ⟨B,nB,fun b hb => ⟨?_,(g b hb).2⟩⟩
  rw [fibreCentreConePlaneIdeal I hom i (live i)]
  exact (g b hb).1

end
end SquareFreeQuintic
