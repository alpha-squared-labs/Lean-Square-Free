/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreFiniteProjection
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Localization.Free
import Mathlib.Tactic

/-! A free module chart for the translating family around the marked section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial RingTheory.Sequence IsLocalRing Finset
open scoped Pointwise
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem freePair {R M : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x y : R)
    (gen : Ideal.span {x,y}=maximalIdeal R) (reg : IsWeaklyRegular M [x,y]) : Module.Free R M := by
  let I : Ideal R := Ideal.span {x}
  let S := R ⧸ I
  let q := Ideal.Quotient.mk I
  let N := QuotSMulTop x M
  have mem : x∈maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have le : I ≤ maximalIdeal R := ((maximalIdeal R).span_singleton_le_iff_mem).mpr mem
  let _ : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top le)
  let _ : IsLocalRing S := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have maxS : Ideal.span {q y}=maximalIdeal S := by
    rw [←map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,←gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    have z : q x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    rw [z,Ideal.span_insert_zero]
  obtain ⟨hx,hy⟩ := (isWeaklyRegular_cons_iff M x [y]).mp reg
  let _ : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  apply (Module.free_quotSMulTop_iff_free R M (by rwa [ringJacobson_eq_maximalIdeal R]) hx).mp
  let _ : Module.Finite S N := Module.Finite.of_restrictScalars_finite R S N
  let _ : Module.FinitePresentation S N := Module.finitePresentation_of_finite S N
  have ry : IsSMulRegular N (q y) := (isSMulRegular_algebraMap_iff S (r := y)).mpr ((isWeaklyRegular_singleton_iff _ _).mp hy)
  apply (Module.free_quotSMulTop_iff_free S N (x := q y) (by rw [ringJacobson_eq_maximalIdeal S,←maxS]; exact Ideal.mem_span_singleton_self _) ry).mp
  let _ : (Ideal.span {q y}).IsMaximal := maxS ▸ maximalIdeal.isMaximal S
  let _ := Ideal.Quotient.field (Ideal.span {q y})
  infer_instance

private theorem weakPair {R : Type} [CommRing R] (x y : R) (hx : x∈nonZeroDivisors R)
    (hy : Ideal.Quotient.mk (Ideal.span {x}) y ∈ nonZeroDivisors (R ⧸ Ideal.span {x})) : IsWeaklyRegular R [x,y] := by
  apply (isWeaklyRegular_cons_iff R x [y]).mpr
  refine ⟨Module.Flat.isSMulRegular_of_nonZeroDivisors hx,(isWeaklyRegular_singleton_iff _ _).mpr ?_⟩
  have eqn : x • (⊤ : Submodule R R) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul,smul_eq_mul,Ideal.mul_top]
  let E := Submodule.quotEquivOfEq _ _ eqn
  apply (E.isSMulRegular_congr y).mpr
  exact (isSMulRegular_algebraMap_iff (R ⧸ Ideal.span {x}) (r := y)).mp (Module.Flat.isSMulRegular_of_nonZeroDivisors hy)

/-- Scalar action of the two translating intercepts on the original affine chart. -/
abbrev fibreCentreInterceptAlgebra (J : Ideal A₄) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    Algebra A₂ (A₄ ⧸ J) := ((Ideal.Quotient.mk J).comp (fibreCentreInterceptMap k h c b d).toRingHom).toAlgebra

/-- The ordered coordinate functions, normal intercept first, give a
weakly regular sequence on the affine chart as a two-parameter module. -/
theorem fibreCentreInterceptRegular (J : Ideal A₄) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (reg : fibreCentreRegularCuts J k h c b d) :
    letI : Module A₂ (A₄ ⧸ J) := (fibreCentreInterceptAlgebra J k h c b d).toModule
    IsWeaklyRegular (A₄ ⧸ J) [(X (1 : Fin 2) : A₂),X 0] := by
  let f : A₂ →+* (A₄ ⧸ J) := (Ideal.Quotient.mk J).comp (fibreCentreInterceptMap k h c b d).toRingHom
  let _ : Algebra A₂ (A₄ ⧸ J) := f.toAlgebra
  let _ : Module A₂ (A₄ ⧸ J) := f.toAlgebra.toModule
  apply (isWeaklyRegular_map_algebraMap_iff (A₄ ⧸ J) (A₄ ⧸ J) _).mp
  have hx : f (X 1)=fibreCentreNormalEquation J k h d := by
    simp only [f,fibreCentreInterceptMap,fibreCentreNormalEquation,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      aeval_X,Matrix.cons_val_one,Matrix.cons_val_fin_one,map_sub,map_sum,←smul_eq_C_mul]
    rfl
  have hy : f (X 0)=fibreCentreLongEquation J k c b := by
    simp only [f,fibreCentreInterceptMap,fibreCentreLongEquation,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      aeval_X,Matrix.cons_val_zero,map_sub,map_sum,←smul_eq_C_mul]
    rfl
  change IsWeaklyRegular (A₄ ⧸ J) [f (X 1),f (X 0)]
  rw [hx,hy]
  exact weakPair _ _ reg.1 reg.2

/-- A common basis after inverting one polynomial nonvanishing at the marked fibre. -/
def fibreCentreFreeInterceptChart (M : Type) [AddCommGroup M] [Module A₂ M] : Prop :=
  ∃ p : A₂,eval (0 : Fin 2 → ℂ) p ≠ 0 ∧ Module.Free (Localization.Away p) (LocalizedModule.Away p M)

private theorem freeNear (M : Type) [AddCommGroup M] [Module A₂ M] [Module.Finite A₂ M]
    (reg : IsWeaklyRegular M [(X 1 : A₂),X 0]) : fibreCentreFreeInterceptChart M := by
  let O := (fibreCentreOriginPoint 2 ℂ).asIdeal
  let S := Localization.AtPrime O
  let N := LocalizedModule O.primeCompl M
  let loc := algebraMap A₂ S
  let f := LocalizedModule.mkLinearMap O.primeCompl M
  let _ : Module.Finite S N := Module.Finite.of_isLocalizedModule O.primeCompl (Rₚ := S) f
  have weak := reg.of_isLocalizedModule S O.primeCompl f
  have origin : Ideal.span {X (1:Fin 2),X 0}=O := by
    apply congrArg Ideal.span
    ext z
    constructor
    · rintro (rfl|mem)
      · exact ⟨1,rfl⟩
      · exact ⟨0,Set.mem_singleton_iff.mp mem |>.symm⟩
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
  have gen : Ideal.span {loc (X 1),loc (X 0)}=maximalIdeal S := by
    calc
      _ = (Ideal.span {X (1:Fin 2),X 0}).map loc := by rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
      _ = O.map loc := congrArg (Ideal.map loc) origin
      _ = _ := IsLocalization.AtPrime.map_eq_maximalIdeal O S
  let _ : Module.Free S N := freePair (loc (X 1)) (loc (X 0)) gen weak
  let _ : Module.FinitePresentation A₂ M := Module.finitePresentation_of_finite A₂ M
  obtain ⟨p,hp,free,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers O.primeCompl f S
  refine ⟨p,fun dead => hp ?_,free⟩
  change p∈fibreCentreOrigin 2 ℂ
  have ker : fibreCentreOrigin 2 ℂ=RingHom.ker (eval (0 : Fin 2 → ℂ)) := by
    apply (fibreCentreOriginMaximal 2 ℂ).eq_of_le (RingHom.ker_ne_top _)
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval (0 : Fin 2 → ℂ) (X j)=0
    simp
  exact ker ▸ dead

/-- The finite translating family admits a single free basis on a
principal neighbourhood of the marked fibre. Its defining polynomial
is nonzero at the origin of the two intercepts. -/
theorem fibreCentreProjectionFreeNear (I : Ideal A₅) [I.IsPrime] (P : MvPolynomial FibreCentrePluckerIndex ℂ)
    (inc : fibreCentreLineIncidence I P) (e : ℕ) (hom : P.IsHomogeneous e)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (away : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b) :
    let J := I.map (TauCeti.dehomogenize i).toRingHom
    letI : Module A₂ (A₄ ⧸ J) := (fibreCentreInterceptAlgebra J k h c b d).toModule
    fibreCentreRegularCuts J k h c b d → fibreCentreFreeInterceptChart (A₄ ⧸ J) := by
  intro J reg
  let _ : Module A₂ (A₄ ⧸ J) := (fibreCentreInterceptAlgebra J k h c b d).toModule
  let _ : Module.Finite A₂ (A₄ ⧸ J) := fibreCentreFiniteChowProjection I P inc e hom i k h c b d away
  exact freeNear _ (fibreCentreInterceptRegular J k h c b d reg)

end
end SquareFreeQuintic
