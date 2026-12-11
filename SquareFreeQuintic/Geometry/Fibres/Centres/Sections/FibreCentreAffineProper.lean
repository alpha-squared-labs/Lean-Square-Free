/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreCutPencil
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import Mathlib.Tactic

/-! The two pencils in the original four affine pivot coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- Two successive nonempty slope opens. The second polynomial may
depend on the chosen first hyperplane. -/
def fibreCentreSlopeOpens (property : (Fin 2 → ℂ) → (Fin 3 → ℂ) → Prop) : Prop :=
  ∃ D : A₂, D ≠ 0 ∧ ∀ d, eval d D ≠ 0 →
    ∃ B : A₃, B ≠ 0 ∧ ∀ b, eval b B ≠ 0 → property d b

private theorem scalarImages {H : Type} [CommRing H] [Algebra ℂ H]
    (f : A₄ →ₐ[ℂ] H) (onto : Function.Surjective f) (k : Fin 4) (c : ℂ)
    (J : Ideal H) [J.IsPrime] (nonmax : ¬ J.IsMaximal) :
    f (X k) - algebraMap ℂ H c ∉ J ∨ ∃ i, f (X (k.succAbove i)) ∉ J := by
  classical
  by_contra! stuck
  let q := Ideal.Quotient.mkₐ ℂ J
  let g := q.comp f
  let B := H ⧸ J
  have atK : g (X k)=algebraMap ℂ B c := by
    have eqn : q (f (X k) - algebraMap ℂ H c)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr stuck.1
    simpa [g,sub_eq_zero] using eqn
  have off (v : Fin 3) : g (X (k.succAbove v))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (stuck.2 v)
  have eqn : g=(Algebra.ofId ℂ B).comp (aeval (Pi.single k c)) := by
    apply algHom_ext
    intro j
    cases j using Fin.succAboveCases k with
    | x => simpa using atK
    | p v => simp [off]
  have surj : Function.Surjective (algebraMap ℂ B) := by
    intro z
    obtain ⟨p,hp⟩ := (Ideal.Quotient.mk_surjective.comp onto : Function.Surjective g) z
    exact ⟨_,(DFunLike.congr_fun eqn p).symm.trans hp⟩
  exact nonmax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr
    ((RingEquiv.ofBijective (algebraMap ℂ B) ⟨(algebraMap ℂ B).injective,surj⟩).symm.isField (Field.toIsField ℂ)))

private theorem finiteDoubleImage {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (onto : Function.Surjective f) (t w : A) (ht : f t = 0) (hw : f w = 0)
    (fin : Module.Finite ℂ ((A ⧸ Ideal.span {t}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {t}) w})) :
    Module.Finite ℂ B := by
  let F : Ideal A := Ideal.span {t}
  have kill : F ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  let g := Ideal.Quotient.liftₐ F f (fun x hx => kill hx)
  let W := Ideal.span {Ideal.Quotient.mk F w}
  have kill' : W ≤ RingHom.ker g.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw)
  let h := Ideal.Quotient.liftₐ W g (fun x hx => kill' hx)
  apply Module.Finite.of_surjective h.toLinearMap
  intro z
  obtain ⟨v,hv⟩ := onto z
  exact ⟨Ideal.Quotient.mk W (Ideal.Quotient.mk F v),hv⟩

/-- The normal equation in the coordinate ring of the original affine surface. -/
def fibreCentreNormalEquation (I : Ideal A₄) (k : Fin 4) (h : Fin 3) (d : Fin 2 → ℂ) : A₄ ⧸ I :=
  let N (v : Fin 3) := Ideal.Quotient.mk I (X (k.succAbove v))
  N h - ∑ v,d v • N (h.succAbove v)

/-- The longitudinal equation, including the chosen point on the coordinate line. -/
def fibreCentreLongEquation (I : Ideal A₄) (k : Fin 4) (c : ℂ) (b : Fin 3 → ℂ) : A₄ ⧸ I :=
  Ideal.Quotient.mk I (X k) - algebraMap ℂ (A₄ ⧸ I) c - ∑ v,b v • Ideal.Quotient.mk I (X (k.succAbove v))

/-- Finite dimension of the double quotient in the original coordinates
implies finite dimension of the actual plane section algebra. -/
theorem fibreCentreFinitePlaneImage (I : Ideal A₄) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    let F := Ideal.span {fibreCentreNormalEquation I k h d}
    Module.Finite ℂ (((A₄ ⧸ I) ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F (fibreCentreLongEquation I k c b)}) →
      Module.Finite ℂ (A₂ ⧸ I.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom) := by
  intro F finite
  let q := Ideal.Quotient.mkₐ ℂ I
  let N (v : Fin 3) := q (X (k.succAbove v))
  let t := fibreCentreNormalEquation I k h d
  let w := fibreCentreLongEquation I k c b
  let L := fibreCentreAffineCut c b
  let M := fibreCentreLinearNormal d
  let chart := fibreCentrePlaneChart k h L M
  let T := I.map chart.toRingHom
  let p := Ideal.Quotient.mkₐ ℂ T
  let E := p.comp chart
  let g := Ideal.Quotient.liftₐ I E (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  have surj : Function.Surjective E := Ideal.Quotient.mk_surjective.comp
    ((fibreCentrePivotSectionKernel h M).1.comp (fibreCentrePivotSectionKernel k L).1)
  apply finiteDoubleImage g (fun z => let ⟨v,hv⟩ := surj z; ⟨q v,hv⟩) t w _ _ finite
  · change g (N h - ∑ v,d v • N (h.succAbove v))=0
    simp only [map_sub,map_sum,map_smul]
    change p (chart (X (k.succAbove h))) - ∑ v,d v • p (chart (X (k.succAbove (h.succAbove v))))=0
    have normal : M = ∑ v,d v • (X v : A₂) := by simp only [M,fibreCentreLinearNormal,smul_eq_C_mul]
    simp only [chart,fibreCentrePlaneChart,AlgHom.comp_apply,section_normal,section_free,normal,map_sum,map_smul,sub_self]
  · simp only [w,fibreCentreLongEquation,map_sub,map_sum,map_smul,AlgHom.commutes]
    change p (chart (X k)) - algebraMap ℂ _ c - ∑ v,b v • p (chart (X (k.succAbove v)))=0
    have long : L = algebraMap ℂ A₃ c + ∑ v,b v • (X v : A₃) := by
      simp only [L,fibreCentreAffineCut,algebraMap_eq,smul_eq_C_mul]
    simp only [chart,fibreCentrePlaneChart,AlgHom.comp_apply,section_normal,section_free,long,map_add,map_sum,map_smul,
      AlgHom.commutes,add_sub_cancel_left,sub_self]

/-- For an integral affine pivot chart of dimension at most two, the
actual plane through the prescribed line point has a finite section on
successive polynomial opens. The section may be empty or nonreduced. -/
theorem fibreCentreAffineProper (I : Ideal A₄) [I.IsPrime] (dim : Algebra.trdeg ℂ (A₄ ⧸ I) ≤ 2)
    (k : Fin 4) (h : Fin 3) (c : ℂ) :
    fibreCentreSlopeOpens fun d b =>
      Module.Finite ℂ (A₂ ⧸ I.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom) := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ I
  let N (v : Fin 3) := q (X (k.succAbove v))
  by_cases live : N h ≠ 0 ∨ ∃ v,N (h.succAbove v) ≠ 0
  · obtain ⟨D,nD,nd⟩ := fibreCentreSlopePolynomial (N h) (fun v => N (h.succAbove v)) live
    refine ⟨D,nD,fun d hd => ?_⟩
    let t := N h - ∑ v,d v • N (h.succAbove v)
    let F := Ideal.span {t}
    let H := (A₄ ⧸ I) ⧸ F
    let s := Ideal.Quotient.mkₐ ℂ F
    let f := s.comp q
    have onto : Function.Surjective f := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    obtain ⟨B,nB,good⟩ := fibreCentreFiniteCutPencil dim t (nd d hd)
      (f (X k) - algebraMap ℂ H c) (fun v => f (X (k.succAbove v)))
      (fun J hJ nJ => @scalarImages H _ _ f onto k c J hJ.1.1 nJ)
    refine ⟨B,nB,fun b hb => ?_⟩
    let w := q (X k) - algebraMap ℂ (A₄ ⧸ I) c - ∑ v,b v • N v
    have finite := good b hb
    have eqn : s w = f (X k) - s (algebraMap ℂ (A₄ ⧸ I) c) - ∑ v,b v • f (X (k.succAbove v)) := by
      simp [w,N,f]
    rw [s.commutes] at eqn
    rw [←eqn] at finite
    exact fibreCentreFinitePlaneImage I k h c b d finite
  · push Not at live
    refine ⟨1,one_ne_zero,fun d _ => ⟨1,one_ne_zero,fun b _ => ?_⟩⟩
    let chart := fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)
    let T := I.map chart.toRingHom
    let p := Ideal.Quotient.mkₐ ℂ T
    have zero (v : Fin 2) : p (X v) = 0 := by
      have mem : X (k.succAbove (h.succAbove v)) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (live.2 v)
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa [T,chart,fibreCentrePlaneChart,section_normal] using Ideal.mem_map_of_mem chart.toRingHom mem
    have eqn : p=(Algebra.ofId ℂ (A₂ ⧸ T)).comp (aeval (0 : Fin 2 → ℂ)) := by
      apply algHom_ext
      simp [zero]
    apply Module.Finite.of_surjective (Algebra.linearMap ℂ (A₂ ⧸ T))
    intro z
    obtain ⟨v,hv⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective p) z
    exact ⟨_,(DFunLike.congr_fun eqn v).symm.trans hv⟩

end
end SquareFreeQuintic
