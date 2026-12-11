/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreLocalPencilDivisor
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import Mathlib.Tactic

/-! The source-side Chow divisor on the actual possibly nonreduced marked section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private theorem generated (J : Ideal A₄) (π : A₂ →ₐ[ℂ] A₄) (z w : A₄) (G : Fin 4 → A₂)
    (v u : Fin 4 → ℂ) (eqn : ∀ j,X j=π (G j)+z*C (v j)+w*C (u j)) :
    let q := Ideal.Quotient.mk J
    letI : Algebra A₂ (A₄ ⧸ J) := (q.comp π.toRingHom).toAlgebra
    Algebra.adjoin A₂ {q z,q w}=⊤ := by
  intro q
  let _ : Algebra A₂ (A₄ ⧸ J) := (q.comp π.toRingHom).toAlgebra
  let A := Algebra.adjoin A₂ {q z,q w}
  have im (a) : q (π a)∈A := A.algebraMap_mem a
  have cs (c : ℂ) : q (C c)∈A := by simpa only [algHom_C,MvPolynomial.algebraMap_eq] using im (C c)
  have vz : q z∈A := Algebra.subset_adjoin (by simp)
  have vw : q w∈A := Algebra.subset_adjoin (by simp)
  have var (j) : q (X j)∈A := by
    rw [eqn,map_add,map_add,map_mul,map_mul]
    exact A.add_mem (A.add_mem (im _) (A.mul_mem vz (cs _))) (A.mul_mem vw (cs _))
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
  change q F∈A
  induction F using MvPolynomial.induction_on with
  | C c => exact cs c
  | add F H a b => rw [map_add]; exact A.add_mem a b
  | mul_X F j a => rw [map_mul]; exact A.mul_mem a (var j)

private theorem sectionAtZero (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) :
    let H := fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)
    ∀ a : A₂,H (fibreCentreInterceptMap k h c b d a)=C (eval (0 : Fin 2 → ℂ) a) := by
  intro H
  have eqn : H.comp (fibreCentreInterceptMap k h c b d) =
      (Algebra.ofId ℂ A₂).comp (aeval (0 : Fin 2 → ℂ)) := by
    apply algHom_ext
    intro a
    fin_cases a <;> simp [H,fibreCentreInterceptMap,fibreCentrePlaneChart,fibreCentreAffineCut,fibreCentreLinearNormal,
      section_free,section_normal,algHom_C,MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun eqn

/-- For an integral projective surface admitting the stated incidence
form, the characteristic polynomial of the marked finite section divides
its actual pencil restriction for all but finitely many complex slopes.
No restriction formula or simple-root condition is assumed on the source. -/
theorem fibreCentreSourcePencilDivisor (I : Ideal A₅) [I.IsPrime] (P : Pl) (inc : fibreCentreLineIncidence I P)
    (e : ℕ) (degree : P.IsHomogeneous e) (hom : ∀ F∈I,∀ n,homogeneousComponent n F∈I)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (live : OAI.QuarticPowerFree.genericPoint I i≠0)
    (away : fibreCentreNoInfinity (OAI.QuarticPowerFree.genericPoint I) i k h d b) :
    let J := I.map (TauCeti.dehomogenize i).toRingHom
    let H := fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)
    let T := J.map H.toRingHom
    fibreCentreRegularCuts J k h c b d → ∀ fin : Module.Finite ℂ (A₂ ⧸ T),
      ∃ bad : Set ℂ,bad.Finite ∧ ∀ l∉bad,@fibreCentrePencilCharacteristic T fin l ∣
        fibreCentrePencilRestriction (fibreCentreSliceBasis i k h c b d) l P := by
  intro J H T regular fin
  let π := fibreCentreInterceptMap k h c b d
  let q := Ideal.Quotient.mkₐ ℂ J
  let a := Ideal.Quotient.mkₐ ℂ T
  let S := A₂ ⧸ T
  let q₀ : (A₄ ⧸ J) →ₐ[ℂ] S := Ideal.Quotient.liftₐ J (a.comp H) (fun t ht => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ht))
  let z (r : Fin 2) : A₄ := X (k.succAbove (h.succAbove r))
  let _ : Algebra A₂ (A₄ ⧸ J) := fibreCentreInterceptAlgebra J k h c b d
  let _ : Module A₂ (A₄ ⧸ J) := (fibreCentreInterceptAlgebra J k h c b d).toModule
  let _ : Module.Finite A₂ (A₄ ⧸ J) := fibreCentreFiniteChowProjection I P inc e degree i k h c b d away
  let _ : J.IsPrime := by
    change (I.map (TauCeti.dehomogenize i).toRingHom).IsPrime
    rw [fibreCentreConeChartIdeal I hom i live]
    exact RingHom.ker_isPrime _
  obtain ⟨p,hp,free⟩ := fibreCentreProjectionFreeNear I P inc e degree i k h c b d away regular
  obtain ⟨G,v,w,chart,_⟩ := fibreCentreParallelCoordinates i k h c b d
  have gen := generated J π (z 0) (z 1) (fun j => G (i.succAbove j)) (fun j => v (i.succAbove j)) (fun j => w (i.succAbove j))
    (fun j => by simpa only [Fin.insertNth_apply_succAbove] using chart (i.succAbove j))
  have onto : Function.Surjective q₀ := by
    intro s
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨g,hg⟩ := ((fibreCentrePivotSectionKernel h _).1.comp (fibreCentrePivotSectionKernel k _).1) f
    exact ⟨q g,congrArg a hg⟩
  have compat (f : A₂) : q₀ (algebraMap A₂ (A₄ ⧸ J) f)=algebraMap ℂ S (aeval (0 : Fin 2 → ℂ) f) := by
    change a (H (π f))=_
    rw [sectionAtZero k h c b d f]
    exact a.commutes _
  obtain ⟨bad,finite,divide⟩ := fibreCentreLocalPencilDivisor A₂ (A₄ ⧸ J) S (aeval (0 : Fin 2 → ℂ))
    q₀.toRingHom onto compat p hp free (q (z 0)) (q (z 1)) gen
  refine ⟨bad,finite,fun l outside => ?_⟩
  obtain ⟨F,ann,origin⟩ := fibreCentreProjectedAnnihilator I P inc i k h c b d (show J.IsRadical from Ideal.IsPrime.isRadical ‹_›) l
  let _ : SMul A₂ (A₄ ⧸ J) := (fibreCentreInterceptAlgebra J k h c b d).toSMul
  let t : A₄ ⧸ J := q (z 0)+algebraMap ℂ A₂ l • q (z 1)
  have label : t=q (z 0+C l*z 1) := by
    change _=q (z 0+C l*z 1)
    rw [map_add,map_mul]
    change q (z 0)+q (π (C l))*q (z 1)=_
    rw [show π (C l)=C l from π.commutes l]
  have div := divide l outside F (by rw [show q (z 0)+algebraMap ℂ A₂ l • q (z 1)=t from rfl,label]; exact ann)
  have val : q₀ t=a (X 0+C l*X 1) := by
    rw [label]
    change a (H (z 0+C l*z 1))=_
    simp [H,z,fibreCentrePlaneChart,section_normal,algHom_C,MvPolynomial.algebraMap_eq]
  rw [←origin]
  change (Algebra.lmul ℂ S (a (X 0+C l*X 1))).charpoly ∣ _
  rw [←val]
  exact div

end
end SquareFreeQuintic
