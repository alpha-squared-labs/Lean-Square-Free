/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreBracketChart
public import TauCeti.RingTheory.MvPolynomial.Plucker.Groebner
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic

/-! Primality of the boundary of the standard line chart by straightening. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial TauCeti
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "M" => MvPolynomial (Fin 5 × Fin 2) ℂ
local notation "V" => (Lex (Fin 2 ↪o Fin 5))ᵒᵈ
local notation "T" => MvPolynomial V ℂ
local notation "L" => Lex (Fin 5 × Fin 2)

private def pivotRows : Fin 2 ↪o Fin 5 := Fin.castLEOrderEmb (by decide)

private def rows : FibreCentrePluckerIndex ≃ (Fin 2 ↪o Fin 5) where
  toFun s := .ofStrictMono ![s.val.1,s.val.2] (Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    exact s.property))
  invFun I := ⟨(I 0,I 1),I.strictMono (by decide)⟩
  left_inv _ := rfl
  right_inv I := by ext i; fin_cases i <;> rfl

private def labels : FibreCentrePluckerIndex ≃ V := rows.trans pluckerVar

private theorem minorValue (I : Fin 2 ↪o Fin 5) :
    maximalMinor ℂ I=X (I 0,0)*X (I 1,1)-X (I 0,1)*X (I 1,0) := by
  rw [maximalMinor_def,Matrix.mvPolynomialMinor_eq_det_submatrix,Matrix.det_fin_two]
  rfl

private theorem toBrackets (P : Pl) : pluckerEval ℂ 5 2 (rename labels P)=fibreCentreBracketMap P := by
  have eqn : (pluckerEval ℂ 5 2).comp (rename labels)=fibreCentreBracketMap := by
    apply algHom_ext
    intro s
    rw [AlgHom.comp_apply,rename_X,pluckerEval_X,minorValue]
    simp only [fibreCentreBracketMap,aeval_X,fibreCentreMinors,labels,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun eqn P

private def cutVars : Set L := {toLex (0,1),toLex (1,1)}
private def cutIdeal : Ideal (MvPolynomial L ℂ) := Ideal.span (X '' cutVars)
private def test : T →ₐ[ℂ] MvPolynomial L ℂ := (rename toLex).comp (pluckerEval ℂ 5 2)

private theorem secondRow (I : Fin 2 ↪o Fin 5) : I 1=1 ↔ I=pivotRows := by
  constructor
  · intro h
    have lt := I.strictMono (show (0:Fin 2)<1 by decide)
    have zero : I 0=0 := by rw [h] at lt; exact Fin.ext (by omega)
    apply DFunLike.ext
    intro i
    fin_cases i
    · exact zero
    · exact h
  · rintro rfl
    rfl

private theorem diagonalAvoids (e : V →₀ ℕ) (chain : IsPluckerChainExponent e)
    (avoid : e (pluckerVar pivotRows)=0) : ∀ i∈cutVars, pluckerDiagonalWeight 5 2 e i=0 := by
  classical
  obtain ⟨⟨m,C⟩,eqn⟩ := (pluckerChainExponentEquiv 5 2).surjective ⟨e,chain⟩
  have he := (coe_pluckerChainExponentEquiv_apply C).symm.trans (congrArg Subtype.val eqn)
  change pluckerChainExponent C=e at he
  rw [←he,pluckerChainExponent_apply] at avoid
  rw [←he]
  intro i hi
  rcases (show i=toLex (0,1) ∨ i=toLex (1,1) from hi) with rfl | rfl
  · rw [pluckerDiagonalWeight_pluckerChainExponent_apply]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have bad := (Finset.mem_filter.mp ha).2
    have lt := (C a).strictMono (show (0:Fin 2)<1 by decide)
    rw [bad] at lt
    exact (not_lt_of_ge (Fin.zero_le _)) lt
  · simpa only [pluckerDiagonalWeight_pluckerChainExponent_apply,secondRow] using avoid

/-- A standard remainder with no pivot column is detected on the boundary:
its leading diagonal monomial survives setting the two pivot-row entries
of the second column equal to zero. -/
private theorem remainderDetected (r : T) (hr : r∈restrictSupport ℂ {e | IsPluckerChainExponent e})
    (avoid : ∀ e∈r.support, e (pluckerVar pivotRows)=0) (van : test r∈cutIdeal) : r=0 := by
  by_contra nz
  obtain ⟨e,he,deg,_⟩ := exists_mem_support_degree_rename_toLex_pluckerEval_eq_and_leadingCoeff_eq ℂ 5 2 hr nz
  have live := rename_toLex_pluckerEval_ne_zero ℂ 5 2 hr nz
  obtain ⟨i,hi,pos⟩ := mem_ideal_span_X_image.mp van _ (MonomialOrder.lex.degree_mem_support live)
  change MonomialOrder.lex.degree (test r)=_ at deg
  rw [deg] at pos
  exact pos (diagonalAvoids e ((mem_restrictSupport_iff ℂ).mp hr he) (avoid e he) i hi)

private theorem pivotCut : test (X (pluckerVar pivotRows))∈cutIdeal := by
  change rename toLex (pluckerEval ℂ 5 2 (X _))∈_
  rw [pluckerEval_X_pluckerVar,minorValue,map_sub,map_mul,map_mul]
  simp only [rename_X]
  apply Ideal.sub_mem
  · apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨toLex (1,1),Or.inr rfl,rfl⟩
  · apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨toLex (0,1),Or.inl rfl,rfl⟩

private theorem cutNormal (f : T) :
    test f∈cutIdeal ↔ ∃ b : T, pluckerEval ℂ 5 2 f=pluckerEval ℂ 5 2 (X (pluckerVar pivotRows)*b) := by
  classical
  let p := pluckerVar pivotRows
  let n := pluckerNormalForm ℂ 5 2 f
  let b := n.divMonomial (Finsupp.single p 1)
  let r := n.modMonomial (Finsupp.single p 1)
  have split : X p*b+r=n := divMonomial_add_modMonomial_single n p
  have norm : pluckerEval ℂ 5 2 n=pluckerEval ℂ 5 2 f := pluckerEval_pluckerNormalForm ..
  have cut : test (X p*b)∈cutIdeal := by rw [map_mul]; exact Ideal.mul_mem_right _ _ pivotCut
  constructor
  · intro van
    have vn : test n∈cutIdeal := by simpa only [test,AlgHom.comp_apply,norm] using van
    have vr : test r∈cutIdeal := by
      rw [←split,map_add] at vn
      exact (cutIdeal.add_mem_iff_right cut).mp vn
    have support (e : V →₀ ℕ) (he : e∈r.support) : ¬ Finsupp.single p 1 ≤ e := by
      intro bad
      exact (mem_support_iff.mp he) (coeff_modMonomial_of_le n bad)
    have hr : r∈restrictSupport ℂ {e | IsPluckerChainExponent e} := by
      apply (mem_restrictSupport_iff ℂ).mpr
      intro e he
      apply (mem_restrictSupport_iff ℂ).mp (pluckerNormalForm_mem_restrictSupport ℂ 5 2 f)
      apply mem_support_iff.mpr
      exact (coeff_modMonomial_of_not_le n (support e he)) ▸ mem_support_iff.mp he
    have absent (e : V →₀ ℕ) (he : e∈r.support) : e p=0 :=
      Nat.eq_zero_of_not_pos (fun pos => support e he (Finsupp.single_le_iff.mpr pos))
    obtain zero := remainderDetected r hr absent vr
    rw [zero,add_zero] at split
    exact ⟨b,norm.symm.trans (congrArg _ split.symm)⟩
  · rintro ⟨g,hg⟩
    change rename toLex (pluckerEval ℂ 5 2 f)∈_
    rw [hg]
    change test (X p*g)∈_
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ pivotCut

/-- The Schubert divisor in the ten-coordinate presentation. The two vanished
matrix entries parametrize its closure, via their contraction to brackets. -/
def fibreCentrePivotBoundary : Ideal Pl :=
  Ideal.comap ((rename toLex).comp fibreCentreBracketMap).toRingHom
    (Ideal.span (X '' ({toLex (0,1),toLex (1,1)} : Set L)))

theorem fibreCentrePivotBoundaryPrime : fibreCentrePivotBoundary.IsPrime :=
  Ideal.IsPrime.comap _ (hK := span_X_image_isPrime cutVars)

/-- On the bracket algebra the prime boundary ideal is generated by the
pivot minor itself, including scheme-theoretically at the boundary. -/
theorem fibreCentrePivotBoundaryIff (P : Pl) :
    P∈fibreCentrePivotBoundary ↔
      ∃ B : Pl, fibreCentreBracketMap P=fibreCentreBracketMap (fibreCentrePivot*B) := by
  have hp : labels ⟨(0,1),by decide⟩=pluckerVar pivotRows := by
    apply pluckerVar.injective.eq_iff.mpr
    ext i
    fin_cases i <;> rfl
  change rename toLex (fibreCentreBracketMap P)∈cutIdeal ↔ _
  rw [←toBrackets]
  change test (rename labels P)∈cutIdeal ↔ _
  rw [cutNormal]
  have eqn (B : Pl) : rename labels (fibreCentrePivot*B)=X (pluckerVar pivotRows)*rename labels B := by
    rw [map_mul,fibreCentrePivot,rename_X,hp]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨rename labels.symm g,?_⟩
    rw [←toBrackets,eqn,rename_rename]
    simpa using hg
  · rintro ⟨B,hB⟩
    exact ⟨rename labels B,by rw [←eqn,toBrackets (fibreCentrePivot*B)]; exact hB⟩

end
end SquareFreeQuintic
