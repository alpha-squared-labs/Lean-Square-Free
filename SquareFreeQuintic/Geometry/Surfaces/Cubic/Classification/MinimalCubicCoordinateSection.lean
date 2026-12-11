/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicInnerDegree
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! Coordinate subspaces retain the degree filtration of any scheme contained in them. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Submodule Module Filter
noncomputable section
local notation "A" n => MvPolynomial (Fin n) ℂ
variable {n : ℕ}

private theorem killInside (e : Fin n ↪ Fin 5) (i : Fin n) :
    killCompl (R := ℂ) e.injective (X (e i))=X i := by
  simpa only [rename_X] using killCompl_rename_app e.injective (X i : A n)

private theorem killOutside (e : Fin n ↪ Fin 5) (i : Fin 5) (out : i∉Set.range e) :
    killCompl (R := ℂ) e.injective (X i)=0 := by
  simp only [killCompl,aeval_X,dite_eq_right out]

private theorem killDegree (e : Fin n ↪ Fin 5) (F : A 5) : (killCompl e.injective F).totalDegree≤F.totalDegree := by
  unfold killCompl
  apply le_trans (totalDegree_aeval_le (D := 1) F (fun j _ => ?_)) (mul_one _).le
  split_ifs <;> simp

private theorem axisReconstruct (P : Ideal (A 5)) (e : Fin n ↪ Fin 5)
    (outside : ∀ i,i∉Set.range e → X i∈P) (F : A 5) :
    (Ideal.Quotient.mkₐ ℂ P) (rename e (killCompl e.injective F))=(Ideal.Quotient.mkₐ ℂ P) F := by
  let q := Ideal.Quotient.mkₐ ℂ P
  have same : (q.comp (rename e)).comp (killCompl e.injective)=q := by
    apply algHom_ext
    intro i
    by_cases h : i∈Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp only [AlgHom.comp_apply,killInside,rename_X]
    · simp only [AlgHom.comp_apply,killOutside e i h,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (outside i h)).symm
  exact DFunLike.congr_fun same F

private theorem restrictMem (P : Ideal (A 5)) (e : Fin n ↪ Fin 5)
    (outside : ∀ i,i∉Set.range e → X i∈P) (F : A 5) :
    killCompl e.injective F∈P.comap (rename e).toRingHom ↔ F∈P := by
  change rename e (killCompl e.injective F)∈P ↔ _
  rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem]
  exact congrArg (fun v => v=0) (axisReconstruct P e outside F) |> Iff.of_eq

/-- The filtered Hilbert polynomial can be computed in just the live coordinate
variables, even for a nonreduced scheme contained in a coordinate plane or line. -/
theorem minimalCubicCoordinateHilbert (P : Ideal (A 5)) (e : Fin n ↪ Fin 5)
    (outside : ∀ i,i∉Set.range e → X i∈P) :
    coordinateHilbert (P.comap (rename e).toRingHom)=coordinateHilbert P := by
  let q := Ideal.Quotient.mkₐ ℂ P
  let φ := q.comp (rename e)
  let J := RingHom.ker φ.toRingHom
  have ker : J=P.comap (rename e).toRingHom := Ideal.ext fun F => Ideal.Quotient.eq_zero_iff_mem
  rw [←ker]
  let ψ : ((A n) ⧸ J) →ₐ[ℂ] ((A 5) ⧸ P) := Ideal.kerLiftAlg φ
  have same (d : ℕ) : fibreCentreHilbert J d=fibreCentreHilbert P d := by
    let U : Submodule ℂ ((A n) ⧸ J) := (totalSpace d).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap
    let W : Submodule ℂ ((A 5) ⧸ P) := (totalSpace d).map q.toLinearMap
    have img : U.map ψ.toLinearMap=W := by
      apply le_antisymm
      · rintro _ ⟨_,⟨F,hF,rfl⟩,rfl⟩
        exact ⟨rename e F,mem_totalSpace.mpr ((totalDegree_rename_le _ F).trans (mem_totalSpace.mp hF)),rfl⟩
      · rintro _ ⟨F,hF,rfl⟩
        let G := killCompl e.injective F
        exact ⟨Ideal.Quotient.mk J G,⟨G,mem_totalSpace.mpr ((killDegree e F).trans (mem_totalSpace.mp hF)),rfl⟩,
          axisReconstruct P e outside F⟩
    change finrank ℂ U=finrank ℂ W
    rw [←img]
    have inj : Function.Injective ψ.toLinearMap := Ideal.kerLiftAlg_injective φ
    let equiv : U ≃ₗ[ℂ] U.map ψ.toLinearMap := U.equivMapOfInjective ψ.toLinearMap inj
    exact equiv.finrank_eq
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually J,coordinateHilbert_eventually P] with d hj hp
  exact hj.symm.trans ((congrArg (fun k : ℕ => (k:ℚ)) (same d)).trans hp)

private theorem axisValue (e : Fin n ↪ Fin 5) (z : Fin 5 → ℂ) (off : ∀ i,i∉Set.range e → z i=0) (F : A 5) :
    aeval (z ∘ e) (killCompl e.injective F)=aeval z F := by
  have same : (aeval (R := ℂ) (z ∘ e)).comp (killCompl e.injective)=aeval z := by
    apply algHom_ext
    intro i
    by_cases hi : i∈Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp only [AlgHom.comp_apply,killInside,aeval_X,Function.comp_apply]
    · simp only [AlgHom.comp_apply,killOutside e i hi,map_zero,aeval_X,off i hi]
  exact DFunLike.congr_fun same F

private theorem bottomDim (n : ℕ) : affineDimension (⊥ : Ideal (A n))=n := by
  let I : Ideal (A n) := ⊥
  have rank := hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)
  change (affineDimension I:Cardinal)=_ at rank
  rw [(AlgEquiv.quotientBot ℂ (A n)).trdeg_eq,MvPolynomial.trdeg_of_isDomain] at rank
  simpa only [Cardinal.mk_fintype,Cardinal.lift_natCast,Fintype.card_fin,Nat.cast_inj] using rank

private theorem enumerateAxes (s : Finset (Fin 5)) (card : s.card=n) :
    ∃ e : Fin n ↪ Fin 5,∀ i,i∈Set.range e ↔ i∈s := by
  let b := s.equivFinOfCardEq card
  let e := b.symm.toEmbedding.trans (Function.Embedding.subtype (fun i => i∈s))
  refine ⟨e,fun i => ⟨fun ⟨j,h⟩ => h ▸ (b.symm j).property,fun hi => ⟨b ⟨i,hi⟩,?_⟩⟩⟩
  exact congrArg Subtype.val (b.symm_apply_apply ⟨i,hi⟩)

/-- A two-dimensional cone prime on a coordinate line fills the entire line.
The assertion also rules out a curve supported on fewer than two coordinates. -/
theorem minimalCubicFullCoordinateLine (P : Ideal (A 5)) [P.IsPrime] (dim : affineDimension P=2)
    (e : Fin 2 ↪ Fin 5) (outside : ∀ i,i∉Set.range e → X i∈P) (s t : ℂ) :
    Pi.single (e 0) s+Pi.single (e 1) t∈zeroLocus ℂ P := by
  let J := P.comap (rename e).toRingHom
  have _ : J.IsPrime := Ideal.IsPrime.comap _
  have dJ : affineDimension J=2 := (congrArg Polynomial.natDegree (minimalCubicCoordinateHilbert P e outside)).trans dim
  have bot : (⊥ : Ideal (A 2))=J := prime_same_dimension_eq _ _ bot_le (bottomDim 2) dJ
  let z : Fin 5 → ℂ := Pi.single (e 0) s+Pi.single (e 1) t
  intro F hF
  have mem : killCompl e.injective F∈J := (restrictMem P e outside F).mpr hF
  have val := axisValue e z (fun j hj => by
    have h (k : Fin 2) : j≠e k := fun eqn => hj ⟨k,eqn.symm⟩
    simp [z,Pi.single_eq_of_ne,h]) F
  rw [←bot,Ideal.mem_bot] at mem
  rw [←val,mem,map_zero]

end
end SquareFreeQuintic
