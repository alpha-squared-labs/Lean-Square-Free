/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulDescent
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulMultiplicity
import Mathlib.Tactic

/-! Explicit three-row coordinates in the exterior powers used for the parameter multiplicity. -/

@[expose] public section
namespace SquareFreeQuintic
open LinearMap Submodule TauCeti
noncomputable section
variable (R : Type) [CommRing R]

private def tupleEquiv : (R × R × R) ≃ₗ[R] (Fin 3 → R) where
  toFun t := ![t.1,t.2.1,t.2.2]
  invFun a := (a 0,a 1,a 2)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' r a := by funext i; fin_cases i <;> rfl

private def pairFaces : Fin 3 ≃ Set.powersetCard (Fin 3) 2 := by
  classical
  let e (i : Fin 3) := Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb i)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  refine ⟨fun a b eqn => ?_,?_⟩
  · have eqn' := Set.powersetCard.ofFinEmbEquiv.injective eqn
    have st := congrArg (fun p : Fin 2 ↪o Fin 3 => Set.range p) eqn'
    apply Set.singleton_injective
    simpa only [Fin.range_succAboveOrderEmb,compl_inj_iff] using st
  · rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin 3) 2),Set.powersetCard.card]
    simp

private def fullFace : Fin 1 ≃ Set.powersetCard (Fin 3) 3 := by
  classical
  let e (_ : Fin 1) := Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 3)).toOrderEmbedding)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  refine ⟨fun _ _ _ => Subsingleton.elim ..,?_⟩
  rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin 3) 3),Set.powersetCard.card]
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The exterior Koszul differentials of a triple are the three elementary
matrices, with one fixed orientation in degrees two and three. -/
theorem fibreBoundaryKoszulCoordinateEquivs (v : Fin 3 → R) :
    let φ := Fintype.linearCombination R v
    let ds := fibreBoundaryTripleDifferentials R (v 0) (v 1) (v 2)
    ∃ (e₀ : R ≃ₗ[R] ⋀[R]^0 (Fin 3 → R)) (e₁ : (R × R × R) ≃ₗ[R] ⋀[R]^1 (Fin 3 → R))
      (e₂ : (R × R × R) ≃ₗ[R] ⋀[R]^2 (Fin 3 → R)) (e₃ : R ≃ₗ[R] ⋀[R]^3 (Fin 3 → R)),
      (∀ t,koszulDifferential φ 0 (e₁ t)=e₀ (ds.1 t)) ∧
      (∀ t,koszulDifferential φ 1 (e₂ t)=e₁ (ds.2.1 t)) ∧
      (∀ t,koszulDifferential φ 2 (e₃ t)=e₂ (ds.2.2 t)) := by
  classical
  intro φ ds
  let b := Pi.basisFun R (Fin 3)
  let W (i : Fin 3) := exteriorPower.ιMulti R 2 (b ∘ i.succAbove)
  let U := exteriorPower.ιMulti R 3 b
  let perm := Equiv.swap (1:Fin 3) 2
  let b₂ := (b.exteriorPower 2).reindex (perm.trans pairFaces).symm
  let b₃ := (b.exteriorPower 3).reindex fullFace.symm
  let zero := exteriorPower.zeroEquiv R (Fin 3 → R)
  let one := exteriorPower.oneEquiv R (Fin 3 → R)
  let e₁ := (tupleEquiv R).trans one.symm
  let e₂ := (tupleEquiv R).trans b₂.equivFun.symm
  let e₃ := (LinearEquiv.funUnique (Fin 1) R R).symm.trans b₃.equivFun.symm
  have bv (i : Fin 3) : φ (b i)=v i := by
    fin_cases i <;> simp [φ,b,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply]
  have faces (i : Fin 3) : b₂ i=W (perm i) := by
    rw [show b₂ i=b.exteriorPower 2 (pairFaces (perm i)) from Module.Basis.reindex_apply ..,
      exteriorPower.basis_apply]
    change exteriorPower.ιMulti R 2 (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb (perm i)))))=_
    rw [Equiv.symm_apply_apply]; rfl
  have full : b₃ 0=U := by
    rw [show b₃ 0=b.exteriorPower 3 (fullFace 0) from Module.Basis.reindex_apply ..,exteriorPower.basis_apply]
    change exteriorPower.ιMulti R 3 (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 3)).toOrderEmbedding))))=_
    rw [Equiv.symm_apply_apply]; rfl
  have two (t : R × R × R) : e₂ t=t.1 • W 0+t.2.1 • W 2+t.2.2 • W 1 := by
    change b₂.equivFun.symm _=_
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_three,faces,faces,faces]
    simp [perm,Equiv.swap_apply_def,tupleEquiv,add_assoc]
  have three (t : R) : e₃ t=t • U := by
    change b₃.equivFun.symm _=_
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_one,full]; rfl
  have dw (i : Fin 3) : one (koszulDifferential φ 1 (W i))=
      v (i.succAbove 0) • b (i.succAbove 1)-v (i.succAbove 1) • b (i.succAbove 0) := by
    simpa only [Function.comp_apply,bv] using oneEquiv_koszulDifferential_one φ (b ∘ i.succAbove)
  have oneTuple (t : R × R × R) : one (e₁ t)=(tupleEquiv R) t := one.apply_symm_apply _
  refine ⟨zero.symm,e₁,e₂,e₃,?_,?_,?_⟩
  · intro t; apply zero.injective
    rw [zero.apply_symm_apply,zeroEquiv_koszulDifferential_zero]
    rw [show exteriorPower.oneEquiv R (Fin 3 → R) (e₁ t)=(tupleEquiv R) t from oneTuple t]
    rw [Fintype.linearCombination_apply,Fin.sum_univ_three]
    change t.1 * v 0 + t.2.1 * v 1 + t.2.2 * v 2 = v 0 * t.1 + v 1 * t.2.1 + v 2 * t.2.2
    ring
  · intro t; apply one.injective
    rw [oneTuple]
    simp only [two,map_add,map_smul,dw]
    ext i
    change _ = ![-v 1*t.2.1-v 2*t.2.2,v 0*t.2.1-v 2*t.1,v 0*t.2.2+v 1*t.1] i
    fin_cases i <;> simp [b,Pi.basisFun_apply,Fin.succAbove] <;> ring
  · intro t
    have diff : koszulDifferential φ 2 U=v 0 • W 0-v 1 • W 1+v 2 • W 2 := by
      rw [show U=exteriorPower.ιMulti R 3 b from rfl,koszulDifferential_ιMulti,Fin.sum_univ_three]
      simp only [bv,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,one_mul,neg_one_mul,neg_one_sq]
      change v 0 • W 0 + (-v 1) • W 1 + v 2 • W 2=_
      rw [_root_.neg_smul (v 1) (W 1),sub_eq_add_neg]
    rw [three,map_smul,diff,two]
    change _=(v 0*t) • W 0+(v 2*t) • W 2+(-(v 1)*t) • W 1
    rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul,neg_mul,_root_.neg_smul (v 1*t) (W 1)]
    rw [mul_comm t (v 0),mul_comm t (v 1),mul_comm t (v 2)]; abel

end
end SquareFreeQuintic
