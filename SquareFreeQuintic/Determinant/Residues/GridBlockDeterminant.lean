/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.GridBlockPatch
public import SquareFreeQuintic.Determinant.Residues.IntegralDeterminant
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import all SquareFreeQuintic.Determinant.Residues.IntegralDeterminant
import all SquareFreeQuintic.Counting.Patches.ProjectiveResidues
import all SquareFreeQuintic.Determinant.Residues.ResidueDeterminant
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.DeformedRoots
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueRelations

/-! The determinant divisibility on the original coordinates of one block. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

/-- The matrix uses the original integral rows, including their contents. -/
def gridBlockSectionMatrix {R : Type*} [CommRing R] {ℓ : ℕ}
    (pts : Fin ℓ → PrimitiveGridBlock) (content : Fin ℓ → ℤ)
    (P : Fin ℓ → MvPolynomial (Fin 5) R) : Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.of fun i j => eval (fun z => ((content i * (pts i).val z : ℤ) : R)) (P j)

/-- Set the chosen homogeneous axis to one and keep the four other coordinates. -/
def gridBlockAxisSection {R : Type*} [CommRing R]
    (a : Fin 5) (P : MvPolynomial (Fin 5) R) : MvPolynomial (Fin 4) R :=
  eval₂ C (fun j => Fin.cases 1 X (Equiv.swap 0 a j)) P

private theorem gridBlockAxisSectionEval {R : Type*} [CommRing R] (a : Fin 5)
    (P : MvPolynomial (Fin 5) R) (x : Fin 5 → R) (hx : x a = 1) :
    eval (fun i => x (Equiv.swap 0 a i.succ)) (gridBlockAxisSection a P) = eval x P := by
  rw [gridBlockAxisSection,mv_eval_substitute]
  apply congrArg (fun y => eval y P)
  funext i
  obtain ⟨j,rfl⟩ := (Equiv.swap 0 a).surjective i
  cases j using Fin.cases <;> simp [hx]

set_option maxHeartbeats 800000 in
private theorem gridBlockSectionRow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (φ : ℤ_[p] →+* R) (a : Fin 5) (x : PrimitiveGridBlock) (axis : gridResidueVector p x a ≠ 0)
    (s : ℤ) (P : MvPolynomial (Fin 5) R) (D : ℕ) (hom : P.IsHomogeneous D) :
    eval (fun j => ((s*x.val j : ℤ) : R)) P =
      ((s*x.val a : ℤ) : R)^D * eval (φ ∘ padicGridRatios p x a) (gridBlockAxisSection a P) := by
  let y (j : Fin 5) : R := φ ((x.val j : ℤ_[p]) * Ring.inverse (x.val a : ℤ_[p]))
  have u := padicPivotUnit x a axis
  have one : y a = 1 := by simp [y, -map_mul, Ring.mul_inverse_cancel _ u]
  have scale (j : Fin 5) : ((s*x.val a : ℤ) : R)*y j = ((s*x.val j : ℤ) : R) := by
    dsimp only [y]
    rw [Int.cast_mul,Int.cast_mul,← map_intCast φ (x.val a),mul_assoc,← map_mul,
      mul_left_comm, Ring.mul_inverse_cancel _ u,mul_one,map_intCast]
  have chart : eval (φ ∘ padicGridRatios p x a) (gridBlockAxisSection a P) = eval y P :=
    gridBlockAxisSectionEval a P y one
  have coords : ((s*x.val a : ℤ) : R) • y = fun j => ((s*x.val j : ℤ) : R) := funext scale
  rw [chart,← hom.eval_smul,coords]

private theorem mapGridBlockPadicRatios {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (φ : ℤ_[p] →+* F) (a : Fin 5) (x : PrimitiveGridBlock) (axis : gridResidueVector p x a ≠ 0) :
    φ ∘ padicGridRatios p x a = gridBlockAffineRatios a x := by
  funext j
  simp [padicGridRatios,gridBlockAffineRatios,(padicPivotUnit x a axis).map_ringInverse φ,div_eq_mul_inv]

private theorem mapGridBlockIntegralEval {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin 4 → R) (g : MvPolynomial (Fin 4) ℤ) :
    φ (eval x (map (Int.castRingHom R) g)) = eval (φ ∘ x) (map (Int.castRingHom S) g) := by
  rw [← mv_eval_map_at,map_map,Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom S)]
  rfl

private theorem gridBlockIntegralZero {p : ℕ} [Fact p.Prime] (a : Fin 5)
    (x : PrimitiveGridBlock) (axis : gridResidueVector p x a ≠ 0) (g : MvPolynomial (Fin 4) ℤ)
    (zero : eval (gridBlockAffineRatios a x) (map (Int.castRingHom ℂ) g) = 0) :
    eval (padicGridRatios p x a) (map (Int.castRingHom ℤ_[p]) g) = 0 := by
  let q := eval (gridBlockAffineRatios (F := ℚ) a x) (map (Int.castRingHom ℚ) g)
  have value (F : Type) [Field F] [CharZero F] :
      Rat.castHom F q = eval (gridBlockAffineRatios a x) (map (Int.castRingHom F) g) := by
    dsimp only [q]
    rw [mapGridBlockIntegralEval]
    apply congrArg (fun y => eval y _)
    funext j
    simp [gridBlockAffineRatios]
  have hq : q = 0 := (Rat.castHom ℂ).injective (by rw [value ℂ,zero,map_zero])
  let φ : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  apply (show Function.Injective φ from Subtype.coe_injective)
  rw [map_zero,mapGridBlockIntegralEval,mapGridBlockPadicRatios φ a x axis,← value ℚ_[p],hq,map_zero]

/-- A prime with a unit axis and nonzero projected Jacobian minor gives
the determinant exponent for the dimension of the single-block patch. -/
theorem gridBlockDeterminantDvd {R : Type*} [CommRing R] {p r ℓ : ℕ} [Fact p.Prime]
    (hr : 0 < r) (Q : IntegerPatch 4) (rank : Nat.card Q.free = r)
    (a : Fin 5) (u : PrimitiveGridBlock) (pts : Fin ℓ → PrimitiveGridBlock)
    (same : ∀ i, gridProjectiveResidue p u = gridProjectiveResidue p (pts i))
    (axis : gridResidueVector p u a ≠ 0)
    (centre : ∀ j, eval (gridBlockAffineRatios a u) (map (Int.castRingHom ℂ) (Q.equations j)) = 0)
    (rows : ∀ i j, eval (gridBlockAffineRatios a (pts i)) (map (Int.castRingHom ℂ) (Q.equations j)) = 0)
    (minor : eval (gridBlockAffineRatios a u) (map (Int.castRingHom (ZMod p)) Q.minor) ≠ 0)
    (content : Fin ℓ → ℤ) (D : ℕ) (P : Fin ℓ → MvPolynomial (Fin 5) R)
    (hom : ∀ j, (P j).IsHomogeneous D) :
    (p : R)^monomialWeight r ℓ ∣ (gridBlockSectionMatrix pts content P).det := by
  classical
  let k := Fintype.card ↥(Q.freeᶜ)
  let dep := (Fintype.equivFin ↥(Q.freeᶜ)).symm
  let free : Fin r ≃ Q.free :=
    (finCongr (by simpa only [Nat.card_eq_fintype_card] using rank.symm)).trans
      (Fintype.equivFin Q.free).symm
  let perm : Fin r ⊕ Fin k ≃ Fin 4 := (Equiv.sumCongr free dep).trans (Equiv.Set.sumCompl Q.free)
  let m := monomialWeight r ℓ
  let I : Ideal R := Ideal.span {(p : R)^m}
  let f := padicQuotientMap R p m
  let φ := Ideal.Quotient.mk I
  let G (j : Fin k) := rename perm.symm (map (Int.castRingHom ℤ_[p]) (Q.equations (dep j)))
  let z (x : PrimitiveGridBlock) := padicGridRatios p x a
  let c := z u ∘ perm
  let w (i : Fin ℓ) := z (pts i) ∘ perm
  have ev (x : PrimitiveGridBlock) (F : MvPolynomial (Fin 4) ℤ_[p]) :
      eval (z x ∘ perm) (rename perm.symm F) = eval (z x) F := by
    rw [eval_rename]
    simp [Function.comp_def]
  have rowAxis (i : Fin ℓ) := residueAxisRatios p u (pts i) (same i) a axis
  have near (i : Fin ℓ) (j : Fin 4) : (p : ℤ_[p]) ∣ z (pts i) j - z u j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
      RingHom.mem_ker,map_sub,sub_eq_zero]
    exact (padicRatioReduction _ _ (rowAxis i).1 _).trans
      ((congrFun (rowAxis i).2 _).symm.trans (padicRatioReduction _ _ axis _).symm)
  have root (j : Fin k) : eval c (G j) = 0 :=
    (ev u _).trans (gridBlockIntegralZero a u axis _ (centre (dep j)))
  have onPatch (i : Fin ℓ) (j : Fin k) : eval (w i) (G j) = 0 :=
    (ev (pts i) _).trans (gridBlockIntegralZero a (pts i) (rowAxis i).1 _ (rows i (dep j)))
  let J : Matrix ↥(Q.freeᶜ) ↥(Q.freeᶜ) ℤ_[p] := Matrix.of fun j l =>
    eval (z u) (pderiv l.val (map (Int.castRingHom ℤ_[p]) (Q.equations j)))
  have reorder : (Matrix.of fun j l => eval c (pderiv (Sum.inr l) (G j))) = J.submatrix dep dep := by
    apply Matrix.ext
    intro j l
    have pos : perm.symm (dep l).val = Sum.inr l := perm.injective (by simp [perm])
    change eval c (pderiv (Sum.inr l)
      (rename perm.symm (map (Int.castRingHom ℤ_[p]) (Q.equations (dep j))))) = _
    rw [← pos,pderiv_rename perm.symm.injective,ev]
    rfl
  let red : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  let y := gridBlockAffineRatios (F := ZMod p) a u
  have jac : red.mapMatrix J = Matrix.of fun j l =>
      eval y (pderiv l.val (map (Int.castRingHom (ZMod p)) (Q.equations j))) := by
    ext j l
    change red (eval (z u) (pderiv l.val (map _ _))) = eval y (pderiv l.val (map _ _))
    rw [pderiv_map,pderiv_map,mapGridBlockIntegralEval,mapGridBlockPadicRatios red a u axis]
  have unit : IsUnit (Matrix.of fun j l => eval c (pderiv (Sum.inr l) (G j))).det := by
    apply unitFromReduction
    change red _ ≠ 0
    rw [reorder,Matrix.det_submatrix_equiv_self,RingHom.map_det,jac]
    have minorEq : eval y (map (Int.castRingHom (ZMod p)) Q.minor) =
        (Matrix.of fun j l => eval y (pderiv l.val (map (Int.castRingHom (ZMod p)) (Q.equations j)))).det := by
      rw [map_integer_minor]
      exact (eval y).map_det _
    rwa [← minorEq]
  let sec (j : Fin ℓ) := rename perm.symm (gridBlockAxisSection a (map φ (P j)))
  let scale (i : Fin ℓ) : R ⧸ I := ((content i * (pts i).val a : ℤ) : R ⧸ I)^D
  let M := gridBlockSectionMatrix pts content P
  have entry : φ.mapMatrix M = Matrix.of (fun i j => scale i * eval (f ∘ w i) (sec j)) := by
    ext i j
    change φ (eval (fun z => ((content i * (pts i).val z : ℤ) : R)) (P j)) =
      scale i * eval (f ∘ w i) (sec j)
    rw [← mv_eval_map_at]
    simp only [Function.comp_def,map_intCast,sec,eval_rename,w,Equiv.apply_symm_apply]
    exact gridBlockSectionRow f a (pts i) (rowAxis i).1 (content i) (map φ (P j)) D
      ((hom j).map φ)
  have h := smoothResidueDeterminant hr (fun j => map f (G j)) (f ∘ c)
    (fun j => (mv_eval_map_at f _ _).trans (by rw [root,map_zero])) (by
      have h : (Matrix.of fun j l => eval (f ∘ c) (pderiv (Sum.inr l) (map f (G j)))) =
          f.mapMatrix (Matrix.of fun j l => eval c (pderiv (Sum.inr l) (G j))) := by
        ext j l
        simp only [Matrix.of_apply,pderiv_map,RingHom.mapMatrix_apply,Matrix.map_apply]
        exact mv_eval_map_at f _ _
      rw [h,← RingHom.map_det]
      exact unit.map f) (p : R ⧸ I) (fun i => f ∘ w i)
    (fun i j => by
      have h := f.map_dvd (near i (perm j))
      change f (p : ℤ_[p]) ∣ f (w i j - c j) at h
      simpa only [map_natCast,map_sub,Function.comp_apply] using h)
    (fun i j => (mv_eval_map_at f _ _).trans (by rw [onPatch,map_zero])) sec scale
  have zero : (p : R ⧸ I)^m = 0 := by
    rw [← map_natCast φ,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← entry,← RingHom.map_det,show (p : R ⧸ I)^monomialWeight r ℓ = 0 from zero,zero_dvd_iff] at h
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end
end SquareFreeQuintic
