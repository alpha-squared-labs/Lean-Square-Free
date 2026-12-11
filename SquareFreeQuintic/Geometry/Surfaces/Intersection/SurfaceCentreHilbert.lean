/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.FiniteBlockHilbert
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexLayers
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexLayers
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.Tactic

/-! A varying right residue gives extra mixed Hilbert columns
in addition to the copies supplied by the field extension. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Submodule Module
open scoped Pointwise
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem valuationLayerFinrank (V : ValuationSubring K)
    (constant : ∀ c : ℂ, algebraMap ℂ K c ∈ V) (u θ : V)
    (nz : (u : K) ≠ 0) (small : (u : K) ∈ V.nonunits)
    (vary : ∀ c : ℂ, (θ : K) - algebraMap ℂ K c ∉ V.nonunits)
    (m n : ℕ) (W Y : Submodule ℂ K) [Module.Finite ℂ Y] (WY : W ≤ Y)
    (cutoff : W ≤ valuationScaledModule V constant ((u : K)^m))
    (columns : ∀ (i : Fin m) (j : Fin n), (u : K)^i.val * (θ : K)^j.val ∈ Y) :
    finrank ℂ W + m*n ≤ finrank ℂ Y := by
  classical
  let f := W.mkQ.comp Y.subtype
  let col (ij : Fin m × Fin n) := (u : K)^ij.1.val * (θ : K)^ij.2.val
  let v (ij : Fin m × Fin n) : f.range :=
    ⟨W.mkQ (col ij), ⟨⟨col ij,columns ij.1 ij.2⟩,rfl⟩⟩
  have independent : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp f.range.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro coefficients relation ij
    have mem : (∑ x, coefficients x • col x) ∈ W := by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      change W.mkQ (∑ x, coefficients x • col x) = 0
      change (∑ x, coefficients x • W.mkQ (col x)) = 0 at relation
      simpa only [map_sum,map_smul] using relation
    have scaled := cutoff mem
    rw [Fintype.sum_prod_type] at scaled
    exact valuationLayerCoefficients V constant u θ nz small vary 1 one_ne_zero m n
      (fun i j => coefficients (i,j)) (by simpa only [one_mul,col] using scaled) ij.1 ij.2
  have dim := f.finrank_range_add_finrank_ker
  have ker : f.ker = W.comap Y.subtype := by
    ext x
    exact Submodule.Quotient.mk_eq_zero W
  rw [ker,(Submodule.comapSubtypeEquivOfLe WY).finrank_eq] at dim
  have count := independent.fintype_card_le_finrank
  simp only [Fintype.card_prod,Fintype.card_fin] at count
  omega

set_option maxHeartbeats 1400000 in
/-- With both complete blocks integral in the valuation ring, all
field-basis copies of the retained sections vanish at least to the
retained left order. The powers of a least-order retained coordinate,
paired with powers of the varying right ratio, then give extra columns. -/
theorem surfaceCentreHilbertAugmentation {E : Type*} [Field E] [Algebra ℂ E]
    [Algebra E K] [IsScalarTower ℂ E K] [FiniteDimensional E K]
    {h k : ℕ} (a b : Fin h → K) (x y : Fin k → E) (p q t j : Fin h)
    (oneA : a p = 1) (oneB : b q = 1)
    (gen : IntermediateField.adjoin E (Set.range a) = ⊤)
    (V : ValuationSubring K) (constant : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (aVal : ∀ i, a i ∈ V) (bVal : ∀ i, b i ∈ V)
    (nz : a t ≠ 0) (small : a t ∈ V.nonunits)
    (vary : ∀ c : ℂ, b j - algebraMap ℂ K c ∉ V.nonunits)
    (xVal : ∀ i, algebraMap E K (x i) ∈ V)
    (xa : ∀ i, a t * algebraMap E K (x i) ∈ span ℂ (Set.range a))
    (yb : ∀ i, algebraMap E K (y i) ∈ span ℂ (Set.range b)) (m n : ℕ) :
    finrank E K * biHilbert x y m n + m*(n+1) ≤
      biHilbert a b (m+(finrank E K-1)) n := by
  let f := IsScalarTower.toAlgHom ℂ E K
  let A := span ℂ (Set.range a)
  let B := span ℂ (Set.range b)
  let X := (span ℂ (Set.range x)).map f.toLinearMap
  let Z := (span ℂ (Set.range y)).map f.toLinearMap
  let H : Submodule ℂ E := (span ℂ (Set.range x))^m * (span ℂ (Set.range y))^n
  let P := span ℂ ({a t} : Set K)
  let c := finrank E K - 1
  let W' : Submodule ℂ K := A^c * H.map f.toLinearMap
  let W := P^m * W'
  let Y : Submodule ℂ K := A^(m+c) * B^n
  let C := valuationScaledModule V constant
  let _ : Module.Finite ℂ H := Module.Finite.of_fg (((fg_span (Set.finite_range x)).pow m).mul
    ((fg_span (Set.finite_range y)).pow n))
  let _ : Module.Finite ℂ Y := Module.Finite.of_fg (((fg_span (Set.finite_range a)).pow _).mul
    ((fg_span (Set.finite_range b)).pow n))
  have sameH : H.map f.toLinearMap = X^m * Z^n := by
    rw [show H = _ from rfl,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  have split : W = (P*X)^m * A^c * Z^n := by
    simp only [W,W',sameH,mul_pow,mul_assoc]
    rw [mul_left_comm (A^c) (X^m)]
  have left : P*X ≤ A := by
    dsimp only [P,X]
    rw [Submodule.map_span,←Set.range_comp,span_mul_span]
    apply span_le.mpr
    rintro _ ⟨u,hu,_,⟨i,rfl⟩,rfl⟩
    rw [Set.mem_singleton_iff.mp hu]
    exact xa i
  have right : Z ≤ B := by
    dsimp only [Z]
    rw [Submodule.map_span,←Set.range_comp]
    exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact yb i)
  have WY : W ≤ Y := by
    rw [split]
    dsimp only [Y]
    rw [pow_add]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' left m) le_rfl) (pow_le_pow_left' right n)
  have integral {r : ℕ} (w : Fin r → K) (hw : ∀ i,w i ∈ V) : span ℂ (Set.range w) ≤ C 1 := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w i / 1 ∈ V
    simpa only [div_one] using hw i
  have pc : P ≤ C (a t) := span_le.mpr (by
    rintro _ ⟨⟩
    change a t / a t ∈ V
    rw [div_self nz]
    exact V.one_mem)
  have xc : X ≤ C 1 := by
    dsimp only [X]
    rw [Submodule.map_span,←Set.range_comp]
    exact integral _ xVal
  have cutoff : W ≤ C ((a t)^m) := by
    have lc : P*X ≤ C (a t) := by
      simpa only [mul_one] using (mul_le_mul' pc xc).trans (valuationScaledMul V constant (a t) 1)
    have lpow := (pow_le_pow_left' lc m).trans (valuationScaledPow V constant (a t) m)
    have rpow := (pow_le_pow_left' (right.trans (integral b bVal)) n).trans (valuationScaledPow V constant 1 n)
    have apow := (pow_le_pow_left' (integral a aVal) c).trans (valuationScaledPow V constant 1 c)
    rw [one_pow] at rpow apow
    rw [split]
    have scale := valuationScaledMul V constant ((a t)^m) 1
    rw [mul_one] at scale
    exact (mul_le_mul' ((mul_le_mul' lpow apow).trans scale) rpow).trans scale
  have dim : finrank ℂ W' = finrank ℂ W := by
    have pp : P^m = (a t)^m • (1 : Submodule ℂ K) := by
      dsimp only [P]
      rw [span_pow,Set.singleton_pow,Submodule.smul_one_eq_span]
    let g := DistribSMul.toLinearMap ℂ K (a t ^ m)
    have eq : W = W'.map g := by
      change P^m * W' = _
      rw [pp,smul_mul_assoc,one_mul,Submodule.pointwise_smul_def]
    have inj : Function.Injective g := mul_right_injective₀ (pow_ne_zero m nz)
    exact (Submodule.equivMapOfInjective g inj W').finrank_eq.trans
      (congrArg (fun S : Submodule ℂ K => finrank ℂ S) eq.symm)
  have weighted := finiteBlockHilbertLower a p oneA gen H c le_rfl
  let u : V := ⟨a t,aVal t⟩
  let θ : V := ⟨b j,bVal j⟩
  have cols (i : Fin m) (l : Fin (n+1)) : (u : K)^i.val * (θ : K)^l.val ∈ Y := by
    rw [show (u : K)^i.val * (θ : K)^l.val =
        (a p^(m+c-i.val)*a t^i.val)*(b q^(n-l.val)*b j^l.val) by simp [u,θ,oneA,oneB]]
    exact twoBlockPowerMem A B (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _))
      (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _)) _ _ _ _
      (i.isLt.le.trans (Nat.le_add_right _ _)) (Nat.le_of_lt_succ l.isLt)
  have augmented := valuationLayerFinrank V constant u θ nz small vary m (n+1) W Y WY cutoff cols
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers]
  rw [dim] at weighted
  exact (Nat.add_le_add_right weighted _).trans augmented

end
end SquareFreeQuintic
