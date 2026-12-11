/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
import all SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic

/-! The two cubic surface charts obtained from a ruling pencil of linear forms. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule Module Matrix
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The two affine generic-point models, in the original five-dimensional space. -/
def minimalCubicChart (x : Fin 5 → K) : Prop :=
  ∃ M : Matrix (Fin 5) (Fin 5) ℂ, M.det≠0 ∧ ∃ t u z : K,z≠0 ∧
    let y := fun i => ∑ j,algebraMap ℂ K (M i j)*x j
    (y=fun i => z*![1,t,u,u*t,u*t^2] i) ∨ (y=fun i => z*![1,t,t^2,t^3,u] i)

private theorem changeCoordinates (x y : Fin 5 → K) (hy : LinearIndependent ℂ y)
    (mem : ∀ i,y i∈span ℂ (Set.range x)) :
    ∃ M : Matrix (Fin 5) (Fin 5) ℂ,M.det≠0 ∧ (fun i => ∑ j,algebraMap ℂ K (M i j)*x j)=y := by
  choose M hM using fun i => (mem_span_range_iff_exists_fun ..).mp (mem i)
  let L := Fintype.linearCombination ℂ x
  have eqn : L ∘ M=y := funext hM
  have ind : LinearIndependent ℂ (Matrix.row (of M)) := LinearIndependent.of_comp L (eqn ▸ hy)
  exact ⟨of M,((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp ind)).ne_zero,
    funext fun i => by simpa only [Matrix.of_apply,Algebra.smul_def] using hM i⟩

private def overlap (t : K) (W : Submodule ℂ K) := W ⊓ W.comap (LinearMap.mulLeft ℂ t)

private theorem overlapDimension (t : K) (nz : t≠0) (W : Submodule ℂ K) [FiniteDimensional ℂ W] :
    finrank ℂ (W ⊔ W.map (LinearMap.mulLeft ℂ t) : Submodule ℂ K) + finrank ℂ (overlap t W) =
      2*finrank ℂ W := by
  let f := LinearMap.mulLeft ℂ t
  have inj : Function.Injective f := mul_right_injective₀ nz
  have inter : (overlap t W).map f=W ⊓ W.map f := by
    ext a
    constructor
    · rintro ⟨p,⟨hp,hq⟩,rfl⟩
      exact ⟨hq,⟨p,hp,rfl⟩⟩
    · rintro ⟨h,⟨p,hp,rfl⟩⟩
      exact ⟨p,⟨hp,h⟩,rfl⟩
  have dim := finrank_sup_add_finrank_inf_eq W (W.map f)
  rw [←inter,←(equivMapOfInjective f inj (overlap t W)).finrank_eq,
    ←(equivMapOfInjective f inj W).finrank_eq] at dim
  exact dim.trans (two_mul _).symm

private theorem existsOutside {H : Submodule ℂ K} [FiniteDimensional ℂ H] {n : ℕ} (v : Fin n → K)
    (lt : n<finrank ℂ H) : ∃ b∈H,b∉span ℂ (Set.range v) := by
  by_contra! all
  let := Module.Finite.span_of_finite ℂ (Set.finite_range v)
  have le : H≤span ℂ (Set.range v) := all
  have bound := (finrank_mono le).trans (finrank_range_le_card v)
  exact (not_le_of_gt lt) (by simpa using bound)

private theorem powerIndependent {p t : K} (pn : p≠0) (tr : Transcendental ℂ t) (n : ℕ) :
    LinearIndependent ℂ (fun i : Fin n => p*t^i.val) :=
  (powers_independent tr n).map' (LinearMap.mulLeft ℂ p) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ pn))

private theorem coneChart (x : Fin 5 → K) (hx : LinearIndependent ℂ x) (t p : K)
    (tr : Transcendental ℂ t) (pn : p≠0) (mem : ∀ j : Fin 4,p*t^j.val∈span ℂ (Set.range x)) :
    minimalCubicChart x := by
  let H := span ℂ (Set.range x)
  let : FiniteDimensional ℂ H := Module.Finite.span_of_finite ℂ (Set.finite_range x)
  let a (j : Fin 4) := p*t^j.val
  have dim : finrank ℂ H=5 := by simp [H,finrank_span_eq_card hx]
  obtain ⟨b,hb,out⟩ := existsOutside (H := H) a (by omega)
  let y : Fin 5 → K := Fin.snoc (α := fun _ : Fin 5 => K) a b
  have both (i : Fin 5) : y i∈H := Fin.lastCases (motive := fun i => y i∈H)
    (by simpa only [y,Fin.snoc_last] using hb) (fun j => by simpa only [y,Fin.snoc_castSucc,a] using mem j) i
  obtain ⟨M,hn,matrix⟩ := changeCoordinates x y ((powerIndependent pn tr 4).finSnoc out) both
  refine ⟨M,hn,t,b/p,p,pn,Or.inr (matrix.trans ?_)⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ : Fin 5 => K) a b (Fin.last 4)=p*(b/p)
    rw [Fin.snoc_last]
    field_simp
  · change Fin.snoc (α := fun _ : Fin 5 => K) a b j.castSucc=_
    rw [Fin.snoc_castSucc]
    fin_cases j <;> simp [a]

private theorem scrollChart (x : Fin 5 → K) (t p b : K) (bn : b≠0)
    (ind : LinearIndependent ℂ ![b,t*b,p,t*p,t*(t*p)])
    (mem : ∀ i : Fin 5, ![b,t*b,p,t*p,t*(t*p)] i∈span ℂ (Set.range x)) :
    minimalCubicChart x := by
  obtain ⟨M,hn,mat⟩ := changeCoordinates x _ ind mem
  refine ⟨M,hn,t,p/b,b,bn,Or.inl (mat.trans ?_)⟩
  funext i
  fin_cases i <;> simp <;> field_simp

/-- A transcendental ratio whose multiplication carries a
three-dimensional space of linear forms back into the five
original coordinates yields precisely the two generic charts. -/
theorem minimalCubicChartOfPencil (x : Fin 5 → K) (hx : LinearIndependent ℂ x) (t : K)
    (tr : Transcendental ℂ t) (W : Submodule ℂ K) [FiniteDimensional ℂ W] (dw : finrank ℂ W=3)
    (inc : W≤span ℂ (Set.range x)) (times : ∀ w∈W,t*w∈span ℂ (Set.range x)) :
    minimalCubicChart x := by
  classical
  let H := span ℂ (Set.range x)
  let : FiniteDimensional ℂ H := Module.Finite.span_of_finite ℂ (Set.finite_range x)
  have dh : finrank ℂ H=5 := by simp [H,finrank_span_eq_card hx]
  let f := LinearMap.mulLeft ℂ t
  have tn : t≠0 := fun zero => tr (zero ▸ isAlgebraic_zero)
  let U := overlap t W
  have uw : U≤W := inf_le_left
  let : FiniteDimensional ℂ U := Module.Finite.of_injective (inclusion uw) (inclusion_injective _)
  have step : W ⊔ W.map f≤H := sup_le inc (map_le_iff_le_comap.mpr times)
  have du := overlapDimension t tn W
  change finrank ℂ (W ⊔ W.map f : Submodule ℂ K)+finrank ℂ U=_ at du
  have bd := finrank_mono step
  have nonzero {V : Submodule ℂ K} (h : 0<finrank ℂ V) : ∃ p∈V,p≠0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro eqn
    rw [eqn,finrank_bot] at h
    exact Nat.lt_irrefl _ h
  by_cases large : 2≤finrank ℂ U
  · have duu := overlapDimension t tn U
    have inside : U ⊔ U.map f≤W := sup_le uw (map_le_iff_le_comap.mpr (show U≤W.comap f from inf_le_right))
    have small := finrank_mono inside
    obtain ⟨p,hp,pn⟩ := nonzero (V := overlap t U) (by change finrank ℂ (U ⊔ U.map f : Submodule ℂ K)+_=_ at duu; omega)
    obtain ⟨⟨p₀,p₁⟩,⟨_,p₂⟩⟩ := hp
    change p∈W at p₀
    change t*p∈W at p₁
    change t*(t*p)∈W at p₂
    apply coneChart x hx t p tr pn
    intro j
    fin_cases j
    · simpa using inc p₀
    · simpa [mul_comm] using inc p₁
    · simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using inc p₂
    · simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using times _ p₂
  · obtain ⟨p,⟨hp,htp⟩,pn⟩ := nonzero (V := U) (by omega)
    change t*p∈W at htp
    let a (j : Fin 2) := p*t^j.val
    obtain ⟨b,hb,out⟩ := existsOutside (H := W) a (by omega)
    let v : Fin 3 → K := Fin.cons (α := fun _ : Fin 3 => K) b a
    have vals : v=![b,p,t*p] := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      change Fin.cons (α := fun _ : Fin 3 => K) b a j.succ=_
      rw [Fin.cons_succ]
      fin_cases j <;> simp [a,mul_comm]
    have vind : LinearIndependent ℂ v := (powerIndependent pn tr 2).finCons out
    have generate : span ℂ (Set.range v)=W := by
      apply eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr ?_))
      · simpa only [finrank_span_eq_card vind,Fintype.card_fin] using dw.symm
      · intro i
        fin_cases i <;> simp [vals] <;> first | exact hb | exact hp | simpa [mul_comm] using htp
    let y := ![b,t*b,p,t*p,t*(t*p)]
    let Y := span ℂ (Set.range y)
    let : FiniteDimensional ℂ Y := Module.Finite.span_of_finite ℂ (Set.finite_range y)
    have genmem (i : Fin 5) : y i∈Y := subset_span (Set.mem_range_self i)
    have top : W ⊔ W.map f≤Y := by
      rw [←generate,map_span,←Set.range_comp]
      apply sup_le <;> apply span_le.mpr <;> apply Set.range_subset_iff.mpr <;> intro i
      · fin_cases i
        · exact genmem 0
        · simpa [vals,y] using genmem 2
        · simpa [vals,y,mul_comm] using genmem 3
      · fin_cases i
        · simpa [vals,f,y] using genmem 1
        · simpa [vals,Function.comp_def,f,y] using genmem 3
        · simpa [vals,Function.comp_def,f,y,mul_comm] using genmem 4
    have dimY := finrank_mono top
    have ind : LinearIndependent ℂ y := linearIndependent_iff_card_le_finrank_span.mpr (by
      rw [Fintype.card_fin]; change 5≤finrank ℂ Y; omega)
    have member (i : Fin 5) : y i∈H := by
      fin_cases i
      · exact inc hb
      · exact times _ hb
      · exact inc hp
      · exact inc htp
      · exact times _ htp
    have bn : b≠0 := fun eqn => out (eqn ▸ zero_mem _)
    exact scrollChart x t p b bn ind member

end
end SquareFreeQuintic
