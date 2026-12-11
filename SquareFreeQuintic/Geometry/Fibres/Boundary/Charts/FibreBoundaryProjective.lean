/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryTangent
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-! The normalized projective generic coefficients at a vertex or a coordinate line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

private theorem simpleTrdeg {F K : Type} [Field F] [Field K] [Algebra F K] (t : K) :
    Algebra.trdeg F (IntermediateField.adjoin F {t})≤1 := by
  let E := IntermediateField.adjoin F ({t} : Set K)
  let y := IntermediateField.AdjoinSimple.gen F t
  have gen : IntermediateField.adjoin F ({y} : Set E)=⊤ := IntermediateField.adjoin_adjoinSimple_gen_eq_top t
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F ({y} : Set E)) E := by
    rw [gen]; exact ⟨fun z => isAlgebraic_algebraMap (⟨z,trivial⟩ : (⊤ : IntermediateField F E))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin F ({y} : Set E)) E := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  simpa only [Cardinal.mk_singleton] using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({y} : Set E)

/-- On the opposite projective chart one coordinate equals one and the n
remaining coordinates are algebraically independent. The same exclusion of
tangent directions holds as for n+1 independent affine cone coordinates. -/
theorem fibreBoundaryProjectiveDirection {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (F : IntermediateField k K) (dim : Algebra.trdeg k F + 2 < (n+1:ℕ))
    (θ u : Fin (n+1) → F) (distinct : Function.Injective θ) (d : ℕ) (hd : 0<d)
    (direction : ∃ i,u i≠0) (b : Fin (n+1) → K) (o : Fin (n+1)) (unit : b o=1)
    (generic : AlgebraicIndependent k (b ∘ o.succAbove)) :
    ¬ ∃ A B : K,∀ i,b i*(u i:K)^d=A+(θ i:K)*B := by
  classical
  rintro ⟨A,B,rows⟩
  have nonzero (i) : b i≠0 := by
    by_cases h : i=o
    · simpa only [h,unit] using (one_ne_zero : (1:K)≠0)
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      exact fun bad => generic.transcendental j (by change IsAlgebraic k (b (o.succAbove j)); rw [bad]; exact isAlgebraic_zero)
  have impossible (t : K) (mem : ∀ i,b i∈IntermediateField.adjoin F ({t} : Set K)) : False := by
    let E := IntermediateField.adjoin F ({t} : Set K)
    let v (i : Fin n) : E := ⟨b (o.succAbove i),mem _⟩
    let f := E.val.restrictScalars k
    have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
    have : FaithfulSMul k F := (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
    have rank := (AlgebraicIndependent.of_comp (x := v) f generic).lift_cardinalMk_le_trdeg
    have lower : (n:Cardinal)≤Algebra.trdeg k E := by
      simpa only [Cardinal.mk_fintype,Fintype.card_fin,Cardinal.lift_natCast,Cardinal.lift_id] using rank
    rw [←trdeg_add_eq k F (A := E)] at lower
    have upper := lower.trans (add_le_add le_rfl (simpleTrdeg (F := F) t))
    exact dim.not_ge (by simpa only [Nat.cast_add_one,add_assoc,one_add_one_eq_two] using add_le_add upper (le_refl (1:Cardinal)))
  have intercept : A=(u o:K)^d-(θ o:K)*B := by
    have h := rows o
    rw [unit,one_mul] at h
    linear_combination -h
  have solve (E : IntermediateField F K) (memB : B∈E) (i) (hi : u i≠0) : b i∈E := by
    have memA : A∈E := intercept ▸ E.sub_mem (pow_mem (E.algebraMap_mem (u o)) _) (E.mul_mem (E.algebraMap_mem (θ o)) memB)
    have val := (eq_div_iff (pow_ne_zero d (Subtype.coe_injective.ne hi))).mpr (rows i)
    exact val ▸ E.div_mem (E.add_mem memA (E.mul_mem (E.algebraMap_mem (θ i)) memB)) (pow_mem (E.algebraMap_mem (u i)) _)
  by_cases z : ∃ i,i≠o ∧ u i=0
  · obtain ⟨j,jo,hj⟩ := z
    have rel := rows j
    rw [hj,ZeroMemClass.coe_zero,zero_pow hd.ne',mul_zero] at rel
    have diff : ((θ o:K)-(θ j:K))≠0 := sub_ne_zero.mpr (Subtype.coe_injective.ne (distinct.ne jo.symm))
    have slope : B=(u o:K)^d/((θ o:K)-(θ j:K)) := (eq_div_iff diff).mpr (by linear_combination rel+intercept)
    let E := IntermediateField.adjoin F ({b j} : Set K)
    have memB : B∈E := slope ▸ E.div_mem (pow_mem (E.algebraMap_mem (u o)) _) (E.sub_mem (E.algebraMap_mem (θ o)) (E.algebraMap_mem (θ j)))
    have bn : B≠0 := by
      intro dead
      have van : A=0 := by simpa [dead] using rel.symm
      obtain ⟨i,hi⟩ := direction
      exact (mul_ne_zero (nonzero i) (pow_ne_zero _ (Subtype.coe_injective.ne hi))) (by simpa [van,dead] using rows i)
    apply impossible (b j)
    intro i
    by_cases hi : u i=0
    · have row := rows i
      rw [hi,ZeroMemClass.coe_zero,zero_pow hd.ne',mul_zero] at row
      have same : ((θ i:K)-(θ j:K))*B=0 := by linear_combination rel-row
      have ij := distinct (Subtype.coe_injective (sub_eq_zero.mp ((mul_eq_zero.mp same).resolve_right bn)))
      exact ij ▸ IntermediateField.mem_adjoin_simple_self F (b j)
    · exact solve E memB i hi
  · apply impossible B
    intro i
    by_cases h : i=o
    · rw [h,unit]; exact one_mem _
    · exact solve _ (IntermediateField.mem_adjoin_simple_self F B) i (fun dead => z ⟨i,h,dead⟩)

attribute [local instance] Ideal.Quotient.field

/-- The pivot equations give a reduction on the projective chart with a
normalized opposite coordinate. Vertex charts require three independent
ratios and line charts require two. -/
theorem fibreBoundaryProjectiveReduction {R k : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Field k] [Algebra k (AlgebraicClosure (R ⧸ maximalIdeal R))]
    {n : ℕ} (u θ b : Fin (n+1) → R) (d s : ℕ) (hd : 0<d) (hs : 0<s) (o j p : Fin (n+1)) (oj : o≠j)
    (inside : ∀ i,u i∈maximalIdeal R) (gen : maximalIdeal R≤Ideal.span (Set.range u)) :
    let m := maximalIdeal R
    let L := AlgebraicClosure (R ⧸ maximalIdeal R)
    let red := (algebraMap (R ⧸ maximalIdeal R) L).comp (Ideal.Quotient.mk m)
    let φ := Ideal.AssociatedGraded.mvPolynomialHom m inside
    let Q := Ideal.span (Set.range fun i => (fibreBoundaryPivotForm θ (fun i => b i^s) d o j i).eval u)
    Function.Injective (red ∘ θ) → red (b p)=1 → AlgebraicIndependent k ((red ∘ b) ∘ p.succAbove) →
    (∀ z∈zeroLocus (k := R ⧸ maximalIdeal R) L (RingHom.ker φ.toRingHom), z≠0 →
      ∃ (h : Fin (n+1)) (F : IntermediateField k L),z h≠0 ∧ Algebra.trdeg k F+2<(n+1:ℕ) ∧
        (∀ i,red (θ i)∈F) ∧ ∀ i,z i/z h∈F) →
    ∃ c : ℕ,m^(c+d)=Q*m^c := by
  intro m L red φ Q distinct unit generic small
  let coeff (i : Fin (n+1)) := red (b i^s)
  have pivot : coeff p=1 := by simp [coeff,unit]
  have powers : AlgebraicIndependent k ((red ∘ b ∘ p.succAbove)^s) := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    rw [←aeval_comp_expand]
    intro x y h
    exact expand_injective hs ((algebraicIndependent_iff_injective_aeval.mp generic) h)
  have ind : AlgebraicIndependent k (coeff ∘ p.succAbove) := by
    simpa [coeff,Function.comp_def,Pi.pow_def] using powers
  exact fibreBoundaryPivotReductionOfExclusion u θ (fun i => b i^s) d o j oj inside gen distinct
    (fun F dim t v inj live => fibreBoundaryProjectiveDirection F dim t v inj d hd live coeff p pivot ind) small

end
end SquareFreeQuintic
