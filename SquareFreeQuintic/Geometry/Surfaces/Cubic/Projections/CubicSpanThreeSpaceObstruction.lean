/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanPlane
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanAffineEquation
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth
import Mathlib.Tactic

/-! Exclusion of a three-space span for the original coordinate systems. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Module Submodule OAI.QuarticPowerFree
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem fourIndependent (D : Branch K) (full : fullProjections D 2)
    (rank : finrank ℂ (span ℂ (Set.range D.a))=4) (I : Fin 4 ↪ Fin 5) :
    LinearIndependent ℂ (D.a ∘ I) := by
  let S := univ.map I
  let f (i : Fin 4) : S := ⟨I i,mem_map_of_mem _ (mem_univ i)⟩
  exact ((branchCoordinates D D.a (Or.inl rfl) 2 full.2.1).2 S (by simp [S,rank])).comp f
    (fun _ _ eqn => I.injective (congrArg Subtype.val eqn))

private theorem linearRelation (D : Branch K) (full : fullProjections D 2)
    (rank : finrank ℂ (span ℂ (Set.range D.a))=4) :
    ∃ w : Fin 5 → ℂ,(∀ i,w i≠0) ∧ ∑ i,w i • D.a i=0 := by
  have dep : ¬LinearIndependent ℂ D.a := by
    intro hi
    have card := finrank_span_eq_card hi
    rw [rank,Fintype.card_fin] at card; contradiction
  obtain ⟨w,rel,j,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨w,fun i h => ?_,rel⟩
  have neq : j≠i := fun eqn => nz (eqn ▸ h)
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq neq
  rw [Fin.sum_univ_succAbove _ i,h,zero_smul,zero_add] at rel
  have zero := Fintype.linearIndependent_iff.mp (fourIndependent D full rank i.succAboveEmb)
    (fun t => w (i.succAbove t)) rel k
  exact nz (hk ▸ zero)

private theorem pairIndex (i j : Fin 4) (ne : i≠j) :
    ∃ I : Fin 3 ↪ Fin 5,I 0=0 ∧ I 1=i.succ ∧ I 2=j.succ := by
  refine ⟨⟨![0,i.succ,j.succ],?_⟩,rfl,rfl,rfl⟩
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all [Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j)]

/-- The six unit triple projections whose retained triple contains coordinate
zero already rule out a three-dimensional projective span. -/
theorem cubicSpanNotThreeSpace (D : Branch K) (full : fullProjections D 2)
    (unit : ∀ I : Fin 3 ↪ Fin 5,I 0=0 → ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) :
    finrank ℂ (span ℂ (Set.range D.a))≠4 := by
  intro rank
  obtain ⟨w,live,rel⟩ := linearRelation D full rank
  let z : Fin 3 → K := ![D.a 1,D.a 2,D.a 3]
  let c : Fin 3 → ℂ := fun i => -w i.castSucc.succ/w 4
  let b := -w 0/w 4
  let L : MvPolynomial (Fin 3) ℂ := C b+∑ i,C (c i)*X i
  have fourth : aeval z L=D.a 4 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_four] at rel
    simp only [Algebra.smul_def] at rel
    change algebraMap ℂ K (w 0)*D.a 0+(algebraMap ℂ K (w 1)*D.a 1+algebraMap ℂ K (w 2)*D.a 2+
      algebraMap ℂ K (w 3)*D.a 3+algebraMap ℂ K (w 4)*D.a 4)=0 at rel
    simp [L,z,b,c,Fin.sum_univ_three,map_div₀]
    have nz : algebraMap ℂ K (w 4)≠0 := (map_ne_zero _).mpr (live 4)
    rw [D.normalized.1,mul_one] at rel
    field_simp [nz]
    linear_combination -rel
  have pair (i j : Fin 4) (ne : i≠j) :
      IntermediateField.adjoin ℂ (Set.range ![D.a i.succ,D.a j.succ])=⊤ := by
    obtain ⟨I,iz,il,ir⟩ := pairIndex i j ne
    obtain ⟨l,s,P,cut,q⟩ := unit I iz
    have vals : (fun t : Fin 2 => D.a (I t.succ)/D.a (I 0))=![D.a i.succ,D.a j.succ] := by
      funext t; fin_cases t <;> simp [iz,il,ir,D.normalized.1]
    exact vals ▸ (cubicSpanTripleField D full I cut q).1
  have coord (i : Fin 3) : D.a i.castSucc.succ=z i := by fin_cases i <;> rfl
  have pairs (i j : Fin 3) (ne : i≠j) : IntermediateField.adjoin ℂ (Set.range ![z i,z j])=⊤ := by
    simpa only [coord] using pair i.castSucc j.castSucc (Fin.castSucc_injective _ |>.ne ne)
  let y : Fin 2 → K := ![z 1,z 2]
  have fieldAlg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range y)) K := by
    change Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range ![z 1,z 2])) K
    rw [pairs 1 2 (by decide)]; infer_instance
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp fieldAlg
  have independent : AlgebraicIndependent ℂ y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ y (by simp [full.1])).1
  have dep : ¬AlgebraicIndependent ℂ (Fin.cases (z 0) y) := by
    intro hi
    have le := hi.lift_cardinalMk_le_trdeg
    simp [full.1] at le
    exact (by decide : ¬(3:ℕ)≤2) (by exact_mod_cast le)
  obtain ⟨F,irr,_,kernel⟩ := exists_principal_relation_of_dependent (z 0) y independent dep
  have rep : Fin.cases (z 0) y=z := by funext i; fin_cases i <;> rfl
  rw [rep] at kernel
  have last (i : Fin 3) : IntermediateField.adjoin ℂ (Set.range ![z i,aeval z L])=⊤ := by
    rw [fourth,←coord]
    exact pair i.castSucc 3 (Fin.castSucc_ne_last i)
  obtain ⟨a,s,eqn⟩ := cubicSpanAffineEquation z (fun i => coord i ▸ (D.unitCoords _).1)
    c (fun i => div_ne_zero (neg_ne_zero.mpr (live _)) (live 4)) b F (fun f => (kernel f).mp) pairs last
  have van := (kernel F).mpr dvd_rfl
  rw [eqn,map_add,aeval_C,map_sum] at van
  let I : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let v : Fin 4 → ℂ := ![a,s 0,s 1,s 2]
  have lin : ∑ j,v j • (D.a ∘ I) j=0 := by
    simpa [v,I,Fin.sum_univ_four,Fin.sum_univ_three,z,Algebra.smul_def,D.normalized.1,add_assoc] using van
  have all := Fintype.linearIndependent_iff.mp (fourIndependent D full rank I) v lin
  have az : a=0 := all 0
  have sz (j : Fin 3) : s j=0 := by fin_cases j <;> first | exact all 1 | exact all 2 | exact all 3
  exact irr.ne_zero (by simp [eqn,az,sz])

end
end SquareFreeQuintic
