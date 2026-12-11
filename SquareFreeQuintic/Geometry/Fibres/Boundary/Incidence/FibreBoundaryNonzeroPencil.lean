/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySpecialization
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryProjective

/-! The nonzero incidence pencil along a coordinate hyperplane of the base or the opposite block. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem rankOfPowers {E : Type} [Field E] [Algebra ℂ E] (y z : Fin 5 → E)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) = ⊤)
    (h : ℕ) (hh : 0<h) (T : IntermediateField ℂ E) (base : ∀ i,y i∈T) (opp : ∀ i,z i^h∈T) :
    Algebra.trdeg ℂ E = Algebra.trdeg ℂ T := by
  let U := algebraicClosure T E
  have contain : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) ≤ U.restrictScalars ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro a (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact U.algebraMap_mem (⟨_,base i⟩:T)
    · exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hh (isAlgebraic_algebraMap (⟨_,opp i⟩:T)))
  rw [gen] at contain
  have : Algebra.IsAlgebraic T E := ⟨fun a => mem_algebraicClosure_iff.mp (contain (show a∈(⊤ : IntermediateField ℂ E) from trivial))⟩
  have : FaithfulSMul ℂ T := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ T).injective
  rw [←trdeg_add_eq ℂ T,trdeg_eq_zero (R := T),add_zero]

/-- If some product on the incidence pencil vanishes and some other
product survives, the whole pair has transcendence degree at most two.
The statement permits either block to carry the square, arbitrary
coordinate pivots, and any point of the actual projected base surface. -/
theorem fibreBoundaryNonzeroPencilRank {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (p : Fin 5) (units : ∀ i,x i≠0) (e : ℕ) (surface : projectedDegree x 2 e)
    (y z : Fin 5 → E) (spec : fibreBoundaryBaseSpecialization x p y)
    (q : Fin 5) (unit : z q=1) (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) = ⊤)
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) (d h : ℕ) (hd : 0<d) (hh : 0<h)
    (a b : E) (rows : ∀ i,y i^d*z i^h=a+algebraMap ℂ E (θ i)*b)
    (j : Fin 5) (van : y j^d*z j^h=0) (live : ∃ i,y i^d*z i^h≠0) :
    Algebra.trdeg ℂ E ≤ 2 := by
  let F := blockField y
  have base (i) : y i∈F := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have dim := fibreBoundaryBaseSpecializationRank x p units e surface y spec
  let c (i : Fin 5) := algebraMap ℂ E (θ i-θ j)
  have rel (i) : y i^d*z i^h=c i*b := by
    dsimp only [c]
    rw [map_sub]
    linear_combination rows i-rows j+van
  have bn : b≠0 := by
    obtain ⟨i,hi⟩ := live
    exact fun zero => hi (by rw [rel,zero,mul_zero])
  have cn (i : Fin 5) (ne : i≠j) : c i≠0 := by
    simpa only [c,map_zero] using (algebraMap ℂ E).injective.ne (sub_ne_zero.mpr (distinct.ne ne))
  have yn (i : Fin 5) (ne : i≠j) : y i≠0 := by
    intro zero
    exact (mul_ne_zero (cn i ne) bn) ((rel i).symm.trans (by rw [zero,zero_pow hd.ne',zero_mul]))
  have slope (ne : q≠j) : b∈F := by
    have eqn : b=y q^d/c q := (eq_div_iff (cn _ ne)).mpr (by simpa [unit,mul_comm] using (rel q).symm)
    exact eqn ▸ F.div_mem (pow_mem (base q) _) (F.algebraMap_mem _)
  have power (T : IntermediateField ℂ E) (above : F≤T) (bm : b∈T) (i : Fin 5) (nz : y i≠0) : z i^h∈T := by
    have eqn : z i^h = c i*b/y i^d := (eq_div_iff (pow_ne_zero _ nz)).mpr ((mul_comm ..).trans (rel i))
    exact eqn ▸ T.div_mem (T.mul_mem (T.algebraMap_mem _) bm) (pow_mem (above (base i)) _)
  by_cases zero : y j=0
  · have upper := dim.2 ⟨j,zero⟩
    let t := if q=j then b else z j
    let L := IntermediateField.adjoin F {t}
    let T := L.restrictScalars ℂ
    have above : F≤T := fun u hu => L.algebraMap_mem (⟨u,hu⟩:F)
    have mem : t∈T := IntermediateField.mem_adjoin_simple_self F t
    have bm : b∈T := by
      by_cases ne : q=j
      · simpa only [t,ite_eq_left ne] using mem
      · exact above (slope ne)
    have zj : z j∈T := by
      by_cases ne : q=j
      · rw [←ne,unit]; exact one_mem _
      · simpa only [t,ite_eq_right ne] using mem
    have rank := rankOfPowers y z gen h hh T (fun i => above (base i)) (fun i => by
      by_cases ij : i=j
      · rw [ij]; exact pow_mem zj _
      · exact power T above bm i (yn i ij))
    change Algebra.trdeg ℂ E = Algebra.trdeg ℂ L at rank
    have : FaithfulSMul F L := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap F L).injective
    have : FaithfulSMul ℂ F := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ F).injective
    rw [rank,←trdeg_add_eq ℂ F]
    exact (add_le_add upper (simpleTrdeg (F := F) t)).trans_eq one_add_one_eq_two
  · have ne : q≠j := by
      rintro rfl
      exact (pow_ne_zero d zero) (by simpa [unit] using van)
    rw [rankOfPowers y z gen h hh F base (fun i => power F le_rfl (slope ne) i
      (fun dead => by by_cases ij : i=j; exact zero (ij ▸ dead); exact yn i ij dead))]
    exact dim.1

end
end SquareFreeQuintic
