/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreRight
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCoordinatePairDegree
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanThreeSpaceObstruction
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCommonCurves
import Mathlib.Tactic

/-! The right degree in the cubic branch with small left triples. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial OAI.QuarticPowerFree Module
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

set_option maxHeartbeats 1400000 in
/-- If every left triple has degree at most two, a pair section that
contains a curve has a point with exactly the two specified zero
coordinates. The union of all triple centres is projectively finite. -/
theorem cubicLeftPairHasTwoZeroPoint {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (i j : Fin 5) (ij : i ≠ j)
    (large : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    ∃ w : V, fibreCentreOnProjectedSurface D.a w ∧ w i = 0 ∧ w j = 0 ∧
      ∀ k, k ≠ i → k ≠ j → w k ≠ 0 := by
  classical
  let J := fibreCentreSurfaceIdeal D.a
  let N := J ⊔ Ideal.span ({X i,X j} : Set A₅)
  have hom := fibreCentreSurfaceHomogeneous D.a
  have cutEq : N = (J ⊔ Ideal.span {X i}) ⊔ Ideal.span {X j} := by
    simp only [N,Ideal.span_insert,sup_assoc]
  have homN : ∀ P ∈ N, ∀ n, homogeneousComponent n P ∈ N := by
    rw [cutEq]
    exact fibreCentreLinearCutHomogeneous _ (fibreCentreLinearCutHomogeneous J hom _ (isHomogeneous_X ℂ i))
      _ (isHomogeneous_X ℂ j)
  have atCut (w : V) : w ∈ zeroLocus ℂ N ↔ w ∈ zeroLocus ℂ J ∧ w i = 0 ∧ w j = 0 := by
    change N ≤ RingHom.ker (aeval (R := ℂ) w).toRingHom ↔ _
    rw [show N = J ⊔ Ideal.span {X i,X j} from rfl,sup_le_iff,Ideal.span_insert,sup_le_iff,
      Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    simp only [RingHom.mem_ker]
    change (w ∈ zeroLocus ℂ J ∧ aeval (R := ℂ) w (X i) = 0 ∧ aeval (R := ℂ) w (X j) = 0) ↔ _
    rw [aeval_X,aeval_X]
  by_contra! all
  have triples (L : Fin 3 ↪ Fin 5) :
      ∃ T : Finset V, T.Nonempty ∧
        (∀ z ∈ T, z ≠ 0 ∧ fibreCentreOnProjectedSurface D.a z ∧ ∀ k, z (L k) = 0) ∧
        ∀ w : V, w ≠ 0 → fibreCentreOnProjectedSurface D.a w → (∀ k, w (L k) = 0) →
          ∃ z ∈ T, ∃ c : ℂ, w = c • z := by
    obtain ⟨_,_,P,hP,small⟩ := rows L
    exact cubicLeftCentreFinite D full mixed three L hP small
  choose T ne points cover using triples
  let U := ((univ : Finset (Fin 3 ↪ Fin 5)).biUnion T).filter (fun w => w i = 0 ∧ w j = 0)
  have point (w : V) (hw : w ∈ U) : w ≠ 0 ∧ w ∈ zeroLocus ℂ N := by
    obtain ⟨mem,wi,wj⟩ := mem_filter.mp hw
    obtain ⟨L,_,hL⟩ := mem_biUnion.mp mem
    obtain ⟨nw,on,_⟩ := points L w hL
    exact ⟨nw,(atCut w).mpr ⟨(surfaceConePoints D.a w).mpr on,wi,wj⟩⟩
  have nonempty : U.Nonempty := by
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card from by simp [ij])
    have off : k ≠ i ∧ k ≠ j := by simpa using hk
    obtain ⟨L,⟨a,ha⟩,⟨b,hb⟩,_⟩ := coordinatePairInTriple ij off.1 off.2
    obtain ⟨w,hw⟩ := ne L
    have zeros := (points L w hw).2.2
    exact ⟨w,mem_filter.mpr ⟨mem_biUnion.mpr ⟨L,mem_univ _,hw⟩,ha ▸ zeros a,hb ▸ zeros b⟩⟩
  have covers (w : V) (hw : w ∈ zeroLocus ℂ N) : ∃ z ∈ U, ∃ c : ℂ, w = c • z := by
    by_cases nw : w = 0
    · obtain ⟨z,hz⟩ := nonempty
      exact ⟨z,hz,0,by simp [nw]⟩
    obtain ⟨on,wi,wj⟩ := (atCut w).mp hw
    have onImage := (surfaceConePoints D.a w).mp on
    obtain ⟨k,ki,kj,wk⟩ := all w onImage wi wj
    obtain ⟨L,⟨a,ha⟩,⟨b,hb⟩,used⟩ := coordinatePairInTriple ij ki kj
    have zeros (t : Fin 3) : w (L t) = 0 := by
      rcases used t with h|h|h <;> rw [h] <;> assumption
    obtain ⟨z,hz,c,eq⟩ := cover L w nw onImage zeros
    have axes := (points L z hz).2.2
    exact ⟨z,mem_filter.mpr ⟨mem_biUnion.mpr ⟨L,mem_univ _,hz⟩,ha ▸ axes a,hb ▸ axes b⟩,c,eq⟩
  have dim := (fibreCentreSectionPointCones N homN U nonempty point covers).1
  exact (not_le_of_gt large) dim.le

/-- In the cubic branch with all `q_I ≤ 2`, at least one `q_I = 2`, and
all `u_I = 2`, the right degree is at least five in both cases of the
coordinate-pair sections. -/
theorem cubicLeftSmallTriplesRightDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2 ∧
        finrank (pairedField D I) K * l = 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2) : 5 ≤ d 2 := by
  by_cases proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1
  · exact cubicLeftProperPairsRightDegree D full mixed three rows two proper
  · push Not at proper
    obtain ⟨i,j,ij,large⟩ := proper
    have left (I : Fin 3 ↪ Fin 5) : ∃ (l s : ℕ) (R : BiPoly 3),
        sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2 := by
      obtain ⟨l,s,R,hR,q,_⟩ := rows I
      exact ⟨l,s,R,hR,q⟩
    have right (I : Fin 3 ↪ Fin 5) : ∃ (l s : ℕ) (R : BiPoly 3),
        sectionEquation D I R l s ∧ finrank (pairedField D I) K * l = 2 := by
      obtain ⟨l,s,R,hR,_,u⟩ := rows I
      exact ⟨l,s,R,hR,u⟩
    obtain ⟨w,on,wi,wj,live⟩ := cubicLeftPairHasTwoZeroPoint D full mixed three left i j ij large
    exact surfaceRightDegreeOfLeftPair D full mixed right w on ij wi wj live

/-- A cubic left image with a common coordinate curve spans a projective
three-space. Its hyperplane equation has all five coefficients nonzero. -/
theorem cubicCommonPairSpan {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s)
    (small : finrank (pairedField D I) K * s ≤ 2)
    (i j : Fin 5) (apart : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j})) :
    finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4 ∧
      ∃ c : Fin 5 → ℂ, (∀ k,c k ≠ 0) ∧ ∑ k,c k • D.a k = 0 := by
  have degree := (cubicLeftProjectionImage D full mixed three I cut small).2
  have lower := cubicSpanNotPlane D full degree
  have dependent : ¬ LinearIndependent ℂ D.a := fun independent =>
    (not_le_of_gt curve) (minimalCubicPairSectionDimension D D.a (Or.inl rfl) independent degree i j apart)
  have upper : ¬5 ≤ finrank ℂ (Submodule.span ℂ (Set.range D.a)) := by
    intro le
    apply dependent
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change 5 ≤ finrank ℂ (Submodule.span ℂ (Set.range D.a))
    exact le
  have rank : finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4 := by omega
  exact ⟨rank,linearRelation D full rank⟩

/-- In the three-space, the actual centre of every small triple is the
point supported on the omitted pair with the indicated coordinates. -/
theorem cubicTripleCentreInThreeSpace {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (c : Fin 5 → ℂ) (live : ∀ k,c k ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s)
    (small : finrank (pairedField D I) K * s ≤ 2)
    (p q : Fin 5) (apart : p ≠ q) (hp : p ∉ Set.range I) (hq : q ∉ Set.range I) :
    let centre : V := Pi.single p (c q) - Pi.single q (c p)
    centre ≠ 0 ∧ fibreCentreOnProjectedSurface D.a centre ∧
      ∀ w : V, fibreCentreOnProjectedSurface D.a w → (∀ i,w (I i) = 0) →
        ∃ t : ℂ,w = t • centre := by
  classical
  intro centre
  let U := (univ.erase p).erase q
  have cover : univ.image I = U := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨a,_,rfl⟩ := mem_image.mp hk
      exact mem_erase.mpr ⟨fun eq => hq ⟨a,eq⟩,mem_erase.mpr ⟨fun eq => hp ⟨a,eq⟩,mem_univ _⟩⟩
    · simp [U,card_image_of_injective _ I.injective,card_erase_of_mem,apart.symm]
  let L : A₅ := ∑ i,C (c i)*X i
  have hom : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 (fun i _ => isHomogeneous_C_mul_X (c i) i)
  have van : aeval D.a L = 0 := by
    simpa only [L,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def] using relation
  have cp : centre p = c q := by simp [centre,apart]
  have cq : centre q = -c p := by simp [centre,apart.symm]
  have cn : centre ≠ 0 := fun eq => live q (by simpa only [cp,Pi.zero_apply] using congrFun eq p)
  have multiples (w : V) (on : fibreCentreOnProjectedSurface D.a w) (axes : ∀ i,w (I i) = 0) :
      ∃ t : ℂ,w = t • centre := by
    have off (k : Fin 5) (kp : k ≠ p) (kq : k ≠ q) : w k = 0 := by
      have hk : k ∈ U := mem_erase.mpr ⟨kq,mem_erase.mpr ⟨kp,mem_univ _⟩⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp (cover.symm ▸ hk)
      exact axes i
    have supported : w = Pi.single p (w p) + Pi.single q (w q) := by
      funext k
      by_cases kp : k = p
      · simp [kp,apart.symm]
      by_cases kq : k = q
      · simp [kq,apart]
      simp [off k kp kq,kp,kq]
    have sum : ∑ i,c i*w i = 0 := by
      simpa only [L,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self,RingHom.id_apply] using on L 1 hom van
    have pair : c p*w p+c q*w q = 0 := by
      conv_lhs at sum => arg 2; ext i; rw [show w i = _ from congrFun supported i]
      simpa [Pi.single_apply,mul_add,Finset.sum_add_distrib] using sum
    let t := w p / c q
    refine ⟨t,funext fun k => ?_⟩
    by_cases kp : k=p
    · rw [kp,Pi.smul_apply,cp,smul_eq_mul,show t*c q = w p from div_mul_cancel₀ _ (live q)]
    by_cases kq : k=q
    · rw [kq,Pi.smul_apply,cq,smul_eq_mul]
      dsimp only [t]
      field_simp [live q]
      linear_combination pair
    rw [off k kp kq]
    simp [centre,kp,kq]
  refine ⟨cn,?_,multiples⟩
  obtain ⟨T,ne,pts,_⟩ := cubicLeftCentreFinite D full mixed three I cut small
  obtain ⟨w,hw⟩ := ne
  obtain ⟨wn,on,axes⟩ := pts w hw
  obtain ⟨t,eval⟩ := multiples w on axes
  have tn : t ≠ 0 := fun zero => wn (by simp [eval,zero])
  intro F n homog hF
  have atCentre := on F n homog hF
  rw [eval,homog.aeval_smul_of_algebra,smul_eq_mul] at atCentre
  exact (mul_eq_zero.mp atCentre).resolve_left (pow_ne_zero _ tn)

end
end SquareFreeQuintic
