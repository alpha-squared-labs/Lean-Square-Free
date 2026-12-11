/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexCoordinateLine
import SquareFreeQuintic.Geometry.Branches.BranchFieldEquiv
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexQuadratic
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Tactic

/-! Coordinate-pair degrees rule out (4,5,4) in the double orbit. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial IsLocalRing OAI.QuarticPowerFree
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem twoVerticesShareActivePair (S : Fin 5 → Finset (Fin 5))
    (large : ∀ v, 3 ≤ (S v).card) :
    ∃ (p q i j : Fin 5), p ≠ q ∧ i ≠ j ∧ i ∈ S p ∧ j ∈ S p ∧ i ∈ S q ∧ j ∈ S q := by
  classical
  let E (v : Fin 5) := (S v).offDiag
  by_contra! no
  have disj : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint E := by
    intro p _ q _ pq
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hp hq
    obtain ⟨hip,hjp,ij⟩ := mem_offDiag.mp hp
    obtain ⟨hiq,hjq,_⟩ := mem_offDiag.mp hq
    exact no p q i j pq ij hip hjp hiq hjq
  have each (v : Fin 5) : 6 ≤ (E v).card := by
    change 6 ≤ (S v).offDiag.card
    rw [offDiag_card]
    have pos := large v
    simpa only [Nat.mul_sub_left_distrib,mul_one] using
      (Nat.mul_le_mul pos (show 2 ≤ (S v).card-1 by omega))
  have lower : 30 ≤ (univ.biUnion E).card := by
    rw [card_biUnion disj]
    have h := sum_le_sum (s := (univ : Finset (Fin 5))) (fun v _ => each v)
    simpa using h
  have upper : (univ.biUnion E).card ≤ ((univ : Finset (Fin 5)).offDiag).card := by
    apply card_le_card
    rintro ⟨i,j⟩ h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp hv).2.2⟩
  norm_num [offDiag_card] at upper
  omega

private theorem vertexCoordinateInMaximalIdeal (J : Ideal A₅) (v i : Fin 5) (iv : i ≠ v)
    (on : J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom) :
    let S := J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom
    let M := fibreCentreClosedChartPoint S 0 on
    let A := Localization.AtPrime M.asIdeal
    vertexLeftCoordinate J v on i ∈ maximalIdeal A := by
  intro S M A
  let F := TauCeti.dehomogenize (R := ℂ) v (X i)
  have van : aeval (R := ℂ) (0 : Fin 4 → ℂ) F = 0 := by
    rw [show F = TauCeti.dehomogenize v (X i) from rfl,TauCeti.aeval_dehomogenize,
      fibreCentreVertexNormalization,aeval_X,Pi.single_eq_of_ne iv]
  have m := (fibreCentreClosedChartPoint_mk S 0 on F).mpr van
  have localM := Ideal.mem_map_of_mem (algebraMap (A₄ ⧸ S) A) m
  rwa [IsLocalization.AtPrime.map_eq_maximalIdeal M.asIdeal A] at localM

set_option maxHeartbeats 1600000 in
/-- For the actual full surface with both projection orbits birational
of bidegree `(2,1)`, the quartic endpoints force `HJ ≥ 6`.
Two vertices share an active pair, and each contributes at least two
to its coordinate-pair cut. The third vertex contributes at least one. -/
private theorem quarticDualTrackInComplexUniverse {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    6 ≤ d 1 := by
  classical
  by_contra! small
  let J := fibreCentreSurfaceIdeal D.a
  let S (v : Fin 5) := J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom
  let on := quarticLeftVertexChartContains D full mixed left right rows
  let M (v : Fin 5) := fibreCentreClosedChartPoint (S v) 0 (on v)
  let A (v : Fin 5) := Localization.AtPrime (M v).asIdeal
  let x (v : Fin 5) := vertexLeftCoordinate J v (on v)
  choose y nonzero dead support equations using fun v => quarticVertexLocalCofactors D full mixed left right rows small v
  let active (v : Fin 5) := (univ : Finset (Fin 5)).filter (fun i => IsUnit (y v i))
  have unit (v i : Fin 5) : i ∈ active v ↔ IsUnit (y v i) := by
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have self (v : Fin 5) : v ∉ active v := (unit v v).not.mpr (dead v)
  have large (v : Fin 5) : 3 ≤ (active v).card := by
    let Q := (univ : Finset (Fin 5)) \ active v
    have size : Q.card = 5 - (active v).card := by simp [Q,card_sdiff_of_subset (subset_univ _)]
    by_contra! small
    obtain ⟨T,hT,card⟩ := exists_subset_card_eq (s := Q) (n := 3) (by omega)
    obtain ⟨I,range⟩ := enumerateAxes T card
    have off (a : Fin 3) : ¬ IsUnit (y v (I a)) :=
      (unit v _).not.mp (mem_sdiff.mp (hT ((range _).mp (Set.mem_range_self a)))).2
    exact (support v (I 0) (I 1) (I 2) (I.injective.ne (by decide)) (I.injective.ne (by decide))
      (I.injective.ne (by decide))).elim (off 0) (fun h => h.elim (off 1) (off 2))
  obtain ⟨p,q,i,j,pq,ij,ip,jp,iq,jq⟩ := twoVerticesShareActivePair active large
  have pi : p ≠ i := fun h => self p (h.symm ▸ ip)
  have pj : p ≠ j := fun h => self p (h.symm ▸ jp)
  have qi : q ≠ i := fun h => self q (h.symm ▸ iq)
  have qj : q ≠ j := fun h => self q (h.symm ▸ jq)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card (show
    ({p,q,i,j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card by simp [pq,pi,pj,qi,qj,ij])
  have off : r ≠ p ∧ r ≠ q ∧ r ≠ i ∧ r ≠ j := by simpa using hr
  have milder := quarticLeftProperCentres D full mixed left right rows small
  obtain ⟨dimN,U,memU,nonneg,total⟩ := quarticLeftCoordinatePairDegree D full mixed left right rows milder i j ij
  let N := J ⊔ Ideal.span ({X i,X j} : Set A₅)
  let z (v : Fin 5) : Fin 5 → ℂ := v.insertNth 1 (0 : Fin 4 → ℂ)
  let P (v : Fin 5) : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal (z v),inferInstance⟩
  let w := conePairLocalEuler J (X i) (X j)
  have van (v a : Fin 5) (av : a ≠ v) : X a ∈ (P v).asIdeal := by
    change X a ∈ fibreCentreSurfaceIdeal (z v)
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X]
    exact congrFun (fibreCentreVertexNormalization v) a |>.trans (Pi.single_eq_of_ne av 1)
  have proof (v : Fin 5) : J ≤ (P v).asIdeal := (fibreCentreConePointIdeal J
    (fibreCentreSurfaceHomogeneous D.a) (z v)).mpr (quarticLeftVertexOn D full mixed left right rows v)
  have dimP (v : Fin 5) : affineDimension (P v).asIdeal = 1 :=
    (fibreCentrePointConeDegree (z v)
      (fun h => one_ne_zero ((Fin.insertNth_apply_same v _ _).symm.trans (congrFun h v)))).1
  have inside (v : Fin 5) (vi : v ≠ i) (vj : v ≠ j) : P v ∈ U := by
    apply (memU _).mpr
    refine ⟨sup_le (proof v) (Ideal.span_le.mpr ?_),dimP v⟩
    rintro _ (rfl | rfl)
    · exact van v i vi.symm
    · exact van v j vj.symm
  have pinj : Function.Injective P := by
    intro a b eq
    by_contra ab
    have mem := van b a ab
    rw [←eq] at mem
    change X a ∈ fibreCentreSurfaceIdeal (z a) at mem
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X] at mem
    exact one_ne_zero ((Fin.insertNth_apply_same a _ _).symm.trans mem)
  have degree := (doubleOrbitLeftProjection D full mixed rows).2
  rw [left] at degree
  obtain ⟨dimJ,_⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 4 (by decide) degree
  have live : X i ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact (D.unitCoords i).1
  have cut (v : Fin 5) (vi : v ≠ i) (vj : v ≠ j) :
      1 ≤ w (P v) ∧ (w (P v) = 1 → Ideal.span {x v i,x v j} = maximalIdeal (A v)) := by
    obtain ⟨le,dim⟩ := (memU (P v)).mp (inside v vi vj)
    have minimal : (P v).asIdeal ∈ N.minimalPrimes := topMinimal dimN le dim
    obtain ⟨pos,one⟩ := fibreCentreClosedChartGenerators J (fibreCentreSurfaceHomogeneous D.a) dimJ v 0
      (on v) (X i) (X j) (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j) live minimal
    exact ⟨pos,fun h => (one h).1⟩
  have heavy (v : Fin 5) (hi : i ∈ active v) (hj : j ∈ active v) : 2 ≤ w (P v) := by
    have vi : v ≠ i := fun e => self v (e.symm ▸ hi)
    have vj : v ≠ j := fun e => self v (e.symm ▸ hj)
    obtain ⟨k,hk,off⟩ := exists_mem_notMem_of_card_lt_card (show ({i,j} : Finset (Fin 5)).card < (active v).card by
      simp only [card_insert_of_notMem (by simpa using ij : i ∉ ({j} : Finset (Fin 5))),card_singleton]
      exact Nat.lt_of_succ_le (large v))
    have kij : k ≠ i ∧ k ≠ j := by simpa using off
    have kv : k ≠ v := fun e => self v (e ▸ hk)
    have reg := quarticLeftVerticesRegular D full mixed left right rows v
    let _ : IsIntegrallyClosed (A v) := reg.2.2
    have chartPrime : (S v).IsPrime := by
      rw [show S v = _ from fibreCentreProjectedChartKernel D.a v (D.unitCoords v).1]
      exact RingHom.ker_isPrime _
    let _ : (S v).IsPrime := chartPrime
    let _ : IsDomain (A v) := IsLocalization.isDomain_of_local_atPrime (M v).isPrime
    have scalar (c : ℂ) (nz : c ≠ 0) : IsUnit (algebraMap ℂ (A v) c) :=
      (isUnit_iff_ne_zero.mpr nz).map (algebraMap ℂ (A v))
    have two : IsUnit (2 : A v) := by simpa only [map_ofNat] using scalar 2 (by norm_num)
    have coef (a b : Fin 5) (ne : a ≠ b) (s : Fin 5) (hs : s ∈ active v) :
        IsUnit (algebraMap ℂ (A v) (D.θ a-D.θ b)*y v s) :=
      (scalar _ (sub_ne_zero.mpr (D.distinct.ne ne))).mul ((unit v s).mp hs)
    have relation :
        (algebraMap ℂ (A v) (D.θ j-D.θ k)*y v i) * (x v i)^2 +
        (algebraMap ℂ (A v) (D.θ k-D.θ i)*y v j) * (x v j)^2 +
        (algebraMap ℂ (A v) (D.θ i-D.θ j)*y v k) * (x v k)^2 = 0 := by
      have h := equations v i j k
      change (algebraMap ℂ (A v) (D.θ j-D.θ k)) * (x v i)^2 * y v i +
          (algebraMap ℂ (A v) (D.θ k-D.θ i)) * (x v j)^2 * y v j +
          (algebraMap ℂ (A v) (D.θ i-D.θ j)) * (x v k)^2 * y v k = 0 at h
      rwa [mul_right_comm _ (y v i) ((x v i)^2),mul_right_comm _ (y v j) ((x v j)^2),
        mul_right_comm _ (y v k) ((x v k)^2)]
    have notGen := quarticVertexPairCannotGenerate (R := A v) reg.2.1 two (nonzero v i) (nonzero v j)
      (vertexCoordinateInMaximalIdeal J v k kv (on v)) (coef j k kij.2.symm i hi)
      (coef k i kij.1 j hj) (coef i j ij k hk) relation
    obtain ⟨positive,gen⟩ := cut v vi vj
    have notOne : w (P v) ≠ 1 := fun h => notGen (gen h)
    omega
  let T : Finset (PrimeSpectrum A₅) := {P p,P q,P r}
  have pq' := pinj.ne pq
  have pr' := pinj.ne off.1.symm
  have qr' := pinj.ne off.2.1.symm
  have sub : T ⊆ U := by
    intro a ha
    rw [show T = {P p,P q,P r} from rfl,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact inside p pi pj
    · exact inside q qi qj
    · exact inside r off.2.2.1 off.2.2.2
  have bound := sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => nonneg a ha)
  change (∑ a ∈ T,w a) ≤ ∑ a ∈ U,w a at bound
  rw [show (∑ a ∈ U,w a) = 4 from total] at bound
  have sum : (∑ a ∈ T,w a) = w (P p)+w (P q)+w (P r) := by
    rw [show T = {P p,P q,P r} from rfl,sum_insert (by simp [pq',pr']),sum_pair qr']
    ring
  rw [sum] at bound
  have hp := heavy p ip jp
  have hq := heavy q iq jq
  have hr := (cut r off.2.2.1 off.2.2.2).1
  omega

/-- The full quartic double orbit has mixed degree
at least six at the two endpoints `H² = J² = 4`. -/
theorem quarticDualTrackMixedDegree {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    6 ≤ d 1 := by
  let _ : Small.{0} K := branchFieldSmall D
  let e : K ≃ₐ[ℂ] Shrink.{0} K := (Shrink.algEquiv ℂ K).symm
  apply quarticDualTrackInComplexUniverse (branchOfFieldEquiv D e) (branchFieldEquivFull D e full)
    (branchFieldEquivMixed D e mixed) left right
  intro I
  obtain ⟨P,row⟩ := rows I
  exact ⟨P,branchFieldEquivBirational D e I row⟩

end
end SquareFreeQuintic
