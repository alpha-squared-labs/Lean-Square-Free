/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointCone
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftSection
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The finite support of the actual section when the centre line is not contained. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- A coordinate centre line not contained in a homogeneous locus meets it in
finitely many rays, each represented by a nonzero point on the locus. -/
theorem coordinateCentrePointCones (J : Ideal A₅) (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (I : Fin 3 ↪ Fin 5)
    (miss : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ w ∉ zeroLocus ℂ J) :
    ∃ T : Finset V, (∀ z ∈ T, z ≠ 0 ∧ (∀ i, z (I i) = 0) ∧ z ∈ zeroLocus ℂ J) ∧
      ∀ w ∈ zeroLocus ℂ J, (∀ i, w (I i) = 0) → w ≠ 0 → ∃ z ∈ T, ∃ t : ℂ, w = t • z := by
  classical
  obtain ⟨v,nv,vzero,vout⟩ := miss
  obtain ⟨q,vq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! all
    exact nv (funext all)
  let U := (univ : Finset (Fin 5)) \ univ.map I
  have card : U.card = 2 := by simp [U,card_sdiff_of_subset (subset_univ _)]
  have omitted (j : Fin 5) : j ∈ U ↔ ∀ i, I i ≠ j := by
    simp [U,mem_sdiff,mem_map,not_exists]
  have qU : q ∈ U := (omitted q).mpr fun i h => vq (h ▸ vzero i)
  obtain ⟨k,eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem qU,card] : (U.erase q).card = 1)
  have km : k ∈ U.erase q := eq ▸ mem_singleton_self k
  have kq : k ≠ q := (mem_erase.mp km).1
  have kU : k ∈ U := (mem_erase.mp km).2
  have used {j : Fin 5} (jq : j ≠ q) (jk : j ≠ k) : ∃ i, I i = j := by
    by_contra! no
    have mem : j ∈ U.erase q := mem_erase.mpr ⟨jq,(omitted j).mpr no⟩
    exact jk (mem_singleton.mp (eq ▸ mem))
  let a (t : ℂ) (j : Fin 5) := if j = q then 1 else if j = k then t else 0
  let b (j : Fin 5) : ℂ := if j = k then 1 else 0
  have aq (t : ℂ) : a t q = 1 := by simp [a]
  have bk : b k = 1 := by simp [b]
  have a0 (t : ℂ) (i : Fin 3) : a t (I i) = 0 := by simp [a,(omitted q).mp qU i,(omitted k).mp kU i]
  have b0 (i : Fin 3) : b (I i) = 0 := by simp [b,(omitted k).mp kU i]
  have shape (w : V) (zero : ∀ i, w (I i) = 0) (wq : w q ≠ 0) : w = w q • a (w k / w q) := by
    funext j
    by_cases jq : j = q
    · simp [jq,aq]
    by_cases jk : j = k
    · simp [jk,a,kq,mul_div_cancel₀ _ wq]
    obtain ⟨i,hi⟩ := used jq jk
    have value : w j = 0 := hi ▸ zero i
    simp [a,jq,jk,value]
  have infinity (w : V) (zero : ∀ i, w (I i) = 0) (wq : w q = 0) : w = w k • b := by
    funext j
    by_cases jk : j = k
    · simp [jk,bk]
    by_cases jq : j = q
    · simp [b,jq,kq.symm,wq]
    obtain ⟨i,hi⟩ := used jq jk
    have value : w j = 0 := hi ▸ zero i
    simp [b,jk,value]
  obtain ⟨n,F,hF,FJ,nF⟩ : ∃ (n : ℕ) (F : A₅), F.IsHomogeneous n ∧ F ∈ J ∧ aeval v F ≠ 0 := by
    by_contra! bad
    exact vout (fun P hP => by
      change aeval v P = 0
      rw [←sum_homogeneousComponent P,map_sum]
      exact sum_eq_zero fun i _ => bad i _ (homogeneousComponent_isHomogeneous ..) (hom P hP i))
  let f : Polynomial ℂ := aeval (fun j => if j = q then 1 else if j = k then Polynomial.X else 0) F
  have value (t : ℂ) : Polynomial.aeval t f = aeval (a t) F := by
    rw [show f = aeval _ F from rfl,comp_aeval_apply]
    congr 1
    apply algHom_ext
    intro j
    by_cases jq : j = q <;> by_cases jk : j = k <;> simp [a,jq,jk,kq]
  have nf : f ≠ 0 := by
    intro hz
    have van : aeval (a (v k / v q)) F = 0 := by rw [←value,hz,map_zero]
    have scaled := hF.aeval_smul_of_algebra (a (v k / v q)) (v q)
    rw [van,smul_zero] at scaled
    exact nF ((congrArg (fun w : V => aeval w F) (shape v vzero vq)).trans scaled)
  let roots := f.roots.toFinset.image a
  let T := (insert b roots).filter (fun w => w ∈ zeroLocus ℂ J)
  refine ⟨T,?_,?_⟩
  · intro z hz
    obtain ⟨mem,point⟩ := mem_filter.mp hz
    rcases mem_insert.mp mem with rfl|hr
    · exact ⟨fun h => one_ne_zero (bk.symm.trans (congrFun h k)),b0,point⟩
    · obtain ⟨t,_,rfl⟩ := mem_image.mp hr
      exact ⟨fun h => one_ne_zero ((aq t).symm.trans (congrFun h q)),a0 t,point⟩
  · intro w point zero nw
    by_cases wq : w q = 0
    · have same := infinity w zero wq
      have wk : w k ≠ 0 := fun h => nw (by simpa only [h,zero_smul] using same)
      have on : b ∈ zeroLocus ℂ J := by
        have normalized := fibreCentreScaleConePoint J hom point (w k)⁻¹
        have eqn : (w k)⁻¹ • w = b := by
          conv_lhs => arg 2; rw [same]
          rw [smul_smul,inv_mul_cancel₀ wk,one_smul]
        exact eqn ▸ normalized
      exact ⟨b,mem_filter.mpr ⟨mem_insert_self _ _,on⟩,w k,same⟩
    · let t := w k / w q
      have same := shape w zero wq
      have on : a t ∈ zeroLocus ℂ J := by
        have normalized := fibreCentreScaleConePoint J hom point (w q)⁻¹
        have eqn : (w q)⁻¹ • w = a t := by
          conv_lhs => arg 2; rw [same]
          rw [smul_smul,inv_mul_cancel₀ wq,one_smul]
        exact eqn ▸ normalized
      have root := (Polynomial.mem_roots_iff_aeval_eq_zero nf).mpr ((value t).trans (on _ FJ))
      exact ⟨a t,mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr root,rfl⟩),on⟩,w q,same⟩

/-- If the pivot chart is a singleton scheme and the centre line is not
contained, all top primes are its point cone or point cones at the centre. -/
theorem tripleFibreSectionPointCones (J : Ideal A₅) (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ) (z : Fin 4 → ℂ)
    (chart : (tripleFibreSection J I s).map (TauCeti.dehomogenize (R := ℂ) (I 0)).toRingHom =
      RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (miss : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ w ∉ zeroLocus ℂ J) :
    let N := tripleFibreSection J I s
    let q := I 0
    let z₀ := q.insertNth 1 z
    affineDimension N = 1 ∧ N ≤ fibreCentreSurfaceIdeal z₀ ∧
      (∀ p : PrimeSpectrum A₅, N ≤ p.asIdeal → affineDimension p.asIdeal = 1 →
        p.asIdeal = fibreCentreSurfaceIdeal z₀ ∨ ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ J ∧
          (∀ i, w (I i) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w) := by
  classical
  intro N q z₀
  let M := J ⊔ Ideal.span {tripleFibreHyperplane I s 0}
  have hn := fibreCentreLinearCutHomogeneous M
    (fibreCentreLinearCutHomogeneous J hom _ (tripleFibreHyperplaneHomogeneous I s 0))
    _ (tripleFibreHyperplaneHomogeneous I s 1)
  obtain ⟨T,points,covers⟩ := coordinateCentrePointCones J hom I miss
  let δ := TauCeti.dehomogenize (R := ℂ) q
  have zpoint : z₀ ∈ zeroLocus ℂ N := by
    intro F hF
    change aeval z₀ F = 0
    rw [←TauCeti.aeval_dehomogenize]
    change δ F ∈ RingHom.ker (aeval (R := ℂ) z).toRingHom
    rw [←chart]
    exact Ideal.mem_map_of_mem δ.toRingHom hF
  have only (w : V) (on : w ∈ zeroLocus ℂ N) (wq : w q ≠ 0) : w = w q • z₀ := by
    let a (j : Fin 4) := w (q.succAbove j) / w q
    have norm : q.insertNth 1 a = (w q)⁻¹ • w := Fin.insertNth_one_div_eq_inv_smul q w wq
    have normalized := fibreCentreScaleConePoint N hn on (w q)⁻¹
    have test : N.map δ.toRingHom ≤ RingHom.ker (aeval (R := ℂ) a).toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro F hF
      change aeval a (δ F) = 0
      rw [show aeval a (δ F) = aeval (q.insertNth 1 a) F from TauCeti.aeval_dehomogenize ..,norm]
      exact normalized F hF
    have equal (j : Fin 4) : a j = z j := by
      have inZ : X j - C (z j) ∈ RingHom.ker (aeval (R := ℂ) z).toRingHom := by simp [RingHom.mem_ker]
      have van := test (chart.symm ▸ inZ)
      change aeval a (X j - C (z j)) = 0 at van
      simpa only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero] using van
    rw [show a = z from funext equal] at norm
    change w = w q • q.insertNth 1 z
    rw [norm,smul_smul,mul_inv_cancel₀ wq,one_smul]
  have on (w : V) (hw : w ∈ insert z₀ T) : w ≠ 0 ∧ w ∈ zeroLocus ℂ N := by
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨fun h => one_ne_zero ((Fin.insertNth_apply_same _ _ _).symm.trans (congrFun h q)),zpoint⟩
    · obtain ⟨nw,zero,point⟩ := points w hw
      exact ⟨nw,(tripleFibreSection_atInfinity J I s w (zero 0)).mpr ⟨point,zero⟩⟩
  have support (w : V) (hw : w ∈ zeroLocus ℂ N) : ∃ u ∈ insert z₀ T, ∃ t : ℂ, w = t • u := by
    by_cases wq : w q = 0
    · by_cases nw : w = 0
      · exact ⟨z₀,mem_insert_self ..,0,by simp [nw]⟩
      · obtain ⟨point,zero⟩ := (tripleFibreSection_atInfinity J I s w wq).mp hw
        obtain ⟨u,hu,t,eq⟩ := covers w point zero nw
        exact ⟨u,mem_insert_of_mem hu,t,eq⟩
    · exact ⟨z₀,mem_insert_self ..,w q,only w hw wq⟩
  obtain ⟨dim,top⟩ := fibreCentreSectionPointCones N hn (insert z₀ T) ⟨_,mem_insert_self ..⟩ on support
  refine ⟨dim,(fibreCentreConePointIdeal N hn z₀).mpr zpoint,fun p le dp => ?_⟩
  obtain ⟨w,hw,eq⟩ := (top p).mp ⟨le,dp⟩
  rcases mem_insert.mp hw with rfl|hw
  · exact Or.inl eq
  · obtain ⟨nw,zero,point⟩ := points w hw
    exact Or.inr ⟨w,nw,point,zero,eq⟩

end
end SquareFreeQuintic
