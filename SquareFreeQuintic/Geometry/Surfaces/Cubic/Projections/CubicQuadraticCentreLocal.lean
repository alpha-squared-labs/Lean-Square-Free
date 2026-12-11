/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicQuadraticCentre
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreClosedChart
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreIntersection
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicCoordinateVertices
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointChart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! A retained triple of degree two on the cubic left image has one simple centre point. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial OAI.QuarticPowerFree Module
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

private theorem normalizedPointConeInjective (p : Fin 5) :
    Function.Injective (fun z : Fin 4 → ℂ => fibreCentreSurfaceIdeal (p.insertNth (α := fun _ => ℂ) 1 z)) := by
  intro z w same
  funext i
  let L : A₅ := X (p.succAbove i)-C (z i)*X p
  have hom : L.IsHomogeneous 1 := (isHomogeneous_X ..).sub (isHomogeneous_C_mul_X (z i) p)
  have h : L ∈ fibreCentreSurfaceIdeal (p.insertNth (α := fun _ => ℂ) 1 z) := by
    rw [fibreCentreSurfaceEquation _ _ hom]
    simp [L]
  change fibreCentreSurfaceIdeal (p.insertNth (α := fun _ => ℂ) 1 z)=
    fibreCentreSurfaceIdeal (p.insertNth (α := fun _ => ℂ) 1 w) at same
  rw [same,fibreCentreSurfaceEquation _ _ hom] at h
  exact (sub_eq_zero.mp (by simpa [L] using h : w i-z i=0)).symm

private theorem pointCutEulerPositive (J : Ideal A₅) [J.IsPrime]
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) (dim : affineDimension J=3)
    (g f : A₅) (hg : g.IsHomogeneous 1) (hf : f.IsHomogeneous 1) (ng : g∉J)
    (w : V) (live : w≠0) (on : w ∈ zeroLocus ℂ J)
    (minimal : fibreCentreSurfaceIdeal w ∈ (J ⊔ Ideal.span {g,f}).minimalPrimes) :
    1 ≤ conePairLocalEuler J g f ⟨fibreCentreSurfaceIdeal w,inferInstance⟩ := by
  obtain ⟨p,hp⟩ : ∃ p,w p≠0 := by
    by_contra! h
    exact live (funext h)
  let z (j : Fin 4) := w (p.succAbove j)/w p
  have norm : p.insertNth 1 z=(w p)⁻¹ • w := Fin.insertNth_one_div_eq_inv_smul p w hp
  have chartOn : p.insertNth 1 z ∈ zeroLocus ℂ J := norm.symm ▸ fibreCentreScaleConePoint J hom on (w p)⁻¹
  have through : J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro G h
    change aeval z (TauCeti.dehomogenize p G)=0
    rw [TauCeti.aeval_dehomogenize]
    exact chartOn G h
  have same : fibreCentreSurfaceIdeal (p.insertNth 1 z)=fibreCentreSurfaceIdeal w := by
    rw [norm,fibreCentrePointConeScale _ (inv_ne_zero hp)]
  have minNorm : fibreCentreSurfaceIdeal (p.insertNth (α := fun _ => ℂ) 1 z) ∈ (J ⊔ Ideal.span {g,f}).minimalPrimes := by
    rwa [same]
  have positive := (fibreCentreClosedChartMultiplicity J hom dim p z through g f hg hf ng minNorm).1
  change 1 ≤ conePairLocalEuler J g f ⟨fibreCentreSurfaceIdeal (p.insertNth 1 z),inferInstance⟩ at positive
  rwa [show (⟨fibreCentreSurfaceIdeal (p.insertNth 1 z),inferInstance⟩ : PrimeSpectrum A₅)=
    ⟨fibreCentreSurfaceIdeal w,inferInstance⟩ from PrimeSpectrum.ext same] at positive

set_option maxHeartbeats 1600000 in
/-- The general proper two-hyperplane cut of an actual cubic left triple
of degree two spends one unit of local Euler degree at the centre. The
centre has one projective point. -/
theorem cubicLeftQuadraticCentreDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {R : BiPoly 3} (hR : sectionEquation D I R l s)
    (two : finrank (pairedField D I) K*s=2) :
    ∃ F : MvPolynomial (Fin 2) ℂ, F≠0 ∧ ∀ t : Fin 2 → ℂ, aeval t F≠0 →
      let J := fibreCentreSurfaceIdeal D.a
      ∃ w : V, w≠0 ∧ fibreCentreOnProjectedSurface D.a w ∧ (∀ i,w (I i)=0) ∧
        conePairLocalEuler J (tripleFibreHyperplane I t 0) (tripleFibreHyperplane I t 1)
          ⟨fibreCentreSurfaceIdeal w,inferInstance⟩=1 ∧
        ∀ u : V, u≠0 → fibreCentreOnProjectedSurface D.a u → (∀ i,u (I i)=0) →
          fibreCentreSurfaceIdeal u=fibreCentreSurfaceIdeal w := by
  classical
  let J := fibreCentreSurfaceIdeal D.a
  have hom := fibreCentreSurfaceHomogeneous D.a
  have deg := (cubicLeftProjectionImage D full mixed three I hR two.le).2
  obtain ⟨dim,degree⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 3 (by decide) deg
  obtain ⟨T,nonempty,centre,cover⟩ := cubicLeftCentreFinite D full mixed three I hR two.le
  obtain ⟨F,fn,outsides⟩ := cubicLeftQuadraticOutsidePoints D full mixed three I hR two
  refine ⟨F,fn,fun t good => ?_⟩
  obtain ⟨a,b,ab,outside⟩ := outsides t good
  let p := I 0
  let w₀ : V := p.insertNth 1 a
  let w₁ : V := p.insertNth 1 b
  let S := insert w₀ (insert w₁ T)
  let g := tripleFibreHyperplane I t 0
  let f := tripleFibreHyperplane I t 1
  let N := tripleFibreSection J I t
  have hg := tripleFibreHyperplaneHomogeneous I t 0
  have hf := tripleFibreHyperplaneHomogeneous I t 1
  have hn := fibreCentreLinearCutHomogeneous _ (fibreCentreLinearCutHomogeneous J hom g hg) f hf
  have ng : g∉J := tripleFibreHyperplane_notMem D full I t 0
  have wp₀ : w₀ p=1 := Fin.insertNth_apply_same ..
  have wp₁ : w₁ p=1 := Fin.insertNth_apply_same ..
  have point₀ : w₀∈zeroLocus ℂ N := (outside a).mpr (Or.inl rfl)
  have point₁ : w₁∈zeroLocus ℂ N := (outside b).mpr (Or.inr rfl)
  have atCentre (z : V) (on : fibreCentreOnProjectedSurface D.a z) (zeros : ∀ i,z (I i)=0) : z∈zeroLocus ℂ N :=
    (tripleFibreSection_atInfinity J I t z (zeros 0)).mpr ⟨(surfaceConePoints D.a z).mpr on,zeros⟩
  have points (z : V) (hz : z∈S) : z≠0 ∧ z∈zeroLocus ℂ N := by
    rcases mem_insert.mp hz with eq|h
    · subst z
      exact ⟨fun h => one_ne_zero (wp₀.symm.trans (congrFun h p)),point₀⟩
    rcases mem_insert.mp h with eq|h
    · subst z
      exact ⟨fun h => one_ne_zero (wp₁.symm.trans (congrFun h p)),point₁⟩
    obtain ⟨nz,on,zeros⟩ := centre z h
    exact ⟨nz,atCentre z on zeros⟩
  have every (z : V) (hz : z∈zeroLocus ℂ N) : ∃ y∈S,∃ c : ℂ,z=c • y := by
    by_cases hp : z p=0
    · by_cases zn : z=0
      · exact ⟨w₀,mem_insert_self _ _,0,by simp [zn]⟩
      obtain ⟨pt,zeros⟩ := (tripleFibreSection_atInfinity J I t z hp).mp hz
      obtain ⟨y,hy,c,eq⟩ := cover z zn ((surfaceConePoints D.a z).mp pt) zeros
      exact ⟨y,mem_insert_of_mem (mem_insert_of_mem hy),c,eq⟩
    · let y (i : Fin 4) := z (p.succAbove i)/z p
      have norm : p.insertNth 1 y=(z p)⁻¹ • z := Fin.insertNth_one_div_eq_inv_smul p z hp
      have on : p.insertNth 1 y∈zeroLocus ℂ N := norm.symm ▸ fibreCentreScaleConePoint N hn hz (z p)⁻¹
      have eq : z=z p • p.insertNth 1 y := by rw [norm,smul_smul,mul_inv_cancel₀ hp,one_smul]
      rcases (outside y).mp on with h|h
      · rw [h] at eq
        exact ⟨w₀,mem_insert_self _ _,z p,eq⟩
      · rw [h] at eq
        exact ⟨w₁,mem_insert_of_mem (mem_insert_self _ _),z p,eq⟩
  obtain ⟨dimN,loci⟩ := fibreCentreSectionPointCones N hn S (insert_nonempty _ _) points every
  have reg : J.colon {g}=J := le_antisymm
    (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem (Submodule.mem_colon_singleton.mp h) |>.resolve_right ng)
    Ideal.le_colon
  obtain ⟨U,top,_,total⟩ := fibreCentrePairDegree J hom hg hf reg dim dimN
  let P (w : V) : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal w,inferInstance⟩
  let weight := conePairLocalEuler J g f
  have live (q : PrimeSpectrum A₅) (hq : q∈U) : 1≤weight q := by
    obtain ⟨z,hz,eq⟩ := (loci q).mp ((top q).mp hq)
    obtain ⟨zn,on⟩ := points z hz
    have zm := topMinimal dimN ((top q).mp hq).1 ((top q).mp hq).2
    have min : fibreCentreSurfaceIdeal z∈(J ⊔ Ideal.span {g,f}).minimalPrimes := by
      have ids : N=J ⊔ Ideal.span {g,f} := by
        change (J ⊔ Ideal.span {g}) ⊔ Ideal.span {f}=_
        rw [sup_assoc,←Ideal.span_union,Set.singleton_union]
      exact ids ▸ eq ▸ zm
    have pt := pointCutEulerPositive J hom dim g f hg hf ng z zn (zeroLocus_anti_mono (le_sup_left.trans le_sup_left) on) min
    rw [show q=P z from PrimeSpectrum.ext eq]
    exact pt
  have mass : (∑ q∈U,weight q)=3 := by
    have eq : (∑ q∈U,(weight q:ℚ)*affineDegree q.asIdeal)=∑ q∈U,(weight q:ℚ) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨z,hz,eq⟩ := (loci q).mp ((top q).mp hq)
      rw [eq,(fibreCentrePointConeDegree z (points z hz).1).2,mul_one]
    change affineDegree J=(∑ q∈U,(weight q:ℚ)*affineDegree q.asIdeal) at total
    rw [degree,eq] at total
    exact_mod_cast total.symm
  have member {u : V} (un : u≠0) (on : u∈zeroLocus ℂ N) : P u∈U :=
    (top _).mpr ⟨(fibreCentreConePointIdeal N hn u).mpr on,(fibreCentrePointConeDegree u un).1⟩
  have p₀ := member (points w₀ (mem_insert_self _ _)).1 point₀
  have p₁ := member (points w₁ (mem_insert_of_mem (mem_insert_self _ _))).1 point₁
  have diff : P w₁≠P w₀ := fun e => ab ((normalizedPointConeInjective p (congrArg PrimeSpectrum.asIdeal e)).symm)
  let B := (U.erase (P w₀)).erase (P w₁)
  have pb₁ := mem_erase.mpr ⟨diff,p₁⟩
  have budget : (∑ q∈B,weight q)+weight (P w₁)+weight (P w₀)=3 := by
    rw [show B=(U.erase (P w₀)).erase (P w₁) from rfl,sum_erase_add _ _ pb₁,sum_erase_add _ _ p₀,mass]
  have rest : (∑ q∈B,weight q)≤1 := by have := live _ p₀; have := live _ p₁; omega
  have used : B ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have size : B.card≤1 := by
    have h : (∑ _q∈B,(1:ℤ)) ≤ ∑ q∈B,weight q := sum_le_sum (fun q hq => live q (used hq))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h.trans rest
  have centreMem (z : V) (zn : z≠0) (on : fibreCentreOnProjectedSurface D.a z) (axes : ∀ i,z (I i)=0) : P z∈B := by
    have nx (u : V) (hp : u p=1) : P z≠P u := by
      intro equal
      have eq : fibreCentreSurfaceIdeal z=fibreCentreSurfaceIdeal u := congrArg PrimeSpectrum.asIdeal equal
      have mem : X p∈fibreCentreSurfaceIdeal z := by
        rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ p),aeval_X]
        exact axes 0
      rw [eq,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ p),aeval_X,hp] at mem
      exact one_ne_zero mem
    exact mem_erase.mpr ⟨nx w₁ wp₁,mem_erase.mpr ⟨nx w₀ wp₀,member zn (atCentre z on axes)⟩⟩
  obtain ⟨w,hw⟩ := nonempty
  obtain ⟨wn,wOn,wAxes⟩ := centre w hw
  have wMem := centreMem w wn wOn wAxes
  have single (q : PrimeSpectrum A₅) (hq : q∈B) : q=P w := (card_le_one_iff.mp size) hq wMem
  have eq : B={P w} := by
    ext q
    exact ⟨fun h => mem_singleton.mpr (single q h),fun h => (mem_singleton.mp h).symm ▸ wMem⟩
  rw [eq,sum_singleton] at rest
  refine ⟨w,wn,wOn,wAxes,le_antisymm rest (live _ (used wMem)),fun u un on axes => ?_⟩
  exact congrArg PrimeSpectrum.asIdeal (single (P u) (centreMem u un on axes))

/-- A single degree-two triple on the cubic left image rules out all
five coordinate vertices. Its two omitted vertices would lie in the
same centre if any vertex lay on the image. -/
theorem cubicLeftQuadraticNoVertex {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {R : BiPoly 3} (hR : sectionEquation D I R l s)
    (two : finrank (pairedField D I) K*s=2) (p : Fin 5) :
    ¬fibreCentreOnProjectedSurface D.a (Pi.single p (1:ℂ)) := by
  classical
  intro vertex
  have all := cubicCoordinateVertexOrbit D p vertex
  obtain ⟨i,j,ij,omitI,omitJ⟩ := centreOmittedPair I
  obtain ⟨F,fn,openSet⟩ := cubicLeftQuadraticCentreDegree D full mixed three I hR two
  obtain ⟨t,ht⟩ : ∃ t : Fin 2 → ℂ, aeval t F≠0 := by
    by_contra! h
    apply fn
    apply MvPolynomial.funext
    intro t
    simpa only [aeval_eq_eval,map_zero] using h t
  obtain ⟨w,_,_,_,_,unique⟩ := openSet t ht
  let v (k : Fin 5) : V := Pi.single k 1
  have vn (k : Fin 5) : v k≠0 := fun eq => (one_ne_zero : (1:ℂ)≠0) (by simpa [v] using congrFun eq k)
  have same : fibreCentreSurfaceIdeal (v i)=fibreCentreSurfaceIdeal (v j) :=
    (unique (v i) (vn i) (all i) (fun k => Pi.single_eq_of_ne (M := fun _ => ℂ) (omitI k) 1)).trans
      (unique (v j) (vn j) (all j) (fun k => Pi.single_eq_of_ne (M := fun _ => ℂ) (omitJ k) 1)).symm
  have mem : X i ∈ fibreCentreSurfaceIdeal (v j) := by
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact Pi.single_eq_of_ne (M := fun _ => ℂ) ij 1
  rw [←same,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X] at mem
  simp [v] at mem

end
end SquareFreeQuintic
