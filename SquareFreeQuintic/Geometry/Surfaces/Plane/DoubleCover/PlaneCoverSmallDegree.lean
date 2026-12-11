/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverAffineField
public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverLineIntegrality
public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverLocalPencil
public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverTimePencil
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneTimeSupport
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.Tactic

/-! The λ≤7 exclusion for the plane double cover. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial IsLocalRing
noncomputable section

local notation "Ternary" => MvPolynomial (Fin 3) ℂ
local notation "Binary" => MvPolynomial (Fin 2) ℂ

private theorem planeCoverAffineLineDegree (p : Fin 3) {a : Ternary}
    (hom : a.IsHomogeneous 1) (separate : ¬ X p ∣ a) :
    (TauCeti.dehomogenize p a).totalDegree = 1 := by
  have upper := (TauCeti.totalDegree_dehomogenize_le p a).trans hom.totalDegree_le
  by_contra neq
  have zero : (TauCeti.dehomogenize p a).totalDegree = 0 := by omega
  let c := (TauCeti.dehomogenize p a).coeff 0
  have eqn : TauCeti.dehomogenize p a = C c := totalDegree_eq_zero_iff_eq_C.mp zero
  have lift : a = C c*X p := TauCeti.dehomogenize_injOn p 1 hom (isHomogeneous_C_mul_X c p) (by
    simpa [TauCeti.dehomogenize_X] using eqn)
  exact separate ⟨C c,lift.trans (mul_comm ..)⟩

set_option maxHeartbeats 4000000 in
/-- At each coordinate line of the actual left plane, the primitive
quadratic pencil satisfies the trace and norm divisibilities when the
fixed time cycle has zero contribution there. -/
theorem planeCoverTimeTraceNormAtLine {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    (M : Matrix (Fin 5) (Fin 3) ℂ)
    (evals : ∀ i, aeval (D.a ∘ I) (planeCoordinateForm M i) = D.a i)
    (units : ∀ J : Fin 3 ↪ Fin 5, IsUnit (M.submatrix J id))
    (separate : Pairwise fun i j => ¬planeCoordinateForm M i ∣ planeCoordinateForm M j)
    (A B C₀ : Ternary) {g : ℕ} (hA : A.IsHomogeneous g) (hB : B.IsHomogeneous g) (hC : C₀.IsHomogeneous g)
    (live : aeval (D.a ∘ I) A ≠ 0)
    (root : aeval (D.a ∘ I) A*D.n^2+aeval (D.a ∘ I) B*D.n+aeval (D.a ∘ I) C₀ = 0)
    (primitive : ∀ f : Ternary, f ∣ A → f ∣ B → f ∣ C₀ → IsUnit f)
    (z : ℂ) (i : Fin 5) (zero : branchTimeCoordinateLeft D z i = 0) :
    let a := planeCoordinateForm M
    a i^2 ∣ B+2*C (D.θ i)*A ∧ a i^4 ∣ A*C (D.θ i)^2+B*C (D.θ i)+C₀ := by
  classical
  intro a
  have linear (k : Fin 5) : (a k).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)
  obtain ⟨p,hp⟩ : ∃ p : Fin 3, I p ≠ i := by
    by_contra! all
    exact (by decide : (0:Fin 3) ≠ 1) (I.injective ((all 0).trans (all 1).symm))
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let q := δ (a i)
  have axis : a (I p) = X p := by
    have h : a (I p)-X p = 0 := planeBranchHomogeneousFaithful D full I
      ((linear (I p)).sub (isHomogeneous_X ℂ p)) (by
        rw [map_sub,aeval_X,evals]
        simp only [Function.comp_apply,sub_self])
    exact sub_eq_zero.mp h
  have distinctLine : ¬ a (I p) ∣ a i := separate hp
  rw [axis] at distinctLine
  have nc : q.totalDegree = 1 := planeCoverAffineLineDegree p (linear i) distinctLine
  have qPrime : Prime q := (irreducible_of_totalDegree_eq_one nc (by
    intro s hs
    have qnz : q ≠ 0 := by intro h; simp [h] at nc
    obtain ⟨m,hm⟩ := exists_coeff_ne_zero qnz
    exact isUnit_iff_ne_zero.mpr (fun h => hm (zero_dvd_iff.mp (h ▸ hs m))))).prime
  let E := blockField D.a
  let x (j : Fin 2) : E := ⟨planeCoverChartRatios D I p j,
    E.div_mem (adjoinedCoordinate D.a _).property (adjoinedCoordinate D.a _).property⟩
  let f := aeval (R := ℂ) x
  let _ : Algebra Binary E := f.toRingHom.toAlgebra
  let _ : IsFractionRing Binary E := planeCoverChartFractionField D full I p a linear evals
  let _ : Algebra Binary K := ((algebraMap E K).comp f.toRingHom).toAlgebra
  let _ : IsScalarTower Binary E K := IsScalarTower.of_algebraMap_eq' rfl
  have evalR (F : Binary) : algebraMap Binary K F = aeval (planeCoverChartRatios D I p) F :=
    comp_aeval_apply x E.val F
  let _ : IsScalarTower ℂ Binary K := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [evalR]
    exact (aeval_C _ _).symm)
  let _ : Algebra.EssFiniteType ℂ K := IntermediateField.fg_top_iff.mp (D.generated ▸
    IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b)))
  let _ : FiniteDimensional E K := finiteOfSameTrdeg 2 full.2.1 full.1
  let _ : Algebra.IsAlgebraic E K := inferInstance
  let P : Ideal Binary := Ideal.span {q}
  let _ : P.IsPrime := (Ideal.span_singleton_prime qPrime.ne_zero).mpr qPrime
  let S₀ := Localization.subalgebra.ofField E P.primeCompl P.primeCompl_le_nonZeroDivisors
  let S : Type := S₀
  let _ : CommRing S := inferInstanceAs (CommRing S₀)
  let _ : IsDomain S := inferInstanceAs (IsDomain S₀)
  let algebraRS : Algebra Binary S := inferInstanceAs (Algebra Binary S₀)
  let algebraSE : Algebra S E := inferInstanceAs (Algebra S₀ E)
  let _ : IsScalarTower Binary S E := inferInstanceAs (IsScalarTower Binary S₀ E)
  let _ : IsLocalization.AtPrime S P := Localization.subalgebra.isLocalization_ofField E _ _
  let _ : IsFractionRing S E := inferInstanceAs (IsFractionRing S₀ E)
  let _ : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S P
  let _ : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  let algebraCS : Algebra ℂ S := ((algebraMap Binary S).comp (algebraMap ℂ Binary)).toAlgebra
  let algebraSK : Algebra S K := ((algebraMap E K).comp (algebraMap S E)).toAlgebra
  have mapSK (u : S) : algebraMap S K u = algebraMap E K (algebraMap S E u) := rfl
  let towerSEK : IsScalarTower S E K := IsScalarTower.of_algebraMap_eq mapSK
  have mapRSK (F : Binary) : algebraMap Binary K F = algebraMap S K (algebraMap Binary S F) := by
    calc
      _ = algebraMap E K (algebraMap Binary E F) := rfl
      _ = algebraMap E K (algebraMap S E (algebraMap Binary S F)) :=
        congrArg (algebraMap E K) (IsScalarTower.algebraMap_apply Binary S E F)
      _ = _ := (mapSK _).symm
  let towerRSK : IsScalarTower Binary S K := IsScalarTower.of_algebraMap_eq mapRSK
  let towerCSK : IsScalarTower ℂ S K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ K c = algebraMap S K (algebraMap Binary S (algebraMap ℂ Binary c))
    rw [←mapRSK,←IsScalarTower.algebraMap_apply ℂ Binary K]
  let coord (k : Fin 5) : S := algebraMap Binary S (δ (a k))
  have values (k : Fin 5) : algebraMap S K (coord k) = D.a k/D.a (I p) := by
    change algebraMap S K (algebraMap Binary S (δ (a k))) = _
    rw [←mapRSK,evalR,planeCoverChartValue D I p (linear k),evals]
    rw [pow_one,mul_comm,←div_eq_mul_inv]
  have atLine (F : Binary) : algebraMap Binary S F ∈ maximalIdeal S ↔ q ∣ F :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P F).trans Ideal.mem_span_singleton
  have principal : maximalIdeal S = Ideal.span {coord i} := by
    rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P S,show P = Ideal.span {q} from rfl,
      Ideal.map_span,Set.image_singleton]
  have unifNonzero : coord i ≠ 0 := by
    intro h
    have e := values i
    rw [h,map_zero] at e
    exact div_ne_zero (D.unitCoords i).1 (D.unitCoords (I p)).1 e.symm
  have notField : ¬ IsField S := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,principal,Ideal.span_singleton_eq_bot]
    exact unifNonzero
  have principalM : (maximalIdeal S).IsPrincipal := by rw [principal]; infer_instance
  let _ : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S notField).out 5 1).mp principalM
  have unif : Irreducible (coord i) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ unifNonzero principal
  have contract {F : Ternary} {m n : ℕ} (hF : F.IsHomogeneous n) (dv : q^m ∣ δ F) : a i^m ∣ F :=
    planeCoverDehomogenizedPowerContraction p (linear i) nc hF dv
  have other (k : Fin 5) (ne : k ≠ i) : IsUnit (coord k) := by
    apply notMem_maximalIdeal.mp
    intro h
    have dvd := contract (linear k) (m := 1) (by simpa only [pow_one] using (atLine _).mp h)
    exact separate ne.symm (by simpa only [pow_one] using dvd)
  obtain ⟨j,hji,hjp⟩ := (by decide : ∀ i k : Fin 5, ∃ j, j ≠ i ∧ j ≠ k) i (I p)
  let J : Fin 3 ↪ Fin 5 := ⟨![i,I p,j],by
    intro r s eq
    fin_cases r <;> fin_cases s <;> simp_all [Ne.symm hp,Ne.symm hji,Ne.symm hjp]⟩
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (units J) (![0,0,1] : Fin 3 → ℂ)
  have point (u : Fin 3) : eval w (a (J u)) = (![0,0,1] : Fin 3 → ℂ) u := by
    simpa [a,planeCoordinateForm,Matrix.mulVec,dotProduct] using congrFun hw u
  have vary (c : ℂ) : coord j-algebraMap ℂ S c ∉ maximalIdeal S := by
    intro h
    change algebraMap Binary S (δ (a j))-algebraMap Binary S (C c) ∈ maximalIdeal S at h
    rw [←map_sub] at h
    have e : δ (a j)-C c = δ (a j-C c*a (I p)) := by simp [δ,axis,TauCeti.dehomogenize_X]
    rw [e] at h
    have dv := contract ((linear j).sub ((linear (I p)).C_mul c)) (m := 1)
      (by simpa only [pow_one] using (atLine _).mp h)
    obtain ⟨F,hF⟩ := dv
    have bad := congrArg (eval w) hF
    have hi : eval w (a i) = 0 := point 0
    have hp₀ : eval w (a (I p)) = 0 := point 1
    have hj : eval w (a j) = 1 := point 2
    simp [hi,hp₀,hj] at bad
  have integral := @planeTimeCoordinateIntegralDvr S E K _ _ _ _ _ algebraCS _ algebraSE _
    _ algebraSK towerSEK towerCSK _ D full d mixed (I p) i j coord values unif other vary z zero
  have outside : D.n ∉ (algebraMap S K).range := by
    rintro ⟨s,eq⟩
    have deg := planeDoubleCoverInputMinpoly D full mixed endPoint plane
    change (minpoly E D.n).natDegree = 2 at deg
    rw [←eq,mapSK,minpoly.eq_X_sub_C,Polynomial.natDegree_X_sub_C] at deg
    omega
  have aLive : δ A ≠ 0 := fun h => live (by
    have ev := planeCoverChartValue D I p hA
    rw [h,map_zero] at ev
    exact (mul_eq_zero.mp ev.symm).resolve_left (pow_ne_zero _ (inv_ne_zero (D.unitCoords _).1)))
  have rootδ : algebraMap Binary K (δ A)*D.n^2 + algebraMap Binary K (δ B)*D.n +
      algebraMap Binary K (δ C₀) = 0 := by
    rw [evalR,evalR,evalR,planeCoverChartValue D I p hA,planeCoverChartValue D I p hB,
      planeCoverChartValue D I p hC]
    linear_combination (D.a (I p))⁻¹^g * root
  have valQ : algebraMap Binary K q = D.a i/D.a (I p) := by
    rw [mapRSK]
    exact values i
  have shift : D.n = algebraMap Binary K (C (D.θ i)) + (algebraMap Binary K q)^2 *
      ((D.n-algebraMap ℂ K (D.θ i))/(D.a i/D.a (I p))^2) := by
    rw [valQ,evalR,aeval_C]
    field_simp [(D.unitCoords i).1,(D.unitCoords (I p)).1]
    ring
  have primitiveδ : ¬(q ∣ δ A ∧ q ∣ δ B ∧ q ∣ δ C₀) := by
    rintro ⟨aA,aB,aC⟩
    exact qPrime.not_isUnit ((primitive (a i)
      (by simpa only [pow_one] using contract hA (m := 1) (by simpa only [pow_one] using aA))
      (by simpa only [pow_one] using contract hB (m := 1) (by simpa only [pow_one] using aB))
      (by simpa only [pow_one] using contract hC (m := 1) (by simpa only [pow_one] using aC))).map δ)
  have avoid : ∀ t ∈ P.primeCompl, ¬q ∣ t :=
    fun _ mem dvd => mem (Ideal.mem_span_singleton.mpr dvd)
  have torsionFree : Module.IsTorsionFree S K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun u v eq =>
      IsFractionRing.injective S E ((algebraMap E K).injective (by simpa only [mapSK] using eq))
  have localDiv := @planeCoverLineDivisibilities Binary S K _ _ _ _ _ _ algebraRS algebraSK _
    towerRSK torsionFree P.primeCompl _ (δ A) (δ B) (δ C₀) (C (D.θ i)) q aLive qPrime avoid
    primitiveδ D.n _ outside integral shift rootδ
  have traceHom : (B+2*C (D.θ i)*A).IsHomogeneous g := by
    simpa only [map_mul,map_ofNat] using hB.add (hA.C_mul (2*D.θ i))
  have normHom : (A*C (D.θ i)^2+B*C (D.θ i)+C₀).IsHomogeneous g := by
    have left := hA.C_mul ((D.θ i)^2)
    have mid := hB.C_mul (D.θ i)
    rw [map_pow,mul_comm ((C (D.θ i))^2) A] at left
    rw [mul_comm (C (D.θ i)) B] at mid
    exact (left.add mid).add hC
  constructor
  · apply contract traceHom
    simpa [δ,map_ofNat] using localDiv.2.1
  · apply contract normHom
    simpa [δ] using localDiv.2.2

/-- The two intersection bounds for the plane double cover. When the
left degree of the paired section is at most seven, the fixed
contribution is positive and increases the mixed lower bound by two. -/
theorem planeDoubleCoverIntersectionBounds {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 2) :
    l+4 ≤ d 1 ∧ 2*l ≤ d 2 ∧ (l ≤ 7 → l+6 ≤ d 1) := by
  obtain ⟨bad,c,finite,formula⟩ := planeDoubleCoverTimeDegreesWithRightBound D full plane mixed endPoint
  obtain ⟨z,hz⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff finite)
  have outside : z ∉ bad := hz.2
  obtain ⟨coord,_,project⟩ := formula z outside
  obtain ⟨mix,right⟩ := project I (by decide : 0 < (2:ℕ)) row
  refine ⟨by omega,right,fun small => ?_⟩
  have positive : 0 < c := by
    by_contra! no
    have zero : c = 0 := by omega
    obtain ⟨M,evals,units,forms,separate,position⟩ := planeDoubleCoverLineForms D full plane I
    obtain ⟨g,A,B,C₀,degree,hA,hB,hC,primitive,live,root⟩ :=
      planeDoubleCoverPrimitiveTimePencil D full mixed endPoint plane I row
    have div (i : Fin 5) := planeCoverTimeTraceNormAtLine D full mixed endPoint plane I M
      evals units separate A B C₀ hA hB hC live root primitive z i ((coord i).trans zero)
    have bound := planeCoverHomogeneousLeadingDegree (planeCoordinateForm M) D.θ D.distinct A B C₀
      primitive (fun i => (forms i).1) (fun i => (forms i).2) separate position (div 0).1 (fun i => (div i).2)
    have upper := hA.totalDegree_le
    omega
  omega

/-- Every retained triple of the actual plane double cover gives a
birational paired section to which the strengthened degree bounds apply. -/
theorem planeDoubleCoverPairedIntersectionBounds {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5) :
    ∃ (l : ℕ) (P : BiPoly 3), 0 < l ∧ birationalSection D I P l 2 ∧
      l+4 ≤ d 1 ∧ 2*l ≤ d 2 ∧ (l ≤ 7 → l+6 ≤ d 1) := by
  obtain ⟨_,l,s,P,hl,hs,eqn⟩ := pairedSectionExists D (Or.inl rfl) full I
  obtain ⟨rfl,bir⟩ := planeDoubleCoverProjection D full mixed endPoint plane I hs eqn
  exact ⟨l,P,hl,⟨eqn,bir⟩,planeDoubleCoverIntersectionBounds D full mixed endPoint plane I eqn⟩

end
end SquareFreeQuintic
