/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry

/-! The full-dimensional generic point of the incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- The time and the left ratios recover all cofactor ratios, also when
one of the two projective projections has lower dimension. -/
theorem branchCofactorFromTime {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K) :
    let m := D.n - algebraMap ℂ K (D.θ 0)
    m ≠ 0 ∧ ∀ i, D.b i = (D.n-algebraMap ℂ K (D.θ i))/(m*D.a i^2) := by
  intro m
  have distinct : D.θ 1 ≠ D.θ 0 := D.distinct.ne (by decide)
  have mn : m ≠ 0 := by
    intro hm
    have row := D.incidence 1
    change m * _ * _ = _ at row
    rw [hm,zero_mul,zero_mul] at row
    exact distinct.symm ((algebraMap ℂ K).injective
      ((sub_eq_zero.mp hm).symm.trans (sub_eq_zero.mp row.symm)))
  refine ⟨mn,fun i => (eq_div_iff (mul_ne_zero mn (pow_ne_zero _ (D.unitCoords i).1))).mpr ?_⟩
  rw [mul_comm]
  exact D.incidence i

/-- A five-dimensional branch has precisely the three ambient incidence
equations. Both projective scales are independent in its evaluation ideal. -/
theorem ambientBranchImageIdeal {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 5) :
    imageIdeal D (Function.Embedding.refl _) = ambientIdeal D.θ (Function.Embedding.refl _) := by
  let m := D.n - algebraMap ℂ K (D.θ 0)
  have distinct : D.θ 1 ≠ D.θ 0 := D.distinct.ne (by decide)
  obtain ⟨mn,right⟩ := branchCofactorFromTime D
  let R := MvPolynomial Bool K
  let F := FractionRing R
  let k := algebraMap R F
  let j := IsScalarTower.toAlgHom ℂ K F
  let c := algebraMap ℂ F
  let L := k (X false)
  let U := k (X true)
  let N := j D.n
  let A (i : Fin 5) := j (D.a i)*L
  let B (i : Fin 5) := j (D.b i)*U
  let T := (j m)⁻¹*L^2*U
  have kn := IsFractionRing.injective R F
  have ln : L ≠ 0 := (map_ne_zero_iff k kn).mpr (X_ne_zero _)
  have un : U ≠ 0 := (map_ne_zero_iff k kn).mpr (X_ne_zero _)
  have jm : j m ≠ 0 := (map_ne_zero_iff j j.injective).mpr mn
  have an (i) : A i ≠ 0 := mul_ne_zero ((map_ne_zero_iff j j.injective).mpr (D.unitCoords i).1) ln
  have tn : T ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero jm) (pow_ne_zero _ ln)) un
  have param (i : Fin 5) : j (D.b i) = (N-c (D.θ i))/(j m*(j (D.a i))^2) := by
    rw [right i,map_div₀,map_mul,map_pow,map_sub]
    rfl
  have eqn (i : Fin 5) : A i^2*B i = (N-c (D.θ i))*T := by
    dsimp only [A,B,T]
    rw [param]
    have ai := (map_ne_zero_iff j j.injective).mpr (D.unitCoords i).1
    field_simp
  let z : Fin 7 → F := Fin.cases T (Fin.cases N A)
  let S := IntermediateField.adjoin ℂ (Set.range z)
  have nS : N ∈ S := IntermediateField.subset_adjoin ℂ _ ⟨(0 : Fin 6).succ,rfl⟩
  have aS (i : Fin 5) : A i ∈ S := IntermediateField.subset_adjoin ℂ _ ⟨i.succ.succ,rfl⟩
  have tS : T ∈ S := IntermediateField.subset_adjoin ℂ _ ⟨0,rfl⟩
  have lS : L ∈ S := by simpa [A,D.normalized.1] using aS 0
  have baseS (i : Fin 5) : j (D.a i) ∈ S := by
    simpa [A,ln] using S.div_mem (aS i) lS
  have mS : j m ∈ S := by
    rw [show j m = N-c (D.θ 0) from by simp only [m,map_sub,j.commutes,N,c]]
    exact S.sub_mem nS (S.algebraMap_mem (D.θ 0))
  have allS (x : K) : j x ∈ S := by
    have incl : IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range D.b) ≤ S.comap j := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact baseS i
      · change j (D.b i) ∈ S
        rw [param]
        exact S.div_mem (S.sub_mem nS (S.algebraMap_mem _)) (S.mul_mem mS (S.pow_mem (baseS i) 2))
    exact incl (D.generated ▸ Set.mem_univ x)
  have uS : U ∈ S := by
    have id : (j m*T)/L^2 = U := by dsimp only [T]; field_simp
    exact id ▸ S.div_mem (S.mul_mem mS tS) (S.pow_mem lS 2)
  have polyS (p : R) : k p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C x => exact allS x
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact S.mul_mem hp (by cases i <;> assumption)
  have gen : S = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R f
    exact S.div_mem (polyS p) (polyS q)
  have rk : Algebra.trdeg ℂ F = 7 := by
    have : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
    have two : Algebra.trdeg K F = 2 := by
      rw [← trdeg_add_eq K R (A := F),trdeg_eq_zero (R := R),add_zero,
        MvPolynomial.trdeg_of_isDomain]
      simp
    rw [← trdeg_add_eq ℂ K (A := F),dim,two]
    norm_num
  have alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) F := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    change Algebra.IsAlgebraic S F
    rw [gen]
    exact ⟨fun f => isAlgebraic_algebraMap (R := (⊤ : IntermediateField ℂ F)) ⟨f,trivial⟩⟩
  have independent : AlgebraicIndependent ℂ z :=
    (alg.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ z (by simp [rk])).1
  have evalInjective : Function.Injective (coneParameterEval c A N T) := by
    let e := MvPolynomial.finSuccEquiv ℂ 6
    have id : (coneParameterEval c A N T).comp e.toRingEquiv.toRingHom = (MvPolynomial.aeval z).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        change coneParameterEval c A N T (MvPolynomial.finSuccEquiv ℂ 6 (C x)) = _
        simp [MvPolynomial.finSuccEquiv_apply,coneParameterEval,c]
      · intro i
        change coneParameterEval c A N T (MvPolynomial.finSuccEquiv ℂ 6 (X i)) = _
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [MvPolynomial.finSuccEquiv_X_zero,coneParameterEval,z]
        · simp [MvPolynomial.finSuccEquiv_X_succ,coneParameterEval,z]
    intro p q hpq
    obtain ⟨p,rfl⟩ := e.surjective p
    obtain ⟨q,rfl⟩ := e.surjective q
    apply congrArg e
    apply independent
    change (MvPolynomial.aeval z).toRingHom p = (MvPolynomial.aeval z).toRingHom q
    rw [← id]
    exact hpq
  let ι := Function.Embedding.refl (Fin 5)
  let I := ambientIdeal D.θ ι
  let f := coneChartMap D.θ ι 0 1
  obtain ⟨n,t,_,row⟩ := coneChartParameters D.θ ι 0 1 distinct
  obtain ⟨v,hv,he⟩ := coneChartEvaluation D.θ ι 0 1 c A B N T distinct an tn eqn n t row
  have inject : ∀ p, v (f p) = 0 → f p = 0 := by
    intro p zero
    obtain ⟨d,H,unit,clear⟩ := coneChartClear D.θ ι 0 1 n t row p
    let e := coneParameterEval (f.comp C) (fun i => f (X (.inl i))) n t
    have van : coneParameterEval c A N T H = 0 := by
      rw [← DFunLike.congr_fun he H]
      change v (e H) = 0
      rw [← clear,map_mul,zero,mul_zero]
    have zeroH : H = 0 := evalInjective (van.trans (map_zero _).symm)
    change e d * f p = e H at clear
    rw [zeroH,map_zero] at clear
    exact unit.mul_right_eq_zero.mp clear
  have ev : k.comp (coneScaleEval D.a D.b) = eval₂Hom c (Sum.elim A B) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply,coneScaleEval,eval₂Hom_C]
      rfl
    · rintro (i|i) <;>
        simp only [RingHom.comp_apply,coneScaleEval,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,map_mul] <;> rfl
  have prime : I.IsPrime := by
    rw [show I = _ from ambientIdeal_pivots D.θ ι 0 1 distinct]
    apply partialIncidencePrime <;> simp
  have locInjective : Function.Injective (algebraMap (BiPoly 5 ⧸ I) (coneChartRing D.θ ι 0 1)) := by
    apply IsLocalization.injective (M := coneChartSet D.θ ι 0 1) (coneChartRing D.θ ι 0 1)
    intro x hx
    have unit := (IsLocalization.map_units (coneChartRing D.θ ι 0 1) ⟨x,hx⟩).map v
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun hz => unit.ne_zero (by simp [hz])
  ext p
  change coneScaleEval D.a D.b p = 0 ↔ p ∈ I
  rw [← map_eq_zero_iff k kn,← RingHom.comp_apply,ev,← hv]
  constructor
  · intro hp
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (locInjective ((inject p hp).trans (map_zero _).symm))
  · intro hp
    change v ((algebraMap _ _) (Ideal.Quotient.mk I p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero,map_zero]

end
end SquareFreeQuintic
