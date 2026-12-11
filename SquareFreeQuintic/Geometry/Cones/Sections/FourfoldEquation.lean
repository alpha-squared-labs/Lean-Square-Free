/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.AmbientBranch
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ProjectionDegrees

/-! The additional equation on the original four-dimensional branch. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section

/-- Time and the scaled left coordinates generate the one-scale function
field. A coordinate transcendence basis of size five yields one principal
relation among the six coordinates. -/
theorem fourfoldAffineEquation {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 4) :
    let z : Fin 6 → K[X] := Fin.cases (C D.n) (fun i : Fin 5 => C (D.a i)*X)
    ∃ Q : MvPolynomial (Fin 6) ℂ, Q ≠ 0 ∧ ∀ H, MvPolynomial.aeval z H = 0 ↔ Q ∣ H := by
  classical
  intro z
  let F := RatFunc K
  let c := IsScalarTower.toAlgHom ℂ K F
  let k := IsScalarTower.toAlgHom ℂ K[X] F
  let x : Fin 6 → F := Fin.cases (c D.n) (fun i : Fin 5 => c (D.a i)*RatFunc.X)
  let E := IntermediateField.adjoin ℂ (Set.range x)
  have values (i : Fin 6) : k (z i) = x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change algebraMap K[X] F (C D.n) = c D.n
      rw [RatFunc.algebraMap_C]
      rfl
    · change algebraMap K[X] F (C (D.a j)*X) = c (D.a j)*RatFunc.X
      rw [map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      rfl
  have mem (i) : x i ∈ E := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have scale : (RatFunc.X : F) ∈ E := by
    have h := mem ((0 : Fin 5).succ)
    change c (D.a 0)*RatFunc.X ∈ E at h
    simpa only [D.normalized.1,map_one,one_mul] using h
  have left (i : Fin 5) : c (D.a i) ∈ E := by
    have h := E.div_mem (mem i.succ) scale
    change c (D.a i)*RatFunc.X/RatFunc.X ∈ E at h
    rwa [mul_div_cancel_right₀ _ (RatFunc.X_ne_zero (K := K))] at h
  have time : c D.n ∈ E := mem 0
  have incl : IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range D.b) ≤ E.comap c := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact left i
    · change c (D.b i) ∈ E
      have right : D.b i = (D.n-algebraMap ℂ K (D.θ i))/((D.n-algebraMap ℂ K (D.θ 0))*D.a i^2) :=
        (branchCofactorFromTime D).2 i
      rw [right,map_div₀,map_mul,map_pow,map_sub,map_sub,c.commutes,c.commutes]
      exact E.div_mem (E.sub_mem time (E.algebraMap_mem _))
        (E.mul_mem (E.sub_mem time (E.algebraMap_mem _)) (E.pow_mem (left i) 2))
  have gen : E = ⊤ := by
    let L : IntermediateField K F := { E.toSubfield with
      algebraMap_mem' := fun g => incl (D.generated ▸ Set.mem_univ g) }
    have contains : IntermediateField.adjoin K {RatFunc.X} ≤ L :=
      IntermediateField.adjoin_simple_le_iff.mpr scale
    rw [RatFunc.adjoin_X] at contains
    exact top_unique fun h hh => contains hh
  have : Algebra.IsAlgebraic K[X] F := IsLocalization.isAlgebraic F (nonZeroDivisors K[X])
  have rankPoly : Algebra.trdeg ℂ K[X] = (5:ℕ) := by
    rw [← trdeg_add_eq ℂ K (A := K[X]),dim,Polynomial.trdeg_of_isDomain]
    norm_num
  have rank : Algebra.trdeg ℂ F = (5:ℕ) := by
    rw [← trdeg_add_eq ℂ K[X] (A := F),trdeg_eq_zero (R := K[X]),add_zero,rankPoly]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) F := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    change Algebra.IsAlgebraic E F
    rw [gen]
    exact ⟨fun g => isAlgebraic_algebraMap (R := (⊤ : IntermediateField ℂ F)) ⟨g,trivial⟩⟩
  obtain ⟨U,subset,basis⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (A := F) (Set.range x)
  let : Fintype U := ((Set.finite_range x).subset subset).fintype
  have rankU := basis.cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype,rank] at rankU
  have cardU : Fintype.card U = 5 := by exact_mod_cast rankU
  let e : Fin 5 ≃ U := (Fintype.equivFinOfCardEq cardU).symm
  choose j hj using fun i : Fin 5 => subset (e i).property
  have independent : AlgebraicIndependent ℂ (z ∘ j) := by
    apply AlgebraicIndependent.of_comp k
    have coordinate : k ∘ (z ∘ j) = fun i => (e i : F) := funext fun i => (values (j i)).trans (hj i)
    rw [coordinate]
    exact basis.1.comp e e.injective
  have ji : Function.Injective j := fun _ _ h => independent.injective (congrArg z h)
  have missing : ∃ i, i ∉ Set.range j := by
    by_contra! all
    have hc := Fintype.card_le_of_surjective j (show Function.Surjective j from all)
    norm_num at hc
  obtain ⟨i,hi⟩ := missing
  let reindex : Fin 6 ≃ Fin 6 :=
    Equiv.ofBijective (Fin.cons i j) ⟨Fin.cons_injective_of_injective hi ji,
      Finite.surjective_of_injective (Fin.cons_injective_of_injective hi ji)⟩
  have dependent := OAI.QuarticPowerFree.finite_basis_extra_dependent (h := 4) (z i) (z ∘ j) rankPoly
  obtain ⟨q,ir,_,kernel⟩ := OAI.QuarticPowerFree.exists_principal_relation_of_dependent _ _ independent dependent
  let y : Fin 6 → K[X] := Fin.cases (z i) (z ∘ j)
  have rel (a : Fin 6) : z (reindex a) = y a := by
    cases a using Fin.cases <;> rfl
  exact ⟨MvPolynomial.renameEquiv ℂ reindex q,(map_ne_zero_iff _ (MvPolynomial.renameEquiv ℂ reindex).injective).mpr ir.ne_zero,
    OAI.QuarticPowerFree.principal_evaluation_kernel_reindex reindex _ _ rel q kernel⟩

/-- A nonzero principal relation on the fourfold descends to a genuine
bihomogeneous equation of the full two-scale image. -/
theorem fourfoldSectionEquation {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 4) :
    ∃ l s : ℕ, ∃ P : BiPoly 5, 0 < l+s ∧ sectionEquation D (Function.Embedding.refl _) P l s := by
  classical
  let ι := Function.Embedding.refl (Fin 5)
  let m := D.n-algebraMap ℂ K (D.θ 0)
  have diff : (1:Fin 5) ≠ 0 := by decide
  have distinct : D.θ (ι 1) ≠ D.θ (ι 0) := D.distinct.ne (ι.injective.ne diff)
  obtain ⟨Q,qn,ker⟩ := fourfoldAffineEquation D dim
  obtain ⟨z,zn,openGen⟩ := pairedOpenChartEquation D.θ ι 0 1 distinct (D.a ∘ ι) (D.b ∘ ι)
    D.n m (fun i => (D.unitCoords _).1) (branchCofactorFromTime D).1 (fun i => D.incidence (ι i)) Q qn ker
  let I := ambientIdeal D.θ ι
  let q := Ideal.Quotient.mk I
  let S := coneChartSet D.θ ι 0 1
  let L := coneChartRing D.θ ι 0 1
  let loc := algebraMap (BiPoly 5 ⧸ I) L
  obtain ⟨F,s,hF⟩ := IsLocalization.exists_mk'_eq S z
  have fac : z*loc s = loc F := hF ▸ IsLocalization.mk'_spec L F s
  have unit : IsUnit (loc s) := IsLocalization.map_units L s
  have Fn : F ≠ 0 := by
    rintro rfl
    exact zn (unit.mul_left_eq_zero.mp (fac.trans (map_zero _)))
  obtain ⟨_,_,g,gn,_,_,contract⟩ := ambientSaturatedFactor (by decide : 5 ∈ ([3,4,5] : List ℕ))
    D.θ ι D.distinct 0 1 diff F Fn
  have preimage : Ideal.comap loc (Ideal.span {z}) = Ideal.span {g} := by
    change Ideal.comap loc ((Ideal.span {F}).map loc) = Ideal.span {g} at contract
    rwa [Ideal.map_span,Set.image_singleton,← fac,Ideal.span_singleton_mul_right_unit (α := L) unit z] at contract
  have gen (p : BiPoly 5) : coneScaleEval (D.a ∘ ι) (D.b ∘ ι) p = 0 ↔ g ∣ q p := by
    rw [openGen]
    change z ∣ loc (q p) ↔ g ∣ q p
    rw [← Ideal.mem_span_singleton (x := loc (q p)),← Ideal.mem_span_singleton (x := q p)]
    change q p ∈ (Ideal.span {z}).comap loc ↔ q p ∈ Ideal.span {g}
    rw [preimage]
  have prime : I.IsPrime := by
    rw [show I = _ from ambientIdeal_pivots D.θ ι 0 1 distinct]
    apply partialIncidencePrime <;> simp
  obtain ⟨l,s,P,hp,pg⟩ := conePrincipalRepresentative (D.a ∘ ι) (D.b ∘ ι) I prime
    (ambientScaleKernel D.θ ι) g gn gen
  have equality : imageIdeal D ι = I ⊔ Ideal.span {P} := by
    have pre := Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective (Ideal.span {P})
    have bot : Ideal.comap q ⊥ = I := (RingHom.ker_eq_comap_bot q).symm.trans Ideal.mk_ker
    rw [Ideal.map_span,Set.image_singleton,bot,sup_comm,show q P = g from pg] at pre
    rw [← pre]
    exact Ideal.ext fun p => (gen p).trans Ideal.mem_span_singleton.symm
  refine ⟨l,s,P,?_,hp,fun mem => gn (pg.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr mem)),equality⟩
  by_contra! zero
  have l0 : l = 0 := by omega
  have s0 : s = 0 := by omega
  have support (d : (Fin 5 ⊕ Fin 5) →₀ ℕ) (hd : d ∈ P.support) : d = 0 := by
    obtain ⟨a,b⟩ := hp d hd
    ext j
    cases j with
    | inl j =>
      exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (a.trans l0))
    | inr j =>
      exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (b.trans s0))
  have cons : P = MvPolynomial.C (P.coeff 0) := by
    simpa only [MvPolynomial.monomial_zero'] using MvPolynomial.eq_monomial_of_support_subset_singleton support
  have van := (gen P).mpr (by rw [pg])
  rw [cons] at van
  have coeff : P.coeff 0 = 0 := by
    simpa only [coneScaleEval,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_eq_zero] using van
  exact gn (by rw [← pg,cons,coeff,map_zero,map_zero])

end
end SquareFreeQuintic
