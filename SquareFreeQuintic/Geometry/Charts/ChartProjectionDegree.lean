/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIntegralBranchCut
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! The coordinate projection of a parent on the original affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Module Filter OAI.QuarticPowerFree
open scoped IntermediateField.algebraAdjoinAdjoin fwdDiff
noncomputable section

variable {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) [I.IsPrime]
variable (v : Fin m → Fin n)

/-- The closure of the image on the chosen affine coordinates. -/
def chartProjectionIdeal : Ideal (MvPolynomial (Fin m) ℂ) :=
  I.comap (rename v).toRingHom

instance chartProjectionIdealPrime : (chartProjectionIdeal I v).IsPrime :=
  Ideal.IsPrime.comap (rename v).toRingHom

/-- The ideal used for projecting the integral rows is the kernel at the
same projected generic point. -/
theorem chartProjectionKernel :
    chartProjectionIdeal I v = RingHom.ker (aeval (genericPoint I ∘ v)).toRingHom := by
  ext P
  change rename v P ∈ I ↔ aeval (genericPoint I ∘ v) P = 0
  rw [← aeval_rename]
  exact (aeval_genericPoint_eq_zero_iff I _).symm

/-- Its affine dimension is the dimension of the field of projected ratios. -/
theorem chartProjectionDimension :
    (affineDimension (chartProjectionIdeal I v) : Cardinal) =
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range (genericPoint I ∘ v))) := by
  let y := genericPoint I ∘ v
  let f := aeval (R := ℂ) y
  let A := Algebra.adjoin ℂ (Set.range y)
  let E := IntermediateField.adjoin ℂ (Set.range y)
  have range : f.range = A := aeval_range y
  let J := chartProjectionIdeal I v
  have ker : ∀ P, P ∈ J ↔ f P = 0 := fun P => by
    change P ∈ chartProjectionIdeal I v ↔ aeval (genericPoint I ∘ v) P = 0
    rw [chartProjectionKernel]
    rfl
  let g : (MvPolynomial (Fin m) ℂ ⧸ J) →ₐ[ℂ] f.range :=
    Ideal.Quotient.liftₐ J f.rangeRestrict (fun P hp => Subtype.ext ((ker P).mp hp))
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ker P).mpr (congrArg Subtype.val hz))
  have surj : Function.Surjective g := by
    intro a
    obtain ⟨P,rfl⟩ := f.rangeRestrict_surjective a
    exact ⟨Ideal.Quotient.mk J P,rfl⟩
  have eq := le_antisymm (trdeg_le_of_injective g inj) (trdeg_le_of_surjective g surj)
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ A).injective
  have fieldRank : Algebra.trdeg ℂ E = Algebra.trdeg ℂ A := by
    rw [← trdeg_add_eq ℂ A (A := E), trdeg_eq_zero (R := A), add_zero]
  rw [fieldRank, ← range, ← eq]
  exact hilbert_natDegree_eq_trdeg _ _ (coordinateHilbert_eventually _)

/-- An integer-valued affine Hilbert polynomial has integral normalized
leading coefficient, including in dimension zero. -/
theorem affineDegreeNat {p : ℕ} (J : Ideal (MvPolynomial (Fin p) ℂ)) [J.IsPrime] :
    ∃ e : ℕ, 0 < e ∧ affineDegree J = (e : ℚ) := by
  let H := coordinateHilbert J
  let k := affineDimension J
  let h (d : ℕ) : ℕ := finrank ℂ ((totalSpace d).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap)
  obtain ⟨N, large⟩ := eventually_atTop.mp (coordinateHilbert_eventually J)
  let z : ℤ := ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ)^(k-j) * k.choose j) * (h (N+j) : ℤ)
  have diff := congrFun H.fwdDiff_iter_degree_eq_factorial (N : ℚ)
  change Nat.iterate (fwdDiff (1:ℚ)) k H.eval (N : ℚ) = H.leadingCoeff • (k.factorial : ℚ) at diff
  rw [fwdDiff_iter_eq_sum_shift] at diff
  have evaluations (j : ℕ) : H.eval ((N:ℚ) + j • (1:ℚ)) = (h (N+j) : ℚ) := by
    simpa only [Nat.smul_one_eq_cast, Nat.cast_add] using (large (N+j) (Nat.le_add_right _ _)).symm
  have integral : (z : ℚ) = H.leadingCoeff * (k.factorial : ℚ) := by
    simp_rw [evaluations, zsmul_eq_mul, smul_eq_mul] at diff
    rw [← diff]
    dsimp only [z]
    push_cast; rfl
  have result : (z : ℚ) = affineDegree J := by
    change (z : ℚ) = (k.factorial : ℚ) * H.coeff k
    rw [integral,show H.coeff k = H.leadingCoeff from H.coeff_natDegree,mul_comm]
  have lower : (1 : ℚ) ≤ z := result.symm ▸ one_le_affineDegree J Ideal.IsPrime.ne_top'
  have positive : (1 : ℤ) ≤ z := by exact_mod_cast lower
  have e : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  refine ⟨z.toNat, ?_, ?_⟩
  · omega
  · exact result.symm.trans (by exact_mod_cast e.symm)

set_option maxHeartbeats 700000 in
private theorem coefficientPowers {E F : Type*} [Field E] [Field F]
    [Algebra ℂ E] [Algebra ℂ F] [Algebra E F] [IsScalarTower ℂ E F]
    (B : Submodule ℂ E) [Module.Finite ℂ B] (W : Submodule ℂ F) [Module.Finite ℂ W]
    (x : F) (tx : Transcendental E x) (N : ℕ)
    (contains : ∀ b ∈ B, ∀ i ≤ N, b • x^i ∈ W) :
    finrank ℂ B * (N+1) ≤ finrank ℂ W := by
  let basis := Module.finBasis ℂ B
  have b := basis.linearIndependent.map' B.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have powers : LinearIndependent E (fun i : Fin (N+1) => x^i.val) := by
    have all := (Polynomial.basisMonomials E).linearIndependent.map' (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp tx))
    simpa only [Function.comp_def, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow,
      AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X] using
        all.comp (fun i : Fin (N+1) => i.val) Fin.val_injective
  let columns (i : Fin (finrank ℂ B) × Fin (N+1)) : W :=
    ⟨(basis i.1 : E) • x^i.2.val, contains _ (basis i.1).property _ (Nat.le_of_lt_succ i.2.isLt)⟩
  have ind : LinearIndependent ℂ columns := LinearIndependent.of_comp W.subtype (linearIndependent_smul b powers)
  simpa only [Fintype.card_prod, Fintype.card_fin] using ind.fintype_card_le_finrank

set_option maxHeartbeats 1600000 in
private theorem projectionSectionProduct (t : Fin n) (N : ℕ)
    (trans : Transcendental (IntermediateField.adjoin ℂ (Set.range (genericPoint I ∘ v))) (genericPoint I t)) :
    finrank ℂ ((totalSpace N).map (Ideal.Quotient.mkₐ ℂ (chartProjectionIdeal I v)).toLinearMap) * (N+1) ≤
      finrank ℂ ((totalSpace (N+N)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) := by
  classical
  let F := FractionRing (MvPolynomial (Fin n) ℂ ⧸ I)
  let E := IntermediateField.adjoin ℂ (Set.range (genericPoint I ∘ v))
  let y (i : Fin m) : E := ⟨genericPoint I (v i), IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  let f := aeval (R := ℂ) y
  have fval : E.val.comp f = aeval (genericPoint I ∘ v) := by ext i; simp [f,y]
  let J := chartProjectionIdeal I v
  have ker : RingHom.ker f.toRingHom = J := by
    change _ = chartProjectionIdeal I v
    rw [chartProjectionKernel I v, ← fval]
    exact (RingHom.ker_comp_of_injective f.toRingHom E.val.injective).symm
  let g : (MvPolynomial (Fin m) ℂ ⧸ J) →ₐ[ℂ] E :=
    Ideal.Quotient.liftₐ J f (fun P hp => show P ∈ RingHom.ker f.toRingHom from ker.symm ▸ hp)
  have ginj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker ▸ (show P ∈ RingHom.ker f.toRingHom from hz))
  let S := (totalSpace N).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  let B := S.map g.toLinearMap
  let Q := (totalSpace (N+N)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  let j := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ I) F
  let W := Q.map j.toLinearMap
  let _ := totalSpace_finite (K := ℂ) (n := m) N
  let _ := totalSpace_finite (K := ℂ) (n := n) (N+N)
  let _ : Module.Finite ℂ S := Module.Finite.map _ _
  let _ : Module.Finite ℂ B := Module.Finite.map _ _
  let _ : Module.Finite ℂ Q := Module.Finite.map _ _
  let _ : Module.Finite ℂ W := Module.Finite.map _ _
  have left := (Submodule.equivMapOfInjective g.toLinearMap ginj S).finrank_eq
  have right := (Submodule.equivMapOfInjective j.toLinearMap (IsFractionRing.injective _ _) Q).finrank_eq
  change finrank ℂ S * (N+1) ≤ finrank ℂ Q
  rw [left,right]
  apply coefficientPowers B W (genericPoint I t) trans N
  rintro b ⟨s,⟨P,hP,rfl⟩,rfl⟩ i hi
  have val : (f P : F) = aeval (genericPoint I) (rename v P) :=
    (DFunLike.congr_fun fval P).trans (aeval_rename v (genericPoint I) P).symm
  let R : MvPolynomial (Fin n) ℂ := rename v P * X t ^ i
  have deg : R.totalDegree ≤ N+N :=
    (totalDegree_mul ..).trans (add_le_add ((totalDegree_rename_le v P).trans (mem_totalSpace.mp hP))
      ((totalDegree_pow ..).trans (by simpa using hi)))
  refine ⟨(Ideal.Quotient.mkₐ ℂ I) R, ⟨R,mem_totalSpace.mpr deg,rfl⟩,?_⟩
  change (j.comp (Ideal.Quotient.mkₐ ℂ I)) R = (f P : F)*genericPoint I t^i
  rw [← aeval_genericPoint, val]
  simp only [R,map_mul,map_pow,aeval_X]

/-- In relative dimension one the affine degree of a projected base is
controlled by the parent degree. This holds before the rows and primes
are selected. -/
theorem chartProjectionDegreeBound (k : ℕ) (base : affineDimension (chartProjectionIdeal I v) = k)
    (parent : affineDimension I = k + 1)
    (gen : IntermediateField.adjoin ℂ (Set.range (genericPoint I)) = ⊤) :
    ((k+1:ℕ):ℚ) * affineDegree (chartProjectionIdeal I v) ≤ (2:ℚ)^(k+1) * affineDegree I := by
  let E := IntermediateField.adjoin ℂ (Set.range (genericPoint I ∘ v))
  have existsT : ∃ t : Fin n, Transcendental E (genericPoint I t) := by
    by_contra! all
    let F := FractionRing (MvPolynomial (Fin n) ℂ ⧸ I)
    let S := (algebraicClosure E F).restrictScalars ℂ
    have incl : IntermediateField.adjoin ℂ (Set.range (genericPoint I)) ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_algebraicClosure_iff.mpr (Classical.not_not.mp (all i))
    have alg : Algebra.IsAlgebraic E F := ⟨fun x =>
      mem_algebraicClosure_iff.mp (incl (gen ▸ (show x ∈ (⊤ : IntermediateField ℂ F) from trivial)))⟩
    have : FaithfulSMul ℂ E := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ E).injective
    have : FaithfulSMul E F := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap E F).injective
    have fieldRank := (chartProjectionDimension I v).symm
    have pRank : Algebra.trdeg ℂ F = (affineDimension I : Cardinal) := by
      have alg' : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ ⧸ I) F :=
        IsLocalization.isAlgebraic F (nonZeroDivisors _)
      rw [← trdeg_add_eq ℂ (MvPolynomial (Fin n) ℂ ⧸ I) (A := F), trdeg_eq_zero_iff.mpr alg', add_zero]
      exact (hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)).symm
    have eq := trdeg_add_eq ℂ E (A := F)
    rw [trdeg_eq_zero_iff.mpr alg, add_zero, fieldRank, pRank, parent, base] at eq
    exact Nat.succ_ne_self k (Nat.cast_injective (R := Cardinal) eq.symm)
  obtain ⟨t,trans⟩ := existsT
  let J := chartProjectionIdeal I v
  let P : Polynomial ℚ := coordinateHilbert J * (Polynomial.X+Polynomial.C 1)
  let Q := (coordinateHilbert I).comp (Polynomial.C (2:ℚ) * Polynomial.X)
  have nz : coordinateHilbert J ≠ 0 := by
    intro h
    have hn := one_le_affineDegree J Ideal.IsPrime.ne_top'
    norm_num [affineDegree,h] at hn
  have dp : P.natDegree = k+1 := by
    have nX : (Polynomial.X + Polynomial.C (1:ℚ)) ≠ 0 := by
      intro eq
      have eq' := congrArg Polynomial.natDegree eq
      simp at eq'
    dsimp [P]
    rw [Polynomial.natDegree_mul nz nX, Polynomial.natDegree_X_add_C]
    exact congrArg (· + 1) base
  have dq : Q.natDegree = k+1 := by
    dsimp [Q]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by norm_num), mul_one]
    exact parent
  have later : Tendsto (fun N : ℕ => N+N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_right N N) tendsto_id
  have vals : ∀ᶠ N : ℕ in atTop, P.eval (N:ℚ) ≤ Q.eval (N:ℚ) := by
    filter_upwards [coordinateHilbert_eventually J,later.eventually (coordinateHilbert_eventually I)] with N hJ hI
    have bound : (finrank ℂ ((totalSpace N).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap) : ℚ) * (N+1) ≤
        (finrank ℂ ((totalSpace (N+N)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) : ℚ) := by
      exact_mod_cast projectionSectionProduct I v t N trans
    rw [hJ,show (finrank ℂ ((totalSpace (N+N)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) : ℚ) =
      (coordinateHilbert I).eval ((N+N:ℕ):ℚ) from hI,Nat.cast_add,← two_mul] at bound
    simpa only [P,Q,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_comp,Polynomial.eval_C] using bound
  have cmp := coeff_le_of_eventually_nat_eval_le P Q (k+1) dp.le dq.le vals
  have coeffP : P.coeff (k+1) = (coordinateHilbert J).coeff k := by
    rw [← dp, Polynomial.coeff_natDegree]
    dsimp [P]
    rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X_add_C,mul_one,← Polynomial.coeff_natDegree]
    exact congrArg (coordinateHilbert J).coeff base
  rw [coeffP] at cmp
  dsimp only [Q] at cmp
  rw [Polynomial.comp_C_mul_X_coeff] at cmp
  have comparison := mul_le_mul_of_nonneg_left cmp (show (0:ℚ) ≤ (k+1).factorial by positivity)
  rw [affineDegree,affineDegree,base,parent,Nat.factorial_succ]
  rw [Nat.factorial_succ] at comparison
  push_cast at comparison ⊢
  convert comparison using 1 <;> ring

end
end SquareFreeQuintic
