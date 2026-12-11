/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverCoordinateValuation
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeGeneric
import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLinePaired
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexLayers
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeGeneric
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-! A pole over a coordinate line contributes to the fixed cycle. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Submodule IsLocalRing
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem coneLeftGrowthOfTranscendental {E : Type*} [Field E] [Algebra ℂ E]
    (x y : Fin 5 → E) (p q j : Fin 5) (xp : x p = 1) (yq : y q = 1)
    (tr : Transcendental ℂ (x j)) (a b : ℕ) :
    (a:ℝ) ≤ conePieceDimension (RingHom.ker (coneScaleEval x y)) (a,b) := by
  classical
  let U := span ℂ (Set.range x)
  let V := span ℂ (Set.range y)
  let W := span ℂ (biMonomialValues x y a b)
  let _ : Module.Finite ℂ W := Module.Finite.of_fg (fg_span (finiteBiMonomials x y a b))
  have oneU : 1 ∈ U := xp ▸ (subset_span (Set.mem_range_self p) : x p ∈ U)
  have oneV : 1 ∈ V := yq ▸ (subset_span (Set.mem_range_self q) : y q ∈ V)
  have inside (k : Fin (a+1)) : (x j)^k.val ∈ W := by
    have left := Submodule.mul_mem_mul (U.pow_mem_pow (subset_span (Set.mem_range_self j)) k.val)
      (U.pow_mem_pow oneU (a-k.val))
    have both := Submodule.mul_mem_mul left (V.pow_mem_pow oneV b)
    change _ ∈ span ℂ (biMonomialValues x y a b)
    rw [biMonomialSpanPowers]
    simpa only [one_pow,mul_one,←pow_add,Nat.add_sub_of_le (show k.val≤a by omega)] using both
  let columns (k : Fin (a+1)) : W := ⟨(x j)^k.val,inside k⟩
  have ind : LinearIndependent ℂ columns := by
    apply LinearIndependent.of_comp W.subtype
    exact powers_independent tr (a+1)
  have dim : a+1 ≤ Module.finrank ℂ W := by
    simpa only [Fintype.card_fin] using ind.fintype_card_le_finrank
  rw [coneScaleKernelDimension]
  exact_mod_cast (a.le_succ.trans dim : a ≤ biHilbert x y a b)

private theorem coneLinearPrimeMinimalOfLeftGrowth {h : ℕ}
    (J P : Ideal (BiPoly h)) [P.IsPrime] (jp : J ≤ P)
    (jh : J.IsHomogeneous (coneDegreeSpace h)) (ph : P.IsHomogeneous (coneDegreeSpace h))
    {l r : ℕ} (lin : coneLinearHilbert J l r)
    (growth : ∀ a b : ℕ, (a:ℝ) ≤ conePieceDimension P (a,b)) :
    P ∈ J.minimalPrimes ∧ 0 < (coneLinearDegrees P).1 := by
  obtain ⟨M,B,bound⟩ := coneLinearHilbertBound lin
  obtain ⟨Q,qMin,qp⟩ := Ideal.exists_minimalPrimes_le jp
  let _ : Q.IsPrime := qMin.isPrime
  have qh := minimalHomogeneous jh qMin
  have qLinear := conePrimeLinearHilbertOfBound Q qh M B
    (fun n hn => (dimensionAntitone qMin.le (n,n)).trans (bound n hn))
  have equal : Q = P := by
    by_contra neq
    obtain ⟨f,fp,nq⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne qp neq)
    obtain ⟨u,nu⟩ := not_forall.mp (mt (qh.mem_iff _).mpr nq)
    let g := (DirectSum.decompose (coneDegreeSpace h) f u : BiPoly h)
    have cut : Q ⊔ Ideal.span {g} ≤ P := sup_le qp (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (ph u fp)))
    obtain ⟨N,C,eqn⟩ := qLinear
    obtain ⟨k,hk⟩ := exists_nat_gt
      (((coneLinearDegrees Q).1:ℝ)*u.1 + ((coneLinearDegrees Q).2:ℝ)*u.2)
    let n := k+N.natAbs+u.1.natAbs+u.2.natAbs+1
    have hn : N < (n:ℤ) := by dsimp [n]; omega
    have ha : N < (n:ℤ)-u.1 := by dsimp [n]; omega
    have hb : N < (n:ℤ)-u.2 := by dsimp [n]; omega
    have upper := dimensionAntitone cut ((n:ℤ),(n:ℤ))
    rw [conePieceCut Q qMin.isPrime qh (DirectSum.decompose (coneDegreeSpace h) f u).property nu] at upper
    change _ ≤ conePieceDimension Q (n,n)-conePieceDimension Q ((n:ℤ)-u.1,(n:ℤ)-u.2) at upper
    rw [eqn _ _ hn hn, eqn _ _ ha hb] at upper
    push_cast at upper
    have kn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by dsimp [n]; omega)
    nlinarith only [upper,growth n n,hk,kn]
  refine ⟨equal ▸ qMin,?_⟩
  rw [←equal]
  have gq (a b : ℕ) : (a:ℝ) ≤ conePieceDimension Q (a,b) := equal ▸ growth a b
  obtain ⟨N,C,eqn⟩ := qLinear
  by_contra! nonpos
  have zero : (coneLinearDegrees Q).1 = 0 := Nat.eq_zero_of_le_zero nonpos
  let b := N.natAbs+1
  obtain ⟨k,hk⟩ := exists_nat_gt (((coneLinearDegrees Q).2:ℝ)*b+C)
  let a := k+N.natAbs+1
  have ha : N < (a:ℤ) := by dsimp [a]; omega
  have hb : N < (b:ℤ) := by dsimp [b]; omega
  have low := gq a b
  rw [eqn _ _ ha hb,zero] at low
  push_cast at low
  have ka : (k:ℝ) ≤ a := by exact_mod_cast (show k ≤ a by dsimp [a]; omega)
  linarith only [low,hk,ka]

set_option maxHeartbeats 1400000 in
/-- In the original cone, a pole above the generic point of the left
coordinate line yields a positive contribution to that coordinate. -/
theorem planeTimeCoordinateLeftOfPole {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (V : ValuationSubring K) (p i j : Fin 5) (constants : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (left : ∀ k, D.a k/D.a p ∈ V)
    (small : D.a i/D.a p ∈ V.nonunits) (units : ∀ k, k ≠ i → (D.a k/D.a p)⁻¹ ∈ V)
    (vary : ∀ c : ℂ, D.a j/D.a p - algebraMap ℂ K c ∉ V.nonunits)
    (pole : (D.n-algebraMap ℂ K (D.θ i))/(D.a i/D.a p)^2 ∉ V) (z : ℂ) :
    0 < branchTimeCoordinateLeft D z i := by
  classical
  let cV : ℂ →+* V := (algebraMap ℂ K).codRestrict V.toSubring constants
  let _ : Algebra ℂ V := cV.toAlgebra
  let _ : IsScalarTower ℂ V K := IsScalarTower.of_algebraMap_eq' rfl
  let E := ResidueField V
  let _ : Algebra ℂ E := ((residue V).comp cV).toAlgebra
  let _ : IsScalarTower ℂ V E := IsScalarTower.of_algebraMap_eq' rfl
  let av (k : Fin 5) : V := ⟨_,left k⟩
  have smallRight := planeCoverPoleRightRatios D V p i constants small units pole
  have right (k : Fin 5) : D.b k/D.b i ∈ V := by
    by_cases eq : k = i
    · rw [eq, div_self (D.unitCoords i).2]
      exact V.one_mem
    · exact V.nonunits_subset (smallRight k eq)
  let bv (k : Fin 5) : V := ⟨_,right k⟩
  let x (k : Fin 5) : E := residue V (av k)
  let y (k : Fin 5) : E := residue V (bv k)
  have xp : x p = 1 := by
    change residue V (av p) = 1
    rw [show av p = 1 from Subtype.ext (div_self (D.unitCoords p).1)]
    exact map_one _
  have yi : y i = 1 := by
    change residue V (bv i) = 1
    rw [show bv i = 1 from Subtype.ext (div_self (D.unitCoords i).2)]
    exact map_one _
  have xi : x i = 0 := (residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp small)
  have yZero (k : Fin 5) (ne : k ≠ i) : y k = 0 :=
    (residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp (smallRight k ne))
  have tr : Transcendental ℂ (x j) := by
    intro alg
    obtain ⟨c,hc⟩ := complexConstantOfAlgebraic alg
    have hz : residue V (av j - cV c) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hc
    exact vary c (V.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp hz))
  let I := RingHom.ker (coneScaleEval D.a D.b)
  let P := RingHom.ker (coneScaleEval x y)
  let _ : P.IsPrime := RingHom.ker_isPrime _
  have Ip : I ≤ P := by
    apply homogeneousLe (coneScaleKernelHomogeneous D.a D.b)
    intro g a b deg hg
    apply (scaleDegreeMem x y deg).mpr
    have van := coneScaleKernelLePairedEvaluation D p i (IsScalarTower.toAlgHom ℂ V K)
      Subtype.val_injective av bv (fun _ => rfl) (fun _ => rfl) hg
    change aeval (Sum.elim av bv) g = 0 at van
    have reduce := comp_aeval_apply (Sum.elim av bv) (IsScalarTower.toAlgHom ℂ V E) g
    have coords : (fun k => (IsScalarTower.toAlgHom ℂ V E) (Sum.elim av bv k)) = Sum.elim x y := by
      funext k
      cases k <;> rfl
    rw [coords,van,map_zero] at reduce
    exact reduce.symm
  have base : branchTimeBase D ≤ P := by
    refine sup_le Ip (Ideal.span_le.mpr ?_)
    rintro _ ⟨k,rfl⟩
    by_cases eq : k = i
    · subst k
      simp [P,coneScaleEval,productCoordinate,xi]
    · simp [P,coneScaleEval,productCoordinate,yZero k eq]
  have pi : X (.inl i) ∈ P := by simp [P,coneScaleEval,xi]
  let J := branchTimeSectionIdeal D z
  have jp : J ≤ P :=
    sup_le Ip (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (base (timeMemberOfBase D full.2.2.2 z))))
  have jh : J.IsHomogeneous (coneDegreeSpace 5) :=
    (coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _ (by
      rintro _ ⟨rfl⟩
      exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))
  have lin := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 _
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  obtain ⟨minimal,degree⟩ := coneLinearPrimeMinimalOfLeftGrowth J P jp jh
    (coneScaleKernelHomogeneous x y) lin (coneLeftGrowthOfTranscendental x y p i j xp yi tr)
  let s : PrimeSpectrum (BiPoly 5) := ⟨P,inferInstance⟩
  have sp : s ∈ coneMinimalComponents J := by simpa [coneMinimalComponents] using minimal
  have hs : s ∈ (coneMinimalComponents J).filter (fun t => X (.inl i) ∈ t.asIdeal) :=
    mem_filter.mpr ⟨sp,pi⟩
  obtain ⟨L,_,_,localEq⟩ := coneMinimalPrimeFactors J jh
  have localPos : 0 < (coneLocalQuotientLength J s).toNat := by
    have nonzero := localPositive s jp
    rw [localEq s minimal] at nonzero ⊢
    exact_mod_cast nonzero
  exact (Nat.mul_pos localPos degree).trans_le
    (single_le_sum (f := fun t => (coneLocalQuotientLength J t).toNat*(coneLinearDegrees t.asIdeal).1)
      (fun _ _ => Nat.zero_le _) hs)

end
end SquareFreeQuintic
