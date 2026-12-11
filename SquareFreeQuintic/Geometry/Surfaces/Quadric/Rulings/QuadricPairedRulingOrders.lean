/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingPairedChart
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricLocalPencilOrder
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCoordinateLayers
import Mathlib.Tactic

/-! Compare the primitive affine pencil to the original time section on a ruling line. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial IsDiscreteValuationRing IsLocalRing
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

def quadricPairedRulingEvaluation {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {p : Fin 2 → K} {varied fixed : Fin 2} {a : ℂ} {i : Fin 5}
    (T : QuadricPairedRulingChart D p varied fixed a i) : BiPoly 5 →ₐ[ℂ] T.localRing.R :=
  aeval (Sum.elim T.left T.right)

def quadricPairedTimeOrder {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [IsDiscreteValuationRing R] (θ : Fin 5 → ℂ) (f : BiPoly 5 →ₐ[ℂ] R) : ℕ :=
  (min (addVal R (f (branchTimePencil θ).1)) (addVal R (f (branchTimePencil θ).2))).toNat

def quadricPairedRulingTimeOrder {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {p : Fin 2 → K} {varied fixed : Fin 2} {a : ℂ} {i : Fin 5}
    (T : QuadricPairedRulingChart D p varied fixed a i) : ℕ :=
  quadricPairedTimeOrder D.θ (quadricPairedRulingEvaluation T)

private theorem pairedTimePencilValues {R : Type*} [CommRing R] [Algebra ℂ R]
    (θ : Fin 5 → ℂ) (different : θ 1 ≠ θ 0) (x y : Fin 5 → R) (N L : R)
    (root : ∀ i, N-algebraMap ℂ R (θ i)*L = x i^2*y i) :
    let f : BiPoly 5 →ₐ[ℂ] R := aeval (Sum.elim x y)
    f (branchTimePencil θ).1 = N ∧ f (branchTimePencil θ).2 = L := by
  intro f
  let c := algebraMap ℂ R
  let δ := θ 1-θ 0
  have invert : c δ⁻¹*c δ=1 := by rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr different),map_one]
  have difference : c δ*L = x 0^2*y 0-x 1^2*y 1 := by
    rw [← root,← root,show c δ = c (θ 1)-c (θ 0) from map_sub c _ _]
    ring
  have evalProduct (i : Fin 5) : f (productCoordinate i) = x i^2*y i := by
    simp [f,productCoordinate]
  have valueL : f (branchTimePencil θ).2 = L := by
    change f (C δ⁻¹*(productCoordinate 0 - productCoordinate 1)) = L
    rw [map_mul,aeval_C,map_sub,evalProduct,evalProduct,← difference,← mul_assoc,invert,one_mul]
  refine ⟨?_,valueL⟩
  change f (productCoordinate 0+C (θ 0)*(branchTimePencil θ).2) = N
  rw [map_add,evalProduct,map_mul,aeval_C,valueL,← root 0,sub_add_cancel]

set_option maxHeartbeats 1200000 in
/-- At the generic point of a reduced coordinate curve, the order removed
from the primitive time pencil is supplied by the original paired section. -/
theorem quadricPairedTimePencilOrder {K R : Type} [Field K] [Algebra ℂ K]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsFractionRing R K] [IsScalarTower ℂ R K] (D : Branch K)
    (time : Transcendental ℂ D.n) (i p q : Fin 5) (x y : Fin 5 → R)
    (left : ∀ j, algebraMap R K (x j) = D.a j/D.a p)
    (right : ∀ j, algebraMap R K (y j) = D.b j/D.b q)
    (uniformizer : Irreducible (x i)) (off : ∀ j, j ≠ i → IsUnit (x j)) (pivot : y q = 1)
    (N L : R) (primitive : IsUnit N ∨ IsUnit L) (ratio : algebraMap R K N = D.n*algebraMap R K L) :
    let e : BiPoly 5 →ₐ[ℂ] R := aeval (Sum.elim x y)
    let c := quadricPairedTimeOrder D.θ e
    c ≤ 2 ∧ (x i)^(2-c) ∣ N-algebraMap ℂ R (D.θ i)*L ∧
    ∀ (z : ℂ) (m : ℕ), m ≤ c →
      branchTimeSectionIdeal D z ≤ (Ideal.span {(x i)^m}).comap e.toRingHom := by
  intro e c
  let f : R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ R K
  let v := addVal R
  obtain ⟨N₀,L₀,_,nVal,roots⟩ := cubicCommonPairedPencil D time p q f
    (IsFractionRing.injective R K) x y left right
  have same : N*L₀ = N₀*L := by
    apply (IsFractionRing.injective R K)
    rw [map_mul,map_mul]
    change f N*f L₀ = f N₀*f L
    change f N = D.n*f L at ratio
    rw [ratio,nVal]
    ring
  obtain ⟨n₀,l₀⟩ := pairedTimePencilValues D.θ (D.distinct.ne (by decide)) x y N₀ L₀ roots
  change e (branchTimePencil D.θ).1 = N₀ at n₀
  change e (branchTimePencil D.θ).2 = L₀ at l₀
  have cEq : c = (min (v N₀) (v L₀)).toNat := by
    change (min (v (e (branchTimePencil D.θ).1)) (v (e (branchTimePencil D.θ).2))).toNat = _
    rw [n₀,l₀]
  obtain ⟨small,member⟩ := quadricLocalPencilRootOrder x y (algebraMap ℂ R ∘ D.θ)
    i q uniformizer off pivot N L N₀ L₀ primitive same roots
  change (min (v N₀) (v L₀)).toNat ≤ 2 at small
  change (x i)^(2-(min (v N₀) (v L₀)).toNat) ∣ N - algebraMap ℂ R (D.θ i)*L at member
  rw [← cEq] at small member
  refine ⟨small,member,fun z m hm => ?_⟩
  have sectionValue : e (branchTimeSection D.θ z) = N₀ - algebraMap ℂ R z*L₀ := by
    rw [branchTimeSection,map_sub,map_mul,n₀,l₀,show e (C z) = algebraMap ℂ R z from e.commutes z]
  have minLe : min (v N₀) (v L₀) ≤ v (e (branchTimeSection D.θ z)) := by
    rw [sectionValue,sub_eq_add_neg,← neg_mul]
    apply le_trans _ (addVal_add (a := N₀) (b := (-algebraMap ℂ R z)*L₀))
    rw [addVal_mul]
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (le_add_of_nonneg_left bot_le))
  have inPower : (x i)^m ∣ e (branchTimeSection D.θ z) := by
    apply addVal_le_iff_dvd.mp
    rw [uniformizer.addVal_pow]
    have hcast : (m:ℕ∞) ≤ c := by exact_mod_cast hm
    rw [cEq] at hcast
    exact hcast.trans ((ENat.natCast_toNat_le_self (min (v N₀) (v L₀))).trans minLe)
  let M : Ideal R := Ideal.span {(x i)^m}
  have base := coneScaleKernelLePairedEvaluation D p q f (IsFractionRing.injective R K) x y left right
  change RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {branchTimeSection D.θ z} ≤ M.comap e.toRingHom
  apply sup_le
  · intro P hp
    have dead : e P = 0 := base hp
    change e P ∈ M
    rw [dead]
    exact M.zero_mem
  · apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change e (branchTimeSection D.θ z) ∈ M
    exact Ideal.mem_span_singleton.mpr inPower

set_option maxHeartbeats 1200000 in
/-- The local root order descends from a ruling line's DVR to the original affine polynomial. -/
theorem quadricPairedRulingPencilOrder {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (time : Transcendental ℂ D.n) (p : Fin 2 → K) (varied fixed : Fin 2) (apart : fixed ≠ varied)
    (a : ℂ) (i : Fin 5) (T : QuadricPairedRulingChart D p varied fixed a i)
    (N L : A) (primitive : IsRelPrime N L) (ratio : aeval p N = D.n*aeval p L) :
    let c := quadricPairedRulingTimeOrder T
    c ≤ 2 ∧ (X fixed - C a)^(2-c) ∣ N-C (D.θ i)*L ∧
    ∀ (z : ℂ) (m : ℕ), m ≤ c →
      branchTimeSectionIdeal D z ≤ (Ideal.span {T.left i^m}).comap (quadricPairedRulingEvaluation T).toRingHom := by
  intro c
  let B := T.localRing
  let R := B.R
  let t := B.evaluate
  have uniformizer : Irreducible (T.left i) := T.normal.irreducible_iff.mp B.uniformizer
  have reduced : IsUnit (t N) ∨ IsUnit (t L) := by
    by_contra! bad
    have dvd (P : A) (h : ¬ IsUnit (t P)) : X fixed - C a ∣ P := by
      have mem : t P ∈ IsLocalRing.maximalIdeal R := by
        by_contra hm
        exact h (notMem_maximalIdeal.mp hm)
      exact (quadricPencilRestrictZero varied fixed apart a P).mp ((B.atLine P).mp mem)
    exact B.uniformizer.not_isUnit ((primitive (dvd N bad.1) (dvd L bad.2)).map t)
  have value : algebraMap R K (t N) = D.n*algebraMap R K (t L) :=
    (B.value N).trans (ratio.trans (congrArg (D.n * ·) (B.value L).symm))
  obtain ⟨small,member,contains⟩ := quadricPairedTimePencilOrder D time i T.leftPivot T.rightPivot T.left T.right
    T.leftValue T.rightValue uniformizer T.leftOff T.rightOne (t N) (t L) reduced value
  refine ⟨small,?_,contains⟩
  apply B.descend
  have eval : B.evaluate (N-C (D.θ i)*L) = t N-algebraMap ℂ R (D.θ i)*t L := by
    rw [map_sub,map_mul,show B.evaluate (C (D.θ i)) = algebraMap ℂ R (D.θ i) from B.evaluate.commutes _]
  rw [eval]
  exact (T.normal.pow_pow (n := 2-c)).dvd.trans member

set_option maxHeartbeats 1200000 in
/-- When a coordinate cut contributes zero fixed left degree, the primitive
root member vanishes to order at least two on every such reduced component. -/
theorem quadricZeroFixedRootSquare {K R : Type} [Field K] [Algebra ℂ K]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsFractionRing R K] [IsScalarTower ℂ R K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (i p param : Fin 5)
    (zero : branchTimeCoordinateLeft D z i = 0) (x : Fin 5 → R) (leftOne : x p = 1)
    (left : ∀ j, algebraMap R K (x j) = D.a j/D.a p) (uniformizer : Irreducible (x i))
    (off : ∀ j, j ≠ i → IsUnit (x j)) (transcend : Transcendental ℂ (residue R (x param)))
    (N L : R) (primitive : IsUnit N ∨ IsUnit L) (ratio : algebraMap R K N = D.n*algebraMap R K L) :
    (x i)^2 ∣ N-algebraMap ℂ R (D.θ i)*L := by
  obtain ⟨q,y,rightOne,right⟩ := cubicRightRatiosInDvr D R
  let e : BiPoly 5 →ₐ[ℂ] R := aeval (Sum.elim x y)
  let c := quadricPairedTimeOrder D.θ e
  obtain ⟨_,member,contains⟩ := quadricPairedTimePencilOrder D full.2.2.2 i p q x y
    left right uniformizer off rightOne N L primitive ratio
  have atLeft (j : Fin 5) : e (X (.inl j)) = x j := aeval_X ..
  have atRight : e (X (.inr q)) = 1 := (aeval_X (Sum.elim x y) (.inr q)).trans rightOne
  have residual : Transcendental ℂ (residue R (e (X (.inl param)))) := by
    rw [atLeft]
    exact transcend
  have atCut : branchTimeSectionIdeal D z ≤ (Ideal.span {(e (X (.inl i)))^c}).comap e.toRingHom := by
    rw [atLeft]
    exact contains z c le_rfl
  have nz : e (X (.inl i)) ≠ 0 := (atLeft i).symm ▸ uniformizer.ne_zero
  have nonunit : e (X (.inl i)) ∈ IsLocalRing.maximalIdeal R := by
    rw [atLeft]
    by_contra outside
    exact uniformizer.not_isUnit (notMem_maximalIdeal.mp outside)
  have one : (1 : BiPoly 5) ∈ coneDegreeSpace 5 (0,0) := isWeightedHomogeneous_one ℂ coneBlockWeight
  have bound := quadricTimeCoordinateLayerBound D full mixed z i (fun _ : Unit => R) (fun _ => e)
    (fun _ => p) (fun _ => q) (fun _ => param) (fun _ => (atLeft p).trans leftOne) (fun _ => atRight)
    c 0 (fun _ => 1) (fun _ => one) (fun _ => by rw [map_one]; exact isUnit_one)
    (fun _ => nz) (fun _ => nonunit) (fun _ => residual) (fun _ => atCut)
    (fun a b h => (h (Subsingleton.elim a b)).elim)
  have cZero : c = 0 := Nat.le_zero.mp (by simpa [zero] using bound)
  change (x i)^(2-c) ∣ N-algebraMap ℂ R (D.θ i)*L at member
  simpa only [cZero,Nat.sub_zero] using member

end
end SquareFreeQuintic
