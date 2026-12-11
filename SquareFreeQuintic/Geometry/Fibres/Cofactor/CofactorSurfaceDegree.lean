/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
public import SquareFreeQuintic.Geometry.Fibres.Rulings.RulingHilbert
import Mathlib.Tactic

/-! The degree-sixteen projection in terms of the Hilbert functions
of the branch and of its coordinatewise-squared image. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial TauCeti.AlgebraicGeometry
open scoped Topology Pointwise
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The Segre row over a base curve, with denominator exponent one for
the squared cofactor graph and two for the original left-direction graph. -/
def rulingCoordinateRow {F : Type*} [Field F] [Algebra ℂ F] (θ : Fin 5 → ℂ)
    (v : Fin 5 → Fˣ) (weight : ℕ) (p : Fin 5 × Fin 5) : F[X] :=
  C ((v p.2 : F) / (v p.1:F)^weight) * (X - C (algebraMap ℂ F (θ p.1)))

/-- The determinant of the coefficients of two of the twenty-five ruling
coordinates. It vanishes identically when their left indices agree. -/
theorem rulingCoordinateMinor {F : Type*} [Field F] [Algebra ℂ F] (θ : Fin 5 → ℂ)
    (v : Fin 5 → Fˣ) (weight : ℕ) (p q : Fin 5 × Fin 5) :
    let f := rulingCoordinateRow θ v weight
    (f p).coeff 1 * (f q).coeff 0 - (f q).coeff 1 * (f p).coeff 0 =
      algebraMap ℂ F (θ p.1-θ q.1) * ((v p.2:F)/(v p.1:F)^weight) * ((v q.2:F)/(v q.1:F)^weight) := by
  simp [rulingCoordinateRow,coeff_C_mul,map_sub]
  ring

/-- Local determinant orders for reciprocal coordinates of arbitrary weight.
The common trivialization contributes twice (weight − 1) times the pole divisor. -/
theorem rulingCoordinateMinorOrders {F : Type*} [Field F] [Algebra ℂ F]
    (hF : TauCeti.IsFunctionField ℂ F) (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (v : Fin 5 → Fˣ) (weight : ℕ) (P : TauCeti.Place ℂ F) :
    let f := rulingCoordinateRow θ v weight
    let det (p q : Fin 5 × Fin 5) := (f p).coeff 1*(f q).coeff 0 - (f q).coeff 1*(f p).coeff 0
    let m := sortedCoordinateOrders hF v P
    IsLeast {z : ℤ | ∃ p q : Fin 5 × Fin 5, det p q ≠ 0 ∧ P.ord (det p q) = z}
      (-(weight:ℤ)*((m 0:ℤ) + m 1) + 2*((weight:ℤ)-1)*(coordinatePoleDivisor hF v).coeff P) := by
  classical
  intro f det m
  let Z i := TauCeti.Divisor.principal hF (v i) + coordinatePoleDivisor hF v
  let a i := ((Z i).coeff P).toNat
  let σ := Tuple.sortDesc a
  obtain ⟨raw,oneZero⟩ := coordinateOrdersAtPlace hF v P
  change ∀ i, (a i:ℤ) = P.ord (v i:F) + (coordinatePoleDivisor hF v).coeff P at raw
  change ∃ i, a i = 0 at oneZero
  have ar (p q : Fin 5 × Fin 5) (ne : p.1 ≠ q.1) :
      det p q ≠ 0 ∧ P.ord (det p q) = (a p.2:ℤ) + a q.2 - (weight:ℤ)*((a p.1:ℤ)+a q.1) +
        2*((weight:ℤ)-1)*(coordinatePoleDivisor hF v).coeff P := by
    have nz := (algebraMap ℂ F).injective.ne (sub_ne_zero.mpr (distinct.ne ne))
    rw [map_zero] at nz
    have vp := div_ne_zero (v p.2).ne_zero (pow_ne_zero weight (v p.1).ne_zero)
    have vq := div_ne_zero (v q.2).ne_zero (pow_ne_zero weight (v q.1).ne_zero)
    change _ ≠ 0 ∧ _ = _
    dsimp only [det,f]
    rw [rulingCoordinateMinor]
    refine ⟨mul_ne_zero (mul_ne_zero nz vp) vq,?_⟩
    rw [P.ord_mul (mul_ne_zero nz vp) vq,P.ord_mul nz vp,P.ord_algebraMap,
      P.ord_div (v p.2).ne_zero (pow_ne_zero weight (v p.1).ne_zero),P.ord_div (v q.2).ne_zero (pow_ne_zero weight (v q.1).ne_zero)]
    rw [P.ord_pow,P.ord_pow,raw,raw,raw,raw]
    ring
  constructor
  · obtain ⟨j,hj⟩ := oneZero
    have ⟨nz,order⟩ := ar (σ 0,j) (σ 1,j) (σ.injective.ne (by decide : (0:Fin 5) ≠ 1))
    refine ⟨(σ 0,j),(σ 1,j),nz,?_⟩
    change _ = -(weight:ℤ)*((a (σ 0):ℤ)+a (σ 1)) + _
    simpa only [hj,Nat.cast_zero,zero_add,zero_sub,neg_mul] using order
  · rintro z ⟨p,q,nz,rfl⟩
    have ne : p.1 ≠ q.1 := by
      intro heq
      exact nz (by dsimp only [det,f]; rw [rulingCoordinateMinor,heq,sub_self,map_zero,zero_mul,zero_mul])
    rw [(ar p q ne).2]
    have sorted : Antitone m := Tuple.antitone_sortDesc a
    have val (i) : m (σ.symm i) = a i := by change a (σ (σ.symm i)) = _; simp
    have high (i) := sorted (Fin.zero_le (σ.symm i))
    have low (i) (h : σ.symm i ≠ 0) := sorted (show (1:Fin 5) ≤ σ.symm i by omega)
    have compare : (a p.1:ℤ)+a q.1 ≤ (m 0:ℤ)+m 1 := by
      by_cases h : σ.symm p.1 = 0
      · have hq : σ.symm q.1 ≠ 0 := fun hq => ne (σ.symm.injective (h.trans hq.symm))
        have hp := high p.1; have hq' := low q.1 hq
        rw [val] at hp hq'
        omega
      · have hp := low p.1 h; have hq := high q.1
        rw [val] at hp hq
        omega

    have product := mul_le_mul_of_nonneg_left compare (Nat.cast_nonneg (α := ℤ) weight)
    have left := Nat.cast_nonneg (α := ℤ) (a p.2)
    have right := Nat.cast_nonneg (α := ℤ) (a q.2)
    linarith only [product,left,right]

/-- Linear polynomial on the generic ruling representing the (i,j)-th
Segre coordinate of the squared graph after common rescaling. -/
def cofactorDiagonalRow {F : Type*} [Field F] [Algebra ℂ F] (θ : Fin 5 → ℂ)
    (v : Fin 5 → Fˣ) (p : Fin 5 × Fin 5) : F[X] :=
  C ((v p.2:F)/v p.1) * (X-C (algebraMap ℂ F (θ p.1)))

private theorem rulingRowOne {F : Type*} [Field F] [Algebra ℂ F] (θ : Fin 5 → ℂ)
    (v : Fin 5 → Fˣ) : rulingCoordinateRow θ v 1 = cofactorDiagonalRow θ v := by
  funext p
  simp [rulingCoordinateRow,cofactorDiagonalRow]

/-- The determinant of the coefficients of two of the twenty-five ruling
coordinates. It vanishes identically when their left indices agree. -/
theorem cofactorDiagonalMinor {F : Type*} [Field F] [Algebra ℂ F] (θ : Fin 5 → ℂ)
    (v : Fin 5 → Fˣ) (p q : Fin 5 × Fin 5) :
    let f := cofactorDiagonalRow θ v
    (f p).coeff 1 * (f q).coeff 0 - (f q).coeff 1 * (f p).coeff 0 =
      algebraMap ℂ F (θ p.1-θ q.1) * ((v p.2:F)/v p.1) * ((v q.2:F)/v q.1) := by
  simpa only [cofactorDiagonalRow,rulingCoordinateRow,pow_one] using rulingCoordinateMinor θ v 1 p q

/-- At each place the smallest order of a nonzero two-row determinant
is minus the sum of the two largest normalized coordinate orders. -/
theorem cofactorDiagonalMinorOrders {F : Type*} [Field F] [Algebra ℂ F]
    (hF : TauCeti.IsFunctionField ℂ F) (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (v : Fin 5 → Fˣ) (P : TauCeti.Place ℂ F) :
    let f := cofactorDiagonalRow θ v
    let det (p q : Fin 5 × Fin 5) := (f p).coeff 1*(f q).coeff 0 - (f q).coeff 1*(f p).coeff 0
    let m := sortedCoordinateOrders hF v P
    IsLeast {z : ℤ | ∃ p q : Fin 5 × Fin 5, det p q ≠ 0 ∧ P.ord (det p q) = z}
      (-(m 0:ℤ) - m 1) := by
  simpa only [cofactorDiagonalRow,rulingCoordinateRow,pow_one,Nat.cast_one,one_mul,neg_mul,neg_add_rev,sub_self,mul_zero,zero_mul,add_zero,zero_add,
    sub_eq_add_neg,add_comm] using rulingCoordinateMinorOrders hF θ distinct v 1 P

/-- The common pole bound for the nonzero Plücker coordinates of the
twenty-five linear rows on the cofactor curve. -/
def cofactorMinorDivisor {F : Type*} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F)
    (v : Fin 5 → Fˣ) : TauCeti.Divisor ℂ F :=
  let m := sortedCoordinateOrders hF v
  ∑ P ∈ coordinateZeroSupport hF v, (m P 0 + m P 1) • WeilDivisor.ofPoint P

/-- Coefficients of the two-largest-order divisor for either curve projection. -/
theorem rulingOrderDivisorCoeff {F : Type*} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F)
    (v : Fin 5 → Fˣ) (off : ∀ P ∉ coordinateZeroSupport hF v, ∀ i, sortedCoordinateOrders hF v P i = 0) :
    let m := sortedCoordinateOrders hF v
    ∀ P, (cofactorMinorDivisor hF v).coeff P = ↑(m P 0+m P 1) := by
  classical
  intro m
  let S := coordinateZeroSupport hF v
  intro P
  change (∑ Q ∈ S, (m Q 0+m Q 1) • WeilDivisor.ofPoint Q) P = _
  rw [Finsupp.finsetSum_apply]
  by_cases hP : P ∈ S
  · rw [Finset.sum_eq_single P]
    · simp [show (WeilDivisor.ofPoint P) P = 1 from WeilDivisor.coeff_ofPoint_self P]
    · intro Q _ ne
      simp [show (WeilDivisor.ofPoint Q) P = 0 from WeilDivisor.coeff_ofPoint_of_ne ne.symm]
    · exact fun h => False.elim (h hP)
  · have zero := off P hP
    change ∀ i, m P i = 0 at zero
    rw [zero,zero]
    apply Finset.sum_eq_zero
    intro Q hQ
    have ne : Q ≠ P := fun h => hP (h ▸ hQ)
    simp [show (WeilDivisor.ofPoint Q) P = 0 from WeilDivisor.coeff_ofPoint_of_ne ne.symm]

/-- Over the algebraically closed constant field each place has degree one. -/
theorem rulingOrderDivisorDegree {F : Type*} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F)
    (v : Fin 5 → Fˣ) : TauCeti.Divisor.degree (cofactorMinorDivisor hF v) =
      (∑ P ∈ coordinateZeroSupport hF v, (sortedCoordinateOrders hF v P 0+sortedCoordinateOrders hF v P 1) : ℕ) := by
  simp [cofactorMinorDivisor,map_nsmul,TauCeti.Divisor.degree_ofPoint,
    fun P : TauCeti.Place ℂ F => P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]

/-- The least local order of the nonzero ruling minors defines an effective
divisor whose degree is the sum in the squared diagonal formula. -/
theorem cofactorMinorDivisorDegree (D : Branch K) (e : ℕ) (hb : projectedDegree D.b 1 e) :
    let hF := cofactorCurveFunctionField D hb
    let v := cofactorCurveCoordinate D
    let m := sortedCoordinateOrders hF v
    let Δ := cofactorMinorDivisor hF v
    let f := cofactorDiagonalRow D.θ v
    let det (p q : Fin 5 × Fin 5) := (f p).coeff 1*(f q).coeff 0 - (f q).coeff 1*(f p).coeff 0
    0 ≤ Δ ∧ (∀ P : TauCeti.Place ℂ (blockField D.b),
      IsLeast {z : ℤ | ∃ p q, det p q ≠ 0 ∧ P.ord (det p q) = z} (-Δ.coeff P)) ∧
      TauCeti.Divisor.degree Δ = (∑ P ∈ coordinateZeroSupport hF v, (m P 0 + m P 1) : ℕ) := by
  classical
  intro hF v m Δ f det
  obtain ⟨_,_,_,off,_⟩ := cofactorCurveOrderSum D e hb
  have coeff := rulingOrderDivisorCoeff hF v off
  refine ⟨WeilDivisor.le_iff.mpr (fun P => ?_),fun P => ?_,?_⟩
  · rw [WeilDivisor.coeff_zero,coeff]
    positivity
  · rw [coeff,Nat.cast_add,neg_add_rev]
    convert cofactorDiagonalMinorOrders hF D.θ D.distinct v P using 1
    ring
  · exact rulingOrderDivisorDegree hF v

/-- Nonzero common rescaling and evaluation at a transcendental parameter
identify every diagonal graded piece with products of the ruling rows. -/
theorem rulingPolynomialHilbert {F : Type*} [Field F] [Algebra ℂ F] (θ : Fin 5 → ℂ)
    (v : Fin 5 → Fˣ) (weight : ℕ) (f : F[X] →ₐ[ℂ] K) (inj : Function.Injective f)
    (a' b' : Fin 5 → K) (z : K) (nz : z ≠ 0)
    (left : ∀ i, f (C ((v i:F)^weight)⁻¹ * (X-C (algebraMap ℂ F (θ i)))) = z*a' i)
    (right : ∀ i, f (C (v i:F)) = 1*b' i) (k : ℕ) :
    biHilbert a' b' k k = Module.finrank ℂ ((Submodule.span ℂ (Set.range
      (rulingCoordinateRow θ v weight)))^k : Submodule ℂ F[X]) := by
  let a (i : Fin 5) : F[X] := C ((v i:F)^weight)⁻¹ * (X-C (algebraMap ℂ F (θ i)))
  let b (i : Fin 5) : F[X] := C (v i:F)
  have eqn := biHilbertScaledImage f inj a b a' b' z 1 nz one_ne_zero left right k k
  rw [← eqn,biHilbert,biMonomialSpanPowers,← mul_pow,Submodule.span_mul_span]
  have rows : Set.range a * Set.range b = Set.range (rulingCoordinateRow θ v weight) := by
    have product (i j : Fin 5) : a i*b j = rulingCoordinateRow θ v weight (i,j) := by
      dsimp only [a,b,rulingCoordinateRow]
      rw [div_eq_mul_inv,map_mul]
      ring
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),(product i j).symm⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,product i j⟩
  rw [rows]

/-- On the actual cofactor branch, every diagonal Hilbert value of the
squared graph is the dimension of the corresponding space of products of
the twenty-five linear polynomials over the cofactor function field. -/
theorem cofactorDiagonalPolynomialHilbert (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K) (k : ℕ) :
    let F := blockField D.b
    let W := Submodule.span ℂ (Set.range (cofactorDiagonalRow D.θ (cofactorCurveCoordinate D)))
    biHilbert (fun i => D.a i^2) D.b k k = Module.finrank ℂ (W^k : Submodule ℂ F[X]) := by
  intro F W
  let v := cofactorCurveCoordinate D
  let a (i : Fin 5) : F[X] := C (↑(v i) : F)⁻¹ * (X-C (algebraMap ℂ F (D.θ i)))
  let b (i : Fin 5) : F[X] := C (v i:F)
  let z := D.n - algebraMap ℂ K (D.θ 0)
  let f := (aeval (R := F) D.n).restrictScalars ℂ
  have tr := cofactorParameterTranscendental D dim
  have inj : Function.Injective f := transcendental_iff_injective.mp tr
  have nz : z ≠ 0 := sub_ne_zero.mpr (fun h => tr (h ▸ isAlgebraic_algebraMap (algebraMap ℂ F (D.θ 0))))
  have left (i) : f (a i) = z * D.a i^2 := by
    change aeval D.n (a i) = _
    simp only [a,map_mul,map_sub,aeval_C,aeval_X,map_inv₀]
    change (D.b i)⁻¹ * (D.n-algebraMap ℂ K (D.θ i)) = z*D.a i^2
    apply (mul_right_cancel₀ (D.unitCoords i).2)
    rw [mul_assoc, mul_comm (D.n-_), ← mul_assoc, inv_mul_cancel₀ (D.unitCoords i).2,one_mul]
    exact (D.incidence i).symm
  have right (i) : f (b i) = 1 * D.b i := by
    change aeval D.n (C _ : F[X]) = _
    rw [aeval_C,one_mul]
    rfl
  have eqn := rulingPolynomialHilbert D.θ v 1 f inj (fun i => D.a i^2) D.b z nz
      (fun i => by simpa only [pow_one] using left i) right k
  rw [rulingRowOne] at eqn
  exact eqn

/-- Squaring the left coordinates pulls the left hyperplane back to 2H
and divides the leading Hilbert term by sixteen on the squared graph.
The right coordinates are retained on both sides. -/
theorem cofactorSquaredHilbertRay (D : Branch K) (r : ℕ) (d : ℕ → ℕ) (hm : MixedDegrees D r d)
    (dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K)
    (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun j : ℕ => (r.factorial:ℝ) * biHilbert (fun i => D.a i^2) D.b (A*j) (B*j) / (j:ℝ)^r)
      atTop (𝓝 (mixedVolume r d (2*A) B / 16)) := by
  let F := blockField D.b
  let E := IntermediateField.adjoin F {D.n}
  have eqn := (cofactorFibreProjectionDegree D dim 1 (by decide)).1
  have ind := (cofactorParityIndependent D dim).2
  rw [← eqn] at ind
  let E' := E.restrictScalars ℂ
  have base (i) : D.b i ∈ E' := E.algebraMap_mem (⟨_,IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩⟩ : F)
  have nm : D.n ∈ E' := IntermediateField.mem_adjoin_simple_self F D.n
  have sq (i) : D.a i^2 ∈ E' := by
    rw [branchCofactorSquare]
    exact E'.div_mem (E'.sub_mem nm (E'.algebraMap_mem _))
      (E'.mul_mem (E'.sub_mem nm (E'.algebraMap_mem _)) (base i))
  have bounds := cofactorSquaredHilbertBounds D.a D.b D.normalized.1 E' sq base ind
  have rate (a c : ℕ) : Tendsto (fun j : ℕ => ((a*j+c:ℕ):ℝ)/j) atTop (𝓝 (a:ℝ)) := by
    have inv : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have lim := tendsto_const_nhds (x := (a:ℝ)) |>.add (inv.const_mul (c:ℝ))
    rw [mul_zero,add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    push_cast
    field_simp
  have ray (c : ℕ) : Tendsto (fun j : ℕ => (r.factorial:ℝ) *
      biHilbert D.a D.b (2*(A*j+c)) (B*j) / (j:ℝ)^r / 16) atTop (𝓝 (mixedVolume r d (2*A) B / 16)) := by
    apply Tendsto.div_const
    apply mixedDegreesMovingLimit D hm _ _ (by positivity) (by positivity)
    · simpa only [Nat.mul_add,← Nat.mul_assoc,Nat.cast_mul,Nat.cast_ofNat] using rate (2*A) (2*c)
    · simpa using rate B 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ray 0) (ray 2) ?_ ?_
  · filter_upwards with j
    have le := (Nat.cast_le (α := ℝ)).mpr (bounds (A*j) (B*j)).1
    simp only [Nat.cast_mul,Nat.cast_ofNat] at le
    simp only [Nat.add_zero]
    rw [div_right_comm]
    gcongr
    rw [mul_div_assoc]
    gcongr
    linarith
  · filter_upwards with j
    have le := (Nat.cast_le (α := ℝ)).mpr (bounds (A*j) (B*j)).2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at le
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_div_assoc]
    gcongr
    linarith

/-- The reference group of rows (0,j) recovers every base coordinate on
a primitive hyperplane, for either denominator exponent. -/
theorem rulingCoordinateSectionDegree {F : Type*} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F)
    (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) (v : Fin 5 → Fˣ) (weight : ℕ)
    (norm : (v 0:F) = 1) (genBase : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤)
    (Δ : TauCeti.Divisor ℂ F) (orders : ∀ P : TauCeti.Place ℂ F, IsLeast
      {z : ℤ | ∃ i j,
        let f := rulingCoordinateRow θ v weight
        rulingDet (f i) (f j) ≠ 0 ∧ P.ord (rulingDet (f i) (f j)) = z} (-Δ.coeff P)) :
    let f := rulingCoordinateRow θ v weight
    ∃ w ∈ Submodule.span ℂ (Set.range f), ∃ x : F, w.coeff 1 ≠ 0 ∧ w.eval x = 0 ∧
      (∀ i, rulingDet w (f i) = w.coeff 1 * (f i).eval x) ∧
      (∀ i, rulingDet w (f i) ≠ 0 ∧ rulingDet w (f i) ∈ TauCeti.riemannRochSpace Δ) ∧
      (∀ P : TauCeti.Place ℂ F, ∃ i, P.ord (rulingDet w (f i)) = -Δ.coeff P) ∧
      Tendsto (fun j : ℕ => (Module.finrank ℂ ((Submodule.span ℂ (Set.range
        (fun i => (f i).eval x)))^j : Submodule ℂ F) : ℝ)/j) atTop (𝓝 (TauCeti.Divisor.degree Δ : ℝ)) := by
  intro f
  have small (i) : (f i).natDegree ≤ 1 := by
    dsimp only [f,rulingCoordinateRow]
    compute_degree
  have slope : (f (0,0)).coeff 1 ≠ 0 := by simp [f,rulingCoordinateRow]
  have rank (i : Fin 5 × Fin 5) : ∃ j, rulingDet (f j) (f i) ≠ 0 := by
    obtain ⟨p,ne⟩ := exists_ne i.1
    refine ⟨(p,p),?_⟩
    change (f _).coeff 1 * (f _).coeff 0 - (f _).coeff 1 * (f _).coeff 0 ≠ 0
    rw [rulingCoordinateMinor]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (distinct.ne ne)))
      (div_ne_zero (v p).ne_zero (pow_ne_zero weight (v p).ne_zero))) (div_ne_zero (v i.2).ne_zero (pow_ne_zero weight (v i.1).ne_zero))
  obtain ⟨w,hw,x,lead,root,det,non,tight⟩ := rulingRestrictionData hF f small Δ ⟨_,slope⟩ rank orders
  refine ⟨w,hw,x,lead,root,det,non,tight,?_⟩
  let o : Fin 5 × Fin 5 := (0,0)
  let z i : Fˣ := Units.mk0 (rulingDet w (f i)) (non i).1
  let T := IntermediateField.adjoin ℂ (Set.range fun i => (z i:F)/z o)
  have evals (i : Fin 5) : (f (0,i)).eval x = (v i:F) * (f o).eval x := by
    simp [f,o,rulingCoordinateRow,norm]
  have member (i) : (v i:F) ∈ T := by
    have eqn : (z (0,i):F)/(z o:F) = (v i:F) := by
      apply (div_eq_iff (z o).ne_zero).mpr
      change rulingDet w (f (0,i)) = (v i:F)*rulingDet w (f o)
      rw [det,det,evals]
      ring
    exact eqn ▸ IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0,i))
  have gen : T = ⊤ := top_unique (genBase ▸
    (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr member)))
  have lim := curveSectionHilbertSlope o hF z Δ (fun i => (non i).2) tight gen
  have dims (j) := scaledCoordinatePowerRank (fun i => (z i:F)) (fun i => (f i).eval x) (w.coeff 1) lead det j
  exact lim.congr (fun j => congrArg (fun n : ℕ => (n:ℝ)/j) (dims j))

/-- A hyperplane section of the squared graph has coordinate Hilbert slope
equal to the degree of its ruling minors. Its normalized evaluations still
generate the entire function field of the cofactor curve. -/
theorem cofactorRulingSectionDegree (D : Branch K) (e : ℕ) (hb : projectedDegree D.b 1 e) :
    let F := blockField D.b
    let hF := cofactorCurveFunctionField D hb
    let v := cofactorCurveCoordinate D
    let Δ := cofactorMinorDivisor hF v
    let f := cofactorDiagonalRow D.θ v
    ∃ w ∈ Submodule.span ℂ (Set.range f), ∃ x : F, w.coeff 1 ≠ 0 ∧ w.eval x = 0 ∧
      (∀ i, rulingDet w (f i) = w.coeff 1 * (f i).eval x) ∧
      (∀ i, rulingDet w (f i) ≠ 0 ∧ rulingDet w (f i) ∈ TauCeti.riemannRochSpace Δ) ∧
      (∀ P : TauCeti.Place ℂ F, ∃ i, P.ord (rulingDet w (f i)) = -Δ.coeff P) ∧
      Tendsto (fun j : ℕ => (Module.finrank ℂ ((Submodule.span ℂ (Set.range
        (fun i => (f i).eval x)))^j : Submodule ℂ F) : ℝ)/j) atTop (𝓝 (TauCeti.Divisor.degree Δ : ℝ)) := by
  intro F hF v Δ f
  obtain ⟨_,orders,_⟩ := cofactorMinorDivisorDegree D e hb
  have gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
    rfl
  have sectionData := rulingCoordinateSectionDegree hF
    D.θ D.distinct v 1 (Subtype.ext D.normalized.2) gen Δ (by
      simp only [rulingRowOne]
      exact orders)
  dsimp only at sectionData
  rw [rulingRowOne] at sectionData
  exact sectionData

/-- On the squared cofactor graph the (1,1) Hilbert degree is the sum, over
the base curve, of its two largest normalized coordinate orders. -/
theorem cofactorSquaredDiagonalHilbert (D : Branch K) (e : ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (hb : projectedDegree D.b 1 e) :
    let hF := cofactorCurveFunctionField D hb
    let v := cofactorCurveCoordinate D
    let m := sortedCoordinateOrders hF v
    let W := Submodule.span ℂ (Set.range (cofactorDiagonalRow D.θ v))
    Tendsto (fun j : ℕ => 2 * (Module.finrank ℂ (W^j : Submodule ℂ (blockField D.b)[X]) : ℝ) / (j:ℝ)^2)
      atTop (𝓝 ((∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1) : ℕ):ℝ)) := by
  intro hF v m W
  let f := cofactorDiagonalRow D.θ v
  let Δ := cofactorMinorDivisor hF v
  obtain ⟨d,hm,_⟩ := existsMixedDegrees D hD
  have dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K := by rw [hb.1,hD]; norm_num
  have ray := cofactorSquaredHilbertRay D 2 d hm dim 1 1 (by decide) (by decide)
  simp only [Nat.cast_one,mul_one,one_mul,Nat.factorial] at ray
  simp_rw [cofactorDiagonalPolynomialHilbert D dim] at ray
  obtain ⟨w,hw,x,lead,root,det,non,tight,curve⟩ := cofactorRulingSectionDegree D e hb
  obtain ⟨_,orders,degree⟩ := cofactorMinorDivisorDegree D e hb
  have small (i) : (f i).natDegree ≤ 1 := by
    dsimp only [f,cofactorDiagonalRow]
    compute_degree
  have bound (i j) : rulingDet (f i) (f j) ∈ TauCeti.riemannRochSpace Δ := by
    by_cases z : rulingDet (f i) (f j) = 0
    · rw [z]
      exact Submodule.zero_mem _
    · exact (TauCeti.mem_riemannRochSpace_iff_neg_le_ord z).mpr
        (fun P => (orders P).2 ⟨i,j,z,rfl⟩)
  have eqn := rulingHilbertDegree (0,0) hF Δ f small hw lead root det non tight bound curve _ ray
  rw [eqn,degree,Int.cast_natCast] at ray
  exact ray

/-- The diagonal Hilbert degree of the squared graph gives the volume
bound when measured in the normalization of the vanishing orders. -/
theorem cofactorSurfaceVolumeOfSquaredDiagonal (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (hb : projectedDegree D.b 1 e) (hm : MixedDegrees D 2 d)
    (diagonal : let hF := cofactorCurveFunctionField D hb
                let v := cofactorCurveCoordinate D
                let m := sortedCoordinateOrders hF v
                let W := Submodule.span ℂ (Set.range (cofactorDiagonalRow D.θ v))
                Tendsto (fun j : ℕ => 2 * (Module.finrank ℂ (W^j : Submodule ℂ (blockField D.b)[X]) : ℝ) / (j:ℝ)^2)
                  atTop (𝓝 ((∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1) : ℕ):ℝ))) :
    let hF := cofactorCurveFunctionField D hb
    let v := cofactorCurveCoordinate D
    let m := sortedCoordinateOrders hF v
    d 0 = 4*((∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1))-2*e) ∧
      2*e ≤ d 0 ∧ 10*(e:ℝ) ≤ mixedVolume 2 d 1 (1/2) := by
  have dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K := by rw [hb.1,hD]; norm_num
  have ray := cofactorSquaredHilbertRay D 2 d hm dim 1 1 (by decide) (by decide)
  have ⟨pure,mix⟩ := cofactorFibreMixedDegrees D 2 e d (Or.inl rfl) hD hb hm
  change d 1 = 8*e at mix
  let hF := cofactorCurveFunctionField D hb
  let v := cofactorCurveCoordinate D
  let m := sortedCoordinateOrders hF v
  let total := ∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1)
  have eqn : (4*(d 0:ℝ) + 32*e)/16 = total := by
    apply tendsto_nhds_unique _ diagonal
    simp_rw [← cofactorDiagonalPolynomialHilbert D dim]
    convert ray using 2
    · norm_num [Nat.factorial]
    · norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,pure,mix]
      ring
  have val : d 0 + 8*e = 4*total := by exact_mod_cast (by linarith : (d 0:ℝ)+8*e = 4*total)
  have self : d 0 = 4*(total-2*e) := by omega
  exact ⟨self, cofactorSurfaceVolumeOfSelfIntersection D e d hD hb hm self⟩

/-- The self-intersection formula and volume bounds for a
surface whose cofactor projection is a curve of degree e. -/
theorem cofactorSurfaceSelfIntersection (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (hb : projectedDegree D.b 1 e) (hm : MixedDegrees D 2 d) :
    let hF := cofactorCurveFunctionField D hb
    let v := cofactorCurveCoordinate D
    let m := sortedCoordinateOrders hF v
    d 0 = 4*((∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1))-2*e) ∧
      2*e ≤ d 0 ∧ 10*(e:ℝ) ≤ mixedVolume 2 d 1 (1/2) :=
  cofactorSurfaceVolumeOfSquaredDiagonal D e d hD hb hm (cofactorSquaredDiagonalHilbert D e hD hb)

theorem cofactorSurfaceVolumeLower (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (hb : projectedDegree D.b 1 e) (hm : MixedDegrees D 2 d) :
    2*e ≤ d 0 ∧ 10*(e:ℝ) ≤ mixedVolume 2 d 1 (1/2) :=
  (cofactorSurfaceSelfIntersection D e d hD hb hm).2

end
end SquareFreeQuintic
