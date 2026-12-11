/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreComparison
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedLocal
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreComparison
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftCentre
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexCofactors
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexQuadratic
import Mathlib.Tactic

/-! The local parameters and right coordinates at the simple centres. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing OAI.QuarticPowerFree Module
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "V" => Fin 5 → ℂ

set_option maxHeartbeats 1200000 in
/-- At a normalized triple centre in the proper-pair case, any two of
the three vanishing coordinates generate the maximal ideal of the
regular two-dimensional local ring. -/
theorem cubicLeftCentreCoordinateParameters {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1)
    (I : Fin 3 ↪ Fin 5) (p : Fin 5) (z : Fin 4 → ℂ)
    (through : (fibreCentreSurfaceIdeal D.a).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (axes : ∀ j : Fin 3, p.insertNth (α := fun _ => ℂ) 1 z (I j) = 0) :
    let J := fibreCentreSurfaceIdeal D.a
    let S := J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    let M := fibreCentreClosedChartPoint S z through
    let A := Localization.AtPrime M.asIdeal
    let a (i : Fin 5) := algebraMap (A₄ ⧸ S) A (Ideal.Quotient.mk S (TauCeti.dehomogenize p (X i)))
    (IsRegularLocalRing A ∧ ringKrullDim A = 2 ∧ IsIntegrallyClosed A) ∧
      ∀ k : Fin 3, Ideal.span {a (I (k.succAbove 0)),a (I (k.succAbove 1))} = maximalIdeal A := by
  intro J S M A a
  let w : V := p.insertNth 1 z
  have on : w ∈ zeroLocus ℂ J := by
    intro F hF
    have h := through (Ideal.mem_map_of_mem (TauCeti.dehomogenize (R := ℂ) p).toRingHom hF)
    change aeval z (TauCeti.dehomogenize p F) = 0 at h
    rwa [TauCeti.aeval_dehomogenize] at h
  have nw : w ≠ 0 := fun eq => one_ne_zero ((Fin.insertNth_apply_same p _ _).symm.trans (congrFun eq p))
  obtain ⟨B,_,_,Q,hQ,qB⟩ := two
  have deg := (cubicLeftProjectionImage D full mixed three B hQ qB.le).2
  have dim := (fibreCentreProjectedConeDegree D.a D.normalized.1 3 (by decide) deg).1
  have cut (k : Fin 3) := cubicLeftCentreCoordinatePairEuler D full mixed three rows
    ⟨B,_,_,Q,hQ,qB⟩ proper I w nw on axes k
  have pair (k : Fin 3) :
      Ideal.span {a (I (k.succAbove 0)),a (I (k.succAbove 1))} = maximalIdeal A ∧
      IsRegularLocalRing A ∧ ringKrullDim A = 2 ∧ IsIntegrallyClosed A := by
    let i := I (k.succAbove 0)
    let j := I (k.succAbove 1)
    have live : X i ∉ J := by
      rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
      exact (D.unitCoords i).1
    obtain ⟨minimal,one⟩ := cut k
    exact (fibreCentreClosedChartGenerators J (fibreCentreSurfaceHomogeneous D.a) dim p z
      through (X i) (X j) (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j)
      live minimal).2 one
  exact ⟨(pair 0).2,fun k => (pair k).1⟩

private theorem surfaceRightNoThreeZeros {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rightEmpty : ∀ (I : Fin 3 ↪ Fin 5) (w : V),
      fibreCentreOnProjectedSurface D.b w → (∀ j, w (I j) = 0) → w = 0)
    {w : V} (point : fibreCentreOnProjectedSurface D.b w) {a b c : Fin 5}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (wa : w a = 0) (wb : w b = 0) (wc : w c = 0) :
    w = 0 := by
  classical
  obtain ⟨I,range⟩ := enumerateAxes ({a,b,c} : Finset (Fin 5)) (n := 3) (by simp [ab,ac,bc])
  apply rightEmpty I w point
  intro j
  have mem := (range (I j)).mp (Set.mem_range_self j)
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with h|h|h
  · exact h.symm ▸ wa
  · exact h.symm ▸ wb
  · exact h.symm ▸ wc

private theorem parameterPairOfRingEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {x y : A}
    (pair : Ideal.span {x,y} = maximalIdeal A) : Ideal.span {e x,e y} = maximalIdeal B := by
  have eq := congrArg (Ideal.map (e : A →+* B)) pair
  rw [Ideal.map_span,Set.image_pair] at eq
  exact eq.trans (IsLocalRing.map_ringEquiv_maximalIdeal e)

set_option maxHeartbeats 1600000 in
/-- In the proper-pair case, rows with `k_I l_I = 2` force `J² ≥ 5`.
If `J² = 4`, the absence of right centres would put all three
retained right ratios in the left local ring as units. The
incidence equation would then contradict the coordinate parameters. -/
theorem cubicLeftProperPairsRightDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2 ∧
        finrank (pairedField D I) K * l = 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1) : 5 ≤ d 2 := by
  classical
  by_contra! small
  obtain ⟨I,l,s,P,hP,qI⟩ := two
  obtain ⟨_,_,Q,hQ,_,uI⟩ := rows I
  have bound := (surfaceProjectionIntersectionBounds D I full mixed hQ).2.1
  rw [uI] at bound
  have four : d 2 = 4 := by omega
  have rightEmpty (B : Fin 3 ↪ Fin 5) (w : V) (on : fibreCentreOnProjectedSurface D.b w)
      (axes : ∀ a, w (B a) = 0) : w = 0 := by
    obtain ⟨_,_,Q,hQ,_,u⟩ := rows B
    exact surfaceRightCentreEmptyOfEqualEndpoint D full mixed B hQ (by rw [u,four]) w on axes
  have leftRows (B : Fin 3 ↪ Fin 5) : ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D B R l s ∧ finrank (pairedField D B) K * s ≤ 2 := by
    obtain ⟨l,s,Q,hQ,left,_⟩ := rows B
    exact ⟨l,s,Q,hQ,left⟩
  let J := fibreCentreSurfaceIdeal D.a
  have hom := fibreCentreSurfaceHomogeneous D.a
  obtain ⟨T,⟨w,hw⟩,centres,_⟩ := cubicLeftCentreFinite D full mixed three I hP qI.le
  obtain ⟨nw,wOn,wZeros⟩ := centres w hw
  have wz := (surfaceConePoints D.a w).mpr wOn
  have noVertex (r : Fin 5) : Pi.single r (1 : ℂ) ∉ zeroLocus ℂ J := fun on =>
    cubicLeftQuadraticNoVertex D full mixed three I hP qI r ((surfaceConePoints D.a _).mp on)
  obtain ⟨p,q,pq,outP,outQ⟩ := centreOmittedPair I
  have wp := nonvertexCentreZeros J hom noVertex I nw wz wZeros outP
  have wq := nonvertexCentreZeros J hom noVertex I nw wz wZeros outQ
  let z (j : Fin 4) := w (p.succAbove j) / w p
  let v : V := p.insertNth 1 z
  have norm : v = (w p)⁻¹ • w := Fin.insertNth_one_div_eq_inv_smul p w wp
  have on : v ∈ zeroLocus ℂ J := norm.symm ▸ fibreCentreScaleConePoint J hom wz (w p)⁻¹
  have axes (i : Fin 3) : v (I i) = 0 := by rw [norm,Pi.smul_apply,smul_eq_mul,wZeros i,mul_zero]
  have vp : v p ≠ 0 := by simp [v]
  have vq : v q ≠ 0 := by rw [norm,Pi.smul_apply,smul_eq_mul]; exact mul_ne_zero (inv_ne_zero wp) wq
  have through := fibreCentreClosedChartIdealInPoint J p z on
  have params := cubicLeftCentreCoordinateParameters D full mixed three leftRows
    ⟨I,l,s,P,hP,qI⟩ proper I p z through axes
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let S := J.map δ.toRingHom
  let M := fibreCentreClosedChartPoint S z through
  let A := Localization.AtPrime M.asIdeal
  let g := (algebraMap (A₄ ⧸ S) A).comp (Ideal.Quotient.mk S)
  have gen := (cubicLeftProjectionImage D full mixed three I hP qI.le).1
  have live (k : Fin 5) := D.unitCoords k
  obtain ⟨R,c,tower,closed,x,E,coords,centre,chart⟩ := fibreCentreProjectedLocalChart D.a p (live p).1 z
    through
    (fibreCentreProjectedChartGenerates D.a D.normalized.1 gen p (live p).1) params.1.2.2
  let e : A ≃+* R.toSubring := E
  let _ : Algebra ℂ R.toSubring := c
  let _ : IsScalarTower ℂ R.toSubring K := tower
  let _ : IsIntegrallyClosedIn R.toSubring K := closed
  let _ : IsNoetherianRing R.toSubring := isNoetherianRing_of_ringEquiv A e
  let _ : IsIntegrallyClosed R.toSubring := @IsIntegrallyClosed.of_equiv A R.toSubring _ _ e params.1.2.2
  have dim : ringKrullDim R.toSubring = 2 := (ringKrullDim_eq_of_ringEquiv e).symm.trans params.1.2.1
  have xval (i : Fin 5) : e (g (δ (X i))) = x i := by
    apply Subtype.ext
    have value := chart (δ (X i))
    change (e (g (δ (X i))) : K) = aeval (fun j => D.a (p.succAbove j) / D.a p) (δ (X i)) at value
    rw [value,TauCeti.aeval_dehomogenize,aeval_X,coords]
    rw [Fin.insertNth_one_div_eq_inv_smul p D.a (live p).1,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have xy : Ideal.span {x (I 0),x (I 1)} = maximalIdeal R.toSubring := by
    have pair : Ideal.span {g (δ (X (I 0))),g (δ (X (I 1)))} = maximalIdeal A := params.2 2
    have eq := parameterPairOfRingEquiv (A := A) (B := R.toSubring) e pair
    rwa [xval,xval] at eq
  have ratios (a : Fin 3) (j : Fin 5) : D.b j / D.b (I a) ∈ R.toSubring := by
    refine projectiveGraphLocalCoordinates R x v centre D.b (fun j => (live j).2) (I a) ?_ j
    intro r b br lift hz
    simp_rw [coords] at lift
    have zeros := zeroProductsOfChart D lift (I.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (axes 0) (axes 1)
    have bp := (mul_eq_zero.mp (zeros p)).resolve_left (pow_ne_zero 2 vp)
    have bq := (mul_eq_zero.mp (zeros q)).resolve_left (pow_ne_zero 2 vq)
    have eq := surfaceRightNoThreeZeros D rightEmpty (rightPointOfChart D lift) pq
      (outP a).symm (outQ a).symm bp bq hz
    exact one_ne_zero (br.symm.trans (congrFun eq r))
  let y (i : Fin 3) : R.toSubring := ⟨_,ratios 0 (I i)⟩
  have unit (i : Fin 3) : IsUnit (y i) := by
    let b : R.toSubring := ⟨_,ratios i (I 0)⟩
    apply IsUnit.of_mul_eq_one b
    apply Subtype.ext
    change (D.b (I i) / D.b (I 0)) * (D.b (I 0) / D.b (I i)) = 1
    field_simp [(live (I 0)).2,(live (I i)).2]
  let θ (i j : Fin 3) : R.toSubring := algebraMap ℂ R.toSubring (D.θ (I i) - D.θ (I j))
  have coeff {i j a : Fin 3} (ne : i ≠ j) : IsUnit (θ i j * y a) :=
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (D.distinct.ne (I.injective.ne ne)))).map
      (algebraMap ℂ R.toSubring)).mul (unit a)
  have eq : (θ 1 2 * y 0) * (x (I 0))^2 + (θ 2 0 * y 1) * (x (I 1))^2 +
      (θ 0 1 * y 2) * (x (I 2))^2 = 0 := by
    let f := IsScalarTower.toAlgHom ℂ R.toSubring K
    apply (show Function.Injective f from Subtype.val_injective)
    have xv (i : Fin 5) : f (x i) = D.a i / D.a p := coords i
    have yv (i : Fin 3) : f (y i) = D.b (I i) / D.b (I 0) := rfl
    simp only [map_add,map_mul,map_pow,map_zero,θ,AlgHom.commutes,xv,yv]
    simpa only [mul_right_comm _ (D.b _ / D.b _) (_ ^ 2)] using
      quarticIncidenceRatios D p (I 0) (I 0) (I 1) (I 2)
  have xlive (i : Fin 3) : x (I i) ≠ 0 := by
    intro eq
    have nz := div_ne_zero (live (I i)).1 (live p).1
    exact nz (by rw [←coords,eq]; rfl)
  have zm : x (I 2) ∈ maximalIdeal R.toSubring := by
    have atCentre := centre (I 2)
    change x (I 2) - algebraMap ℂ R.toSubring (v (I 2)) ∈ maximalIdeal R.toSubring at atCentre
    rwa [axes 2,map_zero,sub_zero] at atCentre
  have twoUnit : IsUnit (2 : R.toSubring) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map
      (algebraMap ℂ R.toSubring)
  exact quarticVertexPairCannotGenerate dim twoUnit (xlive 0) (xlive 1) zm
    (coeff (by decide : (1 : Fin 3) ≠ 2)) (coeff (by decide : (2 : Fin 3) ≠ 0))
    (coeff (by decide : (0 : Fin 3) ≠ 1)) eq xy

end
end SquareFreeQuintic
