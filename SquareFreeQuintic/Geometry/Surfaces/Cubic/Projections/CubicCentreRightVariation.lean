/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreRight
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreRight
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCentreComparison
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexCofactors
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Projections.ProjectiveValuationDescent
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexQuadratic
import Mathlib.Tactic

/-! The right coordinates vary above a simple triple centre. -/

@[expose] public section
namespace SquareFreeQuintic

open IsLocalRing

private theorem parameterPairHeight {R : Type} [CommRing R] [IsLocalRing R]
    (dim : ringKrullDim R = 2) {x y : R} (pair : Ideal.span {x,y} = maximalIdeal R)
    (P : Ideal R) (hp : P.IsPrime) (px : x ∈ P) (py : y ∈ P) : 2 ≤ P.height := by
  have includes : maximalIdeal R ≤ P := by
    rw [←pair]
    apply Ideal.span_le.mpr
    rintro _ (rfl|⟨rfl⟩)
    · exact px
    · exact py
  have eq : P = maximalIdeal R := ((maximalIdeal.isMaximal R).eq_of_le hp.ne_top includes).symm
  have h := maximalIdeal_height_eq_ringKrullDim (R := R)
  rw [dim] at h
  simpa only [eq] using (WithBot.coe_le_coe.mp h.ge : (2 : ℕ∞) ≤ (maximalIdeal R).height)

private theorem parameterTransitionFirstUnit {R : Type} [CommRing R] [IsLocalRing R]
    {x y z s t : R} (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (pair : Ideal.span {y,z} = maximalIdeal R) (rep : s*x+t*y=z)
    (regular : IsSMulRegular (R ⧸ Ideal.span {y}) x) : IsUnit s := by
  let Q := Ideal.span ({y} : Set R)
  let q := Ideal.Quotient.mk Q
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp (pair.symm ▸ hx)
  have rel : x*(1-b*s) = (a+b*t)*y := by
    rw [←rep] at eq
    linear_combination -eq
  have qy : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self y)
  have cancel : q (1-b*s) = 0 := by
    apply regular.right_eq_zero_of_smul
    change q x * q (1-b*s) = 0
    have projected := congrArg q rel
    simpa only [map_mul,qy,mul_zero] using projected
  have small : 1-b*s ∈ maximalIdeal R :=
    ((Ideal.span_singleton_le_iff_mem _).mpr hy) (Ideal.Quotient.eq_zero_iff_mem.mp cancel)
  by_contra hs
  have prod : b*s ∈ maximalIdeal R := (maximalIdeal R).mul_mem_left b hs
  have one : (1 : R) ∈ maximalIdeal R := by
    simpa only [sub_add_cancel] using (maximalIdeal R).add_mem small prod
  exact (maximalIdeal.isMaximal R).ne_top ((maximalIdeal R).eq_top_iff_one.mpr one)

/-- If all three pairs are parameters, a vanishing ternary sum of
squares has all three coefficients in the maximal ideal. -/
theorem cubicCentreTernarySquareCoefficients {R : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (dim : ringKrullDim R = 2) (two : IsUnit (2 : R)) {x y z a b c : R}
    (nx : x ≠ 0) (ny : y ≠ 0) (xy : Ideal.span {x,y} = maximalIdeal R)
    (xz : Ideal.span {x,z} = maximalIdeal R) (yz : Ideal.span {y,z} = maximalIdeal R)
    (relation : a*x^2+b*y^2+c*z^2 = 0) :
    a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R ∧ c ∈ maximalIdeal R := by
  let m := maximalIdeal R
  have hx : x ∈ maximalIdeal R := by rw [←xy]; exact Ideal.subset_span (by simp)
  have hy : y ∈ maximalIdeal R := by rw [←xy]; exact Ideal.subset_span (by simp)
  have hz : z ∈ maximalIdeal R := by rw [←xz]; exact Ideal.subset_span (by simp)
  have height := parameterPairHeight dim xy
  have regY := (fibreCentreNormalParameterRegular x y nx height).2
  have regX := (fibreCentreNormalParameterRegular y x ny (fun P h yp xp => height P h xp yp)).2
  obtain ⟨s,t,rep⟩ := Ideal.mem_span_pair.mp (xy.symm ▸ hz)
  have su := parameterTransitionFirstUnit hx hy yz rep regX
  have tu := parameterTransitionFirstUnit hy hx xz (by rw [add_comm]; exact rep) regY
  let A := a+c*s^2
  let B := 2*c*s*t
  let C := b+c*t^2
  have eq : A*x^2+B*x*y+C*y^2 = 0 := by
    dsimp only [A,B,C]
    rw [←rep] at relation
    linear_combination relation
  have rev : C*y^2+B*y*x+A*x^2 = 0 := by linear_combination eq
  have hA := coefficientOfSquare y x C B A regX rev
  have hC := coefficientOfSquare x y A B C regY eq
  obtain ⟨a',ea⟩ := Ideal.mem_span_singleton'.mp hA
  obtain ⟨c',ec⟩ := Ideal.mem_span_singleton'.mp hC
  have hB : B ∈ m := by
    have factor : (x*y)*(a'*x+B+c'*y) = 0 := by
      rw [←ea,←ec] at eq
      linear_combination eq
    have zero := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero nx ny)
    have sum : a'*x+c'*y ∈ m := m.add_mem (m.mul_mem_left _ hx) (m.mul_mem_left _ hy)
    have e : B = -(a'*x+c'*y) := by linear_combination zero
    exact e.symm ▸ m.neg_mem sum
  have hc : c ∈ m := by
    apply (m.mul_unit_mem_iff_mem ((two.mul su).mul tu)).mp
    convert hB using 1
    simp only [B]
    ring
  have ma : A ∈ m := ((Ideal.span_singleton_le_iff_mem _).mpr hy) hA
  have mc : C ∈ m := ((Ideal.span_singleton_le_iff_mem _).mpr hx) hC
  have ha := m.sub_mem ma (m.mul_mem_right (s^2) hc)
  have hb := m.sub_mem mc (m.mul_mem_right (t^2) hc)
  rw [show A - c*s^2 = a by dsimp only [A]; ring] at ha
  rw [show C - c*t^2 = b by dsimp only [C]; ring] at hb
  exact ⟨ha,hb,hc⟩

open Finset MvPolynomial OAI.QuarticPowerFree Module
noncomputable section

private theorem cubicCentreNoLocalRightChart {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (I : Fin 3 ↪ Fin 5) (p : Fin 5)
    (R : LocalSubring K) [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K]
    [IsIntegrallyClosed R.toSubring] [IsNoetherianRing R.toSubring]
    (dim : ringKrullDim R.toSubring = 2) (x : Fin 5 → R.toSubring)
    (coords : ∀ i, (x i : K) = D.a i/D.a p)
    (params : ∀ k : Fin 3,
      Ideal.span {x (I (k.succAbove 0)),x (I (k.succAbove 1))} = maximalIdeal R.toSubring)
    (small : ∀ i : Fin 3, x (I i) ∈ maximalIdeal R.toSubring)
    (unitOutside : ∀ i, i ∉ Set.range I → IsUnit (x i)) :
    ¬ ∃ q : Fin 5, ∀ i, D.b i/D.b q ∈ R.toSubring := by
  rintro ⟨q,integral⟩
  let m := maximalIdeal R.toSubring
  let y (i : Fin 5) : R.toSubring := ⟨_,integral i⟩
  let c (i j : Fin 5) : R.toSubring := algebraMap ℂ R.toSubring (D.θ i-D.θ j)
  have unit {i j : Fin 5} (ij : i ≠ j) : IsUnit (c i j) :=
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (D.distinct.ne ij))).map (algebraMap ℂ R.toSubring))
  have eq (i j k : Fin 5) :
      (c j k*y i)*(x i)^2 + (c k i*y j)*(x j)^2 + (c i j*y k)*(x k)^2 = 0 := by
    let f := IsScalarTower.toAlgHom ℂ R.toSubring K
    apply (show Function.Injective f from Subtype.val_injective)
    have xv (i : Fin 5) : f (x i) = D.a i/D.a p := coords i
    have yv (i : Fin 5) : f (y i) = D.b i/D.b q := rfl
    simp only [map_add,map_mul,map_pow,map_zero,c,AlgHom.commutes,xv,yv]
    simpa only [mul_right_comm _ (D.b _ / D.b _) (_ ^ 2)] using quarticIncidenceRatios D p q i j k
  have xpos (i : Fin 5) : x i ≠ 0 := by
    intro zero
    exact div_ne_zero (D.unitCoords i).1 (D.unitCoords p).1 (by rw [←coords,zero]; rfl)
  have two : IsUnit (2 : R.toSubring) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map
      (algebraMap ℂ R.toSubring)
  obtain ⟨m₀,m₁,m₂⟩ := cubicCentreTernarySquareCoefficients dim two
    (xpos (I 0)) (xpos (I 1)) (params 2) (params 1) (params 0) (eq (I 0) (I 1) (I 2))
  have coef {i j : Fin 5} (ij : i ≠ j) {b : R.toSubring} (h : c i j*b ∈ m) : b ∈ m :=
    (m.unit_mul_mem_iff_mem (unit ij)).mp h
  have retained (i : Fin 3) : y (I i) ∈ m := by
    fin_cases i
    · exact coef (I.injective.ne (by decide : (1 : Fin 3) ≠ 2)) m₀
    · exact coef (I.injective.ne (by decide : (2 : Fin 3) ≠ 0)) m₁
    · exact coef (I.injective.ne (by decide : (0 : Fin 3) ≠ 1)) m₂
  have all (k : Fin 5) : y k ∈ m := by
    by_cases used : k ∈ Set.range I
    · obtain ⟨i,rfl⟩ := used
      exact retained i
    have zero₀ : (c (I 1) k*y (I 0))*(x (I 0))^2 ∈ m :=
      m.mul_mem_left _ (m.pow_mem_of_mem (small 0) 2 (by decide))
    have zero₁ : (c k (I 0)*y (I 1))*(x (I 1))^2 ∈ m :=
      m.mul_mem_left _ (m.pow_mem_of_mem (small 1) 2 (by decide))
    have e := eq (I 0) (I 1) k
    have neg : (c (I 0) (I 1)*y k)*(x k)^2 =
        -((c (I 1) k*y (I 0))*(x (I 0))^2 + (c k (I 0)*y (I 1))*(x (I 1))^2) := by
      linear_combination e
    have last : (c (I 0) (I 1)*y k)*(x k)^2 ∈ m := neg ▸ m.neg_mem (m.add_mem zero₀ zero₁)
    exact coef (I.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      ((m.mul_unit_mem_iff_mem ((unitOutside k used).pow 2)).mp last)
  have yq : y q = 1 := Subtype.ext (div_self (D.unitCoords q).2)
  exact all q (yq.symm ▸ isUnit_one)

set_option maxHeartbeats 1800000 in
/-- A regular triple centre has a dominating valuation with varying right residue. -/
theorem cubicLeftCentreVaryingRightResidue {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1)
    (I : Fin 3 ↪ Fin 5) (w : Fin 5 → ℂ) (nw : w ≠ 0)
    (onW : w ∈ zeroLocus ℂ (fibreCentreSurfaceIdeal D.a)) (axesW : ∀ i, w (I i) = 0) :
    ∃ (V : ValuationSubring K) (p q i : Fin 5), w p ≠ 0 ∧
      (∀ c : ℂ, algebraMap ℂ K c ∈ V) ∧
      (∀ j, D.a j/D.a p ∈ V) ∧ (∀ k : Fin 3, D.a (I k)/D.a p ∈ V.nonunits) ∧
      (∀ j, D.b j/D.b q ∈ V) ∧
      ∀ c : ℂ, D.b i/D.b q-algebraMap ℂ K c ∉ V.nonunits := by
  classical
  obtain ⟨B,l,s,P,hP,qB⟩ := two
  let J := fibreCentreSurfaceIdeal D.a
  have hom := fibreCentreSurfaceHomogeneous D.a
  have noVertex (r : Fin 5) : Pi.single r (1 : ℂ) ∉ zeroLocus ℂ J := fun on =>
    cubicLeftQuadraticNoVertex D full mixed three B hP qB r ((surfaceConePoints D.a _).mp on)
  obtain ⟨p,wp⟩ : ∃ p, w p ≠ 0 := by
    by_contra! off
    exact nw (funext off)
  let z (j : Fin 4) := w (p.succAbove j)/w p
  let v : Fin 5 → ℂ := p.insertNth 1 z
  have norm : v = (w p)⁻¹ • w := Fin.insertNth_one_div_eq_inv_smul p w wp
  have on : v ∈ zeroLocus ℂ J := norm.symm ▸ fibreCentreScaleConePoint J hom onW (w p)⁻¹
  have axes (i : Fin 3) : v (I i) = 0 := by rw [norm,Pi.smul_apply,smul_eq_mul,axesW i,mul_zero]
  have live (i : Fin 5) (hi : i ∉ Set.range I) : v i ≠ 0 := by
    have wi := nonvertexCentreZeros J hom noVertex I nw onW axesW (fun j eq => hi ⟨j,eq⟩)
    rw [norm,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero wp) wi
  have through := fibreCentreClosedChartIdealInPoint J p z on
  have params := cubicLeftCentreCoordinateParameters D full mixed three rows
    ⟨B,l,s,P,hP,qB⟩ proper I p z through axes
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let S := J.map δ.toRingHom
  let M := fibreCentreClosedChartPoint S z through
  let A := Localization.AtPrime M.asIdeal
  let g := (algebraMap (MvPolynomial (Fin 4) ℂ ⧸ S) A).comp (Ideal.Quotient.mk S)
  have gen := (cubicLeftProjectionImage D full mixed three B hP qB.le).1
  have ap := (D.unitCoords p).1
  obtain ⟨R,c,tower,closed,x,E,coords,centre,chart⟩ := fibreCentreProjectedLocalChart D.a p ap z through
    (fibreCentreProjectedChartGenerates D.a D.normalized.1 gen p ap) params.1.2.2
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
    rw [value,TauCeti.aeval_dehomogenize,aeval_X,coords,Fin.insertNth_one_div_eq_inv_smul p D.a ap,
      Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have param (k : Fin 3) :
      Ideal.span {x (I (k.succAbove 0)),x (I (k.succAbove 1))} = maximalIdeal R.toSubring := by
    have pair : Ideal.span {g (δ (X (I (k.succAbove 0)))),g (δ (X (I (k.succAbove 1))))} = maximalIdeal A :=
      params.2 k
    have eq := parameterPairOfRingEquiv (A := A) (B := R.toSubring) e pair
    rwa [xval,xval] at eq
  have residual (i : Fin 5) : x i - algebraMap ℂ R.toSubring (v i) ∈ maximalIdeal R.toSubring := centre i
  have small (i : Fin 3) : x (I i) ∈ maximalIdeal R.toSubring := by
    simpa only [axes i,map_zero,sub_zero] using residual (I i)
  have unit (i : Fin 5) (hi : i ∉ Set.range I) : IsUnit (x i) := by
    by_contra bad
    have scalar : IsUnit (algebraMap ℂ R.toSubring (v i)) :=
      ((isUnit_iff_ne_zero.mpr (live i hi)).map (algebraMap ℂ R.toSubring))
    have mem := (maximalIdeal R.toSubring).sub_mem bad (residual i)
    rw [sub_sub_cancel] at mem
    exact mem scalar
  have noChart := cubicCentreNoLocalRightChart D I p R dim x coords param small unit
  have existsVal : ∃ (V : ValuationSubring K), R ≤ V.toLocalSubring ∧ ∃ q : Fin 5,
      (∀ j, D.b j/D.b q ∈ V) ∧ ∃ i : Fin 5,
        ∀ c : ℂ, D.b i/D.b q-algebraMap ℂ K c ∉ V.nonunits := by
    by_contra! all
    exact noChart (projectiveValuationDescent R D.b (fun j => (D.unitCoords j).2)
      (fun V dom q h i => all V dom q h i))
  obtain ⟨V,dom,q,right,i,vary⟩ := existsVal
  let incl : R.toSubring →+* V := Subring.inclusion dom.1
  let _ : IsLocalHom incl := dom.2
  refine ⟨V,p,q,i,wp,?_,?_,?_,right,vary⟩
  · intro c
    apply dom.1
    rw [IsScalarTower.algebraMap_apply ℂ R.toSubring K]
    exact Subtype.property _
  · intro j
    rw [←coords]
    exact dom.1 (x j).property
  · intro k
    rw [←coords]
    exact V.coe_mem_nonunits_iff.mpr (map_nonunit incl _ (small k))

end
end SquareFreeQuintic
