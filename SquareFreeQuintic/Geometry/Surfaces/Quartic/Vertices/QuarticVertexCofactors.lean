/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexMixed
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexRegular
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedSpecialization
import SquareFreeQuintic.Geometry.Projections.ProjectiveValuationDescent
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanProjectionField
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftCentre
import Mathlib.Tactic

/-! The right chart descends to each actual left vertex in the small mixed-degree case. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The local-ring image of a homogeneous coordinate in the closed vertex chart. -/
def vertexLeftCoordinate (J : Ideal A₅) (v : Fin 5)
    (on : J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom) :
    let S := J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom
    let M := fibreCentreClosedChartPoint S 0 on
    Fin 5 → Localization.AtPrime M.asIdeal := by
  intro S M i
  exact algebraMap (A₄ ⧸ S) (Localization.AtPrime M.asIdeal) (Ideal.Quotient.mk S (TauCeti.dehomogenize v (X i)))

private theorem quarticIncidenceRatios (D : Branch K) (v q i j k : Fin 5) :
    algebraMap ℂ K (D.θ j-D.θ k)*(D.a i/D.a v)^2*(D.b i/D.b q) +
    algebraMap ℂ K (D.θ k-D.θ i)*(D.a j/D.a v)^2*(D.b j/D.b q) +
    algebraMap ℂ K (D.θ i-D.θ j)*(D.a k/D.a v)^2*(D.b k/D.b q) = 0 := by
  have term (r : Fin 5) (c : ℂ) :
      algebraMap ℂ K c*(D.a r/D.a v)^2*(D.b r/D.b q) =
      (algebraMap ℂ K c*(D.a r^2*D.b r))/(D.a v^2*D.b q) := by
    field_simp [(D.unitCoords v).1,(D.unitCoords q).2]
  have product (r : Fin 5) : D.a r^2*D.b r =
      (D.n-algebraMap ℂ K (D.θ r))/(D.n-algebraMap ℂ K (D.θ 0)) := by
    rw [branchCofactorSquare,←div_div,div_mul_cancel₀ _ (D.unitCoords r).2]
  rw [term i (D.θ j-D.θ k),term j (D.θ k-D.θ i),term k (D.θ i-D.θ j),
    product i,product j,product k]
  simp only [map_sub,div_eq_mul_inv]
  ring

private theorem vertexRightCoordinates (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (small : d 1 < 6)
    (v : Fin 5) (R : LocalSubring K) [Algebra ℂ R.toSubring] [IsScalarTower ℂ R.toSubring K]
    [IsIntegrallyClosedIn R.toSubring K] (u : Fin 5 → R.toSubring)
    (coord : ∀ i, (u i : K) = D.a i/D.a v) (origin : ∀ i, i ≠ v → u i ∈ maximalIdeal R.toSubring) :
    ∃ q, ∀ j, D.b j/D.b q ∈ R.toSubring := by
  apply projectiveValuationDescent R D.b (fun j => (D.unitCoords j).2)
  intro V dom q integral i
  by_contra! varying
  let e : R.toSubring →+* V := Subring.inclusion dom.1
  let _ : IsLocalHom e := dom.2
  have const (c : ℂ) : algebraMap ℂ K c ∈ V := dom.1 (by
    rw [IsScalarTower.algebraMap_apply ℂ R.toSubring K]
    exact Subtype.property _)
  have vanish (j : Fin 5) (jv : j ≠ v) : D.a j/D.a v ∈ V.nonunits := by
    rw [←coord]
    exact V.coe_mem_nonunits_iff.mpr (map_nonunit e _ (origin j jv))
  exact (not_le_of_gt small) (quarticMixedDegreeOfVaryingVertex D full mixed left right rows v
    ⟨V,const,vanish,q,i,integral,varying⟩)

set_option maxHeartbeats 1200000 in
/-- Under the small mixed-degree hypothesis the vertex has an actual
right chart. At the vertex its own right coordinate vanishes, any
three distinct right coordinates cannot all vanish, and the normalized
incidence equation holds in the left local ring. -/
theorem quarticVertexLocalCofactors (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (small : d 1 < 6)
    (v : Fin 5) :
    let J := fibreCentreSurfaceIdeal D.a
    let S := J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom
    let on := quarticLeftVertexChartContains D full mixed left right rows v
    let M := fibreCentreClosedChartPoint S 0 on
    let A := Localization.AtPrime M.asIdeal
    let x := vertexLeftCoordinate J v on
    ∃ y : Fin 5 → A,
      (∀ i, x i ≠ 0) ∧ ¬ IsUnit (y v) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → IsUnit (y i) ∨ IsUnit (y j) ∨ IsUnit (y k)) ∧
      ∀ i j k,
        algebraMap ℂ A (D.θ j-D.θ k)*(x i)^2*y i +
        algebraMap ℂ A (D.θ k-D.θ i)*(x j)^2*y j +
        algebraMap ℂ A (D.θ i-D.θ j)*(x k)^2*y k = 0 := by
  classical
  intro J S on M A x
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨P,hP⟩ := rows I
  have one : Module.finrank (pairedField D I) K = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr hP.2
  have field : blockField D.a = ⊤ := (cubicSpanTripleField D full I hP.1 (by simpa only [mul_one])).2
  have live (i : Fin 5) := D.unitCoords i
  have xgen := fibreCentreProjectedChartGenerates D.a D.normalized.1 field v (live v).1
  have normal : IsIntegrallyClosed A := (quarticLeftVerticesRegular D full mixed left right rows v).2.2
  obtain ⟨R,c,tower,closed,u,E,coord,origin,chart⟩ :=
    fibreCentreProjectedLocalChart D.a v (live v).1 0 on xgen normal
  let _ : Algebra ℂ R.toSubring := c
  let _ : IsScalarTower ℂ R.toSubring K := tower
  let _ : IsIntegrallyClosedIn R.toSubring K := closed
  have origin' (i : Fin 5) (iv : i ≠ v) : u i ∈ maximalIdeal R.toSubring := by
    simpa only [fibreCentreVertexNormalization,Pi.single_eq_of_ne iv, map_zero,sub_zero] using origin i
  obtain ⟨q,integral⟩ := vertexRightCoordinates D full mixed left right rows small v R u coord origin'
  let y (i : Fin 5) : A := E.symm ⟨_,integral i⟩
  let δ := TauCeti.dehomogenize (R := ℂ) v
  let l := (algebraMap (A₄ ⧸ S) A).comp (Ideal.Quotient.mk S)
  have lc (c : ℂ) : l (C c) = algebraMap ℂ A c := rfl
  let f := R.toSubring.subtype.comp E.toRingHom
  have fconst (c : ℂ) : f (algebraMap ℂ A c) = algebraMap ℂ K c := by
    rw [←lc]
    exact (chart (C c)).trans (aeval_C _ _)
  let F : A →ₐ[ℂ] K := {toRingHom := f, commutes' := fconst}
  have inj : Function.Injective F := Subtype.val_injective.comp E.injective
  have norm : v.insertNth 1 (fun j : Fin 4 => D.a (v.succAbove j)/D.a v) = (D.a v)⁻¹ • D.a :=
    Fin.insertNth_one_div_eq_inv_smul v D.a (live v).1
  have xval (i : Fin 5) : F (x i) = D.a i/D.a v := by
    change (E (l (δ (X i))) : K) = _
    calc
      _ = aeval (fun j : Fin 4 => D.a (v.succAbove j)/D.a v) (δ (X i)) := chart _
      _ = _ := by
        rw [TauCeti.aeval_dehomogenize,norm,aeval_X]
        exact (div_eq_inv_mul _ _).symm
  have yval (i : Fin 5) : F (y i) = D.b i/D.b q := by
    change (E (E.symm (⟨_,integral i⟩ : R.toSubring)) : K) = _
    rw [E.apply_symm_apply]
  have incidence (i j k : Fin 5) :
      algebraMap ℂ A (D.θ j-D.θ k)*(x i)^2*y i +
      algebraMap ℂ A (D.θ k-D.θ i)*(x j)^2*y j +
      algebraMap ℂ A (D.θ i-D.θ j)*(x k)^2*y k = 0 := by
    apply inj
    simp only [map_add,map_mul,map_pow,map_zero,AlgHom.commutes,xval,yval]
    exact quarticIncidenceRatios D v q i j k
  obtain ⟨g',gval'⟩ := fibreCentreProjectedLocalSpecialization S 0 on (aeval (R := ℂ) (0 : Fin 4 → ℂ)) on
    (fun _ h => h)
  let g : A →ₐ[ℂ] ℂ := g'
  have gval (P : A₄) : g (l P) = aeval (R := ℂ) (0 : Fin 4 → ℂ) P := gval' P
  have gc (a : ℂ) : g (algebraMap ℂ A a) = a := (g.commutes a).trans (Algebra.algebraMap_self_apply a)
  let w (i : Fin 5) := g (y i)
  have gx (i : Fin 5) : g (x i) = (Pi.single v (1 : ℂ) : Fin 5 → ℂ) i := by
    change g (l (δ (X i))) = _
    rw [gval (δ (X i)),TauCeti.aeval_dehomogenize,fibreCentreVertexNormalization,aeval_X]
  have wq : w q = 1 := by
    have h : y q = 1 := inj (by rw [yval,div_self (live q).2,map_one])
    rw [show w q = g (y q) from rfl,h,map_one]
  have lift (P : BiPoly 5)
      (van : aeval (Sum.elim (fun i => D.a i/D.a v) (fun i => D.b i/D.b q)) P = 0) :
      aeval (Sum.elim (Pi.single v (1 : ℂ)) w) P = 0 := by
    have coordsK : (fun i => F (Sum.elim x y i)) =
        Sum.elim (fun i => D.a i/D.a v) (fun i => D.b i/D.b q) := by
      funext a
      cases a <;> simp only [Sum.elim_inl,Sum.elim_inr,xval,yval]
    have coordsC : (fun i => g (Sum.elim x y i)) = Sum.elim (Pi.single v (1 : ℂ)) w := by
      funext a
      cases a <;> simp only [Sum.elim_inl,Sum.elim_inr,gx,w]
    have zero : aeval (Sum.elim x y) P = 0 := inj (by
      rw [MvPolynomial.comp_aeval_apply,coordsK,map_zero,van])
    simpa only [MvPolynomial.comp_aeval_apply,coordsC,map_zero] using congrArg g zero
  have nonzero (i : Fin 5) : x i ≠ 0 := by
    intro zero
    exact div_ne_zero (live i).1 (live v).1 (by rw [←xval,zero,map_zero])
  have wv : w v = 0 := by
    let i := v.succAbove 0
    let j := v.succAbove 1
    have eq := congrArg g (incidence i j v)
    simp only [map_add,map_mul,map_pow,map_zero,gc,gx,
      Pi.single_eq_of_ne (Fin.succAbove_ne v 0),Pi.single_eq_of_ne (Fin.succAbove_ne v 1),i,j,
      Pi.single_eq_same,zero_pow (by decide : 2 ≠ 0),one_pow,zero_mul,mul_zero,add_zero,zero_add,mul_one] at eq
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (D.distinct.ne
      (v.succAbove_right_injective.ne (by decide : (0 : Fin 4) ≠ 1))))
  have unit (i : Fin 5) : IsUnit (y i) ↔ w i ≠ 0 := by
    let res : A →+* ℂ := g.toRingHom
    have onto : Function.Surjective res := fun a => ⟨algebraMap ℂ A a,gc a⟩
    have ker : RingHom.ker res = maximalIdeal A :=
      @IsLocalRing.ker_eq_maximalIdeal A ℂ _ _ _ res onto
    refine ⟨fun h => (h.map g).ne_zero,fun h => ?_⟩
    by_contra nu
    have mem : y i ∈ maximalIdeal A := nu
    rw [←ker] at mem
    exact h mem
  refine ⟨y,nonzero,fun hv => (unit v).mp hv wv,?_,incidence⟩
  intro i j k ij ik jk
  simp only [unit]
  by_contra! bad
  have dead := quarticRightThreeCoordinatesZero D full mixed right rows w (rightPointOfChart D lift)
    ij ik jk bad.1 bad.2.1 bad.2.2
  exact one_ne_zero (wq.symm.trans (congrFun dead q))

end
end SquareFreeQuintic
