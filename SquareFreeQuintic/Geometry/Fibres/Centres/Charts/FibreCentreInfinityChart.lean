/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreAffineProper
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! The two normalized affine charts covering the
line at infinity in the projective slicing plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- On a chart where one free normal coordinate equals one, a first
cut at the pivot infinity divisor followed by the normal cut is finite.
A further longitudinal cut misses its support. -/
theorem fibreCentreInfinityChart {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (dim : Algebra.trdeg ℂ A ≤ 2)
    (t s : A) (nt : t ≠ 0) (N : Fin 3 → A) (h : Fin 3) (v : Fin 2) (normalized : N (h.succAbove v)=1) :
    fibreCentreSlopeOpens fun d b => ∀ φ : A →ₐ[ℂ] ℂ, φ t = 0 →
      φ (N h) = ∑ j,d j * φ (N (h.succAbove j)) → φ s ≠ ∑ j,b j * φ (N j) := by
  let F := Ideal.span {t}
  let q := Ideal.Quotient.mkₐ ℂ F
  obtain ⟨D,nD,proper⟩ := fibreCentreFiniteCutPencil dim t nt (q (N h)) (fun j => q (N (h.succAbove j)))
    (fun J hp _ => Or.inr ⟨v,by rw [normalized,map_one]; exact fun hm => hp.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr hm)⟩)
  refine ⟨D,nD,fun d hd => ?_⟩
  let y := q (N h) - ∑ j,d j • q (N (h.succAbove j))
  let G := Ideal.span {y}
  let p := Ideal.Quotient.mkₐ ℂ G
  have finite : Module.Finite ℂ (((A ⧸ F) ⧸ G)) := proper d hd
  obtain ⟨B,nB,good⟩ := fibreCentreUnitCutPencil (p (q s)) (fun j => p (q (N j)))
    (fun J hJ => Or.inr ⟨h.succAbove v,by rw [normalized,map_one,map_one]; exact fun hm => hJ.ne_top ((Ideal.eq_top_iff_one _).mpr hm)⟩)
  refine ⟨B,nB,fun b hb φ zero first second => ?_⟩
  let φ₁ := Ideal.Quotient.liftₐ F φ (fun x hx =>
    (show F ≤ RingHom.ker φ.toRingHom from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr zero)) hx)
  have kill : φ₁ y = 0 := by
    simp only [y,map_sub,map_sum,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr first
  let φ₂ := Ideal.Quotient.liftₐ G φ₁ (fun x hx =>
    (show G ≤ RingHom.ker φ₁.toRingHom from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr kill)) hx)
  have nonzero := ((good b hb).map φ₂).ne_zero
  apply nonzero
  simp only [map_sub,map_sum,map_smul,smul_eq_mul]
  exact sub_eq_zero.mpr second

/-- The complex points of the projective closure, in homogeneous coordinates,
specified by all homogeneous equations of the generic point. -/
def fibreCentreOnProjectedSurface {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (z : Fin 5 → ℂ) : Prop :=
  ∀ (P : MvPolynomial (Fin 5) ℂ) (n : ℕ), P.IsHomogeneous n → aeval x P = 0 → aeval z P = 0

/-- On a live affine chart a homogeneous equation vanishes at the
projected generic point exactly when its dehomogenization is in the
kernel used for the base surface. -/
theorem fibreCentreChartHomogeneous {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (r : Fin 5) (xr : x r ≠ 0) (P : MvPolynomial (Fin 5) ℂ) {n : ℕ} (hP : P.IsHomogeneous n) :
    fibreBoundaryBaseEvaluation x r (TauCeti.dehomogenize r P) = 0 ↔ aeval x P = 0 := by
  let x' (j : Fin 5) : blockField x := ⟨x j,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)⟩
  have xr' : x' r ≠ 0 := fun h => xr (congrArg Subtype.val h)
  change aeval (fun j => x' (r.succAbove j) / x' r) (TauCeti.dehomogenize r P)=0 ↔ _
  rw [TauCeti.aeval_dehomogenize,Fin.insertNth_one_div_eq_inv_smul r x' xr',hP.aeval_smul_of_algebra,
    smul_eq_mul,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero xr'))]
  have eqn := MvPolynomial.comp_aeval_apply x' (blockField x).val P
  change _ ↔ aeval (fun j => (blockField x).val (x' j)) P = 0
  rw [←eqn]
  exact (map_eq_zero_iff _ (blockField x).val.injective).symm

/-- The homogeneous cone incidence relation gives an evaluation on the
actual affine base quotient whenever the point lies in that pivot chart. -/
theorem fibreCentreChartPoint {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (z : Fin 5 → ℂ) (r : Fin 5) (xr : x r ≠ 0) (zr : z r ≠ 0) (lies : fibreCentreOnProjectedSurface x z) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom
    let N := r.insertNth 1 (fun j => Ideal.Quotient.mk I (X j))
    ∃ φ : (MvPolynomial (Fin 4) ℂ ⧸ I) →ₐ[ℂ] ℂ, ∀ j, φ (N j) = z j / z r := by
  intro I N
  let e := aeval (R := ℂ) (fun j => z (r.succAbove j) / z r)
  have kill (p) (hp : p∈I) : e p=0 := by
    obtain ⟨P,hP,rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq r (p := p) le_rfl
    have coe := (fibreCentreChartHomogeneous x r xr P hP).mp hp
    change eval (fun j => z (r.succAbove j)/z r) (TauCeti.dehomogenize r P)=0
    rw [TauCeti.eval_dehomogenize_div r hP z zr,show eval z P = 0 from lies P _ hP coe,mul_zero]
  let φ := Ideal.Quotient.liftₐ I e kill
  refine ⟨φ,fun j => ?_⟩
  cases j using Fin.succAboveCases r with
  | x => simp [N,zr]
  | p j => simp [N,φ,e]

end
end SquareFreeQuintic
