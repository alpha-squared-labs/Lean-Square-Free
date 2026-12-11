/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreClosedChart
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! The original projective chart kernels and semilinear transport at vertices. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- Dehomogenizing the ideal of the projected generic point gives exactly
the evaluation kernel at its four affine ratios. -/
theorem fibreCentreProjectedChartKernel {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (p : Fin 5) (xp : x p ≠ 0) :
    (fibreCentreSurfaceIdeal x).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom =
      RingHom.ker (aeval (R := ℂ) fun j => x (p.succAbove j) / x p).toRingHom := by
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let J := fibreCentreSurfaceIdeal x
  let y : Fin 4 → K := fun j => x (p.succAbove j) / x p
  have norm (F : MvPolynomial (Fin 5) ℂ) {d : ℕ} (hF : F.IsHomogeneous d) :
      aeval y (δ F) = 0 ↔ F ∈ J := by
    rw [fibreCentreSurfaceEquation x F hF,TauCeti.aeval_dehomogenize,
      Fin.insertNth_one_div_eq_inv_smul p x xp,hF.aeval_smul_of_algebra,smul_eq_mul,mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero xp))]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro F hF
    change aeval y (δ F) = 0
    conv_lhs => rw [←sum_homogeneousComponent F,map_sum,map_sum]
    exact Finset.sum_eq_zero fun d _ => (norm _ (homogeneousComponent_isHomogeneous ..)).mpr
      (fibreCentreSurfaceHomogeneous x F hF d)
  · intro F hF
    obtain ⟨G,hG,rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq p (p := F) le_rfl
    exact Ideal.mem_map_of_mem δ.toRingHom ((norm G hG).mp hF)

theorem fibreCentreVertexNormalization (p : Fin 5) :
    p.insertNth (α := fun _ => ℂ) 1 (0 : Fin 4 → ℂ) = Pi.single p 1 := by
  funext j
  cases j using Fin.succAboveCases p with
  | x => simp
  | p j => simp

private theorem affineChartEvaluation {K : Type} [CommRing K] [Algebra ℂ K]
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (e : Equiv.Perm (Fin 4)) (x y : Fin 4 → K)
    (coef : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (move : ∀ j, τ (x j) = y (e j)) (F : A₄) :
    aeval y ((mapEquiv _ σ).trans (renameEquiv ℂ e).toRingEquiv F) = τ (aeval x F) := by
  let E := (mapEquiv (Fin 4) σ).trans (renameEquiv ℂ e).toRingEquiv
  change aeval y (E F) = _
  induction F using MvPolynomial.induction_on with
  | C c => simpa [E] using (coef c).symm
  | add F G f g => rw [map_add,map_add,map_add,map_add,f,g]
  | mul_X F j h =>
    rw [map_mul,map_mul,map_mul,map_mul,h,show E (X j) = X (e j) by simp [E],aeval_X,aeval_X,move]

/-- Semilinear permutation of the homogeneous coordinate blocks gives
isomorphic local rings at the corresponding coordinate vertices. -/
theorem fibreCentreVertexLocalTransport {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coef : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (move : ∀ j, τ (x j) = x (π j) / x (π 0)) (live : ∀ j, x j ≠ 0) (p : Fin 5) :
    let J := fibreCentreSurfaceIdeal x
    let S (q : Fin 5) := J.map (TauCeti.dehomogenize (R := ℂ) q).toRingHom
    ∀ (on : S p ≤ RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom)
      (on' : S (π p) ≤ RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom),
    let M := fibreCentreClosedChartPoint (S p) 0 on
    let N := fibreCentreClosedChartPoint (S (π p)) 0 on'
    Nonempty (Localization.AtPrime M.asIdeal ≃+* Localization.AtPrime N.asIdeal) := by
  intro J S on on' M N
  have perm (j : Fin 4) : ∃ k, (π p).succAbove k = π (p.succAbove j) :=
    Fin.exists_succAbove_eq (π.injective.ne (Fin.succAbove_ne p j))
  choose e he using perm
  have inj : Function.Injective e := fun i j eq => p.succAbove_right_injective
    (π.injective ((he i).symm.trans ((congrArg (π p).succAbove eq).trans (he j))))
  let E := Equiv.ofBijective e ⟨inj,Finite.surjective_of_injective inj⟩
  let T := (mapEquiv (Fin 4) σ).trans (renameEquiv ℂ E).toRingEquiv
  let y (q : Fin 5) (j : Fin 4) := x (q.succAbove j) / x q
  have coord (j : Fin 4) : τ (y p j) = y (π p) (E j) := by
    change τ (x (p.succAbove j) / x p) = x ((π p).succAbove (e j)) / x (π p)
    rw [map_div₀,move,move,he]
    field_simp [live]
  have keep (F : A₄) : T F ∈ S (π p) ↔ F ∈ S p := by
    rw [show S (π p) = _ from fibreCentreProjectedChartKernel x _ (live _),
      show S p = _ from fibreCentreProjectedChartKernel x _ (live _)]
    change aeval (y (π p)) (T F) = 0 ↔ aeval (y p) F = 0
    rw [affineChartEvaluation σ τ E (y p) (y (π p)) coef coord, map_eq_zero_iff _ τ.injective]
  have eq : S (π p) = (S p).map T.toRingHom := by
    have c : (S (π p)).comap T.toRingHom = S p := Ideal.ext keep
    rw [←c,Ideal.map_comap_of_surjective T.toRingHom T.surjective]
  let U := Ideal.quotientEquiv (S p) (S (π p)) T eq
  refine ⟨Localization.localRingEquiv M.asIdeal N.asIdeal U ?_⟩
  ext F
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective F
  change Ideal.Quotient.mk (S p) F ∈ (fibreCentreClosedChartPoint (S p) 0 on).asIdeal ↔
    Ideal.Quotient.mk (S (π p)) (T F) ∈ (fibreCentreClosedChartPoint (S (π p)) 0 on').asIdeal
  rw [fibreCentreClosedChartPoint_mk,fibreCentreClosedChartPoint_mk]
  rw [affineChartEvaluation σ σ E 0 0 (fun _ => rfl) (fun _ => map_zero σ),map_eq_zero_iff _ σ.injective]

end
end SquareFreeQuintic
