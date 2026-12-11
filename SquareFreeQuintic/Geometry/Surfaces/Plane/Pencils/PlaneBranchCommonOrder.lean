/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneBranchLinearModel
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! The common order is obtained by transporting the reduced time pencil
itself, with its homogeneous coordinate scale, on the branch. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem rootPowerTransport (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    (a : Fin 5 → MvPolynomial (Fin 3) ℂ) (linear : ∀ i,(a i).IsHomogeneous 1)
    (coords : ∀ i, aeval (D.a ∘ I) (a i) = D.a i)
    {g : ℕ} {N L : MvPolynomial (Fin 3) ℂ} (dn : N.IsHomogeneous g) (dl : L.IsHomogeneous g)
    (cop : IsRelPrime N L) (live : aeval (D.a ∘ I) L ≠ 0)
    (ratio : aeval (D.a ∘ I) N = D.n * aeval (D.a ∘ I) L) (i j : Fin 5) (m : ℕ)
    (div : a i^m ∣ N-C (D.θ i)*L) : a j^m ∣ N-C (D.θ j)*L := by
  obtain ⟨σ,π,τ,send,hc,hn,action⟩ := branchRootTransport D i j
  let x := D.a ∘ I
  let e := aeval (R := ℂ) x
  let b (k : Fin 3) := a (π (I k))
  let S := (aeval (R := ℂ) b).toRingHom.comp (MvPolynomial.map σ.toRingHom)
  let c := D.a (π 0)
  have cn : c ≠ 0 := (D.unitCoords _).1
  have hom {p : MvPolynomial (Fin 3) ℂ} {r : ℕ} (h : p.IsHomogeneous r) :
      (S p).IsHomogeneous r := by
    change (aeval (R := ℂ) b (MvPolynomial.map σ.toRingHom p)).IsHomogeneous r
    simpa only [one_mul] using (h.map σ.toRingHom).aeval b (fun k => linear _)
  have val {p : MvPolynomial (Fin 3) ℂ} {r : ℕ} (h : p.IsHomogeneous r) :
      e (S p) = c^r * τ (e p) := by
    let y (k : Fin 3) := τ (x k)
    have fieldMap := map_aeval_eq_aeval_map σ.toRingHom τ.toRingHom
      (RingHom.ext fun z => (hc z).symm) p x
    have values : (fun k => e (b k)) = c • y := by
      funext k
      change e (a (π (I k))) = c*τ (D.a (I k))
      rw [coords,(action _).2.1]
      field_simp [c,(D.unitCoords (π 0)).1]; simp [c]
    change e (aeval b (MvPolynomial.map σ.toRingHom p)) = _
    rw [comp_aeval_apply,values,(h.map σ.toRingHom).aeval_smul_of_algebra,smul_eq_mul]
    exact congrArg _ fieldMap.symm
  have line (t) : S (a t) = a (π t) := by
    apply sub_eq_zero.mp
    apply planeBranchHomogeneousFaithful D full I ((hom (linear t)).sub (linear _))
    rw [map_sub,val (linear t),coords,coords,(action t).2.1,pow_one]
    field_simp [c,(D.unitCoords (π 0)).1]; simp [c]
  have cross : S N*L = N*S L := by
    apply sub_eq_zero.mp
    apply planeBranchHomogeneousFaithful D full I (((hom dn).mul dl).sub (dn.mul (hom dl)))
    change e (_-_) = 0
    rw [map_sub,map_mul,map_mul,val dn,val dl,ratio,map_mul,hn]
    ring
  obtain ⟨q,hq⟩ := cop.symm.dvd_of_dvd_mul_left (show L ∣ N*S L from cross ▸ dvd_mul_left ..)
  have sl : S L ≠ 0 := fun eqn => (mul_ne_zero (pow_ne_zero _ cn) ((map_ne_zero τ).mpr live)) (by
    rw [←val dl,eqn,map_zero])
  have ll : L ≠ 0 := fun eqn => live (by rw [eqn,map_zero])
  have qn : q≠0 := fun eqn => sl (by rw [hq,eqn,mul_zero])
  have deg := (hom dl).totalDegree sl
  rw [hq,totalDegree_mul_of_isDomain ll qn,dl.totalDegree ll] at deg
  obtain ⟨t,ht⟩ : ∃ t : ℂ,q=C t := ⟨_,totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have tn : t≠0 := fun z => qn (by rw [ht,z,map_zero])
  have scalarN : S N=N*C t := mul_right_cancel₀ ll (by rw [cross,hq,ht]; ring)
  have scalarC (v : ℂ) : S (C v) = C (σ v) := by simp [S]
  have common := map_dvd S div
  rw [map_pow,line,send,map_sub,map_mul,scalarC,(action i).1,send,scalarN,hq,ht] at common
  apply ((tn.isUnit.map (C : ℂ →+* MvPolynomial (Fin 3) ℂ)).dvd_mul_right).mp
  convert common using 1
  ring

/-- The five root members of the primitive pencil have the same exact order
on their respective coordinate lines. Each residual polynomial is nonzero
on its own line as a polynomial restriction. -/
theorem planeBranchCommonLineOrder (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    (a : Fin 5 → MvPolynomial (Fin 3) ℂ) (linear : ∀ i,(a i).IsHomogeneous 1)
    (prime : ∀ i,Prime (a i)) (coords : ∀ i, aeval (D.a ∘ I) (a i) = D.a i)
    {g : ℕ} {N L : MvPolynomial (Fin 3) ℂ} (dn : N.IsHomogeneous g) (dl : L.IsHomogeneous g)
    (cop : IsRelPrime N L) (live : aeval (D.a ∘ I) L ≠ 0)
    (ratio : aeval (D.a ∘ I) N = D.n * aeval (D.a ∘ I) L) :
    ∃ (v : ℕ) (Q : Fin 5 → MvPolynomial (Fin 3) ℂ), ∀ i,
      a i^v * Q i = N-C (D.θ i)*L ∧ ¬a i ∣ Q i := by
  let F (i) := N-C (D.θ i)*L
  have nonzero (i) : F i≠0 := by
    intro z
    have val := congrArg (aeval (R := ℂ) (D.a ∘ I)) z
    simp only [F,map_zero,map_sub,map_mul,aeval_C,ratio,sub_eq_zero] at val
    exact full.2.2.2 (mul_right_cancel₀ live val ▸ isAlgebraic_algebraMap _)
  have finite (i) := (prime i).finiteMultiplicity_iff_ne_zero.mpr (nonzero i)
  let v (i) := multiplicity (a i) (F i)
  have le (i j) : v i ≤ v j := (finite j).pow_dvd_iff_le_multiplicity.mp
    (rootPowerTransport D full I a linear coords dn dl cop live ratio i j (v i) (pow_multiplicity_dvd ..))
  choose Q eqn avoid using fun i => (finite i).exists_eq_pow_mul_and_not_dvd
  exact ⟨v 0,Q,fun i => ⟨by change a i^(v 0)*Q i=F i; rw [le_antisymm (le 0 i) (le i 0)]; exact (eqn i).symm,avoid i⟩⟩

end
end SquareFreeQuintic
