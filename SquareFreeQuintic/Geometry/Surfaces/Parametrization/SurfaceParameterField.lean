/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.SegreHilbertNormalization

/-! Rational recovery on the parameter surface,
including every positive Segre–Veronese ray. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset IntermediateField
noncomputable section

/-- On the parameter chart where all factors are nonzero, the joint
coordinate ratios recover n and v. The image in every positive bidegree
therefore has the very same function field as the parameter surface. -/
theorem diagonalSurfaceSegreField {K : Type*} [Field K] [Algebra ℂ K]
    (θ A B : Fin 5 → ℂ) (n v : K) (θne : θ 0 ≠ θ 1)
    (det : A 0*B 1-A 1*B 0 ≠ 0) (p r : ℕ) (hp : 0<p) (hr : 0<r) :
    let c := algebraMap ℂ K
    let q := fun i => n-c (θ i)
    let u := fun i => c (A i)+c (B i)*v
    let a := surfaceClearedRatios q u
    let b := surfaceClearedRatios (fun i => u i^2) q
    (∀ i, q i ≠ 0 ∧ u i ≠ 0) →
    adjoin ℂ (Set.range (segreRayCoordinates (fun i => a i/a 0) (fun i => b i/b 0) p r)) =
      adjoin ℂ ({n,v} : Set K) := by
  intro c q u a b live
  let S := adjoin ℂ (Set.range (fun i => a i/a 0) ∪ Set.range (fun i => b i/b 0))
  let E := adjoin ℂ ({n,v} : Set K)
  have nzA (i) : a i ≠ 0 := mul_ne_zero (live i).1 (prod_ne_zero_iff.mpr fun j _ => (live j).2)
  have nzB (i) : b i ≠ 0 := mul_ne_zero (pow_ne_zero _ (live i).2) (prod_ne_zero_iff.mpr fun j _ => (live j).1)
  rw [segreRayGenerated _ _ (0 : Fin 5) ⟨div_self (nzA 0),div_self (nzB 0)⟩ p r hp hr]
  change S = E
  apply le_antisymm
  · have qmem (i) : q i ∈ E := E.sub_mem (mem_adjoin_pair_left ℂ n v) (E.algebraMap_mem _)
    have umem (i) : u i ∈ E := E.add_mem (E.algebraMap_mem _) (E.mul_mem (E.algebraMap_mem _) (mem_adjoin_pair_right ℂ n v))
    have amem (i) : a i ∈ E := E.mul_mem (qmem i) (prod_mem fun j _ => umem j)
    have bmem (i) : b i ∈ E := by
      change u i^2*(∏ j ∈ univ.erase i, q j) ∈ E
      exact E.mul_mem (pow_mem (umem i) (2 : ℕ)) (prod_mem fun j _ => qmem j)
    apply adjoin_le_iff.mpr
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact E.div_mem (amem i) (amem 0)
    · exact E.div_mem (bmem i) (bmem 0)
  · let X := a 1/a 0
    let Y := b 1/b 0
    have hx : X ∈ S := subset_adjoin ℂ _ (Or.inl ⟨1,rfl⟩)
    have hy : Y ∈ S := subset_adjoin ℂ _ (Or.inr ⟨1,rfl⟩)
    have aProd (i) : a i*u i = q i*∏ j, u j := by
      rw [← prod_erase_mul _ _ (mem_univ i)]; exact mul_assoc ..
    have bProd (i) : b i*q i = u i^2*∏ j, q j := by
      rw [← prod_erase_mul _ _ (mem_univ i)]; exact mul_assoc ..
    have ax : X*(u 1*q 0) = q 1*u 0 := by
      dsimp only [X]; field_simp [nzA 0]; linear_combination (q 0)*aProd 1-(q 1)*aProd 0
    have byy : Y*(q 1*u 0^2) = u 1^2*q 0 := by
      dsimp only [Y]; field_simp [nzB 0]; linear_combination (u 0)^2*bProd 1-(u 1)^2*bProd 0
    have uRatio : X*Y = u 1/u 0 := by
      field_simp [(live 0).2]
      apply mul_right_cancel₀ (mul_ne_zero (live 1).2 (live 0).1)
      linear_combination (Y*u 0)*ax + byy
    have qRatio : X*(X*Y) = q 1/q 0 := by
      rw [uRatio]; field_simp [(live 0).1,(live 0).2]; linear_combination ax
    have um : u 1/u 0 ∈ S := uRatio ▸ S.mul_mem hx hy
    have qm : q 1/q 0 ∈ S := qRatio ▸ S.mul_mem hx (S.mul_mem hx hy)
    have nq : q 1/q 0 ≠ 1 := by
      intro h
      have eqn := (div_eq_iff (live 0).1).mp h
      apply θne; apply c.injective
      dsimp only [q] at eqn; linear_combination eqn
    have vu : (u 1/u 0)*c (B 0)-c (B 1) ≠ 0 := by
      intro h
      apply det; apply c.injective
      rw [map_sub,map_mul,map_mul,map_zero]
      field_simp [(live 0).2] at h
      dsimp only [u] at h; linear_combination -h
    have nval : n=(q 1/q 0*c (θ 0)-c (θ 1))/(q 1/q 0-1) := by
      apply (eq_div_iff (sub_ne_zero.mpr nq)).2
      have h := div_mul_cancel₀ (q 1) (live 0).1
      change (q 1/q 0)*(n-c (θ 0))=n-c (θ 1) at h
      linear_combination h
    have vval : v=(c (A 1)-(u 1/u 0)*c (A 0))/((u 1/u 0)*c (B 0)-c (B 1)) := by
      apply (eq_div_iff vu).2
      have h := div_mul_cancel₀ (u 1) (live 0).2
      change (u 1/u 0)*(c (A 0)+c (B 0)*v)=c (A 1)+c (B 1)*v at h
      linear_combination h
    apply adjoin_le_iff.mpr
    rintro t (h|h)
    · subst t; rw [nval]; exact S.div_mem (S.sub_mem (S.mul_mem qm (S.algebraMap_mem _)) (S.algebraMap_mem _)) (S.sub_mem qm S.one_mem)
    · change t=v at h; subst t; rw [vval]
      exact S.div_mem (S.sub_mem (S.algebraMap_mem _) (S.mul_mem um (S.algebraMap_mem _)))
        (S.sub_mem (S.mul_mem um (S.algebraMap_mem _)) (S.algebraMap_mem _))

open Polynomial

/-- At the generic point of the actual polynomial parameter surface the
fractions of its positive Segre coordinates generate the whole rational
function field, with no chart nonvanishing assumptions. -/
theorem diagonalSurfaceGenericDegreeOne (θ A B : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (separate : ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) (p r : ℕ) (hp : 0<p) (hr : 0<r) :
    let R := ℂ[X][X]
    let K := FractionRing R
    let f := algebraMap R K
    let S := diagonalSurfaceSections θ A B
    adjoin ℂ (Set.range (segreRayCoordinates (fun i => f (S.1 i)/f (S.1 0))
      (fun i => f (S.2 i)/f (S.2 0)) p r)) = ⊤ := by
  intro R K f S
  let n := f (C X)
  let v := f X
  let c := algebraMap ℂ K
  have fc (z : ℂ) : f (C (C z)) = c z := rfl
  let q (i : Fin 5) : R := C (X-C (θ i))
  let u (i : Fin 5) : R := C (C (A i))+C (C (B i))*X
  have fq (i) : f (q i) = n-c (θ i) := by simp only [q,map_sub,n,fc]
  have fu (i) : f (u i) = c (A i)+c (B i)*v := by simp only [u,map_add,map_mul,v,fc]
  have fi : Function.Injective f := IsFractionRing.injective R K
  have live (i) : n-c (θ i) ≠ 0 ∧ c (A i)+c (B i)*v ≠ 0 := by
    rw [← fq,← fu]
    refine ⟨(map_ne_zero_iff f fi).mpr (C_ne_zero.mpr (X_sub_C_ne_zero _)),
      (map_ne_zero_iff f fi).mpr ?_⟩
    intro eqn
    have az : A i = 0 := by
      have h := congrArg (fun z : ℂ[X][X] => z.coeff 0) eqn
      change (C (C (A i))+C (C (B i))*X : ℂ[X][X]).coeff 0 = (0 : ℂ[X][X]).coeff 0 at h
      simpa [coeff_add,coeff_mul_X] using h
    have bz : B i = 0 := by
      have h := congrArg (fun z : ℂ[X][X] => z.coeff 1) eqn
      change (C (C (A i))+C (C (B i))*X : ℂ[X][X]).coeff 1 = (0 : ℂ[X][X]).coeff 1 at h
      simpa [coeff_add,coeff_mul_X,coeff_C] using h
    obtain ⟨j,ne⟩ := exists_ne i
    exact separate i j ne.symm (by rw [az,bz]; ring)
  have idA (i) : f (S.1 i) = surfaceClearedRatios (fun i => n-c (θ i)) (fun i => c (A i)+c (B i)*v) i := by
    change f ((C X - C (C (θ i)))*∏ j ∈ univ.erase i,u j)=_
    simp only [surfaceClearedRatios,map_mul,map_sub,map_prod,fu,fc,n]
  have idB (i) : f (S.2 i) = surfaceClearedRatios (fun i => (c (A i)+c (B i)*v)^2) (fun i => n-c (θ i)) i := by
    change f ((u i)^2*∏ j ∈ univ.erase i,(C X-C (C (θ j))))=_
    simp only [surfaceClearedRatios,map_mul,map_pow,map_prod,fu,map_sub,fc,n]
  simp_rw [idA,idB]
  rw [diagonalSurfaceSegreField θ A B n v (distinct.ne (by decide)) (separate 0 1 (by decide)) p r hp hr live]
  let E := adjoin ℂ ({n,v} : Set K)
  have polynomials {T : Type} [CommRing T] (g : T[X] →+* K)
      (coeffs : ∀ t, g (C t) ∈ E) (var : g X ∈ E) (P : T[X]) : g P ∈ E := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact E.add_mem ha hb
    | monomial d a => rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]; exact E.mul_mem (coeffs a) (pow_mem var d)
  have inner (P : ℂ[X]) : f (C P) ∈ E :=
    polynomials (f.comp C) (fun z => E.algebraMap_mem z) (mem_adjoin_pair_left ℂ n v) P
  apply top_unique
  intro t _
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective R t
  exact E.div_mem (polynomials f inner (mem_adjoin_pair_right ℂ n v) x)
    (polynomials f inner (mem_adjoin_pair_right ℂ n v) y)

end
end SquareFreeQuintic
