/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineLocal
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineLocal
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-! Clearing the two pivot denominators for intersections and annihilator ideals. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ

private theorem cancelPivot {S : Type*} [CommRing S] (u : Sˣ) (z : S) : (↑u⁻¹*z)*(u:S)=z := by
  rw [mul_comm (↑u⁻¹:S) z,mul_assoc,Units.inv_mul, mul_one]

/-- Membership of a dehomogenized form in the chart ideal is precisely membership
in the original ideal after multiplication by a power of the two pivots. -/
theorem coneAffineSaturation (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (I : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5)) {a b : ℕ} {F : BiPoly 5} (deg : bidegree F a b) :
    let δ := coneAffineDehom p q idx
    let w := (X (.inl p)*X (.inr q) : BiPoly 5)
    δ F∈I.map δ.toRingHom ↔ ∃ n : ℕ,w^n*F∈I := by
  intro δ w
  let S := Localization.Away w
  let ρ := algebraMap (BiPoly 5) S
  let l (i : Fin 5) := ρ (X (.inl i))
  let r (i : Fin 5) := ρ (X (.inr i))
  have unit : IsUnit (l p*r q) := by
    rw [show l p*r q=ρ w from (map_mul ρ _ _).symm]
    exact IsLocalization.Away.algebraMap_isUnit w
  obtain ⟨u,hu⟩ := isUnit_of_mul_isUnit_left unit
  obtain ⟨v,hv⟩ := isUnit_of_mul_isUnit_right unit
  let k : A₈ →+* S := eval₂Hom (ρ.comp C)
    (Sum.elim (fun i => ↑u⁻¹*l (p.succAbove i)) (fun j => ↑v⁻¹*r (q.succAbove j)) ∘ idx.symm)
  let ψ : MvPolynomial Bool A₈ →+* S := eval₂Hom k (fun t => if t then (v:S) else (u:S))
  have lval (i) : k (fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i)*(u:S)=l i := by
    rcases p.eq_self_or_eq_succAbove i with rfl|⟨j,rfl⟩
    · simpa [fibreBoundaryAffineBlock] using hu
    · simp [fibreBoundaryAffineBlock,k,cancelPivot]
  have rval (i) : k (fibreBoundaryAffineBlock q (idx ∘ Sum.inr) i)*(v:S)=r i := by
    rcases q.eq_self_or_eq_succAbove i with rfl|⟨j,rfl⟩
    · simpa [fibreBoundaryAffineBlock] using hv
    · simp [fibreBoundaryAffineBlock,k,cancelPivot]
  have comp : ψ.comp (coneAffineScale p q idx)=ρ := by
    apply ringHom_ext
    · intro c; simp [ψ,k,coneAffineScale,coneScaleEval]
    · rintro (i|i) <;> simp [ψ,coneAffineScale,coneScaleEval,lval,rval,l,r]
  have form {G : BiPoly 5} {i j : ℕ} (dG : bidegree G i j) : ρ G=k (δ G)*(u:S)^i*(v:S)^j := by
    calc
      _ = ψ (coneAffineScale p q idx G) := DFunLike.congr_fun comp.symm G
      _ = _ := by rw [chartMonomial p q idx dG]; simp [ψ,δ]
  let L := I.map ρ
  have test {G : BiPoly 5} {i j : ℕ} (dG : bidegree G i j) : ρ G∈L ↔ k (δ G)∈L := by
    rw [form dG,L.mul_unit_mem_iff_mem (v.isUnit.pow j),L.mul_unit_mem_iff_mem (u.isUnit.pow i)]
  have sub : I.map δ.toRingHom≤L.comap k := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact homogeneousLe hi fun G _ _ dg mem => (test dg).mp (Ideal.mem_map_of_mem ρ mem)
  constructor
  · intro mem
    have val := (test deg).mpr (sub mem)
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers w) S I F).mp val
    exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩
    have mapped := Ideal.mem_map_of_mem δ.toRingHom hn
    simpa [δ,w,coneAffineDehom,fibreBoundaryAffineBlock] using mapped

/-- Intersections of homogeneous ideals commute with passing to a double affine chart. -/
theorem coneAffineIdealInf (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (I J : Ideal (BiPoly 5))
    (hi : I.IsHomogeneous (coneDegreeSpace 5)) (hj : J.IsHomogeneous (coneDegreeSpace 5)) :
    let δ := (coneAffineDehom p q idx).toRingHom
    (I⊓J).map δ=I.map δ⊓J.map δ := by
  intro δ
  apply le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right))
  intro H mem
  obtain ⟨_,F,deg,rfl⟩ := coneAffineHomogeneousLift p q idx H
  obtain ⟨i,hi'⟩ := (coneAffineSaturation p q idx I hi deg).mp mem.1
  obtain ⟨j,hj'⟩ := (coneAffineSaturation p q idx J hj deg).mp mem.2
  apply (coneAffineSaturation p q idx (I⊓J) (hi.inf hj) deg).mpr
  exact ⟨j+i,by rw [pow_add,mul_assoc]; exact I.mul_mem_left _ hi',
    by rw [Nat.add_comm,pow_add,mul_assoc]; exact J.mul_mem_left _ hj'⟩

/-- The chart ideal of a colon by a single bihomogeneous equation is the
ordinary affine colon, including when either equation has zero divisors. -/
theorem coneAffineIdealColon (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (I : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5)) {a b : ℕ} {g : BiPoly 5} (dg : bidegree g a b) :
    let δ := (coneAffineDehom p q idx).toRingHom
    (I.colon {g}).map δ=(I.map δ).colon {δ g} := by
  intro δ
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro F mem
    apply Submodule.mem_colon_singleton.mpr
    change δ F*δ g∈I.map δ
    rw [←map_mul]
    exact Ideal.mem_map_of_mem δ (Submodule.mem_colon_singleton.mp mem)
  · intro H mem
    obtain ⟨n,F,deg,rfl⟩ := coneAffineHomogeneousLift p q idx H
    have prod : bidegree (F*g) (n+a) (n+b) := by
      apply (bidegree_iff_coneWeight _).mpr
      change IsWeightedHomogeneous coneBlockWeight (F*g) (((n+a:ℕ):ℤ),((n+b:ℕ):ℤ))
      simpa only [Nat.cast_add,Prod.mk_add_mk] using
        ((bidegree_iff_coneWeight F).mp deg).mul ((bidegree_iff_coneWeight g).mp dg)
    have memprod : δ (F*g)∈I.map δ := by rw [map_mul]; exact Submodule.mem_colon_singleton.mp mem
    obtain ⟨i,hit⟩ := (coneAffineSaturation p q idx I hi prod).mp memprod
    let w := (X (.inl p)*X (.inr q) : BiPoly 5)
    have col : w^i*F ∈ I.colon {g} := Submodule.mem_colon_singleton.mpr (by simpa [mul_assoc,w] using hit)
    simpa [δ,w,coneAffineDehom,fibreBoundaryAffineBlock] using Ideal.mem_map_of_mem δ col

end
end SquareFreeQuintic
