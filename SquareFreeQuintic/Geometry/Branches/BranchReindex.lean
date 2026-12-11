/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry

/-! Changing the ordering of the embeddings also changes the two axes
used to normalize the generic point. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem ratioField (a : Fin 5 → K) (zero : a 0=1) (live : ∀ i,a i≠0) (π : Equiv.Perm (Fin 5)) :
    blockField (fun i => a (π i)/a (π 0))=blockField a := by
  let x (i) := a (π i)/a (π 0)
  have gen (i) : x i∈blockField x := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have old (i) : a i∈blockField a := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩; exact (blockField a).div_mem (old _) (old _)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have h := (blockField x).div_mem (gen (π.symm i)) (gen (π.symm 0))
    change a i∈blockField x
    simpa only [x,Equiv.apply_symm_apply,div_div_div_cancel_right₀ (live _),zero,div_one] using h

/-- Relabel and renormalize a rationally descended branch. Its descent
action is conjugated by the relabeling permutation. -/
def reindexedBranch (D : Branch K) (π : Equiv.Perm (Fin 5)) : Branch K where
  f := D.f
  quintic := D.quintic
  θ := D.θ ∘ π
  distinct := D.distinct.comp π.injective
  roots i := D.roots (π i)
  a i := D.a (π i)/D.a (π 0)
  b i := D.b (π i)/D.b (π 0)
  n := D.n
  unitCoords i := ⟨div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1,div_ne_zero (D.unitCoords _).2 (D.unitCoords _).2⟩
  normalized := ⟨div_self (D.unitCoords _).1,div_self (D.unitCoords _).2⟩
  incidence i := by
    dsimp only [Function.comp_apply]
    rw [←D.incidence (π 0),←D.incidence (π i),div_pow]
    field_simp [(D.unitCoords (π 0)).1,(D.unitCoords (π 0)).2]
  generated := by
    have gen := D.generated
    rw [IntermediateField.adjoin_union] at gen ⊢
    change blockField _ ⊔ blockField _=⊤
    rwa [ratioField D.a D.normalized.1 (fun i => (D.unitCoords i).1) π,
      ratioField D.b D.normalized.2 (fun i => (D.unitCoords i).2) π]
  descent σ := by
    obtain ⟨ρ,τ,scalar,time,rows⟩ := D.descent σ
    refine ⟨(π.trans ρ).trans π.symm,τ,scalar,time,fun i => ?_⟩
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,map_div₀,(rows _).1,(rows _).2.1,(rows _).2.2,
      div_div_div_cancel_right₀ (D.unitCoords _).1,div_div_div_cancel_right₀ (D.unitCoords _).2,and_self]

/-- Permuting both blocks and choosing new axes preserves the Hilbert
function at every bidegree. -/
theorem reindexedBranchHilbert (D : Branch K) (π : Equiv.Perm (Fin 5)) (n s : ℕ) :
    biHilbert (reindexedBranch D π).a (reindexedBranch D π).b n s=biHilbert D.a D.b n s := by
  have perm (a b : Fin 5 → K) (ρ : Equiv.Perm (Fin 5)) :
      biMonomialValues (a ∘ ρ) (b ∘ ρ) n s ⊆ biMonomialValues a b n s := by
    rintro _ ⟨I,J,ni,sj,rfl⟩
    refine ⟨I ∘ ρ.symm,J ∘ ρ.symm,?_,?_,?_⟩
    · simpa only [Function.comp_apply,Equiv.sum_comp] using ni
    · simpa only [Function.comp_apply,Equiv.sum_comp] using sj
    · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
        Equiv.prod_comp ρ (fun i => a i^I (ρ.symm i)*b i^J (ρ.symm i))
  have same : biMonomialValues (D.a ∘ π) (D.b ∘ π) n s=biMonomialValues D.a D.b n s := by
    apply Set.Subset.antisymm (perm ..)
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using perm (D.a ∘ π) (D.b ∘ π) π.symm
  have scale := biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id (D.a ∘ π) (D.b ∘ π)
    (reindexedBranch D π).a (reindexedBranch D π).b (D.a (π 0)) (D.b (π 0)) (D.unitCoords _).1 (D.unitCoords _).2
    (fun i => by change _=D.a (π 0)*(D.a (π i)/D.a (π 0)); field_simp [(D.unitCoords _).1]; rfl)
    (fun i => by change _=D.b (π 0)*(D.b (π i)/D.b (π 0)); field_simp [(D.unitCoords _).2]; rfl) n s
  rw [←scale,biHilbert,biHilbert,same]

/-- Full projection dimensions and nonconstant time persist under relabeling. -/
theorem reindexedBranchFullProjections (D : Branch K) (π : Equiv.Perm (Fin 5)) (full : fullProjections D 2) :
    fullProjections (reindexedBranch D π) 2 := by
  change _ ∧ Algebra.trdeg ℂ (blockField (fun i => D.a (π i)/D.a (π 0)))=_ ∧
      Algebra.trdeg ℂ (blockField (fun i => D.b (π i)/D.b (π 0)))=_ ∧ _
  rw [ratioField D.a D.normalized.1 (fun i => (D.unitCoords i).1),
      ratioField D.b D.normalized.2 (fun i => (D.unitCoords i).2)]
  exact full

/-- Full projections and the original mixed coefficients survive a change
of ordering, including a change of the normalization coordinate. -/
theorem reindexedBranchSurface (D : Branch K) (π : Equiv.Perm (Fin 5)) {d : ℕ → ℕ}
    (full : fullProjections D 2) (mixed : MixedDegrees D 2 d) :
    fullProjections (reindexedBranch D π) 2 ∧ MixedDegrees (reindexedBranch D π) 2 d := by
  constructor
  · exact reindexedBranchFullProjections D π full
  · intro a b ap bp
    simpa only [reindexedBranchHilbert] using (show _ from mixed a b ap bp)

/-- A point of the original double cone remains a point of the reordered
cone after any separate change of scale in its two complex blocks. -/
theorem reindexedBranchConePoint (D : Branch K) (π : Equiv.Perm (Fin 5)) (a b : Fin 5 → ℂ)
    (point : Sum.elim a b∈zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) (u v : ℂ) :
    Sum.elim (fun i => u*a (π i)) (fun i => v*b (π i))∈
      zeroLocus ℂ (imageIdeal (reindexedBranch D π) (Function.Embedding.refl _)) := by
  let J := Function.Embedding.refl (Fin 5)
  let new := reindexedBranch D π
  let cone (Z : Branch K) := eval₂Hom (C.comp (algebraMap ℂ K))
    (Sum.elim (fun i => C (Z.a i)*X false) (fun i => C (Z.b i)*X true))
  let changeVars : BiPoly 5 →+* BiPoly 5 := eval₂Hom C
    (Sum.elim (fun i => C u*X (.inl (π i))) (fun i => C v*X (.inr (π i))))
  let axis (t : Bool) : MvPolynomial Bool K := if t then
    C (algebraMap ℂ K v*D.b (π 0))*X true else C (algebraMap ℂ K u*D.a (π 0))*X false
  let scales := eval₂Hom C axis
  have transport : (cone D).comp changeVars=scales.comp (cone new) := by
    apply ringHom_ext
    · intro c; simp [cone,changeVars,scales]
    · intro t
      cases t with
      | inl i =>
        simp [cone,changeVars,scales,axis,new,reindexedBranch,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
        left; rw [←map_mul,mul_inv_cancel₀ (D.unitCoords (π 0)).1,map_one,mul_one]
      | inr i =>
        simp [cone,changeVars,scales,axis,new,reindexedBranch,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
        left; rw [←map_mul,mul_inv_cancel₀ (D.unitCoords (π 0)).2,map_one,mul_one]
  intro P hp
  change cone new P=0 at hp
  have lift : changeVars P ∈ imageIdeal D J := by
    change (cone D).comp changeVars P=0
    rw [transport,RingHom.comp_apply,hp,map_zero]
  have val := point _ lift
  change eval (Sum.elim a b) (changeVars P)=0 at val
  change eval (Sum.elim (fun i => u*a (π i)) (fun i => v*b (π i))) P=0
  have ev : (eval (Sum.elim a b)).comp changeVars =
      eval (Sum.elim (fun i => u*a (π i)) (fun i => v*b (π i))) := by
    apply ringHom_ext
    · intro c; simp [changeVars]
    · intro t; cases t <;> simp [changeVars]
  exact (DFunLike.congr_fun ev P).symm.trans val

end
end SquareFreeQuintic
