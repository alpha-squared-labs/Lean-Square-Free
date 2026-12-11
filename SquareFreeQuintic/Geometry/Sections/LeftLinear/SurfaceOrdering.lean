/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceJets
import Mathlib.Tactic

/-! The two five-cycle orbits of triples, and the effect of
reordering a moving section on its boundary coefficients. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section

/-- Edge numbers for positions 01, 02 and 12. Only distinct endpoints are used. -/
def surfaceEdgeNumber (i j : Fin 3) : Fin 3 :=
  if i+j = 1 then 0 else if i+j = 2 then 1 else 2

private def tripleOrder : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

private theorem tripleOrder_inj : ∀ s, Function.Injective (tripleOrder s) := by decide

private def triplePerm (s : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective _ ⟨tripleOrder_inj s,Finite.surjective_of_injective (tripleOrder_inj s)⟩

private theorem triplePerm_apply (s : Fin 6) (i : Fin 3) : triplePerm s i = tripleOrder s i := rfl

/-- Choose an orbit endpoint and order the shared pair. The edge shape is
the one required by the external quintic test. A single translation keeps
the shared pair as a set and replaces just the chosen endpoint. -/
private theorem tripleChartTable : ∀ (i : Fin 3 → Fin 5) (e : Fin 3 → Bool),
    Function.Injective i → (∃ k, e k = true) →
    ∃ s u : Fin 6, ∃ a : Fin 5,
      let η := tripleOrder s
      let J (j : Fin 3) := i (tripleOrder u j) + a
      let edge (j k : Fin 3) := e (surfaceEdgeNumber (η j) (η k))
      ((edge 0 1 = true ∧ (edge 0 2 = true ∨ edge 1 2 = true)) ∨
        (edge 0 1 = false ∧ edge 0 2 = false ∧ edge 1 2 = true)) ∧
      J 0 = i (η 0) ∧ J 2 = i (η 2) ∧ ∀ k, J 1 ≠ i k := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 8000000 in
  decide

theorem surfaceOrbitCharts (ρ : Equiv.Perm (Fin 5)) (I : Fin 3 ↪ Fin 5) (d : Fin 3 → ℂ)
    (hd : d ≠ 0) :
    ∃ η ν : Equiv.Perm (Fin 3), ∃ a : Fin 5,
      let J (j : Fin 3) := ρ (ρ.symm (I (ν j))+a)
      let edge (j k : Fin 3) := d (surfaceEdgeNumber (η j) (η k))
      ((edge 0 1 ≠ 0 ∧ (edge 0 2 ≠ 0 ∨ edge 1 2 ≠ 0)) ∨
        (edge 0 1 = 0 ∧ edge 0 2 = 0 ∧ edge 1 2 ≠ 0)) ∧
      J 0 = I (η 0) ∧ J 2 = I (η 2) ∧ J 1 ∉ Set.range I := by
  classical
  let i := ρ.symm ∘ I
  let e (k : Fin 3) := decide (d k ≠ 0)
  have h : ∃ k, e k = true := by
    by_contra! h
    apply hd
    funext k
    simpa [e] using h k
  obtain ⟨s,u,a,edges,h0,h2,hy⟩ := tripleChartTable i e (ρ.symm.injective.comp I.injective) h
  refine ⟨triplePerm s,triplePerm u,a,?_,?_,?_,?_⟩
  · simpa only [triplePerm_apply,e,decide_eq_true_eq,decide_eq_false_iff_not,not_not] using edges
  · simpa [i,triplePerm_apply] using congrArg ρ h0
  · simpa [i,triplePerm_apply] using congrArg ρ h2
  · rintro ⟨k,he⟩
    exact hy k (by simpa only [triplePerm_apply,i,Function.comp_apply,Equiv.symm_apply_apply] using congrArg ρ.symm he.symm)

/-- Each triple has a center and two endpoints in cyclic coordinates.
For either endpoint there is a translate in the same orbit that replaces
precisely that endpoint, fixing the two ordered shared positions. -/
theorem bilinearSurfaceOrbit (ρ : Equiv.Perm (Fin 5)) (I : Fin 3 ↪ Fin 5) :
    ∃ κ : Equiv.Perm (Fin 3), ∃ d : Fin 5, d ≠ 0 ∧
      ρ.symm (I (κ 0))+d = ρ.symm (I (κ 1)) ∧ ρ.symm (I (κ 1))+d = ρ.symm (I (κ 2)) ∧
      ∀ r ≠ κ 1, ∃ η ν : Equiv.Perm (Fin 3), ∃ shift : Fin 5,
        let J (i : Fin 3) := ρ (ρ.symm (I (ν i))+shift)
        η 1 = r ∧ J 1 ∉ Set.range I ∧ J 0 = I (η 0) ∧ J 2 = I (η 2) := by
  let f (j : Fin 3) := ρ.symm (I j)
  have arithmetic : ∀ f : Fin 3 → Fin 5, Function.Injective f →
      ∃ k : Fin 6, ∃ d : Fin 5, d ≠ 0 ∧ f (tripleOrder k 0)+d = f (tripleOrder k 1) ∧
        f (tripleOrder k 1)+d = f (tripleOrder k 2) := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 8000000 in
    decide
  have swapEndpoint : ∀ (f : Fin 3 → Fin 5) (k : Fin 6) (d : Fin 5) (r : Fin 3),
      d ≠ 0 → f (tripleOrder k 0)+d = f (tripleOrder k 1) → f (tripleOrder k 1)+d = f (tripleOrder k 2) →
      r ≠ tripleOrder k 1 → ∃ s t : Fin 6, ∃ h : Fin 5,
          tripleOrder s 1 = r ∧ (∀ j, f (tripleOrder t 1)+h ≠ f j) ∧
          f (tripleOrder t 0)+h = f (tripleOrder s 0) ∧ f (tripleOrder t 2)+h = f (tripleOrder s 2) := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 8000000 in
    set_option synthInstance.maxSize 4096 in
    decide
  obtain ⟨k,d,nd,l,r⟩ := arithmetic f (ρ.symm.injective.comp I.injective)
  refine ⟨triplePerm k,d,nd,l,r,fun i ne => ?_⟩
  obtain ⟨s,t,h,which,out,left,right⟩ := swapEndpoint f k d i nd l r ne
  refine ⟨triplePerm s,triplePerm t,h,which,?_,?_,?_⟩
  · rintro ⟨j,eqn⟩
    apply out j
    simpa only [f,triplePerm_apply,Equiv.symm_apply_apply] using congrArg ρ.symm eqn.symm
  · simpa only [f,triplePerm_apply,Equiv.apply_symm_apply] using congrArg ρ left
  · simpa only [f,triplePerm_apply,Equiv.apply_symm_apply] using congrArg ρ right

/-- The pullback of a section under a reordering of its coordinates and a
semilinear action on its constants. -/
def conjugateBiSection {h : ℕ} (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin h)) : BiPoly h ≃+* BiPoly h :=
  (MvPolynomial.mapEquiv _ σ).trans (MvPolynomial.renameEquiv ℂ (Equiv.sumCongr η.symm η.symm)).toRingEquiv

theorem conjugateBiSection_degree {h l s : ℕ} (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin h)) (P : BiPoly h)
    (hp : bidegree P l s) : bidegree (conjugateBiSection σ η P) l s := by
  let ψ := Equiv.sumCongr η.symm η.symm
  intro m hm
  change m ∈ (MvPolynomial.rename ψ (MvPolynomial.map σ.toRingHom P)).support at hm
  rw [MvPolynomial.support_rename_of_injective ψ.injective,MvPolynomial.support_map_of_injective P σ.injective] at hm
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
  have idx (i) : d.mapDomain ψ i = d (ψ.symm i) := by
    change d.mapDomain ψ.toEmbedding i = _
    rw [← Finsupp.embDomain_eq_mapDomain ψ.toEmbedding]
    simpa using Finsupp.embDomain_apply_self ψ.toEmbedding d (ψ.symm i)
  simp only [idx]
  change (∑ i, d (.inl (η i))) = l ∧ (∑ i, d (.inr (η i))) = s
  simpa only [Equiv.sum_comp η (fun i => d (.inl i)),Equiv.sum_comp η (fun i => d (.inr i))] using hp d hd

/-- Reordering both projective blocks pulls the Laurent coefficient back
by the inverse permutation. The torus center is reordered with the section. -/
theorem sectionBoundaryReorder {h : ℕ} (P : BiPoly h) (z : Fin h → ℂ) (e : Fin h → ℤ) (η : Equiv.Perm (Fin h)) :
    boundaryCoefficient (conjugateBiSection (RingEquiv.refl ℂ) η P) (z ∘ η) e =
      boundaryCoefficient P z (e ∘ η.symm) := by
  classical
  let ψ := Equiv.sumCongr η.symm η.symm
  have re : conjugateBiSection (RingEquiv.refl ℂ) η P = MvPolynomial.rename ψ P := by
    simp [conjugateBiSection,ψ]
  have idx (m : (Fin h ⊕ Fin h) →₀ ℕ) (i) : m.mapDomain ψ i = m (ψ.symm i) := by
    change m.mapDomain ψ.toEmbedding i = _
    rw [← Finsupp.embDomain_eq_mapDomain ψ.toEmbedding]
    simpa using Finsupp.embDomain_apply_self ψ.toEmbedding m (ψ.symm i)
  have prod : (∏ i, (z ∘ η) i ^ e i) = ∏ j, z j ^ (e ∘ η.symm) j := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using Equiv.prod_comp η (fun j => z j ^ (e ∘ η.symm) j)
  rw [re,boundaryCoefficient,boundaryCoefficient,prod,MvPolynomial.support_rename_of_injective ψ.injective]
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_image (fun _ _ _ _ h => (Finsupp.mapDomain_injective ψ.injective) h)]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_rename_mapDomain _ ψ.injective]
  apply if_congr _ rfl rfl
  simp only [idx]
  change (∀ i, (m (.inl (η i)) : ℤ)-2*(m (.inr (η i)) : ℤ) = e i) ↔
    ∀ i, (m (.inl i) : ℤ)-2*(m (.inr i) : ℤ) = e (η.symm i)
  exact ⟨fun h i => by simpa using h (η.symm i),fun h i => by simpa using h (η i)⟩

private def pairIndices : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

private def edgeChange (η : Fin 3 → Fin 3) (i k : Fin 3) : ℤ :=
  let u := η (pairIndices i).1
  let w := η (pairIndices i).2
  if surfaceEdgeNumber u w = k then (if u < w then 1 else -1) else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem permutedColumnTable : ∀ (η : Fin 3 → Fin 3), Function.Injective η → ∀ c : Fin 18,
    ∃ d : Fin 18, (∀ i, surfaceBoundaryColumn d (η i) = surfaceBoundaryColumn c i) ∧
    ∀ k, ∑ j, surfaceEdgeCoefficient c j * edgeChange η j k = surfaceEdgeCoefficient d k := by decide

/-- Reindex, keeping the signs on oriented edges. The very same
permutation both preserves the coefficient limits and
produces one of the four shapes in the external Newton test. -/
theorem surfaceReorderedLimit (P : ℕ → BiPoly 3) (z : ℕ → Fin 3 → ℂ) (s : ℕ → ℂ)
    (v : ExponentBox 3 1 2 → ℂ) (d : Fin 3 → ℂ) (η : Equiv.Perm (Fin 3))
    (lim : ∀ e, Tendsto (fun t => s t * boundaryCoefficient (P t) (z t) (exponent (l := 1) (s := 2) e)) atTop (𝓝 (v e)))
    (edges : ∀ c, v (surfaceBoundaryColumn c) = ∑ i, (surfaceEdgeCoefficient c i : ℂ)* d i)
    (shape : let edge i j := d (surfaceEdgeNumber (η i) (η j))
             (edge 0 1 ≠ 0 ∧ (edge 0 2 ≠ 0 ∨ edge 1 2 ≠ 0)) ∨
             (edge 0 1 = 0 ∧ edge 0 2 = 0 ∧ edge 1 2 ≠ 0)) :
    let H t := conjugateBiSection (RingEquiv.refl ℂ) η (P t)
    let v' (e : ExponentBox 3 1 2) := v (e ∘ η.symm)
    (∀ e, Tendsto (fun t => s t * boundaryCoefficient (H t) (z t ∘ η) (exponent (l := 1) (s := 2) e)) atTop (𝓝 (v' e))) ∧
    ∃ d' : Fin 3 → ℂ, (∀ c, v' (surfaceBoundaryColumn c) = ∑ i, (surfaceEdgeCoefficient c i : ℂ)* d' i) ∧
      ((d' 0 ≠ 0 ∧ (d' 1 ≠ 0 ∨ d' 2 ≠ 0)) ∨ (d' 0 = 0 ∧ d' 1 = 0 ∧ d' 2 ≠ 0)) := by
  intro H v'
  let d' (i : Fin 3) := ∑ k, (edgeChange η i k : ℂ)*d k
  refine ⟨fun e => ?_,d',fun c => ?_,?_⟩
  · dsimp only [H,v']
    simp_rw [sectionBoundaryReorder]
    rw [show exponent (l := 1) (s := 2) e ∘ η.symm = exponent (l := 1) (s := 2) (e ∘ η.symm) from rfl]
    exact lim _
  · obtain ⟨c',hcol,hint⟩ := permutedColumnTable η η.injective c
    have eqn : surfaceBoundaryColumn c ∘ η.symm = surfaceBoundaryColumn c' := funext fun i => by simpa using (hcol (η.symm i)).symm
    dsimp only [v']
    rw [eqn,edges]
    dsimp only [d']
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm (f := fun i k => (surfaceEdgeCoefficient c i : ℂ) * (edgeChange η i k : ℂ) * d k)]
    simp only [← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact_mod_cast (hint k).symm
  · have zero (i : Fin 3) : d' i = 0 ↔ d (surfaceEdgeNumber (η (pairIndices i).1) (η (pairIndices i).2)) = 0 := by
      simp only [d',edgeChange,Int.cast_ite,Int.cast_one,Int.cast_neg,Int.cast_zero,ite_mul,zero_mul,one_mul,
        neg_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      split <;> simp
    simpa only [ne_eq,zero,show pairIndices 0 = (0,1) by decide,show pairIndices 1 = (0,2) by decide,show pairIndices 2 = (1,2) by decide] using shape

end
end SquareFreeQuintic
