/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryLocalMonic
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportTransport

/-! The multiplicity of the full three-equation incidence ideal at boundary components. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial IsLocalRing
noncomputable section

/-- The newly adjoined local support coordinate. -/
def fibreBoundarySupportVariable (R : Type) [CommRing R] [IsLocalRing R] : fibreBoundarySupportLocalRing R :=
  algebraMap R[X] _ X

private theorem stepEquations {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) (a : R) (h : ℕ) :
    let S := fibreBoundarySupportLocalRing R
    let g := algebraMap R S
    fibreBoundarySupportStepIdeal I a h =
      I.map g ⊔ Ideal.span {fibreBoundarySupportVariable R ^h - g a} := by
  intro S g
  unfold fibreBoundarySupportStepIdeal
  rw [Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_sub,map_pow]
  rfl

/-- The incidence ideal in the actual one-coordinate local extension over a vertex. -/
def fibreBoundaryVertexIncidenceIdeal {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (θ : Fin 5 → ℂ) (ι : Fin 4 ↪ Fin 5) (u : Fin 5 → R) (b : Fin 4 → R) (d : ℕ) :
    Ideal (fibreBoundarySupportLocalRing R) :=
  let g := Algebra.algHom ℂ R (fibreBoundarySupportLocalRing R)
  fibreBoundaryIncidenceAt θ (g ∘ u) (Function.extend ι (g ∘ b) (fun _ => fibreBoundarySupportVariable R)) d

/-- The incidence ideal in the two-coordinate local extension at a line generic point.
The p-th support coordinate is adjoined first. -/
def fibreBoundaryLineIncidenceIdeal {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (θ : Fin 5 → ℂ) (ι : Fin 3 ↪ Fin 5) (u : Fin 5 → R) (b : Fin 3 → R) (p : Fin 5) (d : ℕ) :
    Ideal (fibreBoundarySupportLocalRing (fibreBoundarySupportLocalRing R)) :=
  let S := fibreBoundarySupportLocalRing R
  let T := fibreBoundarySupportLocalRing S
  let f := Algebra.algHom ℂ R S
  let g := Algebra.algHom ℂ S T
  let l := g.comp f
  let y (i : Fin 5) := if i=p then g (fibreBoundarySupportVariable R) else fibreBoundarySupportVariable S
  fibreBoundaryIncidenceAt θ (l ∘ u) (Function.extend ι (l ∘ b) y) d

/-- At a vertex the support has one coordinate. In the local chart the
three original incidence equations have multiplicity h d² μ. -/
theorem fibreBoundaryVertexIncidenceWeight {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra ℂ R] (θ : Fin 5 → ℂ) (ι : Fin 4 ↪ Fin 5) (o j : Fin 4)
    (distinct : θ (ι j) ≠ θ (ι o)) (u : Fin 5 → R) (b : Fin 4 → R) (p : Fin 5)
    (hp : p ∉ Set.range ι) (support : ∀ i ∉ Set.range ι,i=p)
    (small : ∀ i,u (ι i) ∈ maximalIdeal R) (units : ∀ i ∉ Set.range ι,IsUnit (u i))
    (d h μ : ℕ) (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2))
    (primary : maximalIdeal R ≤ (fibreBoundaryOmittedIdeal θ ι o j u b d h).radical)
    (old : fibreBoundaryParameterWeight (fibreBoundaryOmittedIdeal θ ι o j u b d h) 2 (d^2*μ)) :
    fibreBoundaryParameterWeight (fibreBoundaryVertexIncidenceIdeal θ ι u b d) 3 (h*(d^2*μ)) := by
  let S := fibreBoundarySupportLocalRing R
  let g := Algebra.algHom ℂ R S
  let v := Function.extend ι (g ∘ b) (fun _ => fibreBoundarySupportVariable R)
  change fibreBoundaryParameterWeight (fibreBoundaryIncidenceAt θ (g ∘ u) v d) _ _
  let Q := fibreBoundaryOmittedIdeal θ ι o j u b d h
  let a := fibreBoundarySupportRadicand θ ι o j u b d h
  have compatible (i) : v (ι i) = g (b i) := ι.injective.extend_apply ..
  have ⟨ideal,vanish⟩ := fibreBoundaryIncidenceSupportTransport g θ ι o j distinct u b v compatible
    (maximalIdeal R) small units d h orientation
  have z := Function.extend_apply' (f := (ι : Fin 4 → Fin 5)) (g ∘ b) (fun _ => fibreBoundarySupportVariable R) p hp
  have image : (Set.range fun i : {i : Fin 5 // i ∉ Set.range ι} => v i.val^h - g (a i.val)) =
      {fibreBoundarySupportVariable R ^h - g (a p)} := by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      change v i.val^h - g (a i.val) = _
      rw [support i.val i.property]
      exact congrArg (fun w : S => w^h-g (a p)) z
    · rintro (rfl : t = _)
      exact ⟨⟨p,hp⟩,congrArg (fun w : S => w^h-g (a p)) z⟩
  have eqn : fibreBoundaryIncidenceAt θ (g ∘ u) v d = fibreBoundarySupportStepIdeal Q (a p) h :=
    ideal.trans ((congrArg (fun s : Set S => Q.map g.toRingHom ⊔ Ideal.span s) image).trans (stepEquations Q (a p) h).symm)
  rw [eqn]
  have pos : 0<h := by rcases orientation with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  exact fibreBoundaryLocalMonicWeight Q primary (a p) (vanish p) h pos 2 (d^2*μ) (Or.inr rfl) old

/-- At the generic point of a coordinate line the support has two
coordinates. In the double local chart the original incidence ideal has
multiplicity h² d μ, including for a singular base. -/
theorem fibreBoundaryLineIncidenceWeight {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra ℂ R] (θ : Fin 5 → ℂ) (ι : Fin 3 ↪ Fin 5) (o j : Fin 3)
    (distinct : θ (ι j) ≠ θ (ι o)) (u : Fin 5 → R) (b : Fin 3 → R) (p q : Fin 5) (pq : p ≠ q)
    (hp : p ∉ Set.range ι) (hq : q ∉ Set.range ι) (support : ∀ i ∉ Set.range ι,i=p ∨ i=q)
    (small : ∀ i,u (ι i) ∈ maximalIdeal R) (units : ∀ i ∉ Set.range ι,IsUnit (u i))
    (d h μ : ℕ) (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2))
    (primary : maximalIdeal R ≤ (fibreBoundaryOmittedIdeal θ ι o j u b d h).radical)
    (old : fibreBoundaryParameterWeight (fibreBoundaryOmittedIdeal θ ι o j u b d h) 1 (d*μ)) :
    fibreBoundaryParameterWeight (fibreBoundaryLineIncidenceIdeal θ ι u b p d) 3 (h^2*d*μ) := by
  let S := fibreBoundarySupportLocalRing R
  let T := fibreBoundarySupportLocalRing S
  let f := Algebra.algHom ℂ R S
  let g := Algebra.algHom ℂ S T
  let l := g.comp f
  let y (i : Fin 5) := if i=p then g (fibreBoundarySupportVariable R) else fibreBoundarySupportVariable S
  let v := Function.extend ι (l ∘ b) y
  change fibreBoundaryParameterWeight (fibreBoundaryIncidenceAt θ (l ∘ u) v d) _ _
  let Q := fibreBoundaryOmittedIdeal θ ι o j u b d h
  let a := fibreBoundarySupportRadicand θ ι o j u b d h
  let K := fibreBoundarySupportStepIdeal Q (a p) h
  let J := fibreBoundarySupportStepIdeal K (f (a q)) h
  have compatible (i) : v (ι i) = l (b i) := ι.injective.extend_apply ..
  have ⟨ideal,vanish⟩ := fibreBoundaryIncidenceSupportTransport l θ ι o j distinct u b v compatible
    (maximalIdeal R) small units d h orientation
  have vp : v p = g (fibreBoundarySupportVariable R) := (Function.extend_apply' (f := (ι : Fin 3 → Fin 5)) _ _ _ hp).trans (by simp [y])
  have vq : v q = fibreBoundarySupportVariable S := (Function.extend_apply' (f := (ι : Fin 3 → Fin 5)) _ _ _ hq).trans (by simp [y,pq.symm])
  let first := g (fibreBoundarySupportVariable R)^h - l (a p)
  let second := fibreBoundarySupportVariable S ^h - l (a q)
  have image : (Set.range fun i : {i : Fin 5 // i ∉ Set.range ι} => v i.val^h - l (a i.val)) = {first,second} := by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      change v i.val^h - l (a i.val) ∈ {first,second}
      rcases support i.val i.property with left | right
      · rw [left,vp]; exact Set.mem_insert _ _
      · rw [right,vq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | (rfl : t = _))
      · exact ⟨⟨p,hp⟩,congrArg (fun w : T => w^h-l (a p)) vp⟩
      · exact ⟨⟨q,hq⟩,congrArg (fun w : T => w^h-l (a q)) vq⟩
  have eqn : fibreBoundaryIncidenceAt θ (l ∘ u) v d = J := by
    rw [ideal,image,Ideal.span_insert]
    unfold J K
    rw [stepEquations,stepEquations,Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_sub,map_pow,sup_assoc]
    rfl
  have pos : 0<h := by rcases orientation with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have radical := (fibreBoundaryLocalMonicPowers Q primary (a p) (vanish p) h pos).1
  have one := fibreBoundaryLocalMonicWeight Q primary (a p) (vanish p) h pos 1 (d*μ) (Or.inl rfl) old
  have two := fibreBoundaryLocalMonicWeight K radical (f (a q)) (map_nonunit (algebraMap R S) _ (vanish q))
    h pos 2 (h*(d*μ)) (Or.inr rfl) one
  rw [eqn,show h^2*d*μ = h*(h*(d*μ)) by ring]
  exact two

end
end SquareFreeQuintic
