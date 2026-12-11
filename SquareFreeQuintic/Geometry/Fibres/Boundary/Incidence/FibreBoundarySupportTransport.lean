/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupport

/-! The support radicands and the full incidence ideal under changes of the local base. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- The equations remaining on the coordinates that vanish on the base. -/
def fibreBoundaryOmittedIdeal {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (θ : Fin 5 → ℂ) (ι : Fin n ↪ Fin 5) (o j : Fin n) (u : Fin 5 → R)
    (b : Fin n → R) (d h : ℕ) : Ideal R :=
  Ideal.span (Set.range fun i => (fibreBoundaryPivotForm (algebraMap ℂ R ∘ θ ∘ ι)
    (fun k => b k^h) d o j i).eval (u ∘ ι))

/-- The actual coefficient of the monic support equation, reconstructed
from the two pivot products. It uses only the generic opposite ratios on
the omitted coordinates. -/
def fibreBoundarySupportRadicand {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (θ : Fin 5 → ℂ) (ι : Fin n ↪ Fin 5) (o j : Fin n) (u : Fin 5 → R)
    (b : Fin n → R) (d h : ℕ) (i : Fin 5) : R :=
  let w := incidenceWeight θ (ι o) (ι j) i
  let v (k : Fin n) := b k^h*u (ι k)^d
  Ring.inverse (u i^d)*(algebraMap ℂ R (1-w)*v o + algebraMap ℂ R w*v j)

/-- The original three equations evaluated on the chosen orientation of the two blocks. -/
def fibreBoundaryIncidenceAt {T : Type} [CommRing T] [Algebra ℂ T]
    (θ : Fin 5 → ℂ) (u v : Fin 5 → T) (d : ℕ) : Ideal T :=
  (ambientIdeal θ (Function.Embedding.refl _)).map
    (aeval (R := ℂ) (if d=2 then Sum.elim u v else Sum.elim v u)).toRingHom

/-- Pulling the chart into a support-coordinate ring gives the original
three-equation ideal. Its coefficients already belong to the smaller ring,
and the supported radicands vanish at the specified generic centre. -/
theorem fibreBoundaryIncidenceSupportTransport {R T : Type} [CommRing R] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ T] (g : R →ₐ[ℂ] T) {n : ℕ} (θ : Fin 5 → ℂ) (ι : Fin n ↪ Fin 5)
    (o j : Fin n) (distinct : θ (ι j) ≠ θ (ι o)) (u : Fin 5 → R) (b : Fin n → R)
    (v : Fin 5 → T) (compatible : ∀ k,v (ι k) = g (b k)) (m : Ideal R)
    (small : ∀ i,u (ι i) ∈ m) (units : ∀ i ∉ Set.range ι, IsUnit (u i)) (d h : ℕ)
    (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    let Q := fibreBoundaryOmittedIdeal θ ι o j u b d h
    let a := fibreBoundarySupportRadicand θ ι o j u b d h
    fibreBoundaryIncidenceAt θ (g ∘ u) v d = Q.map g.toRingHom ⊔
      Ideal.span (Set.range fun i : {i : Fin 5 // i ∉ Set.range ι} => v i.val^h - g (a i.val)) ∧
      ∀ i,a i ∈ m := by
  intro Q a
  have hd : 0<d := by rcases orientation with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have part (k : Fin n) : b k^h*u (ι k)^d ∈ m :=
    m.mul_mem_left _ (Ideal.pow_mem_of_mem _ (small k) _ hd)
  refine ⟨?_,fun i => m.mul_mem_left _ (m.add_mem (m.mul_mem_left _ (part o)) (m.mul_mem_left _ (part j)))⟩
  have mapped := (fibreBoundarySupportEquations θ ι o j distinct (g ∘ u) v ⊤ (fun _ => trivial)
    (fun i hi => (units i hi).map g) d h orientation).1
  unfold fibreBoundaryIncidenceAt
  rw [mapped]
  congr 1
  · unfold Q fibreBoundaryOmittedIdeal
    rw [Ideal.map_span,←Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    simp [fibreBoundaryPivotForm,compatible,Function.comp_apply]
  · apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    simp only [a,fibreBoundarySupportRadicand,Function.comp_apply,compatible,map_add,map_mul,
      IsUnit.map_ringInverse g ((units i.val i.property).pow d),map_pow,AlgHom.commutes]

end
end SquareFreeQuintic
