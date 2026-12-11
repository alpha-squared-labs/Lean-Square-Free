/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceIntermediateProjection
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceCentreHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceIntermediateProjection
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicRetainedHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentDegrees
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.Tactic

/-! a left centre with varying right residue contributes an
extra unit to the mixed coefficient of the actual surface. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Submodule Module
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem leftTripleRightHilbertAugmentation (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (V : ValuationSubring K) (p q j : Fin 5)
    (constant : ∀ c : ℂ,algebraMap ℂ K c ∈ V)
    (left : ∀ i,D.a i/D.a p ∈ V) (small : ∀ i : Fin 3,D.a (I i)/D.a p ∈ V.nonunits)
    (right : ∀ i,D.b i/D.b q ∈ V) (vary : ∀ c : ℂ,D.b j/D.b q-algebraMap ℂ K c ∉ V.nonunits)
    (m n : ℕ) :
    let r := finrank (leftTripleRightField D I) K
    r*biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b m n + m*(n+1) ≤
      biHilbert D.a D.b (m+(r-1)) n := by
  classical
  intro r
  let E := leftTripleRightField D I
  let F := blockField D.b
  have FE : F ≤ E := le_sup_right
  let inclusion := IntermediateField.inclusion FE
  let _ : Algebra F E := inclusion.toRingHom.toAlgebra
  let _ : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower ℂ E K := IntermediateField.isScalarTower_mid' (S := E)
  let _ : FiniteDimensional F K := (surfaceRightProjectionFields D full I).1
  let _ : FiniteDimensional E K := FiniteDimensional.right F E K
  obtain ⟨t,_,maximal⟩ := exists_max_image (univ : Finset (Fin 3))
    (fun i => V.valuation (D.a (I i))) univ_nonempty
  let a (i : Fin 5) := D.a i/D.a p
  let b (i : Fin 5) := D.b i/D.b q
  let α (i : Fin 3) := D.a (I i)/D.a (I t)
  have ap := (D.unitCoords p).1
  have bq := (D.unitCoords q).2
  have atLive := (D.unitCoords (I t)).1
  have a0 := (D.unitCoords (I 0)).1
  have αVal (i : Fin 3) : α i ∈ V := by
    apply V.mem_of_valuation_le_one
    dsimp only [α]
    rw [Valuation.map_div,div_le_one₀ ((map_ne_zero V.valuation).mpr atLive).pos]
    exact maximal i (mem_univ i)
  have αE (i : Fin 3) : α i ∈ E := by
    have coordinate (k : Fin 3) : D.a (I k)/D.a (I 0) ∈ E :=
      (show surfaceRatioField (D.a ∘ I) ≤ E from le_sup_left)
        (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self k))
    simpa only [div_div_div_cancel_right₀ a0] using E.div_mem (coordinate i) (coordinate t)
  have bE (i : Fin 5) : b i ∈ E :=
    FE (F.div_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
      (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self q)))
  let x₃ (i : Fin 3) : E := ⟨α i,αE i⟩
  let x := padTriple x₃
  let y (i : Fin 5) : E := ⟨b i,bE i⟩
  have xImage : (algebraMap E K) ∘ x = padTriple α := by
    funext i
    refine Fin.addCases (m := 3) (n := 2) (fun k => ?_) (fun k => ?_) i
    · change ((padTriple x₃ (k.castAdd 2) : E) : K) = padTriple α (k.castAdd 2)
      rw [padTripleLeft,padTripleLeft]
    · change ((padTriple x₃ (Fin.natAdd 3 k) : E) : K) = padTriple α (Fin.natAdd 3 k)
      rw [padTripleRight,padTripleRight]
      rfl
  have yImage : (algebraMap E K) ∘ y = b := rfl
  have gen : IntermediateField.adjoin E (Set.range a) = ⊤ := by
    apply adjoinOverCoordinateBlock y
    rw [yImage,Set.union_comm,IntermediateField.adjoin_union,
      surfaceCoordinateFieldNormalize D.a p D.normalized.1 ap,
      surfaceCoordinateFieldNormalize D.b q D.normalized.2 bq]
    exact (IntermediateField.adjoin_union ℂ).symm.trans D.generated
  have xVal (i : Fin 5) : algebraMap E K (x i) ∈ V := by
    change (((algebraMap E K) ∘ x) i) ∈ V
    rw [xImage]
    refine Fin.addCases (m := 3) (n := 2) (fun k => ?_) (fun k => ?_) i
    · rw [padTripleLeft]
      exact αVal k
    · rw [padTripleRight]
      exact V.zero_mem
  have xa (i : Fin 5) : a (I t)*algebraMap E K (x i) ∈ span ℂ (Set.range a) := by
    change a (I t)*(((algebraMap E K) ∘ x) i) ∈ span ℂ (Set.range a)
    rw [xImage]
    refine Fin.addCases (m := 3) (n := 2) (fun k => ?_) (fun k => ?_) i
    · rw [padTripleLeft]
      have eq : a (I t)*α k = a (I k) := by
        dsimp only [a,α]
        rw [mul_comm,div_mul_div_comm,mul_comm (D.a (I t)),mul_div_mul_right _ _ atLive]
      rw [eq]
      exact subset_span (Set.mem_range_self _)
    · rw [padTripleRight,mul_zero]
      exact (span ℂ (Set.range a)).zero_mem
  have image : biHilbert x y m n = biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b m n := by
    have value := biHilbertScaledImage E.val E.val.injective x y (padTriple (D.a ∘ I)) D.b
      (D.a (I t))⁻¹ (D.b q)⁻¹ (inv_ne_zero atLive) (inv_ne_zero bq) (fun i => by
        change (((algebraMap E K) ∘ x) i) = _
        rw [xImage]
        refine Fin.addCases (m := 3) (n := 2) (fun k => ?_) (fun k => ?_) i
        · rw [padTripleLeft,padTripleLeft]
          exact div_eq_inv_mul ..
        · simp only [padTripleRight,mul_zero])
      (fun _ => div_eq_inv_mul ..) m n
    rw [value,biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,paddedSpan,←retainedSpan D I]
  have source : biHilbert a b (m+(r-1)) n = biHilbert D.a D.b (m+(r-1)) n :=
    biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id a b D.a D.b (D.a p)⁻¹ (D.b q)⁻¹
      (inv_ne_zero ap) (inv_ne_zero bq) (fun _ => div_eq_inv_mul ..) (fun _ => div_eq_inv_mul ..) _ _
  rw [←image,←source]
  exact surfaceCentreHilbertAugmentation a b x y p q (I t) j (div_self ap) (div_self bq) gen V constant
    left right (div_ne_zero atLive ap) (small t) vary xVal xa (fun i => subset_span (Set.mem_range_self i)) m n

set_option maxHeartbeats 1500000 in
/-- The baseline increases by one if all three left ratios
vanish at a valuation with a nonconstant right residue. -/
theorem surfaceProjectionMixedStrictAtValuation (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s)
    (V : ValuationSubring K) (p q j : Fin 5)
    (constant : ∀ c : ℂ,algebraMap ℂ K c ∈ V)
    (left : ∀ i,D.a i/D.a p ∈ V) (small : ∀ i : Fin 3,D.a (I i)/D.a p ∈ V.nonunits)
    (right : ∀ i,D.b i/D.b q ∈ V) (vary : ∀ c : ℂ,D.b j/D.b q-algebraMap ℂ K c ∉ V.nonunits) :
    let k := finrank (pairedField D I) K
    2*(k*s)+k*l+1 ≤ d 1 := by
  intro k
  let r := finrank (leftTripleRightField D I) K
  let c := r-1
  let H := biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b
  let G := biHilbert D.a D.b
  obtain ⟨e,_,endpoint,lower,_,ray⟩ := surfaceIntermediateProjection D I full mixed cut
  have comparison (B : ℕ) (positive : 0<B) :
      (r:ℝ)*mixedVolume 2 e 1 B+2*B ≤ mixedVolume 2 d 1 B := by
    have lim : Tendsto (fun m : ℕ => 2*(G m (B*m):ℝ)/(m:ℝ)^2) atTop (𝓝 (mixedVolume 2 d 1 B)) := by
      simpa only [Nat.factorial_two,Nat.cast_ofNat,Nat.one_mul,Nat.cast_one] using mixed 1 B one_pos positive
    have shift := shiftedHilbertLimit (fun m => G m (B*m)) _ lim 1 c
    simp only [Nat.cast_one,one_mul] at shift
    have retainedLimit := (ray 1 B one_pos positive).const_mul (r:ℝ)
    simp only [Nat.one_mul,Nat.cast_one] at retainedLimit
    have extra : Tendsto (fun m : ℕ => 2*((m*(B*m+1):ℕ):ℝ)/(m:ℝ)^2) atTop (𝓝 (2*(B:ℝ))) := by
      apply (quadraticLimit (2*(B:ℝ)) 2 0).congr
      intro m
      push_cast
      ring
    apply le_of_tendsto_of_tendsto (retainedLimit.add extra) shift
    filter_upwards with m
    have h := leftTripleRightHilbertAugmentation D full I V p q j constant left small right vary m (B*m)
    have enlarge : G (m+c) (B*m) ≤ G (c+m) (B*(c+m)) :=
      surfaceTwoBlockHilbertMonotone D.a D.b 0 0 D.normalized.1 D.normalized.2
        (le_of_eq (Nat.add_comm _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have bound : r*H m (B*m)+m*(B*m+1) ≤ G (c+m) (B*(c+m)) := h.trans enlarge
    rw [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hr := (Nat.cast_le (α := ℝ)).mpr bound
    push_cast at hr
    change (r:ℝ)*(2*(H m (B*m):ℝ))+2*((m*(B*m+1):ℕ):ℝ) ≤ _
    push_cast
    linarith only [hr]
  have ordered (B : ℕ) (positive : 0<B) :
      (r*e 2)*B^2+2*(r*e 1+1)*B+r*e 0 ≤ d 2*B^2+2*d 1*B+d 0 := by
    have h := comparison B positive
    norm_num [mixedVolume,sum_range_succ,Nat.choose] at h
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [h]
  have strict := (leadingIntersection ordered).2 endpoint
  exact (Nat.add_le_add_right lower 1).trans strict

end
end SquareFreeQuintic
