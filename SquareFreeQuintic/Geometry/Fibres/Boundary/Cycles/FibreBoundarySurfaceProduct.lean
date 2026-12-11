/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryProductDifference
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal

/-! The projected surface Hilbert polynomial and the unconstrained opposite block. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial Finset
open scoped Topology
noncomputable section

/-- The actual block Hilbert function of a normalized projected surface
is eventually a quadratic polynomial with leading coefficient e/2. -/
theorem fibreBoundaryBaseHilbertQuadratic {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (one : x 0=1) (e : ℕ) (surface : projectedDegree x 2 e) :
    ∃ c b : ℝ, ∀ᶠ n : ℕ in atTop, (biHilbert x (fun _ => 1) n 0 : ℝ) =
      (e:ℝ)/2*(n:ℝ)^2+c*n+b := by
  let F := blockField x
  let z (i : Fin 5) : F := ⟨x i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have gen : IntermediateField.adjoin ℂ (Set.range z) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,←Set.range_comp]
    rfl
  have generated : IntermediateField.adjoin ℂ (Set.range z ∪ Set.range (fun _ : Fin 5 => (1:F))) = ⊤ := by
    exact top_unique (gen ▸ IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
  obtain ⟨P,degree,_,values⟩ := diagonalHilbertPolynomial z (fun _ => (1:F)) 0 ⟨Subtype.ext one,rfl⟩ surface.1 generated
  have dim (n : ℕ) : biHilbert z (fun _ => (1:F)) n n = biHilbert x (fun _ => 1) n 0 := by
    rw [biHilbertScaledImage F.val F.val.injective z (fun _ => 1) x (fun _ => 1)
      1 1 one_ne_zero one_ne_zero (fun _ => (one_mul _).symm) (fun _ => by simp) n n]
    have identity : Submodule.span ℂ (Set.range (fun _ : Fin 5 => (1:K))) = 1 := by
      rw [Set.range_const,Submodule.one_eq_span]
    have equal : Submodule.span ℂ (biMonomialValues x (fun _ => 1) n n) =
        Submodule.span ℂ (biMonomialValues x (fun _ => 1) n 0) := by
      rw [biMonomialSpanPowers,biMonomialSpanPowers,identity,one_pow,one_pow]
    exact congrArg (fun V : Submodule ℂ K => Module.finrank ℂ V) equal
  let a : ℝ := P.coeff 2
  let c : ℝ := P.coeff 1
  let b : ℝ := P.coeff 0
  have formula : ∀ᶠ n : ℕ in atTop, (biHilbert x (fun _ => 1) n 0 : ℝ) = a*n^2+c*n+b := by
    filter_upwards [values] with n hn
    rw [dim] at hn
    have eval := P.eval_eq_sum_range' (n := 3) (by omega) (n:ℚ)
    rw [eval] at hn
    simp [sum_range_succ] at hn
    have val := congrArg (fun t : ℚ => (t:ℝ)) hn
    dsimp [a,b,c]
    push_cast at val
    linarith
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => (2:ℝ)*biHilbert x (fun _ => 1) n 0/(n:ℝ)^2) atTop (𝓝 (2*a)) := by
    have H := (tendsto_const_nhds (x := a) |>.add (inv.const_mul c) |>.add ((inv.pow 2).const_mul b)).const_mul 2
    apply (show Tendsto _ _ (𝓝 (2*a)) from by simpa using H).congr'
    filter_upwards [formula,eventually_gt_atTop (0:ℕ)] with n hn pos
    rw [hn]
    field_simp
  have leading : 2*a=e := tendsto_nhds_unique lim (by simpa using surface.2)
  refine ⟨c,b,?_⟩
  rwa [show (e:ℝ)/2=a by linarith]

/-- On both actual base projections, the three-shift product Hilbert
difference has the stated cubic limit on every positive integral ray.
The (A,B) arguments here always specify the original prime-factor and
cofactor blocks, in that order. -/
theorem fibreBoundaryBranchProductLimits {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (e A B : ℕ) (ha : 0<A) (hb : 0<B) :
    let H (x : Fin 5 → K) (m : ℕ) : ℝ := biHilbert x (fun _ => 1) m 0
    (projectedDegree D.a 2 e → Tendsto (fun n : ℕ =>
      6*coneCutDifference (fibreBoundaryProductPiece (H D.a) (n*A) (n*B)) [(2,1),(2,1),(2,1)] 0 0/(n:ℝ)^3)
      atTop (𝓝 ((e:ℝ)*(12*(B:ℝ)^3+18*A*B^2+3*A^2*B)))) ∧
    (projectedDegree D.b 2 e → Tendsto (fun n : ℕ =>
      6*coneCutDifference (fibreBoundaryProductPiece (H D.b) (n*B) (n*A)) [(1,2),(1,2),(1,2)] 0 0/(n:ℝ)^3)
      atTop (𝓝 ((e:ℝ)*(6*(A:ℝ)^3+36*A^2*B+24*A*B^2)))) := by
  intro H
  constructor
  · intro surface
    obtain ⟨c,b,poly⟩ := fibreBoundaryBaseHilbertQuadratic D.a D.normalized.1 e surface
    convert fibreBoundaryProductDifferenceLimit (H D.a) e c b poly A B 2 1 ha hb using 3
    push_cast
    ring
  · intro surface
    obtain ⟨c,b,poly⟩ := fibreBoundaryBaseHilbertQuadratic D.b D.normalized.2 e surface
    convert fibreBoundaryProductDifferenceLimit (H D.b) e c b poly B A 1 2 hb ha using 3
    push_cast
    ring

end
end SquareFreeQuintic
