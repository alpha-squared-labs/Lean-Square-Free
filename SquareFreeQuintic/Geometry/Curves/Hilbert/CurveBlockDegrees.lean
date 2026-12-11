/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Hilbert.MovingCurveHilbert
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! The two mixed degrees on the function field of the original curve. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter TauCeti TauCeti.AlgebraicGeometry Submodule
open scoped Topology
noncomputable section

private theorem rayPoles {K : Type*} [Field K] [Algebra ℂ K] (hF : IsFunctionField ℂ K)
    (a b : Fin 5 → Kˣ) (p q : ℕ) :
    coordinatePoleDivisor hF (segreRayCoordinates a b p q)=p • coordinatePoleDivisor hF a+q • coordinatePoleDivisor hF b := by
  classical
  let z := segreRayCoordinates a b p q
  ext P
  have value (i) : P.ord (z i:K)= (∑ j,P.ord (a (i.1 j):K))+(∑ j,P.ord (b (i.2 j):K)) := by
    change P.ord ((Units.coeHom K) ((∏ j,a (i.1 j))*(∏ j,b (i.2 j))))=_
    simp only [map_mul,map_prod,Units.coeHom_apply]
    rw [P.ord_mul (prod_ne_zero_iff.mpr (fun j _ => (a _).ne_zero)) (prod_ne_zero_iff.mpr (fun j _ => (b _).ne_zero)),
      P.ord_prod _ (fun j _ => (a _).ne_zero),P.ord_prod _ (fun j _ => (b _).ne_zero)]
  have bound {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Kˣ) (i) :
      -(coordinatePoleDivisor hF v).coeff P ≤ P.ord (v i:K) := by
    have eff := WeilDivisor.le_iff.mp (coordinateEffective hF v i) P
    rw [WeilDivisor.coeff_zero,WeilDivisor.coeff_add,Divisor.coeff_principal] at eff
    linarith
  obtain ⟨i,ai⟩ := coordinateMinimum hF a P
  obtain ⟨j,bj⟩ := coordinateMinimum hF b P
  obtain ⟨k,hit⟩ := coordinateMinimum hF z P
  have lo := bound z (fun _ => i,fun _ => j)
  rw [value] at hit lo
  have ha := sum_le_sum (s := univ) (fun t _ => bound a (k.1 t))
  have hb := sum_le_sum (s := univ) (fun t _ => bound b (k.2 t))
  simp only [ai,bj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo ha hb
  rw [WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,WeilDivisor.coeff_nsmul]
  change (coordinatePoleDivisor hF z).coeff P=_
  linarith

/-- On the normalization of the *whole* curve the pole degrees of the
two normalized coordinate blocks are exactly its two mixed degrees,
including when the maps to the projected images have nontrivial degree. -/
theorem curveBlockPoleDegrees {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d) :
    ∃ hF : IsFunctionField ℂ K,
      Divisor.degree (coordinatePoleDivisor hF (fun i => Units.mk0 (D.a i) (D.unitCoords i).1))=(d 0:ℤ) ∧
      Divisor.degree (coordinatePoleDivisor hF (fun i => Units.mk0 (D.b i) (D.unitCoords i).2))=(d 1:ℤ) := by
  classical
  have fg : Algebra.EssFiniteType ℂ K := by
    apply IntermediateField.fg_top_iff.mp
    rw [←D.generated]
    exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b))
  let hF : IsFunctionField ℂ K := isFunctionField_iff_trdeg_eq_one.mpr rank
  let a (i) := Units.mk0 (D.a i) (D.unitCoords i).1
  let b (i) := Units.mk0 (D.b i) (D.unitCoords i).2
  let A := Divisor.degree (coordinatePoleDivisor hF a)
  let B := Divisor.degree (coordinatePoleDivisor hF b)
  have ray (p : ℕ) (hp : 0 < p) : (p:ℤ)*A+B=p*(d 0:ℤ)+d 1 := by
    let z := segreRayCoordinates a b p 1
    let o : (Fin p → Fin 5) × (Fin 1 → Fin 5) := (fun _ => 0,fun _ => 0)
    have coe : (fun i => (z i:K))=segreRayCoordinates D.a D.b p 1 := by funext i; simp [z,segreRayCoordinates,a,b]
    have one : z o=1 := Units.ext (by
      change (fun i => (z i:K)) o=1
      rw [coe]; simp [segreRayCoordinates,o,D.normalized.1,D.normalized.2])
    have gen : IntermediateField.adjoin ℂ (Set.range (fun i => (z i:K)))=⊤ := by
      rw [coe,segreRayGenerated _ _ 0 D.normalized p 1 hp one_pos,D.generated]
    have slope := curveCoordinateHilbertSlope hF z one gen
    change Tendsto _ atTop (𝓝 (Divisor.degree (coordinatePoleDivisor hF (segreRayCoordinates a b p 1)):ℝ)) at slope
    simp only [rayPoles,one_smul,map_add,map_nsmul,nsmul_eq_mul] at slope
    have other := mixed p 1 hp one_pos
    simp only [mixedVolume,sum_range_succ,Nat.factorial_one,Nat.cast_one,one_mul,pow_one,Nat.choose_self,
      Nat.choose_zero_right,pow_zero,mul_one,Nat.sub_zero,Nat.sub_self,sum_range_zero,zero_add] at other
    have eqH (m : ℕ) : biHilbert D.a D.b (p*m) m=Module.finrank ℂ ((span ℂ (Set.range (fun i => (z i:K))))^m : Submodule ℂ K) := by
      rw [coe,←segreRayHilbert]; simp
    simp_rw [eqH] at other
    have eqn := tendsto_nhds_unique slope other
    dsimp only [A,B]
    push_cast at eqn
    exact_mod_cast (show (p:ℝ)*(Divisor.degree (coordinatePoleDivisor hF a):ℝ)+(Divisor.degree (coordinatePoleDivisor hF b):ℝ)=(p:ℝ)*(d 0:ℝ)+d 1 by linarith)
  have one := ray 1 one_pos
  have two := ray 2 (by decide)
  norm_num at one two
  refine ⟨hF,?_,?_⟩
  · change A=_
    linarith
  · change B=_
    linarith

/-- The span of each block has dimension bounded by its mixed degree plus
one on the original curve. -/
theorem curveBlockSpanBound {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d) :
    Module.finrank ℂ (span ℂ (Set.range D.a))≤d 0+1 ∧ Module.finrank ℂ (span ℂ (Set.range D.b))≤d 1+1 := by
  obtain ⟨hF,left,right⟩ := curveBlockPoleDegrees D rank d mixed
  have bound (x : Fin 5 → K) (nz : ∀ i,x i≠0) (norm : x 0=1) (n : ℕ)
      (deg : Divisor.degree (coordinatePoleDivisor hF (fun i => Units.mk0 (x i) (nz i)))=(n:ℤ)) :
      Module.finrank ℂ (span ℂ (Set.range x))≤n+1 := by
    let v (i) := Units.mk0 (x i) (nz i)
    let H := coordinatePoleDivisor hF v
    let : Module.Finite ℂ (riemannRochSpace H) := finiteDimensional_riemannRochSpace hF H
    have inc : span ℂ (Set.range x)≤riemannRochSpace H := span_le.mpr (Set.range_subset_iff.mpr
      (fun i => (mem_riemannRochSpace_units_iff hF).mpr (coordinateEffective hF v i)))
    have bd := Divisor.dim_le_degree_posPart_add_one hF isIntegrallyClosedIn_of_isAlgClosed H
    rw [posPart_eq_self.mpr (coordinatePoleDivisorEffective hF v (Units.ext norm)),Divisor.dim_def,deg] at bd
    exact (Submodule.finrank_mono inc).trans (by exact_mod_cast bd)
  exact ⟨bound D.a _ D.normalized.1 _ left,bound D.b _ D.normalized.2 _ right⟩

end
end SquareFreeQuintic
