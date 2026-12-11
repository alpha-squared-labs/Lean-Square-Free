/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticProjection
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! A rational parameter on the actual quadratic left projection. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule IntermediateField TauCeti TauCeti.AlgebraicGeometry
noncomputable section

/-- The degree-two direction system is complete and birational on the
original curve. Removing one point of its pole divisor produces a pencil
of degree one, hence a rational generator inside the left coordinate span. -/
theorem curveQuadraticParameter {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) :
    blockField D.a=⊤ ∧ ∃ (t : K) (e : RatFunc ℂ ≃ₐ[ℂ] K),
      t∈span ℂ (Set.range D.a) ∧ e RatFunc.X=t := by
  classical
  have plane := (curveQuadraticProjection D rank d mixed two small).1
  obtain ⟨hF,degree,_⟩ := curveBlockPoleDegrees D rank d mixed
  let v (i) := Units.mk0 (D.a i) (D.unitCoords i).1
  let H := coordinatePoleDivisor hF v
  let W := span ℂ (Set.range D.a)
  have deg : Divisor.degree H=2 := by simpa only [two,Nat.cast_ofNat] using degree
  have eff : 0≤H := coordinatePoleDivisorEffective hF v (Units.ext D.normalized.1)
  let : Module.Finite ℂ (riemannRochSpace H) := finiteDimensional_riemannRochSpace hF H
  have inc : W≤riemannRochSpace H := span_le.mpr (Set.range_subset_iff.mpr
    (fun i => (mem_riemannRochSpace_units_iff hF).mpr (coordinateEffective hF v i)))
  have hi := Divisor.dim_le_degree_posPart_add_one hF isIntegrallyClosedIn_of_isAlgClosed H
  rw [posPart_eq_self.mpr eff,deg] at hi
  have size : Divisor.dim H=3 := by
    have lower := Submodule.finrank_mono inc
    rw [←Divisor.dim_def] at lower
    change Module.finrank ℂ (span ℂ (Set.range D.a))≤Divisor.dim H at lower
    omega
  have full : W=riemannRochSpace H := Submodule.eq_of_le_of_finrank_eq inc (plane.trans (size.symm.trans (Divisor.dim_def H)))
  obtain ⟨P,positive⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero eff (fun h => by rw [h,map_zero] at deg; omega)
  have point : WeilDivisor.ofPoint P≤H := by
    simpa only [zero_add] using (WeilDivisor.add_ofPoint_le_of_coeff_lt eff (show (0 : Divisor ℂ K).coeff P<H.coeff P by simpa using positive))
  let J := H-WeilDivisor.ofPoint P
  have lo : 0≤J := sub_nonneg.mpr point
  have upper : J≤H := sub_le_self _ (WeilDivisor.ofPoint_nonneg _)
  have dj : Divisor.degree J=1 := by
    rw [show J=H-WeilDivisor.ofPoint P from rfl,map_sub,deg,Divisor.degree_ofPoint,P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
    norm_num
  have dim := Divisor.dim_le_dim_add_degree_sub hF upper
  rw [size,deg,dj] at dim
  obtain ⟨t,mem,tr⟩ := Divisor.exists_mem_riemannRochSpace_transcendental hF isIntegrallyClosedIn_of_isAlgClosed
    (show 2≤Divisor.dim J by omega)
  have member : t∈W := full ▸ riemannRochSpace_mono upper mem
  let u := Units.mk0 t tr.ne_zero
  have poles : Divisor.poles hF u≤J := (poles_le_iff_mem_riemannRochSpace hF lo u).mpr mem
  let E := adjoin ℂ {t}
  have : FiniteDimensional E K := hF.finiteDimensional_adjoin tr
  have nonneg := Divisor.degree_nonneg (sub_nonneg.mpr poles)
  rw [map_sub,dj,Divisor.degree_poles hF u tr] at nonneg
  have index : Module.finrank E K=1 := by
    have pos : 0 < Module.finrank E K := Module.finrank_pos
    change 0≤1-(Module.finrank E K:ℤ) at nonneg
    omega
  have all : E=⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp index
  have spanIn : W≤(blockField D.a).toSubalgebra.toSubmodule := span_le.mpr (Set.range_subset_iff.mpr
    (fun i => subset_adjoin ℂ _ (Set.mem_range_self i)))
  have gen : blockField D.a=⊤ := top_unique (all ▸ (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (spanIn member)) : E≤blockField D.a))
  let e := (RatFunc.algEquivOfTranscendental t tr).trans ((IntermediateField.equivOfEq all).trans IntermediateField.topEquiv)
  exact ⟨gen,t,e,member,by simp [e]⟩

end
end SquareFreeQuintic
