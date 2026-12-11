/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectionHilbert
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.Tactic

/-! Identifying the Plücker degree of the primitive
line-incidence form with the surface degree. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Filter
open scoped Topology
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

private theorem chooseSlope (E : A₅) (B : A₃) (nE : E≠0) (nB : B≠0) :
    ∃ z : Fin 5 → ℂ,eval z E≠0 ∧ eval ![z 2,z 1,z 0] B≠0 := by
  let i : Fin 3 → Fin 5 := ![2,1,0]
  have inj : Function.Injective i := by decide
  have nz : rename i B≠0 := fun e => nB (rename_injective i inj (e.trans (map_zero _).symm))
  by_contra! no
  apply mul_ne_zero nE nz
  apply MvPolynomial.funext
  intro z
  rw [map_mul,map_zero,eval_rename]
  by_cases hz : eval z E=0
  · rw [hz,zero_mul]
  · have coord : z ∘ i=![z 2,z 1,z 0] := by funext j; fin_cases j <;> rfl
    rw [coord,no z hz,mul_zero]

/-- The degree of a two-dimensional affine coordinate ring is the limit
of twice its shifted Hilbert function divided by n squared. -/
theorem fibreCentreShiftedHilbertLimit {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ))
    (dim : affineDimension I=2) (k : ℕ) :
    Tendsto (fun n : ℕ => (2:ℝ)*fibreCentreHilbert I (n+k)/(n:ℝ)^2) atTop (𝓝 (affineDegree I:ℝ)) := by
  let P := coordinateHilbert I
  have degree : P.natDegree=2 := dim
  have leading : 2*P.coeff 2=affineDegree I := by rw [affineDegree,dim]; norm_num [Nat.factorial,P]
  let a : ℝ := (P.coeff 2:ℚ)
  let b₁ : ℝ := (P.coeff 1:ℚ)
  let b₀ : ℝ := (P.coeff 0:ℚ)
  have value : ∀ᶠ m : ℕ in atTop, (fibreCentreHilbert I m:ℝ)=a*(m:ℝ)^2+b₁*m+b₀ := by
    filter_upwards [coordinateHilbert_eventually I] with m hm
    change (fibreCentreHilbert I m:ℚ)=P.eval (m:ℚ) at hm
    rw [P.eval_eq_sum_range' (n := 3) (by omega)] at hm
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,mul_one,zero_add] at hm
    have eqn := congrArg (fun r : ℚ => (r:ℝ)) hm
    push_cast at eqn
    dsimp only [a,b₁,b₀]
    change (fibreCentreHilbert I m:ℝ)=_
    linarith
  have shift : Tendsto (fun n : ℕ => n+k) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have L := ((tendsto_const_nhds (x := a)).add (inv.const_mul (2*a*k+b₁)) |>.add
    ((inv.pow 2).const_mul (a*k^2+b₁*k+b₀))).const_mul 2
  have lead : 2*a=(affineDegree I:ℝ) := by dsimp only [a]; exact_mod_cast leading
  rw [←lead]
  apply (show Tendsto _ _ (𝓝 (2*a)) from by simpa using L).congr'
  filter_upwards [shift.eventually value,eventually_gt_atTop (0:ℕ)] with n hm hn
  change (fibreCentreHilbert I (n+k):ℝ)=_ at hm
  rw [hm,Nat.cast_add]
  have hn' : (n:ℝ)≠0 := by positivity
  field_simp
  ring

private theorem shiftedLimit {K : Type} [Field K] [Algebra ℂ K] (b : Fin 3 → K) (Q : A₃)
    (kernel : RingHom.ker (aeval (R := ℂ) b).toRingHom=Ideal.span {Q}) (nz : Q≠0) (k : ℕ) :
    Tendsto (fun n : ℕ => (2:ℝ)*fibreCentreCoordinateRank (Fin.cons 1 b) (n+k)/(n:ℝ)^2) atTop (𝓝 (Q.totalDegree:ℝ)) := by
  have vanish : aeval b Q=0 := (show Q∈RingHom.ker (aeval (R := ℂ) b).toRingHom from kernel ▸ Ideal.subset_span (Set.mem_singleton _))
  have pos : 0<Q.totalDegree := Nat.pos_of_ne_zero fun eqn =>
    ((isUnit_iff_totalDegree_eq_zero nz).mpr eqn |>.map (aeval b)).ne_zero vanish
  simpa only [fibreCentreParallelImageHilbert,kernel,affineDegree_hypersurface Q nz pos,Rat.cast_natCast] using
    fibreCentreShiftedHilbertLimit (Ideal.span {Q}) (affineDimension_hypersurface Q nz pos) k

/-- A finite birational projection with reduced image equation Q
preserves the quadratic Hilbert coefficient, including its factor 2!. -/
theorem fibreCentreImageDegree {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (E : ℝ)
    (mid : Tendsto (fun n : ℕ => (2:ℝ)*fibreCentreCoordinateRank x n/(n:ℝ)^2) atTop (𝓝 E)) (b : Fin 3 → K) (Q : A₃)
    (kernel : RingHom.ker (aeval (R := ℂ) b).toRingHom=Ideal.span {Q}) (nz : Q≠0)
    (k : ℕ) (bounds : ∀ n, fibreCentreCoordinateRank (Fin.cons 1 b) n≤fibreCentreCoordinateRank x n ∧
      fibreCentreCoordinateRank x n≤fibreCentreCoordinateRank (Fin.cons 1 b) (n+k)) : (Q.totalDegree:ℝ)=E := by
  have lo := shiftedLimit b Q kernel nz 0
  have hi := shiftedLimit b Q kernel nz k
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto lo mid
    apply Eventually.of_forall
    intro n
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (bounds n).1) (by norm_num)) (by positivity)
  · apply le_of_tendsto_of_tendsto mid hi
    apply Eventually.of_forall
    intro n
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (bounds n).2) (by norm_num)) (by positivity)

/-- In the adapted chart the primitive global incidence equation has
exactly the Hilbert degree of the actual projected surface. -/
theorem fibreCentreAdaptedChowDegree {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (E : ℝ)
    (limit : Tendsto (fun n : ℕ => (2:ℝ)*fibreCentreCoordinateRank (fibreCentrePointFrame t u) n/(n:ℝ)^2) atTop (𝓝 E))
    (dim : ∀ r,Algebra.trdeg ℂ (MvPolynomial (Fin 4) ℂ ⧸ RingHom.ker
      (fibreBoundaryBaseEvaluation (fibreCentrePointFrame t u) r).toRingHom)≤2) (q : A₆) (irr : Irreducible q)
    (pos : q.degreeOf 0≠0) (gen : ∀ P,aeval (fibreCentreAffineLineParameters t u) P=0 ↔ q∣P)
    (H : Pl) (h : ℕ) (hom : H.IsHomogeneous h) (chart : fibreCentreAffinePluckerMap H=q)
    (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)) H) : (h:ℝ)=E := by
  let x := fibreCentrePointFrame t u
  obtain ⟨s,T,nT,full⟩ := fibreCentreFullPencilOpen x (show (1:K)≠0 from one_ne_zero) dim H h hom inc (chart ▸ irr)
  obtain ⟨B,nB,inverse⟩ := fibreCentreParallelInverseOpen t u q pos gen
  obtain ⟨z,liveE,liveB⟩ := chooseSlope T B nT nB
  let c : Fin 3 → ℂ := ![z 2,z 1,z 0]
  let b := fun j => u j-t*algebraMap ℂ K (c j)
  let Q := fibreCentreParallelEquation c H
  obtain ⟨away,simple,deg,_,_⟩ := full z liveE
  obtain ⟨total,reduced⟩ := fibreCentreReducedParallelEquation s z H h hom deg simple
  have relation : aeval (fibreCentreAffineLineParameters t u) (fibreCentreAffinePluckerMap H)=0 :=
    chart ▸ (gen q).mpr dvd_rfl
  have kernel := fibreCentreParallelKernel t u s c H inc away relation reduced
  obtain ⟨F,d,hF,rel,off⟩ := fibreCentreEquationOffDirection x s c H inc away
  obtain ⟨nz,ratio⟩ := inverse c liveB
  obtain ⟨k,bounds⟩ := fibreCentreParallelHilbertBounds t u c F d hF rel off _ _ nz ratio
  rw [←total]
  exact fibreCentreImageDegree x E limit b Q kernel reduced.ne_zero k bounds

end
end SquareFreeQuintic
