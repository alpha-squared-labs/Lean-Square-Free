/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexCofactors
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicBranchLines
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

/-! The descended vertex chart rules out coordinate lines in the quartic. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Fin.NatCast
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem vertexCoordinateLineSpecialization (J : Ideal A₅) (v j : Fin 5) (vj : v ≠ j)
    (on : J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom)
    (line : ∀ c : ℂ, Pi.single v 1 + Pi.single j c ∈ zeroLocus ℂ J) :
    let S := J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom
    let M := fibreCentreClosedChartPoint S 0 on
    let A := Localization.AtPrime M.asIdeal
    let t : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
    ∃ f : A →ₐ[ℂ] RatFunc ℂ, ∀ i, f (vertexLeftCoordinate J v on i) =
      if i = v then 1 else if i = j then t else 0 := by
  classical
  intro S M A t
  let δ := TauCeti.dehomogenize (R := ℂ) v
  let c (r : Fin 4) : Polynomial ℂ := if v.succAbove r = j then Polynomial.X else 0
  let p := aeval (R := ℂ) c
  let e := IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)
  have specialize (s : ℂ) (F : A₄) :
      (p F).eval s = aeval (fun r : Fin 4 => if v.succAbove r = j then s else 0) F := by
    change (Polynomial.aeval s : Polynomial ℂ →ₐ[ℂ] ℂ) (aeval c F) = _
    rw [MvPolynomial.comp_aeval_apply]
    apply congrArg (fun u : Fin 4 → ℂ => aeval u F)
    funext r
    by_cases h : v.succAbove r = j <;> simp [c,h]
  have kill : S ≤ RingHom.ker p.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    change p (δ P) = 0
    apply Polynomial.funext
    intro s
    rw [specialize,TauCeti.aeval_dehomogenize,Polynomial.eval_zero]
    have point : v.insertNth 1 (fun r : Fin 4 => if v.succAbove r = j then s else 0) =
        (Pi.single v (1 : ℂ) + Pi.single j s : Fin 5 → ℂ) := by
      funext i
      cases i using Fin.succAboveCases v with
      | x => simp [Pi.single_eq_of_ne vj]
      | p r => simp [Pi.single_apply,Fin.succAbove_ne v r]
    exact point ▸ line s P hP
  have atZero (F : A₄) : (p F).eval 0 = aeval (R := ℂ) (0 : Fin 4 → ℂ) F := by
    simp only [specialize,ite_self,Pi.zero_def]
  have live (F : A₄) (nz : aeval (R := ℂ) (0 : Fin 4 → ℂ) F ≠ 0) : (e.comp p) F ≠ 0 := by
    intro h
    have zero : p F = 0 := (map_eq_zero_iff e (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mp h
    exact nz (by rw [←atZero,zero,Polynomial.eval_zero])
  obtain ⟨f,value⟩ := fibreCentreProjectedLocalSpecialization S 0 on (e.comp p)
    (fun F h => by change e (p F) = 0; rw [show p F = 0 from kill h,map_zero]) live
  refine ⟨f,fun i => ?_⟩
  change f (algebraMap (A₄ ⧸ S) A (Ideal.Quotient.mk S (δ (X i)))) = _
  rw [value,AlgHom.comp_apply,TauCeti.dehomogenize_X]
  cases i using Fin.succAboveCases v with
  | x => simp
  | p r =>
    rw [Fin.insertNth_apply_succAbove,show p (X r)=c r from aeval_X c r]
    simp only [Fin.succAbove_ne v r,ite_false]
    by_cases h : v.succAbove r = j
    · simp only [c,h,ite_true]
      rfl
    · simp [c,h]

private theorem coordinateLineForcesRightNonunit {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (v j : Fin 5) (vj : v ≠ j) (J : Ideal A₅)
    (on : J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom)
    (line : ∀ c : ℂ, Pi.single v 1 + Pi.single j c ∈ zeroLocus ℂ J) :
    let S := J.map (TauCeti.dehomogenize (R := ℂ) v).toRingHom
    let M := fibreCentreClosedChartPoint S 0 on
    let A := Localization.AtPrime M.asIdeal
    let x := vertexLeftCoordinate J v on
    ∀ y : Fin 5 → A,
      (∀ i k l,
        algebraMap ℂ A (D.θ k-D.θ l)*(x i)^2*y i +
        algebraMap ℂ A (D.θ l-D.θ i)*(x k)^2*y k +
        algebraMap ℂ A (D.θ i-D.θ k)*(x l)^2*y l = 0) →
      ¬ IsUnit (y j) := by
  classical
  intro S M A x y incidence unit
  obtain ⟨f,value⟩ := vertexCoordinateLineSpecialization J v j vj on line
  let U : Finset (Fin 5) := (univ.erase v).erase j
  have card : U.card = 3 := by
    simp [U,card_erase_of_mem (mem_erase.mpr ⟨vj.symm,mem_univ j⟩)]
  obtain ⟨k,hk,l,hl,kl⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have off (i : Fin 5) (hi : i ∈ U) : f (x i) = 0 := by
    have vi := (mem_erase.mp (mem_erase.mp hi).2).1
    have ji := (mem_erase.mp hi).1
    exact (value i).trans (by simp [vi,ji])
  let t : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
  have tn : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr
    Polynomial.X_ne_zero
  have fj : f (x j) = t := (value j).trans (by simp only [vj.symm,ite_false,ite_true,t])
  have fc (z : ℂ) : f (algebraMap ℂ A z) = algebraMap ℂ (RatFunc ℂ) z := f.commutes z
  have eq := congrArg f (incidence k l j)
  simp only [map_add,map_mul,map_pow,map_zero,fc,off k hk,off l hl,fj,
    zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,zero_add] at eq
  have coeff : algebraMap ℂ (RatFunc ℂ) (D.θ k-D.θ l) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ (RatFunc ℂ)).injective).mpr (sub_ne_zero.mpr (D.distinct.ne kl))
  have vanish := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero coeff (pow_ne_zero 2 tn))
  exact (unit.map f).ne_zero vanish

/-- No coordinate line of the actual left quartic is contained when
`H² = J² = 4` and `HJ < 6`. At a common vertex two incident lines
would force three distinct right coordinates into its maximal ideal. -/
theorem quarticLeftNoCoordinateLine {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (small : d 1 < 6)
    (i j : Fin 5) (apart : i ≠ j) :
    ¬ ∀ s t : ℂ, fibreCentreOnProjectedSurface D.a (Pi.single i s + Pi.single j t) := by
  intro line
  obtain ⟨ρ,σ,τ,π,shift,coeff,_,act⟩ := branchFiveCycle D
  let a := ρ.symm i
  let b := ρ.symm j
  let m := b-a
  have target : a+m = b := by simp [m,add_sub_cancel]
  have mn : m ≠ 0 := fun e => apart (ρ.symm.injective (by simpa only [e,add_zero] using target))
  have orbit (n : ℕ) : lineOn D.a (ρ (a+(n:Fin 5))) (ρ (b+(n:Fin 5))) := by
    induction n with
    | zero => simpa [a,b] using (show lineOn D.a i j from line)
    | succ n ih =>
      have step := moveLine D.a σ.toRingEquiv τ π coeff (fun k => (act k).2.1) _ _ ih
      simpa only [shift,Nat.cast_succ,add_assoc] using step
  let k := ρ (b+m)
  have next : lineOn D.a j k := by
    simpa only [Fin.cast_val_eq_self,target,show ρ b = j by simp [b]] using orbit m.val
  have jk : j ≠ k := by
    intro eq
    have h : b = b+m := ρ.injective (by simpa [b,k] using eq)
    exact mn (add_left_cancel (a := b) ((add_zero b).trans h)).symm
  have ik : i ≠ k := by
    intro eq
    have h : a = b+m := ρ.injective (by simpa [a,k] using eq)
    rw [←target] at h
    exact (show ∀ a m : Fin 5, m ≠ 0 → a ≠ a+m+m from by decide) a m mn h
  let J := fibreCentreSurfaceIdeal D.a
  have on := quarticLeftVertexChartContains D full mixed left right rows j
  obtain ⟨y,_,vj,support,incidence⟩ := quarticVertexLocalCofactors D full mixed left right rows small j
  have ni := coordinateLineForcesRightNonunit D j i apart.symm J on
    (fun s => (surfaceConePoints D.a _).mpr (by simpa only [add_comm] using line s 1)) y incidence
  have nk := coordinateLineForcesRightNonunit D j k jk J on
    (fun s => (surfaceConePoints D.a _).mpr (next 1 s)) y incidence
  exact (support i j k apart ik jk).elim ni (fun h => h.elim vj nk)

/-- Every coordinate centre admits an actual point outside the small
mixed-degree quartic. This is the properness input of the pair cuts. -/
theorem quarticLeftProperCentres {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (small : d 1 < 6) (I : Fin 3 ↪ Fin 5) :
    ∃ w : Fin 5 → ℂ, w ≠ 0 ∧ (∀ j, w (I j) = 0) ∧ ¬ fibreCentreOnProjectedSurface D.a w := by
  classical
  by_contra! contained
  let U := (univ : Finset (Fin 5)) \ univ.map I
  have card : U.card = 2 := by simp [U,card_sdiff_of_subset (subset_univ _)]
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < U.card by omega)
  apply quarticLeftNoCoordinateLine D full mixed left right rows small i j ij
  intro s t
  let w : Fin 5 → ℂ := Pi.single i s + Pi.single j t
  have zero (a : Fin 3) : w (I a) = 0 := by
    have off (k : Fin 5) (hk : k ∈ U) : I a ≠ k := fun e => (mem_sdiff.mp hk).2
      (mem_map.mpr ⟨a,mem_univ _,e⟩)
    simp [w,Pi.single_eq_of_ne (off i hi),Pi.single_eq_of_ne (off j hj)]
  by_cases nw : w = 0
  · have vertex := quarticLeftVertexOn D full mixed left right rows i
    exact (surfaceConePoints D.a w).mp (nw ▸ (by
      simpa only [zero_smul] using fibreCentreScaleConePoint (fibreCentreSurfaceIdeal D.a)
        (fibreCentreSurfaceHomogeneous D.a) vertex 0))
  · exact contained w nw zero

end
end SquareFreeQuintic
