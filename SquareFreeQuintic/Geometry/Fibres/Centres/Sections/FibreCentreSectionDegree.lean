/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionPostulation
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartDegree
import Mathlib.Tactic

/-! The affine length of a possibly nonreduced projective plane section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "Cone" => MvPolynomial (Fin (r+1)) ℂ
local notation "Aff" => MvPolynomial (Fin r) ℂ

/-- If the section misses infinity, for large d its homogeneous degree-d
piece is identified with the degree-at-most-d filtration of the affine chart. -/
theorem fibreCentreSectionGradedRank (H : Ideal Cone) (hom : ∀ f∈H,∀ j,homogeneousComponent j f∈H)
    (i : Fin (r+1)) (away : ∀ z∈zeroLocus ℂ H,z i=0 → z=0) :
    let δ := TauCeti.dehomogenize (R := ℂ) i
    ∀ᶠ d : ℕ in atTop,Module.finrank ℂ ((homogeneousSubmodule (Fin (r+1)) ℂ d).map (Ideal.Quotient.mkₐ ℂ H).toLinearMap)=
      fibreCentreHilbert (H.map δ.toRingHom) d := by
  classical
  intro δ
  let J := H.map δ.toRingHom
  let q := Ideal.Quotient.mkₐ ℂ H
  let a := Ideal.Quotient.mkₐ ℂ J
  let φ := Ideal.Quotient.liftₐ H (a.comp δ) (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))
  filter_upwards [fibreCentreSectionPostulation H hom i away] with d bound
  let U := (homogeneousSubmodule (Fin (r+1)) ℂ d).map q.toLinearMap
  let V := (totalSpace d : Submodule ℂ Aff).map a.toLinearMap
  let L := φ.toLinearMap.domRestrict U
  have rangeL : L.range=V := by
    apply le_antisymm
    · rintro _ ⟨⟨_,⟨p,hp,rfl⟩⟩,rfl⟩
      exact ⟨δ p,mem_totalSpace.mpr ((TauCeti.totalDegree_dehomogenize_le i p).trans ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le),rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨f,hf,df⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (mem_totalSpace.mp hp)
      exact ⟨⟨q f,f,hf,rfl⟩,congrArg a df⟩
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨_,⟨p,hp,rfl⟩⟩ hz
    have hdeg := (mem_homogeneousSubmodule _ _).mp hp
    have mem : δ p∈J := Ideal.Quotient.eq_zero_iff_mem.mp (show a (δ p)=0 from hz)
    obtain ⟨f,hf,small,eqn⟩ := bound _ mem ((TauCeti.totalDegree_dehomogenize_le i p).trans hdeg.totalDegree_le)
    let F := ∑ j∈Finset.range (f.totalDegree+1), homogeneousComponent j f * X i ^ (d-j)
    have high : F.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun j hj => by
      have le := (Nat.le_of_lt_succ (mem_range.mp hj)).trans small
      simpa only [Nat.add_sub_cancel' le] using (homogeneousComponent_isHomogeneous j f).mul (isHomogeneous_X_pow i (d-j))
    have localEq : δ F=δ p := by
      simp only [F,map_sum,map_mul,map_pow,δ,TauCeti.dehomogenize_X,Fin.insertNth_apply_same,one_pow,mul_one]
      rw [←map_sum,sum_homogeneousComponent]; exact eqn
    have equal : F=p := TauCeti.dehomogenize_injOn i d high hdeg localEq
    apply Subtype.ext
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [←equal]
    exact H.sum_mem fun j _ => H.mul_mem_right _ (hom f hf j)
  have rank := (LinearEquiv.ofInjective L inj).finrank_eq
  rwa [rangeL] at rank

/-- A homogeneous plane section of cone dimension one, with no projective
point at infinity, has affine coordinate algebra of length its Hilbert
degree. Embedded components at the cone vertex are allowed. -/
theorem fibreCentreSectionDegree (H : Ideal Cone) (hom : ∀ f∈H,∀ j,homogeneousComponent j f∈H)
    (i : Fin (r+1)) (away : ∀ z∈zeroLocus ℂ H,z i=0 → z=0) (dim : affineDimension H=1) (e : ℕ)
    (deg : affineDegree H=(e:ℚ)) :
    let J := H.map (TauCeti.dehomogenize (R := ℂ) i).toRingHom
    Module.Finite ℂ (Aff ⧸ J) ∧ Module.finrank ℂ (Aff ⧸ J)=e := by
  intro J
  let P := coordinateHilbert H
  have lead : P.coeff 1=(e:ℚ) := by simpa only [affineDegree,dim,Nat.factorial_one,Nat.cast_one,one_mul] using deg
  have val (x : ℚ) : P.eval x=P.coeff 0+(e:ℚ)*x := by
    have eqn := P.as_sum_range_C_mul_X_pow' (n := 2) (by change affineDimension H < 2; omega)
    conv_lhs => rw [eqn]
    simp [sum_range_succ,lead]
  obtain ⟨D,gr⟩ := eventually_atTop.mp (fibreCentreSectionGradedRank H hom i away)
  obtain ⟨N,hpoly⟩ := eventually_atTop.mp (coordinateHilbert_eventually H)
  have length (m : ℕ) (hm : N ≤ m) (hd : D ≤ m+1) : fibreCentreHilbert J (m+1)=e := by
    have diff := fibreCentreGradedIncrement H hom m
    dsimp only at diff
    rw [gr (m+1) hd] at diff
    have cast : (fibreCentreHilbert H m:ℚ)+fibreCentreHilbert J (m+1)=fibreCentreHilbert H (m+1) := by exact_mod_cast diff
    rw [show (fibreCentreHilbert H m:ℚ)=P.eval (m:ℚ) from hpoly m hm,
      show (fibreCentreHilbert H (m+1):ℚ)=P.eval ((m+1:ℕ):ℚ) from hpoly _ (by omega),val,val] at cast
    push_cast at cast
    exact_mod_cast (by linarith : (fibreCentreHilbert J (m+1):ℚ)=e)
  let n := max D N+1
  have now : fibreCentreHilbert J n=e := length _ (le_max_right ..) (by omega)
  have next : fibreCentreHilbert J (n+1)=e := length _ (by dsimp only [n]; omega) (by dsimp only [n]; omega)
  let q := Ideal.Quotient.mkₐ ℂ J
  let W (k : ℕ) := (totalSpace k).map q.toLinearMap
  let _ : Module.Finite ℂ (totalSpace (σ := Fin r) (K := ℂ) (n+1)) := totalSpace_finite _
  let _ : Module.Finite ℂ (totalSpace (σ := Fin r) (K := ℂ) n) := totalSpace_finite _
  have eqn : W n=W (n+1) := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono (fun p hp => mem_totalSpace.mpr ((mem_totalSpace.mp hp).trans (Nat.le_succ n)))) (next.trans now.symm).le
  have top : W n=⊤ := fibreCentreCutoffStabilizes J n eqn
  have onto : Function.Surjective (q.toLinearMap.domRestrict (totalSpace n)) := LinearMap.range_eq_top.mp
    (by rw [LinearMap.range_domRestrict]; exact top)
  refine ⟨Module.Finite.of_surjective _ onto,?_⟩
  change Module.finrank ℂ (W n)=e at now
  rwa [top,finrank_top] at now

end
end SquareFreeQuintic
