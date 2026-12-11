/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonSection
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreGradedProjection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanThreeSpaceObstruction
import all SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreGradedProjection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
import Mathlib.Tactic

/-! The cubic equation in the three-space spanned by a left image. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ
local notation "P₅" => MvPolynomial (Fin 5) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem cubicThreeSpaceHilbert (x : Fin 4 → K) (a : Fin 5 → K) (U : Fin 4 ↪ Fin 5)
    (coords : x = a ∘ U) (spanEq : Submodule.span ℂ (Set.range x) = Submodule.span ℂ (Set.range a)) :
    coordinateHilbert (RingHom.ker (fibreCentreRayMap x).toRingHom) =
      coordinateHilbert (fibreCentreSurfaceIdeal a) := by
  classical
  let R := fibreCentreRayMap x
  let S := fibreCentreRayMap a
  let I := RingHom.ker R.toRingHom
  let J := fibreCentreSurfaceIdeal a
  have jKer : J = RingHom.ker S.toRingHom := by
    ext f
    change aeval (fun j => Polynomial.C (a j)*Polynomial.X) (MvPolynomial.map (algebraMap ℂ K) f) = 0 ↔
      fibreCentreRayMap a f = 0
    rw [fibreCentreRayMap,aeval_map_algebraMap]
  let ι := rename (R := ℂ) U
  have restrictions (j : Fin 5) : ∃ c : Fin 4 → ℂ, ∑ i,c i • x i = a j :=
    (Submodule.mem_span_range_iff_exists_fun ..).mp (spanEq.symm ▸ Submodule.subset_span (Set.mem_range_self j))
  choose c hc using restrictions
  let L (j : Fin 5) : P₄ := ∑ i,C (c j i)*X i
  have hom (j : Fin 5) : (L j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ 1 (fun i _ => isHomogeneous_C_mul_X (c j i) i)
  let π : P₅ →ₐ[ℂ] P₄ := aeval L
  have restrict : S.comp ι = R := by
    apply algHom_ext
    intro i
    simp [S,R,ι,fibreCentreRayMap,coords]
  have extend : R.comp π = S := by
    apply algHom_ext
    intro j
    simp only [AlgHom.comp_apply,π,aeval_X]
    change fibreCentreRayMap x (L j) = fibreCentreRayMap a (X j)
    have original : fibreCentreRayMap a (X j) = Polynomial.C (a j)*Polynomial.X := aeval_X ..
    rw [original,fibreCentreRayHomogeneous _ _ _ (hom j),pow_one]
    have eval : aeval x (L j) = a j := by
      simpa only [L,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def] using hc j
    rw [eval]
  let q := Ideal.Quotient.mkₐ ℂ J
  let g := q.comp ι
  have ker : I = RingHom.ker g.toRingHom := by
    ext f
    change R f = 0 ↔ Ideal.Quotient.mk J (ι f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,jKer,RingHom.mem_ker]
    change R f = 0 ↔ S (ι f) = 0
    rw [show S (ι f) = R f from DFunLike.congr_fun restrict f]
  have sectionEq (f : P₅) : g (π f) = q f := by
    apply sub_eq_zero.mp
    change q (ι (π f)) - q f = 0
    rw [←map_sub]
    change Ideal.Quotient.mk J (ι (π f) - f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,jKer,RingHom.mem_ker,map_sub]
    have equal : S (ι (π f)) = S f :=
      (DFunLike.congr_fun restrict (π f)).trans (DFunLike.congr_fun extend f)
    exact sub_eq_zero.mpr equal
  let h : (P₄ ⧸ I) →ₐ[ℂ] (P₅ ⧸ J) :=
    Ideal.Quotient.liftₐ I g (fun f hf => RingHom.mem_ker.mp
      (show f ∈ RingHom.ker g.toRingHom from ker ▸ hf))
  have inj : Function.Injective h := by
    apply (injective_iff_map_eq_zero h).mpr
    intro v
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
    intro hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [ker,RingHom.mem_ker]
    exact hz
  have same (n : ℕ) : fibreCentreHilbert I n = fibreCentreHilbert J n := by
    let A := (totalSpace n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
    let B := (totalSpace n).map q.toLinearMap
    have target : A.map h.toLinearMap = B := by
      apply le_antisymm
      · rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
        exact ⟨ι f,mem_totalSpace.mpr ((totalDegree_rename_le _ f).trans (mem_totalSpace.mp hf)),rfl⟩
      · rintro _ ⟨f,hf,rfl⟩
        have hπ : (π f).totalDegree ≤ f.totalDegree := by
          have le := totalDegree_aeval_le (D := 1) f (fun j _ => (hom j).totalDegree_le)
          simpa only [mul_one] using le
        exact ⟨Ideal.Quotient.mk I (π f),⟨π f,mem_totalSpace.mpr (hπ.trans (mem_totalSpace.mp hf)),rfl⟩,sectionEq f⟩
    exact ((Submodule.equivMapOfInjective h.toLinearMap inj A).finrank_eq).trans
      (congrArg (fun V : Submodule ℂ (P₅ ⧸ J) => finrank ℂ V) target)
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually I,coordinateHilbert_eventually J] with n hi hj
  exact hi.symm.trans ((congrArg (fun m : ℕ => (m:ℚ)) (same n)).trans hj)

set_option maxHeartbeats 1400000 in
/-- In a three-space spanned by the left image, four independent
coordinates give a homogeneous prime generator of the image degree. -/
theorem surfaceThreeSpaceEquation (D : Branch K) (full : fullProjections D 2)
    {e : ℕ} (ep : 0<e) (degree : projectedDegree D.a 2 e)
    (rank : finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4) (U : Fin 4 ↪ Fin 5) :
    ∃ F : P₄, F.IsHomogeneous e ∧ Irreducible F ∧ ∀ Q : P₄,
      fibreCentreRayMap (D.a ∘ U) Q = 0 ↔ F ∣ Q := by
  let a := D.a ∘ U
  let R := fibreCentreRayMap a
  let J := RingHom.ker R.toRingHom
  have independent := fourIndependent D full rank U
  let _ : Module.Finite ℂ (Submodule.span ℂ (Set.range D.a)) := Module.Finite.of_fg
    (Submodule.fg_span (Set.finite_range D.a))
  have spanEq : Submodule.span ℂ (Set.range a) = Submodule.span ℂ (Set.range D.a) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.range_comp_subset_range ..))
    rw [rank,finrank_span_eq_card independent,Fintype.card_fin]
  have hilbert : coordinateHilbert J = coordinateHilbert (fibreCentreSurfaceIdeal D.a) :=
    cubicThreeSpaceHilbert a D.a U rfl spanEq
  obtain ⟨dim,deg⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 e ep degree
  have dimJ : affineDimension J = 3 := (congrArg Polynomial.natDegree hilbert).trans dim
  have degJ : affineDegree J = e := by
    rw [affineDegree,dimJ,hilbert]
    rw [affineDegree,dim] at deg
    exact deg
  let z (i : Fin 4) := Polynomial.C (a i)*Polynomial.X
  let y (i : Fin 3) := z i.succ
  let I := (⟨Fin.succ,Fin.succ_injective _⟩ : Fin 3 ↪ Fin 4).trans U
  have ind : AlgebraicIndependent ℂ y := (surfaceLeftTripleFinite D full I).2
  have dep : ¬ AlgebraicIndependent ℂ z := by
    intro all
    have bot : J = ⊥ := by
      apply eq_bot_iff.mpr
      intro Q hQ
      have injective : Function.Injective R := algebraicIndependent_iff_injective_aeval.mp all
      exact Ideal.mem_bot.mpr (injective ((show R Q = 0 from hQ).trans (map_zero R).symm))
    rw [bot,bottomDim 4] at dimJ
    contradiction
  have permute : Fin.cases (z 0) y = z := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  obtain ⟨F,irr,pos,kernel⟩ := exists_principal_relation_of_dependent (z 0) y ind (permute.symm ▸ dep)
  rw [permute] at kernel
  have kerJ : J = Ideal.span {F} := by
    ext Q
    rw [Ideal.mem_span_singleton]
    exact kernel Q
  have van : R F = 0 := (kernel F).mpr dvd_rfl
  have degPos : 0 < F.totalDegree := (Nat.pos_of_ne_zero pos).trans_le (degreeOf_le_totalDegree F 0)
  have n : F.totalDegree = e := by
    rw [kerJ,affineDegree_hypersurface F irr.ne_zero degPos] at degJ
    exact_mod_cast degJ
  have other (j : ℕ) (hj : j ≠ F.totalDegree) : homogeneousComponent j F = 0 := by
    have zero : R (homogeneousComponent j F) = 0 := by
      rw [fibreCentreRayHomogeneous _ _ j (homogeneousComponent_isHomogeneous _ _),←coeffRay a F j,van]
      simp
    by_contra! live
    have large := totalDegree_le_of_dvd_of_isDomain ((kernel _).mp zero) live
    rw [(homogeneousComponent_isHomogeneous j F).totalDegree live] at large
    exact live (homogeneousComponent_eq_zero j F (lt_of_le_of_ne large hj.symm))
  have same : F = homogeneousComponent F.totalDegree F := by
    calc
      F = ∑ j ∈ range (F.totalDegree+1),homogeneousComponent j F := (sum_homogeneousComponent F).symm
      _ = _ := Finset.sum_eq_single F.totalDegree (fun j _ hj => other j hj) (by simp)
  have hom : F.IsHomogeneous F.totalDegree :=
    (congrArg (fun Q : P₄ => Q.IsHomogeneous F.totalDegree) same).mpr
      (homogeneousComponent_isHomogeneous F.totalDegree F)
  exact ⟨F,n ▸ hom,irr,kernel⟩

/-- Any four actual left coordinates of the cubic image spanning a
three-space have a principal cone ideal generated in homogeneous degree three. -/
theorem cubicThreeSpaceEquation (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 3) (rank : finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4)
    (U : Fin 4 ↪ Fin 5) :
    ∃ F : P₄, F.IsHomogeneous 3 ∧ Irreducible F ∧ ∀ Q : P₄,
      fibreCentreRayMap (D.a ∘ U) Q = 0 ↔ F ∣ Q :=
  surfaceThreeSpaceEquation D full (by decide) degree rank U

end
end SquareFreeQuintic
