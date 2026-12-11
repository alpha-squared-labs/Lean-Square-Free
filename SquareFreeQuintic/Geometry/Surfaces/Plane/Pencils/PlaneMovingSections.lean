/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneSmallBaseSum
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneProperSections
import Mathlib.Tactic

/-! General residual hyperplanes chosen after fixing the
affine chart in which all base lengths have been computed. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k]

private abbrev PointRing (x : Fin 2 → k) :=
  Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))

private theorem pointResidue (x : Fin 2 → k) :
    ∃ ρ : PointRing x →ₐ[k] k, ∀ z, ρ z ≠ 0 → IsUnit z := by
  let P := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
  let S := PointRing x
  have nz (s : P.primeCompl) : (aeval x) s.val ≠ 0 :=
    fun zero => s.property ((mem_vanishingIdeal_singleton_iff x _).mpr zero)
  let ρ : S →ₐ[k] k := IsLocalization.liftAlgHom (M := P.primeCompl) (f := aeval x) (fun s => (nz s).isUnit)
  have val (f : MvPolynomial (Fin 2) k) : ρ (algebraMap _ S f) = aeval x f := IsLocalization.lift_eq ..
  refine ⟨ρ,fun z live => ?_⟩
  obtain ⟨⟨f,s⟩,eqn⟩ := IsLocalization.surj P.primeCompl z
  have h := congrArg ρ eqn
  rw [map_mul,val f,val s.val] at h
  have fn : aeval x f ≠ 0 := h ▸ mul_ne_zero live (nz s)
  have unit := (IsLocalization.AtPrime.isUnit_to_map_iff S P f).mpr
    (fun mem => fn ((mem_vanishingIdeal_singleton_iff x _).mp mem))
  exact isUnit_of_mul_isUnit_left (eqn.symm ▸ unit)

/-- Choose two global residual sections whose complete intersection
is contained in the specified chart and generates the entire base ideal
at every specified point there. Its length outside these points completes
their base length to h². -/
theorem planeResidualMovingSections [IsAlgClosed k] {h : ℕ} (positive : 0<h)
    (N L : MvPolynomial (Fin 3) k) (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k)
    (v : ℕ) (distinct : Function.Injective θ)
    (root : ∀ t, a t^(min v 2)*Q t=N-C (θ t)*L)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i < j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (a₀ b₀ : k) (pts : Finset (Fin 2 → k)) :
    let B := fun t => Q t * ∏ j ∈ univ.erase t, a j^(2-min v 2)
    let φ := planeBezoutChart a₀ b₀
    (∀ t, (B t).IsHomogeneous h) →
    (∀ z : Fin 3 → k, z ≠ 0 → (∀ t, eval z (B t)=0) → z 0+a₀*z 1+b₀*z 2≠0) →
    ∃ u w : Fin 5 → k, ∃ moving : Finset (Fin 2 → k),
      let U := φ (∑ t,u t • B t)
      let V := φ (∑ t,w t • B t)
      let base := fun x : Fin 2 → k =>
        let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
        Module.length S (S ⧸ Ideal.span (Set.range (fun t => algebraMap _ S (φ (B t)))))
      U.totalDegree=h ∧ V.totalDegree=h ∧ IsRelPrime U V ∧
      (∀ z : Fin 3 → k, z ≠ 0 → eval z (∑ t,u t • B t)=0 → eval z (∑ t,w t • B t)=0 →
        z 0+a₀*z 1+b₀*z 2≠0) ∧
      (∀ x ∈ pts, let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
        Ideal.span {algebraMap _ S U,algebraMap _ S V} =
          Ideal.span (Set.range (fun t => algebraMap _ S (φ (B t))))) ∧
      (∀ x, x∈moving ↔ x∉pts ∧ eval x U=0 ∧ eval x V=0) ∧
      (∑ x ∈ moving, planeAffinePointLength x U V) + (∑ x ∈ pts, base x) = ((h^2 : ℕ) : ℕ∞) := by
  intro B φ deg inside
  classical
  let G (i) := homogeneousComponent h (φ (B i))
  obtain ⟨live,primitive,retain⟩ := planeChartNetAtInfinity positive a₀ b₀ B deg inside
  let R (p : pts) := PointRing p.val
  let f (p : pts) : MvPolynomial (Fin 3) k →ₐ[k] R p :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (R p)).comp φ
  choose ρ unit using fun p : pts => pointResidue p.val
  choose i j lt outside using fun p : pts => planeChartLinePosition a a₀ b₀ position p.val
  have generates (p : pts) : Ideal.span (Set.range (f p ∘ B)) = Ideal.span {f p (B (i p)),f p (B (j p))} := by
    let P := (vanishingIdeal k {p.val} : Ideal (MvPolynomial (Fin 2) k))
    have others (t) (hi : t≠i p) (hj : t≠j p) : IsUnit (f p (a t)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (R p) P _).mpr
        (fun z => outside p t hi hj ((mem_vanishingIdeal_singleton_iff _ _).mp z))
    have diff : IsUnit (f p (C (θ (i p))) - f p (C (θ (j p)))) := by
      rw [← map_sub,← map_sub]; exact (((sub_ne_zero.mpr (distinct.ne (lt p).ne)).isUnit).map C).map (f p)
    have eqns (t) := congrArg (f p) (root t)
    have hloc := planeCoordinateBaseIdeals (f p N) (f p L) (f p ∘ a) (fun t => f p (C (θ t)))
      (f p ∘ Q) (min v 2) (2-min v 2) (i p) (j p) (lt p).ne diff others
      (fun t => by simpa only [Function.comp_apply,map_sub,map_pow,map_mul] using eqns t)
    simpa only [B,Function.comp_def,map_mul,map_prod,map_pow] using hloc.2.2
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin 2) k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨u,w,nonzero,proper,localPair⟩ := planeCommonBaseSections G live primitive R ρ unit
    (fun p => f p ∘ B) i j (fun p => (lt p).ne) generates
  let U := φ (∑ t,u t • B t)
  let V := φ (∑ t,w t • B t)
  obtain ⟨du,dv,tops,allInside⟩ := retain u w proper
  have liveU : U ≠ 0 := by intro zero; rw [show φ (∑ t,u t • B t)=0 from zero,totalDegree_zero] at du; omega
  obtain ⟨allPts,cover,total⟩ := planeAffineBezoutPoints liveU tops
  let length (x : Fin 2 → k) := planeAffinePointLength x U V
  let all := allPts ∪ pts
  let base (x : Fin 2 → k) := Module.length (PointRing x)
    (PointRing x ⧸ Ideal.span (Set.range (fun t => algebraMap _ (PointRing x) (φ (B t)))))
  have localEq (x) (hx : x∈pts) : Ideal.span {algebraMap _ (PointRing x) U,algebraMap _ (PointRing x) V} =
      Ideal.span (Set.range (fun t => algebraMap _ (PointRing x) (φ (B t)))) := by
    let p : pts := ⟨x,hx⟩
    have evalSum (v : Fin 5 → k) : algebraMap _ (PointRing x) (φ (∑ t,v t • B t)) = ∑ t,v t • f p (B t) := by
      change f p (∑ t,v t • B t) = _; rw [map_sum]; simp only [map_smul]
    rw [show algebraMap _ (PointRing x) U = _ from evalSum u,
      show algebraMap _ (PointRing x) V = _ from evalSum w]
    exact localPair p
  have baseLength := sum_congr (s₁ := pts) rfl (fun x hx => show length x=base x from
    congrArg (fun J : Ideal (PointRing x) => Module.length (PointRing x) (PointRing x ⧸ J)) (localEq x hx))
  have extend : (∑ x ∈ allPts,length x) = ∑ x ∈ all,length x := by
    apply sum_subset subset_union_left
    intro x _ outside
    exact planeAffinePointLengthOff (fun z => outside ((cover x).mpr z))
  have split := sum_sdiff (f := length) (show pts⊆all from subset_union_right)
  rw [baseLength,← extend,← total,du,dv,← pow_two] at split
  refine ⟨u,w,all \ pts,du,dv,planeRelPrimeOfTopForms liveU tops,allInside,localEq,?_,split⟩
  · intro x
    simp only [all,mem_sdiff,mem_union,cover]
    tauto

end
end SquareFreeQuintic
