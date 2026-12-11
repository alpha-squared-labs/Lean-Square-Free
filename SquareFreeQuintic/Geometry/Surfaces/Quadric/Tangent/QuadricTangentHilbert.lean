/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreNet
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertTwist
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentChartColength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreNet
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.Tactic

/-! Transfer of the cofactor colength bound to the right mixed coefficient. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Module MvPolynomial Submodule
open scoped Topology
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "box" => quadricAffineBox

private theorem tangentChartBoxPowers (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (n : ℕ) :
    (span ℂ (Set.range (fun i => quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i))))^n=box n n := by
  let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E
  have same : Set.range (a ∘ ρ)=Set.range a := ρ.surjective.range_comp a
  have first : span ℂ (Set.range a)=box 1 1 := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (quadricAffineBoxMem _ _ _).mpr
        ⟨splitChartCoordinateDegree _ _ _ i 0,splitChartCoordinateDegree _ _ _ i 1⟩
    · rw [←segreMapPiece,homogeneousSubmodule_one_eq_span_X,map_span,←Set.range_comp]
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      change quadricSegreDehomogenize (X j) ∈ span ℂ (Set.range a)
      rw [quadricSegreDehomogenize,aeval_X]
      exact quadricChartCoordinateSpan 1 _ _ _ j
  change (span ℂ (Set.range (a ∘ ρ)))^n=_
  rw [same,first,←segreMapPiece,←segreMapPiece,←Submodule.map_pow,homogeneousSubmodule_one_pow]

private theorem sectionChartKernelAgreement (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E E' : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (model' : ∀ w, E' w 0*E' w 3-E' w 1*E' w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (F : B) {n : ℕ} (hom : F.IsHomogeneous n) :
    quadricTangentAffineSection ρ c E F=0 ↔ quadricTangentAffineSection ρ c E' F=0 := by
  have rate (E₀ E₁ : W ≃ₗ[ℂ] W)
      (m₀ : ∀ w, E₀ w 0*E₀ w 3-E₀ w 1*E₀ w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
      (m₁ : ∀ w, E₁ w 0*E₁ w 3-E₁ w 1*E₁ w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
      (zero : quadricTangentAffineSection ρ c E₀ F=0) : quadricTangentAffineSection ρ c E₁ F=0 := by
    apply MvPolynomial.funext
    intro q
    let w := E₁.symm (quadricAffineSegrePoint q)
    have eq := m₁ w
    rw [show E₁ w=quadricAffineSegrePoint q from E₁.apply_symm_apply _] at eq
    have z : d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w)=0 := by
      rw [←eq]
      simp [quadricAffineSegrePoint]
    rw [map_zero,←aeval_eq_eval,tangentAffineSectionEval]
    exact tangentAffineSectionZero ρ c live E₀ d m₀ hom zero _ (quadricTangentNormalizeSum ρ c live w)
      ((mul_eq_zero.mp z).resolve_left dn)
  exact ⟨rate E E' model model',rate E' E model' model⟩

/-- The mixed Hilbert values of the homogeneous coordinate systems agree in
any two split charts of the same normalized quadric. -/
theorem quadricTangentHilbertChartChange (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E E' : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (model' : ∀ w, E' w 0*E' w 3-E' w 1*E' w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (L R : Fin 5 → B) (dl : ∀ i,(L i).IsHomogeneous 1) (dr : ∀ i,(R i).IsHomogeneous 4) (n s : ℕ) :
    let f := quadricTangentAffineSection ρ c E
    let g := quadricTangentAffineSection ρ c E'
    biHilbert (f ∘ L) (f ∘ R) n s=biHilbert (g ∘ L) (g ∘ R) n s := by
  intro f g
  let l := span ℂ (Set.range L)
  let r := span ℂ (Set.range R)
  let M := l^n*r^s
  let S := homogeneousSubmodule (Fin 5) ℂ
  have hl : l≤S 1 := span_le.mpr (by rintro _ ⟨j,rfl⟩; exact dl j)
  have hr : r≤S 4 := span_le.mpr (by rintro _ ⟨j,rfl⟩; exact dr j)
  have leftPower : l^n ≤ S n := by
    rw [show S n=(S 1)^n from (homogeneousSubmodule_one_pow (σ := Fin 5) (R := ℂ) n).symm]
    exact pow_le_pow_left' hl n
  have rightPower : r^s ≤ S (4*s) := by
    rw [show S (4*s)=(S 1)^(4*s) from (homogeneousSubmodule_one_pow (σ := Fin 5) (R := ℂ) (4*s)).symm,pow_mul]
    exact pow_le_pow_left' (hr.trans_eq (homogeneousSubmodule_one_pow (σ := Fin 5) (R := ℂ) 4).symm) s
  have grade : M≤S (n+4*s) := by
    exact (mul_le_mul' leftPower rightPower).trans (homogeneousSubmodule_mul ..)
  let _ : Module.Finite ℂ M := Module.Finite.of_fg
    (((fg_span (Set.finite_range L)).pow n).mul ((fg_span (Set.finite_range R)).pow s))
  let f₀ := f.toLinearMap.domRestrict M
  let g₀ := g.toLinearMap.domRestrict M
  have ker : f₀.ker=g₀.ker := by
    ext p
    exact sectionChartKernelAgreement ρ c live E E' d dn model model' p (grade p.property)
  have rf := f₀.finrank_range_add_finrank_ker
  have rg := g₀.finrank_range_add_finrank_ker
  rw [←ker] at rg
  have ranks : finrank ℂ f₀.range=finrank ℂ g₀.range := by omega
  have image (e : B →ₐ[ℂ] A) : (e.toLinearMap.domRestrict M).range =
      (span ℂ (Set.range (e ∘ L)))^n * (span ℂ (Set.range (e ∘ R)))^s := by
    rw [LinearMap.range_domRestrict,show M=l^n*r^s from rfl,
      Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
    simp only [l,r,Submodule.map_span,←Set.range_comp,AlgHom.coe_toLinearMap]
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers]
  exact (congrArg (fun S : Submodule ℂ A => finrank ℂ S) (image f)).symm.trans
    (ranks.trans (congrArg (fun S : Submodule ℂ A => finrank ℂ S) (image g)))

private theorem tangentHilbertQuadraticLower (s m h : ℕ)
    (bound : (4*s+m+1)^2 ≤ h+12*(s+1).choose 2) : 20*s^2 ≤ 2*h := by
  have tri : 2*(s+1).choose 2=(s+1)*s := by
    simpa [mul_comm] using Nat.choose_succ_right_eq (s+1) 1
  have twice : 2*(4*s+m+1)^2 ≤ 2*h+12*((s+1)*s) := calc
    _ ≤ 2*(h+12*(s+1).choose 2) := Nat.mul_le_mul_left 2 bound
    _ = 2*h+12*(2*(s+1).choose 2) := by ring
    _ = _ := by rw [tri]
  nlinarith only [twice,Nat.zero_le s,Nat.zero_le m,Nat.zero_le (m*s),Nat.zero_le (m^2)]

set_option maxHeartbeats 1750000 in
/-- The colength bound `12 * (s+1).choose 2` for the powers of the right
base ideal yields `J² ≥ 20` for the actual branch. -/
theorem quadricTangentRightDegreeOfColength {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (G : Fin 5 → P) (degree : ∀ i,(G i).IsHomogeneous 4)
    (avoid : ∀ z : Fin 4 → ℂ,z≠0 → z 3=0 → z 0*z 3=z 1*z 2 → ∃ i,aeval z (G i)≠0) :
    let b := quadricSegreDehomogenize ∘ G
    let I := Ideal.span (Set.range b)
    (∀ s : ℕ, Module.Finite ℂ (A ⧸ (I ^ s)) ∧ finrank ℂ (A ⧸ (I ^ s)) ≤ 12*(s+1).choose 2) →
    (∀ n s : ℕ, biHilbert D.a D.b n s=finrank ℂ (box n n*(span ℂ (Set.range b))^s : Submodule ℂ A)) →
    20≤d 2 := by
  intro b I colength same
  let rightSpan := span ℂ (Set.range b)
  have powers (n : ℕ) : (box 1 1)^n=box n n := by
    rw [←segreMapPiece,←segreMapPiece,←Submodule.map_pow,homogeneousSubmodule_one_pow]
  obtain ⟨M,cut⟩ := hilbertFixedTwist (box 1 1) rightSpan (Module.Finite.iff_fg.mp inferInstance)
    (fg_span (Set.finite_range b)) 4 4 (fun s => 12*(s+1).choose 2) (by
      intro s
      filter_upwards [quadricSegreNetBoxBound G degree avoid s (colength s).1] with n ⟨u,v⟩
      rw [powers,pow_two,add_comm n (4*s)] at *
      exact ⟨u,v.trans (Nat.add_le_add_left (colength s).2 _)⟩)
  have base (s : ℕ) (hs : M ≤ s) : (4*s+M+1)^2≤biHilbert D.a D.b M s+12*(s+1).choose 2 := by
    rw [same,←powers,pow_two]
    exact cut s hs
  have monotone (n n' s : ℕ) (le : n≤n') : biHilbert D.a D.b n s≤biHilbert D.a D.b n' s := by
    rw [same,same]
    let _ : Module.Finite ℂ (box n' n' * rightSpan^s : Submodule ℂ A) :=
      Module.Finite.of_fg ((Module.Finite.iff_fg.mp (quadricAffineBoxFinite n' n')).mul
        ((fg_span (Set.finite_range b)).pow s))
    have boxLe : box n n ≤ box n' n' := by
      intro p hp
      obtain ⟨p₀,p₁⟩ := (quadricAffineBoxMem p n n).mp hp
      exact (quadricAffineBoxMem p n' n').mpr ⟨p₀.trans le,p₁.trans le⟩
    change finrank ℂ (box n n * rightSpan^s : Submodule ℂ A) ≤
      finrank ℂ (box n' n' * rightSpan^s : Submodule ℂ A)
    exact Submodule.finrank_mono (mul_le_mul_left boxLe (rightSpan^s))
  have comparison (q : ℕ) (hq : 0<q) : 20*(q:ℝ)^2 ≤ mixedVolume 2 d 1 q := by
    have limit := mixed 1 q one_pos hq
    simp only [show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat,one_mul,Nat.cast_one] at limit
    apply ge_of_tendsto limit
    filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (0:ℕ)] with k hk kp
    have kq : k≤q*k := Nat.le_mul_of_pos_left _ hq
    have hs : (4*(q*k)+M+1)^2≤biHilbert D.a D.b k (q*k)+12*((q*k)+1).choose 2 :=
      (base (q*k) (hk.trans kq)).trans (Nat.add_le_add_right (monotone M k (q*k) hk) _)
    have real := (Nat.cast_le (α := ℝ)).mpr (tangentHilbertQuadraticLower _ _ _ hs)
    push_cast at real
    apply (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr kp : (0:ℝ)<k))).mpr
    rwa [mul_pow,←mul_assoc] at real
  have le : ∀ᶠ q : ℕ in atTop,20*(q:ℝ)^2+0*(q:ℝ)+0 ≤ (d 2:ℝ)*(q:ℝ)^2+2*d 1*(q:ℝ)+d 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    have g := comparison q hq
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose] at g
    linarith
  have degree := le_of_tendsto_of_tendsto (quadraticLimit 20 0 0) (quadraticLimit (d 2:ℝ) (2*d 1) (d 0))
    (le.mono fun n hn => div_le_div_of_nonneg_right hn (sq_nonneg (n:ℝ)))
  exact_mod_cast degree

end
end SquareFreeQuintic
