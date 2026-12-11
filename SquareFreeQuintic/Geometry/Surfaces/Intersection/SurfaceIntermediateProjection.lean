/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicRetainedHilbert
import all SquareFreeQuintic.Geometry.Branches.BranchFieldEquiv
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicRetainedHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
import all SquareFreeQuintic.Geometry.Projections.PairedLeftProjectionRank
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Tactic

/-! A projection that retains one complete block preserves its endpoint
after weighting by the field degree. The intermediate image that retains
the left triple and the complete right block allows both comparisons. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Submodule Module
open scoped Topology Pointwise
noncomputable section

private theorem biHilbertSwap {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ} (a b : Fin h → K) (m n : ℕ) :
    biHilbert a b m n = biHilbert b a n m := by
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,mul_comm]

private theorem surfaceMixedVolumeSwap (d : ℕ → ℕ) (A B : ℝ) :
    mixedVolume 2 (fun j => d (2-j)) A B = mixedVolume 2 d B A := by
  norm_num [mixedVolume,sum_range_succ,Nat.choose]
  ring

private theorem surfaceTwoBlockHilbertMonotone {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ}
    (a b : Fin h → K) (i j : Fin h) (ai : a i=1) (bj : b j=1)
    {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    biHilbert a b m n ≤ biHilbert a b m' n' := by
  let U := span ℂ (Set.range a)
  let V := span ℂ (Set.range b)
  have oneU : 1 ≤ U := Submodule.one_le.mpr (ai ▸ subset_span (Set.mem_range_self i))
  have oneV : 1 ≤ V := Submodule.one_le.mpr (bj ▸ subset_span (Set.mem_range_self j))
  let _ : Module.Finite ℂ (U^m' * V^n' : Submodule ℂ K) :=
    Module.Finite.of_fg (((fg_span (Set.finite_range a)).pow m').mul ((fg_span (Set.finite_range b)).pow n'))
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers]
  change finrank ℂ (U^m * V^n : Submodule ℂ K) ≤ finrank ℂ (U^m' * V^n' : Submodule ℂ K)
  exact Submodule.finrank_mono (mul_le_mul' (pow_right_monotone oneU hm) (pow_right_monotone oneV hn))

variable {E K : Type*} [Field E] [Field K] [Algebra ℂ E] [Algebra ℂ K]

private theorem finiteBlockBiHilbertLower [Algebra E K] [IsScalarTower ℂ E K] [FiniteDimensional E K]
    {h k : ℕ} (a b : Fin h → K) (x y : Fin k → E) (i : Fin h) (one : a i=1)
    (gen : IntermediateField.adjoin E (Set.range a) = ⊤)
    (xa : span ℂ (Set.range ((algebraMap E K) ∘ x)) ≤ span ℂ (Set.range a))
    (yb : span ℂ (Set.range ((algebraMap E K) ∘ y)) ≤ span ℂ (Set.range b))
    (m n : ℕ) :
    finrank E K * biHilbert x y m n ≤ biHilbert a b (m+(finrank E K-1)) n := by
  let f := IsScalarTower.toAlgHom ℂ E K
  let U := span ℂ (Set.range a)
  let W := span ℂ (Set.range b)
  let B : Submodule ℂ E := (span ℂ (Set.range x))^m * (span ℂ (Set.range y))^n
  let p := finrank E K-1
  let _ : Module.Finite ℂ B := Module.Finite.of_fg (((fg_span (Set.finite_range x)).pow m).mul
    ((fg_span (Set.finite_range y)).pow n))
  let _ : Module.Finite ℂ (U^(m+p) * W^n : Submodule ℂ K) :=
    Module.Finite.of_fg (((fg_span (Set.finite_range a)).pow (m+p)).mul ((fg_span (Set.finite_range b)).pow n))
  have image : B.map f.toLinearMap ≤ U^m * W^n := by
    simp only [B,Submodule.map_mul,Submodule.map_pow,Submodule.map_span,←Set.range_comp]
    exact mul_le_mul' (pow_le_pow_left' xa m) (pow_le_pow_left' yb n)
  have h := finiteBlockHilbertLower a i one gen B p le_rfl
  have bound : U^p * B.map f.toLinearMap ≤ U^(m+p) * W^n := by
    calc
      _ ≤ U^p * (U^m * W^n) := mul_le_mul' le_rfl image
      _ = _ := by rw [pow_add,←mul_assoc,mul_comm (U^p) (U^m)]
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers]
  exact h.trans (Submodule.finrank_mono bound)

private theorem surfaceFiniteBlockRay [Algebra E K] [IsScalarTower ℂ E K] [FiniteDimensional E K]
    {h k : ℕ} (a b : Fin h → K) (x y : Fin k → E) (i j : Fin h) (ai : a i=1) (bj : b j=1)
    (gen : IntermediateField.adjoin E (Set.range a) = ⊤)
    (xa : span ℂ (Set.range ((algebraMap E K) ∘ x)) ≤ span ℂ (Set.range a))
    (yb : span ℂ (Set.range ((algebraMap E K) ∘ y)) ≤ span ℂ (Set.range b))
    (p q : ℕ) (hp : 0<p) {image source : ℝ}
    (lhs : Tendsto (fun n : ℕ => 2*(biHilbert x y (p*n) (q*n):ℝ)/(n:ℝ)^2) atTop (𝓝 image))
    (rhs : Tendsto (fun n : ℕ => 2*(biHilbert a b (p*n) (q*n):ℝ)/(n:ℝ)^2) atTop (𝓝 source)) :
    (finrank E K:ℝ)*image ≤ source := by
  let c := finrank E K-1
  have shifted := shiftedHilbertLimit (fun n => biHilbert a b (p*n) (q*n)) source rhs 1 c
  simp only [Nat.cast_one,one_mul] at shifted
  apply le_of_tendsto_of_tendsto (lhs.const_mul (finrank E K:ℝ)) shifted
  filter_upwards with n
  rw [←mul_div_assoc,mul_left_comm (finrank E K:ℝ)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [←Nat.cast_mul]
  exact_mod_cast (finiteBlockBiHilbertLower a b x y i ai gen xa yb (p*n) (q*n)).trans
    (surfaceTwoBlockHilbertMonotone a b i j ai bj
      (show p*n+c ≤ p*(c+n) by
        rw [Nat.mul_add]
        have hc := Nat.le_mul_of_pos_left c hp
        omega)
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

private theorem surfaceCoordinateFieldNormalize (a : Fin 5 → K) (p : Fin 5) (base : a 0=1) (live : a p ≠ 0) :
    IntermediateField.adjoin ℂ (Set.range (fun i => a i/a p)) = blockField a := by
  let F := IntermediateField.adjoin ℂ (Set.range (fun i => a i/a p))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact (blockField a).div_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
      (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self p))
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have h := F.div_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
      (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0 : Fin 5)))
    rwa [div_div_div_cancel_right₀ live,base,div_one] at h

private def padTriple {F : Type*} [Zero F] (x : Fin 3 → F) : Fin 5 → F :=
  fun i => Fin.addCases (motive := fun _ => F) x (fun _ : Fin 2 => 0) i

private theorem padTripleLeft {F : Type*} [Zero F] (x : Fin 3 → F) (i : Fin 3) :
    padTriple x (i.castAdd 2) = x i := Fin.addCases_left i

private theorem padTripleRight {F : Type*} [Zero F] (x : Fin 3 → F) (i : Fin 2) :
    padTriple x (Fin.natAdd 3 i) = 0 := Fin.addCases_right i

private theorem paddedSpan (x : Fin 3 → K) :
    span ℂ (Set.range (padTriple x)) = span ℂ (Set.range x) := by
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨i,rfl⟩
    refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
    · rw [padTripleLeft]
      exact subset_span (Set.mem_range_self j)
    · rw [padTripleRight]
      exact (span ℂ (Set.range x)).zero_mem
  · rintro _ ⟨i,rfl⟩
    apply subset_span
    exact ⟨i.castAdd 2,padTripleLeft x i⟩

private theorem paddedAdjoin (x : Fin 3 → K) :
    IntermediateField.adjoin ℂ (Set.range (padTriple x)) =
      IntermediateField.adjoin ℂ (Set.range x) := by
  let F := IntermediateField.adjoin ℂ (Set.range x)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
    · rw [padTripleLeft]
      exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)
    · rw [padTripleRight]
      exact F.zero_mem
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castAdd 2,padTripleLeft x i⟩

/-- The function field of the image retaining the left triple and the complete right block. -/
def leftTripleRightField (D : Branch K) (I : Fin 3 ↪ Fin 5) : IntermediateField ℂ K :=
  surfaceRatioField (D.a ∘ I) ⊔ blockField D.b

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The intermediate image retaining the full right block has the
original right endpoint and the paired left endpoint after
weighting by its field degree. Its weighted mixed coefficient
lies between the paired and complete mixed coefficients. -/
theorem surfaceIntermediateProjection {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (I : Fin 3 ↪ Fin 5) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s) :
    let r := finrank (leftTripleRightField D I) K
    let k := finrank (pairedField D I) K
    ∃ e : ℕ → ℕ, r*e 0 = k*s ∧ r*e 2 = d 2 ∧ 2*(k*s)+k*l ≤ r*e 1 ∧ r*e 1 ≤ d 1 ∧
      ∀ A B : ℕ, 0<A → 0<B →
        Tendsto (fun m : ℕ => 2*(biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b (A*m) (B*m):ℝ)/(m:ℝ)^2)
          atTop (𝓝 (mixedVolume 2 e A B)) := by
  classical
  intro r k
  let L := surfaceRatioField (D.a ∘ I)
  let B := blockField D.b
  let E := leftTripleRightField D I
  let C := pairedField D I
  have lE : L ≤ E := le_sup_left
  have bE : B ≤ E := le_sup_right
  have ap : D.a (I 0) ≠ 0 := (D.unitCoords (I 0)).1
  have bp : D.b (I 0) ≠ 0 := (D.unitCoords (I 0)).2
  let α (i : Fin 3) := D.a (I i) / D.a (I 0)
  let β (i : Fin 3) := D.b (I i) / D.b (I 0)
  have lC : L ≤ C := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,0,rfl⟩)
  have cE : C ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
    · have mem (t : Fin 3) : α t ∈ E := lE (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self t))
      have h := E.div_mem (mem i) (mem j)
      change D.a (I i) / D.a (I j) ∈ E
      simpa only [α, div_div_div_cancel_right₀ ap] using h
    · have mem (t : Fin 3) : D.b (I t) ∈ E := bE (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self _))
      exact E.div_mem (mem i) (mem j)
  let fL := IntermediateField.inclusion lE
  let fB := IntermediateField.inclusion bE
  let fC := IntermediateField.inclusion cE
  let _ : Algebra L E := fL.toRingHom.toAlgebra
  let _ : Algebra B E := fB.toRingHom.toAlgebra
  let _ : Algebra C E := fC.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ L E := IsScalarTower.of_algebraMap_eq (fun c => (fL.commutes c).symm)
  let _ : IsScalarTower ℂ B E := IsScalarTower.of_algebraMap_eq (fun c => (fB.commutes c).symm)
  let _ : IsScalarTower ℂ C E := IsScalarTower.of_algebraMap_eq (fun c => (fC.commutes c).symm)
  let _ : IsScalarTower ℂ B K := IntermediateField.isScalarTower_mid' (S := B)
  let _ : IsScalarTower ℂ E K := IntermediateField.isScalarTower_mid' (S := E)
  let _ : IsScalarTower L E K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower B E K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower C E K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨finL,cone⟩ := surfaceLeftTripleFinite D full I
  let _ : FiniteDimensional L K := finL
  let _ : FiniteDimensional B K := (surfaceRightProjectionFields D full I).1
  let _ : FiniteDimensional C K := pairedProjectionFinite D 2 I full.1 full.2.1
  let _ : FiniteDimensional E K := FiniteDimensional.right L E K
  let _ : FiniteDimensional L E := FiniteDimensional.left L E K
  let _ : FiniteDimensional B E := FiniteDimensional.left B E K
  let _ : FiniteDimensional C E := FiniteDimensional.left C E K
  have dimB : Algebra.trdeg ℂ B = 2 := full.2.2.1
  have dimE : Algebra.trdeg ℂ E = 2 := by
    apply le_antisymm ((trdeg_le_of_injective E.val E.val.injective).trans full.1.le)
    have le := trdeg_le_of_injective fB fB.injective
    rw [dimB] at le
    exact le
  let x₃ : Fin 3 → L := adjoinedCoordinate α
  let x : Fin 5 → L := padTriple x₃
  let y : Fin 5 → B := adjoinedCoordinate D.b
  let X : Fin 5 → E := fL ∘ x
  let Y : Fin 5 → E := fB ∘ y
  have x0 : x 0 = 1 := by
    change padTriple x₃ ((0 : Fin 3).castAdd 2) = 1
    rw [padTripleLeft]
    exact Subtype.ext (div_self ap)
  have y0 : y 0 = 1 := Subtype.ext D.normalized.2
  have X0 : X 0=1 := by simp [X,x0]
  have Y0 : Y 0=1 := by simp [Y,y0]
  have genx : IntermediateField.adjoin ℂ (Set.range x) = ⊤ := (paddedAdjoin x₃).trans (adjoinedCoordinateGenerates α)
  have geny : IntermediateField.adjoin ℂ (Set.range y) = ⊤ := adjoinedCoordinateGenerates D.b
  have ambientX : ((algebraMap E K) ∘ X) = padTriple α := by
    funext i
    refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
    · change (x (j.castAdd 2) : K) = padTriple α (j.castAdd 2)
      dsimp only [x]
      rw [padTripleLeft,padTripleLeft]
      rfl
    · change (x (Fin.natAdd 3 j) : K) = padTriple α (Fin.natAdd 3 j)
      dsimp only [x]
      rw [padTripleRight,padTripleRight]
      rfl
  have ambientY : ((algebraMap E K) ∘ Y) = D.b := rfl
  have genE : IntermediateField.adjoin ℂ (Set.range X ∪ Set.range Y) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.map_top,IntermediateField.fieldRange_val,IntermediateField.adjoin_map,Set.image_union,←Set.range_comp,←Set.range_comp,
      IntermediateField.adjoin_union]
    change IntermediateField.adjoin ℂ (Set.range ((algebraMap E K) ∘ X)) ⊔
      IntermediateField.adjoin ℂ (Set.range ((algebraMap E K) ∘ Y)) = E
    rw [ambientX,ambientY,paddedAdjoin]
    rfl
  obtain ⟨e,ray⟩ := surfaceCoordinateMixedRays X Y 0 ⟨X0,Y0⟩ genE dimE
  have pureLeft (m : ℕ) : finrank ℂ ((span ℂ (Set.range x))^m : Submodule ℂ L) = (m+2).choose 2 := by
    dsimp only [x]
    rw [paddedSpan]
    exact surfaceRatioHilbert (D.a ∘ I) ap cone m
  have leftLimit : Tendsto (fun m : ℕ => 2*(finrank ℂ ((span ℂ (Set.range x))^m : Submodule ℂ L):ℝ)/(m:ℝ)^2)
      atTop (𝓝 ((1:ℕ):ℝ)) := by
    simpa only [pureLeft,zero_add,Nat.one_mul,Nat.cast_one,one_mul] using shiftedPlaneHilbertLimit 1 0
  have eLeft : e 0 = finrank L E * 1 :=
    surfaceCoordinateLeftCoefficient x Y 0 ⟨x0,Y0⟩ genx genE dimE leftLimit ray
  have leftDegree : r*e 0 = k*s := by
    rw [eLeft,mul_one]
    change finrank E K * finrank L E = k*s
    rw [mul_comm,Module.finrank_mul_finrank L E K]
    exact pairedLeftProjectionRank D full I cut
  obtain ⟨δ,rightLimit⟩ := surfacePureHilbertLimit y 0 y0 geny full.2.2.1
  have rightRay {F : Type} [Field F] [Algebra ℂ F] (z w : Fin 5 → F) (v : ℕ → ℕ)
      (lim : ∀ A B : ℕ, 0<A → 0<B →
        Tendsto (fun m : ℕ => 2*(biHilbert z w (A*m) (B*m):ℝ)/(m:ℝ)^2)
          atTop (𝓝 (mixedVolume 2 v A B))) (A B : ℕ) (hA : 0<A) (hB : 0<B) :
      Tendsto (fun m : ℕ => 2*(biHilbert w z (A*m) (B*m):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 (fun j => v (2-j)) A B)) := by
    rw [surfaceMixedVolumeSwap]
    simpa only [biHilbertSwap z w] using lim B A hB hA
  have fullRays (A B : ℕ) (hA : 0<A) (hB : 0<B) :
      Tendsto (fun m : ℕ => 2*(biHilbert D.a D.b (A*m) (B*m):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 d A B)) := by
    simpa only [show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] using mixed A B hA hB
  have eRight : e 2 = finrank B E * δ := by
    exact surfaceCoordinateLeftCoefficient y X 0 ⟨y0,X0⟩ geny (by rw [Set.union_comm]; exact genE)
      dimE rightLimit (rightRay X Y e ray)
  have dRight : d 2 = finrank B K * δ := by
    exact surfaceCoordinateLeftCoefficient y D.a 0 ⟨y0,D.normalized.1⟩ geny (by rw [Set.union_comm]; exact D.generated)
      full.1 rightLimit (rightRay D.a D.b d fullRays)
  have rightDegree : r*e 2 = d 2 := by
    rw [eRight,dRight]
    change finrank E K * (finrank B E * δ) = _
    rw [←mul_assoc,mul_comm (finrank E K) (finrank B E),Module.finrank_mul_finrank B E K]
  have actualHilbert (m n : ℕ) : biHilbert X Y m n = biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b m n := by
    have image := biHilbertScaledImage E.val E.val.injective X Y
      (padTriple (D.a ∘ I)) D.b (D.a (I 0))⁻¹ 1
      (inv_ne_zero ap) one_ne_zero (fun i => by
        change (((algebraMap E K) ∘ X) i) = _
        rw [ambientX]
        refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
        · rw [padTripleLeft,padTripleLeft]
          exact div_eq_inv_mul ..
        · simp only [padTripleRight,mul_zero])
      (fun _ => (one_mul _).symm) m n
    rw [image,biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,paddedSpan,←retainedSpan D I]
  let A := fun i => D.a i / D.a (I 0)
  have aOne : A (I 0) = 1 := div_self ap
  have genA : IntermediateField.adjoin E (Set.range A) = ⊤ := by
    apply adjoinOverCoordinateBlock Y
    rw [ambientY,Set.union_comm,IntermediateField.adjoin_union,surfaceCoordinateFieldNormalize D.a (I 0) D.normalized.1 ap]
    exact (IntermediateField.adjoin_union ℂ).symm.trans D.generated
  have xBound : span ℂ (Set.range ((algebraMap E K) ∘ X)) ≤ span ℂ (Set.range A) := by
    rw [ambientX,paddedSpan]
    exact span_mono (show Set.range (A ∘ I) ⊆ _ from Set.range_comp_subset_range ..)
  have yBound : span ℂ (Set.range ((algebraMap E K) ∘ Y)) ≤ span ℂ (Set.range D.b) := by
    rw [ambientY]
  have fullImage (m n : ℕ) : biHilbert A D.b m n = biHilbert D.a D.b m n :=
    biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id A D.b D.a D.b (D.a (I 0))⁻¹ 1
      (inv_ne_zero ap) one_ne_zero (fun _ => div_eq_inv_mul ..) (fun _ => (one_mul _).symm) m n
  have upper (p q : ℕ) (hp : 0<p) (hq : 0<q) : (r:ℝ)*mixedVolume 2 e p q ≤ mixedVolume 2 d p q := by
    apply surfaceFiniteBlockRay A D.b X Y (I 0) 0 aOne D.normalized.2 genA xBound yBound p q hp (ray p q hp hq)
    simpa only [fullImage] using fullRays p q hp hq
  let xC (i : Fin 3) : C := ⟨α i, lC (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))⟩
  let yC (i : Fin 3) : C := ⟨β i, IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,0,rfl⟩)⟩
  let Y' (i : Fin 5) : E := Y i / Y (I 0)
  have Yp : Y (I 0) ≠ 0 := fun h => bp (congrArg Subtype.val h)
  have Yn : Y' (I 0)=1 := div_self Yp
  have fromC : (algebraMap C E) ∘ padTriple xC = X := by
    funext i
    apply Subtype.ext
    refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
    · change ((padTriple xC (j.castAdd 2) : C) : K) = (x (j.castAdd 2) : K)
      dsimp only [x]
      rw [padTripleLeft,padTripleLeft]
      rfl
    · change ((padTriple xC (Fin.natAdd 3 j) : C) : K) = (x (Fin.natAdd 3 j) : K)
      dsimp only [x]
      rw [padTripleRight,padTripleRight]
      rfl
  have genY' : IntermediateField.adjoin C (Set.range Y') = ⊤ := by
    apply adjoinOverCoordinateBlock (padTriple xC)
    rw [fromC,IntermediateField.adjoin_union,surfaceCoordinateFieldNormalize Y (I 0) Y0 Yp]
    exact (IntermediateField.adjoin_union ℂ).symm.trans genE
  have pairX : ((algebraMap C E) ∘ xC) = X ∘ (Fin.castAdd 2) := by
    funext i
    have h := congrFun fromC (i.castAdd 2)
    simpa only [Function.comp_apply,padTripleLeft] using h
  have pairY : ((algebraMap C E) ∘ yC) = Y' ∘ I := by
    funext i
    exact Subtype.ext rfl
  have smallImage (m n : ℕ) : biHilbert xC yC m n = biHilbert (D.a ∘ I) (D.b ∘ I) m n :=
    biHilbertScaledImage C.val C.val.injective xC yC (D.a ∘ I) (D.b ∘ I) (D.a (I 0))⁻¹ (D.b (I 0))⁻¹
      (inv_ne_zero ap) (inv_ne_zero bp) (fun _ => div_eq_inv_mul ..) (fun _ => div_eq_inv_mul ..) m n
  have normImage (m n : ℕ) : biHilbert X Y' m n = biHilbert X Y m n :=
    biHilbertScaledImage (AlgHom.id ℂ E) Function.injective_id X Y' X Y 1 (Y (I 0))⁻¹
      one_ne_zero (inv_ne_zero Yp) (fun _ => (one_mul _).symm) (fun _ => div_eq_inv_mul ..) m n
  have sub (p q : ℕ) (hp : 0<p) (hq : 0<q) :
      (finrank C E:ℝ)*pairedVolume 2 l s p q ≤ mixedVolume 2 e p q := by
    apply surfaceFiniteBlockRay Y' X yC xC (I 0) 0 Yn X0 genY'
      (by rw [pairY]; exact span_mono (Set.range_comp_subset_range ..))
      (by rw [pairX]; exact span_mono (Set.range_comp_subset_range ..)) q p hq
    · simp only [biHilbertSwap yC xC,smallImage]
      simpa only [show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat,Nat.mul_comm] using
        pairedHilbert D 2 l s (Or.inl rfl) I P cut p q hp hq
    · simpa only [biHilbertSwap Y' X,normImage] using ray p q hp hq
  have lower (p q : ℕ) (hp : 0<p) (hq : 0<q) : (k:ℝ)*pairedVolume 2 l s p q ≤ (r:ℝ)*mixedVolume 2 e p q := by
    have eq : r * finrank C E = k := by
      change finrank E K * finrank C E = finrank C K
      rw [mul_comm, Module.finrank_mul_finrank C E K]
    have h := mul_le_mul_of_nonneg_left (sub p q hp hq) (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
    rwa [←mul_assoc,←Nat.cast_mul,eq] at h
  have leftSlope (n : ℕ) (hn : 0<n) :
      (k*s)*n^2+2*(2*(k*s)+k*l)*n+2*(k*l) ≤ (r*e 0)*n^2+2*(r*e 1)*n+r*e 2 := by
    have h := lower n 1 hn one_pos
    norm_num [mixedVolume,pairedVolume,sum_range_succ,Nat.choose] at h
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [h]
  have rightSlope (n : ℕ) (hn : 0<n) :
      (r*e 2)*n^2+2*(r*e 1)*n+r*e 0 ≤ d 2*n^2+2*d 1*n+d 0 := by
    have h := upper 1 n one_pos hn
    norm_num [mixedVolume,sum_range_succ,Nat.choose] at h
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [h]
  exact ⟨e,leftDegree,rightDegree,(leadingIntersection leftSlope).2 leftDegree.symm,
    (leadingIntersection rightSlope).2 rightDegree,fun p q hp hq => by
      simpa only [actualHilbert] using ray p q hp hq⟩

private theorem surfacePairedFieldMap {F G : Type*} [Field F] [Algebra ℂ F] [Field G] [Algebra ℂ G]
    (D : Branch F) (e : F ≃ₐ[ℂ] G) (I : Fin 3 ↪ Fin 5) :
    pairedField (branchOfFieldEquiv D e) I = (pairedField D I).map e.toAlgHom := by
  let ratios (f : Fin 5 → F) := {z | ∃ i j, z = f (I i)/f (I j)}
  let images (f : Fin 5 → G) := {z | ∃ i j, z = f (I i)/f (I j)}
  have mapped (f : Fin 5 → F) : e '' ratios f = images (e ∘ f) := by
    ext z
    constructor
    · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
      exact ⟨i,j,map_div₀ e ..⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,⟨i,j,rfl⟩,map_div₀ e ..⟩
  change IntermediateField.adjoin ℂ (images (e ∘ D.a) ∪ images (e ∘ D.b)) =
    (IntermediateField.adjoin ℂ (ratios D.a ∪ ratios D.b)).map e.toAlgHom
  rw [IntermediateField.adjoin_map,Set.image_union]
  change _ = IntermediateField.adjoin ℂ (e '' ratios D.a ∪ e '' ratios D.b)
  rw [mapped,mapped]

/-- For a full surface projection, a paired section of bidegree `(l,s)` gives
the basic mixed-degree bound. The mixed coefficient is at least `k * (l + 2*s)`,
where `k` is the degree of the branch field over the paired field. -/
theorem surfaceProjectionMixedLower {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (I : Fin 3 ↪ Fin 5) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s) :
    let k := finrank (pairedField D I) K
    2*(k*s)+k*l ≤ d 1 := by
  let _ : Small.{0} K := branchFieldSmall D
  let e : K ≃ₐ[ℂ] Shrink.{0} K := (Shrink.algEquiv ℂ K).symm
  let Z := branchOfFieldEquiv D e
  have cut' : sectionEquation Z I P l s := ⟨cut.1,cut.2.1,(branchFieldEquivImage D e I).trans cut.2.2⟩
  obtain ⟨w,_,_,lo,hi,_⟩ := surfaceIntermediateProjection Z I (branchFieldEquivFull D e full)
    (branchFieldEquivMixed D e mixed) cut'
  have rk : finrank (pairedField D I) K = finrank (pairedField Z I) (Shrink.{0} K) := by
    rw [show pairedField Z I = _ from surfacePairedFieldMap D e I]
    exact Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap (pairedField D I) e.toAlgHom).toRingEquiv
      e.toRingEquiv rfl
  intro k
  change 2*(finrank (pairedField D I) K*s)+finrank (pairedField D I) K*l ≤ _
  rw [rk]
  exact lo.trans hi

end
end SquareFreeQuintic
