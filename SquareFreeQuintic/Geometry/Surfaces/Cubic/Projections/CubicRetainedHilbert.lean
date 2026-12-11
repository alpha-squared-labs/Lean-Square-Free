/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalLayers
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanWindow
import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBirationalProducts
import Mathlib.Tactic

/-! Hilbert comparisons for the three retained left coordinates and the complete cofactor block. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Submodule IntermediateField
open scoped Topology
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

private abbrev retained (D : Branch K) (I : Fin 3 ↪ Fin 5) : Fin 5 → K :=
  cubicRetainedLeft D.a (univ.image I)

private theorem retainedValue (D : Branch K) (I : Fin 3 ↪ Fin 5) (j : Fin 3) :
    retained D I (I j)=D.a (I j) := by
  simp [retained,cubicRetainedLeft,Finset.mem_image_of_mem _ (mem_univ j)]

private theorem retainedSpan (D : Branch K) (I : Fin 3 ↪ Fin 5) :
    span ℂ (Set.range (retained D I))=span ℂ (Set.range (D.a ∘ I)) := by
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨j,rfl⟩
    by_cases live : j∈univ.image I
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp live
      rw [retainedValue]
      exact subset_span (Set.mem_range_self k)
    · simp [retained,cubicRetainedLeft,live]
  · rintro _ ⟨j,rfl⟩
    rw [Function.comp_apply,←retainedValue D I j]
    exact subset_span (Set.mem_range_self (I j))

/-- The mixed Hilbert limit of the three-coordinate left projection and
the full right block exists in every positive integral direction. -/
theorem cubicRetainedMixedRays (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => D.a (I j.succ)/D.a (I 0)))=⊤)
    (dim : Algebra.trdeg ℂ K=2) :
    ∃ d : ℕ → ℕ,∀ A B : ℕ,0<A → 0<B →
      Tendsto (fun m : ℕ => 2*(biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b (A*m) (B*m):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 d A B)) := by
  let x := retained D I
  let u := D.a (I 0)
  let v := D.b (I 0)
  have un : u≠0 := (D.unitCoords _).1
  have vn : v≠0 := (D.unitCoords _).2
  let a (i : Fin 5) := x i/u
  let b (i : Fin 5) := D.b i/v
  have base : a (I 0)=1 ∧ b (I 0)=1 := ⟨by simp [a,x,u,retainedValue,un],div_self vn⟩
  have field : IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b)=⊤ := by
    apply top_unique
    rw [←gen]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨j,rfl⟩
    exact Or.inl ⟨I j.succ,by simp [a,x,u,retainedValue]⟩
  have value (A B : ℕ) : biHilbert x D.b A B=biHilbert a b A B :=
    biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id x D.b a b u v un vn
      (fun i => (mul_div_cancel₀ _ un).symm) (fun i => (mul_div_cancel₀ _ vn).symm) A B
  obtain ⟨d,ray⟩ := surfaceCoordinateMixedRays a b (I 0) base field dim
  exact ⟨d,fun A B ha hb => by simpa only [←value] using ray A B ha hb⟩

/-- A single denominator exponent bounds both changes in the first block.
On the left the three coordinates give the pure plane Hilbert function.
On the right the full left system can be cleared into powers of the
retained one, with no additional right degree. -/
theorem cubicRetainedHilbertCompare (D : Branch K) (I : Fin 3 ↪ Fin 5) (full : fullProjections D 2)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => D.a (I j.succ)/D.a (I 0)))=⊤) :
    ∃ c : ℕ,0<c ∧ ∀ A B : ℕ,
      biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b A B≤(A+c*B+2).choose 2 ∧
      biHilbert D.a D.b A B≤biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b (c*A) B ∧
      biHilbert (D.a ∘ I) (D.b ∘ I) A B≤biHilbert (cubicRetainedLeft D.a (univ.image I)) D.b A B := by
  classical
  let a := retained D I
  let U := span ℂ (Set.range a)
  let W := span ℂ (Set.range D.b)
  let S (j : Fin 2) := D.a (I j.succ)/D.a (I 0)
  let u := D.a (I 0)
  have un : u≠0 := (D.unitCoords _).1
  have includes (j : Fin 3) : D.a (I j)∈U := retainedValue D I j ▸ subset_span (Set.mem_range_self (I j))
  obtain ⟨n,t,tn,_,clear⟩ := homogeneousCommonDenominator U (Set.range S) gen
    (by
      rintro _ ⟨j,rfl⟩
      refine ⟨1,u,un,by simpa only [pow_one] using includes 0,?_⟩
      rw [show S j=D.a (I j.succ)/u from rfl,mul_div_cancel₀ _ un,pow_one]
      exact includes _) ((univ.image D.a)∪(univ.image D.b))
  let c := n+1
  let s := u*t
  have sn : s≠0 := mul_ne_zero un tn
  have allClear (z : K) (hz : z∈(univ.image D.a)∪(univ.image D.b)) : s*z∈U^c := by
    have mem := Submodule.mul_mem_mul (clear z hz) (includes 0)
    rwa [←pow_succ,show (t*z)*D.a (I 0)=s*z by change (t*z)*u=(u*t)*z; ring] at mem
  let x (i : Fin 5) := s*D.a i
  let y (i : Fin 5) := s*D.b i
  have hx : span ℂ (Set.range x)≤U^c :=
    span_le.mpr (by rintro _ ⟨j,rfl⟩; exact allClear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ j))))
  have hy : span ℂ (Set.range y)≤U^c :=
    span_le.mpr (by rintro _ ⟨j,rfl⟩; exact allClear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ j))))
  have uf : U.FG := fg_span (Set.finite_range a)
  have wf : W.FG := fg_span (Set.finite_range D.b)
  refine ⟨c,Nat.succ_pos n,fun A B => ⟨?_,?_,?_⟩⟩
  · have same := biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id a y a D.b
      1 s one_ne_zero sn (fun _ => (one_mul _).symm) (fun _ => rfl) A B
    have fin : Module.Finite ℂ (U^A*(U^c)^B : Submodule ℂ K) :=
      Module.Finite.of_fg ((uf.pow A).mul ((uf.pow c).pow B))
    rw [←same,biHilbert,biMonomialSpanPowers]
    have target := cubicSpanTripleHilbert D full I (A+c*B)
    rw [←retainedSpan D I,show span ℂ (Set.range (retained D I))=U from rfl] at target
    rw [←target,pow_add,pow_mul]
    exact Submodule.finrank_mono (mul_le_mul_right (pow_le_pow_left' hy B) (U^A))
  · have same := biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id x D.b D.a D.b
      s 1 sn one_ne_zero (fun _ => rfl) (fun _ => (one_mul _).symm) A B
    have fin : Module.Finite ℂ ((U^c)^A*W^B : Submodule ℂ K) := Module.Finite.of_fg (((uf.pow c).pow A).mul (wf.pow B))
    rw [←same,biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers]
    change Module.finrank ℂ ((span ℂ (Set.range x))^A*W^B : Submodule ℂ K)≤Module.finrank ℂ (U^(c*A)*W^B : Submodule ℂ K)
    rw [pow_mul]
    exact Submodule.finrank_mono (mul_le_mul_left (pow_le_pow_left' hx A) (W^B))
  · have fin : Module.Finite ℂ (U^A*W^B : Submodule ℂ K) := Module.Finite.of_fg ((uf.pow A).mul (wf.pow B))
    rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,←retainedSpan D I]
    have smaller : span ℂ (Set.range (D.b ∘ I))≤W := span_mono (Set.range_comp_subset_range ..)
    have powBound : (span ℂ (Set.range (D.b ∘ I)))^B≤W^B := pow_le_pow_left' smaller B
    exact Submodule.finrank_mono (mul_le_mul_right powBound (U^A))

end
end SquareFreeQuintic
