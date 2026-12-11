/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneUnitSamples
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneBranchMixedDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowerSum
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneNetPowerCodimension

/-! Identifying the moving intersection with the right endpoint
of the bigraded Hilbert polynomial of the original branch. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Submodule Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem selfRay (H : ℕ → ℕ → ℕ) (h A t : ℕ) (V : ℝ)
    (ray : Tendsto (fun k : ℕ => 2*(H (A*k) k : ℝ)/(k:ℝ)^2) atTop (𝓝 V))
    (count : ∀ k : ℕ, 0<k → H (A*k) k+(k+1).choose 2*t=((A+h)*k+2).choose 2) :
    V+(t:ℝ)=((A:ℝ)+h)^2 := by
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have form : Tendsto (fun k : ℕ => ((A:ℝ)+h+(k:ℝ)⁻¹)*((A:ℝ)+h+2*(k:ℝ)⁻¹)-
      (1+(k:ℝ)⁻¹)*t) atTop (𝓝 (((A:ℝ)+h)^2-t)) := by
    have c : Tendsto (fun _ : ℕ => (A:ℝ)+h) atTop (𝓝 ((A:ℝ)+h)) := tendsto_const_nhds
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [sq] using ((c.add inv).mul (c.add (inv.const_mul 2))).sub ((one.add inv).mul_const (t:ℝ))
  have explicit := form.congr' (f₂ := fun k : ℕ => 2*(H (A*k) k : ℝ)/(k:ℝ)^2) (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have choose (j : ℕ) : (j+1).choose 2*2=(j+1)*j := by
      simpa only [Nat.choose_one_right,Nat.add_sub_cancel] using Nat.choose_succ_right_eq (j+1) 1
    let L := (A+h)*k
    have c := count k hk
    have card : 2*H (A*k) k+(k+1)*k*t=(L+2)*(L+1) := by
      change _ = (L+2).choose 2 at c
      nlinarith only [c,congrArg (·*t) (choose k),choose (L+1)]
    have eqn := (Nat.cast_inj (R := ℝ)).mpr card
    dsimp only [L] at eqn
    push_cast at eqn
    have kr : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    field_simp [kr]
    linear_combination -eqn)
  linarith only [tendsto_nhds_unique ray explicit]

/-- The right self-intersection coefficient follows from codimensions
of ordinary affine base-ideal powers along a positive ray. -/
theorem planeUnitBranchSelfDegree (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) (m : PlaneBranchPencilModel D) :
    d 2 + 12*min m.v 2=6*m.l+12 := by
  classical
  let B := planeBranchNet m
  let h := (B 0).totalDegree
  let W := span ℂ (Set.range B)
  have hm := (planeUnitBranchMixedDegree D full mixed unit m).1
  change d 1=h at hm
  have cap : min m.v 2 ≤ 2 := min_le_right ..
  have hpos : 0<h := by
    have e := (planeUnitBranchMixedDegree D full mixed unit m).2
    rw [hm] at e; omega
  obtain ⟨degree,_,pieces⟩ := planeUnitBranchHilbert D full m
  obtain ⟨a,b,u,w,base,moving,noInf,covers,away,_,localData,formula⟩ := planeUnitBranchIntersectionData D full m
  let φ := planeBezoutChart a b
  let F := ∑ i,u i • B i
  let G := ∑ i,w i • B i
  let U := φ F
  let V := φ G
  let baseIdeal := Ideal.span ((W.map φ.toLinearMap) : Set (MvPolynomial (Fin 2) ℂ))
  have ideal : baseIdeal=Ideal.span (Set.range (fun t => φ (B t))) := by
    dsimp only [baseIdeal,W]
    rw [Submodule.map_span]
    rw [show ∀ T : Set (MvPolynomial (Fin 2) ℂ), Ideal.span ((Submodule.span ℂ T) : Set _) = Ideal.span T
      from fun T => Submodule.span_span_of_tower ℂ (MvPolynomial (Fin 2) ℂ) T]
    congr 1
    rw [←Set.range_comp]; rfl
  have localMap (x : Fin 2 → ℂ) :
      let S := Localization.AtPrime (vanishingIdeal ℂ {x} : Ideal (MvPolynomial (Fin 2) ℂ))
      baseIdeal.map (algebraMap _ S)=Ideal.span (Set.range (fun i => algebraMap _ S (φ (B i)))) := by
    intro S
    rw [ideal,Ideal.map_span,← Set.range_comp]; rfl
  have member (v : Fin 5 → ℂ) : ∑ i,v i • B i∈W := W.sum_mem (fun i _ => W.smul_mem _ (subset_span (Set.mem_range_self i)))
  have avoid (z) (nz : z≠0) (fz : eval z F=0) (gz : eval z G=0) := noInf z nz (Or.inr ⟨fz,gz⟩)
  obtain ⟨du,dv,tops⟩ := planePairAtInfinity a b (degree (member u)) (degree (member w)) hpos hpos avoid
  change U.totalDegree=h at du
  change V.totalDegree=h at dv
  have un : U≠0 := by intro zero; rw [zero,totalDegree_zero] at du; omega
  let loss := ∑ x ∈ base,planePointIdealLength x baseIdeal
  let move := ∑ x ∈ moving,planeAffinePointLength x U V
  have partition : loss+move=((h^2:ℕ):ℕ∞) := by
    have sum := planeNetBaseAndMoving baseIdeal U V un (by rw [du,dv]; exact tops) base moving away (fun x hx => by
      let S := Localization.AtPrime (vanishingIdeal ℂ {x} : Ideal (MvPolynomial (Fin 2) ℂ))
      have eqn := (localMap x).trans ((localData x hx).1).symm
      exact congrArg (fun J : Ideal S => Module.length S (S ⧸ J)) eqn)
    rwa [du,dv,←pow_two] at sum
  have finite : loss+move≠⊤ := partition ▸ ENat.natCast_ne_top _
  have lf : loss≠⊤ := fun top => finite (by simp [top])
  have mf : move≠⊤ := fun top => finite (by simp [top])
  have fullBase (x : Fin 2 → ℂ) (support : baseIdeal≤vanishingIdeal ℂ {x}) : x∈base := by
    rw [ideal] at support
    exact (covers x).mpr (Or.inr (fun i => (mem_vanishingIdeal_singleton_iff _ _).mp
      (support (Ideal.subset_span (Set.mem_range_self i)))))
  have rank (n s : ℕ) (sp : 0<s) (large : 2*(h*s)≤n) :
      biHilbert D.a D.b n s+(s+1).choose 2*loss.toNat=(n+h*s+2).choose 2 := by
    obtain ⟨finite,codim⟩ := planeNetPowerCodimension a b W degree hpos F G (member u) (member w) avoid n s sp large
    let _ : Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ (baseIdeal^s)) := finite
    have total := planeAffineBasePowerSum baseIdeal s base fullBase (fun x hx => by
      let S := Localization.AtPrime (vanishingIdeal ℂ {x} : Ideal (MvPolynomial (Fin 2) ℂ))
      change Module.length S (S ⧸ (baseIdeal^s).map (algebraMap _ S))=_ • Module.length S (S ⧸ baseIdeal.map (algebraMap _ S))
      rw [Ideal.map_pow,localMap]
      exact (localData x hx).2 s)
    change (Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ (baseIdeal^s)) : ℕ∞) = (s+1).choose 2 • loss at total
    have sub := congrArg ENat.toNat total
    simp only [nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast] at sub
    rw [pieces,←sub]
    exact codim
  let A := 2*h+1
  have pos : 0<A := by dsimp [A]; omega
  have ray := mixed A 1 pos one_pos
  norm_num [Nat.factorial] at ray
  have lead := selfRay (biHilbert D.a D.b) h A loss.toNat (mixedVolume 2 d A 1) ray (fun k kp => by
    rw [Nat.add_mul A h]
    exact rank (A*k) k kp (by change 2*(h*k) ≤ (2*h+1)*k; nlinarith))
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,unit,hm] at lead
  have self : d 2+loss.toNat=h^2 := by exact_mod_cast (by linarith only [lead] : (d 2:ℝ)+loss.toNat=(h:ℝ)^2)
  have same := congrArg ENat.toNat partition
  rw [ENat.toNat_add lf mf,ENat.toNat_natCast] at same
  change move+12*(min m.v 2 : ℕ)=((6*m.l+12 : ℕ) : ℕ∞) at formula
  have value := congrArg ENat.toNat formula
  have coeff : (12:ℕ∞)*(min m.v 2 : ℕ) = ((12*min m.v 2 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [coeff,ENat.toNat_add mf (ENat.natCast_ne_top _),ENat.toNat_natCast,ENat.toNat_natCast] at value
  omega

end
end SquareFreeQuintic
