/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneMovingSections
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlanePencilLineDegree
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! The numerical moving self-intersection, obtained from actual
sections of the residual system on the parameter plane. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
variable {k : Type*} [Field k] [IsAlgClosed k]

private abbrev LocalRingAt (x : Fin 2 → k) :=
  Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))

private def baseLength (B : Fin 5 → MvPolynomial (Fin 3) k) (a b : k) (x : Fin 2 → k) :=
  Module.length (LocalRingAt x) (LocalRingAt x ⧸ Ideal.span (Set.range
    (fun t => algebraMap _ (LocalRingAt x) (planeBezoutChart a b (B t)))))

private theorem baseChart {g v : ℕ} (N L : MvPolynomial (Fin 3) k)
    (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g) (degree : min v 2<g)
    (live : N ≠ 0) (proper : IsRelPrime N L) (distinct : Function.Injective θ)
    (lines : ∀ t, (a t).IsHomogeneous 1) (prime : ∀ t, Prime (a t))
    (separate : Pairwise fun i j => ¬a i ∣ a j) (exactOrder : v<2 → ∀ t, ¬a t ∣ Q t)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (root : ∀ t, a t^(min v 2)*Q t=N-C (θ t)*L) :
    let B := fun t => Q t*∏ j ∈ univ.erase t,a j^(2-min v 2)
    ∃ c d : k, ∃ pts : Finset (Fin 2 → k),
      let φ := planeBezoutChart c d
      (∀ z : Fin 3 → k, z ≠ 0 → ((eval z N=0 ∧ eval z L=0) ∨ ∀ t,eval z (B t)=0) →
        z 0+c*z 1+d*z 2≠0) ∧
      (∀ x, x∈pts ↔ (eval x (φ N)=0 ∧ eval x (φ L)=0) ∨ ∀ t,eval x (φ (B t))=0) ∧
      let b := ∑ x ∈ pts,baseLength B c d x
      (v=0 → b=((g^2+10*g+40 : ℕ) : ℕ∞)) ∧ (v=1 → b=((g^2+15 : ℕ) : ℕ∞)) ∧
      (2≤v → ((g^2+40 : ℕ) : ℕ∞)=b+10*g) := by
  intro B
  by_cases low : v<2
  · have cap : min v 2=v := min_eq_left low.le
    rw [cap] at root degree
    obtain ⟨c,d,pts,inside,cover,total⟩ := planeSmallBaseTotal N L a Q θ nDeg lDeg (by omega) degree
      live proper distinct lines prime separate (exactOrder low) position root
    have eqB : B = fun t => Q t*∏ j ∈ univ.erase t,a j^(2-v) := by
      funext t; simp only [B,cap]
    rw [eqB]
    refine ⟨c,d,pts,inside,cover,?_,?_,by omega⟩
    · rintro rfl
      simpa [B,baseLength,add_assoc] using total
    · rintro rfl
      simpa [B,baseLength] using total
  · have cap : min v 2=2 := min_eq_right (by omega)
    rw [cap] at root degree
    have net : B=Q := by funext t; simp [B,cap]
    obtain ⟨c,d,pts,inside,cover,netCover,total⟩ := planeHighBaseTotal N L a Q θ nDeg lDeg (by omega)
      live proper distinct lines prime separate position root
    rw [net]
    refine ⟨c,d,pts,?_,?_,by omega,by omega,fun _ => ?_⟩
    · intro z nz hit
      have pen : eval z N=0 ∧ eval z L=0 := by
        rcases hit with pen|zero
        · exact pen
        have kill (i) : eval z N-θ i*eval z L=0 := by
          simpa [zero] using (congrArg (eval z) (root i)).symm
        have eqn : (θ 0-θ 1)*eval z L=0 := by linear_combination kill 1-kill 0
        have lz := (mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr (distinct.ne (by decide)))
        exact ⟨by simpa [lz] using kill 0,lz⟩
      exact inside z nz pen.1 pen.2
    · intro x
      exact ⟨fun hx => Or.inl ((cover x).mp hx),fun hit => hit.elim (cover x).mpr (netCover x)⟩
    · simpa only [Nat.cast_add,Nat.cast_ofNat,baseLength] using total

/-- Two general homogeneous residual sections
have an explicit intersection length away
from both base loci. The primitive three-coordinate
projection contributes degree λ+2. -/
theorem planeNetMovingLength {g l v : ℕ} (N L : MvPolynomial (Fin 3) k)
    (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k) (I : Fin 3 ↪ Fin 5)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g) (positive : 0<g)
    (live : N ≠ 0) (proper : IsRelPrime N L) (distinct : Function.Injective θ)
    (lines : ∀ t, (a t).IsHomogeneous 1) (prime : ∀ t, Prime (a t))
    (separate : Pairwise fun i j => ¬a i ∣ a j) (exactOrder : v<2 → ∀ t, ¬a t ∣ Q t)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (root : ∀ t, a t^(min v 2)*Q t=N-C (θ t)*L)
    (projected : (Q (I 0)*∏ t ∈ univ.erase (0 : Fin 3), a (I t)^(2-min v 2)).totalDegree=l+2) :
    let B := fun t => Q t*∏ j ∈ univ.erase t,a j^(2-min v 2)
    ∃ c d : k, ∃ u w : Fin 5 → k, ∃ base moving : Finset (Fin 2 → k),
      let φ := planeBezoutChart c d
      let U := φ (∑ i,u i • B i)
      let V := φ (∑ i,w i • B i)
      (∀ z : Fin 3 → k, z ≠ 0 →
        ((eval z N=0 ∧ eval z L=0) ∨
         (eval z (∑ i,u i • B i)=0 ∧ eval z (∑ i,w i • B i)=0)) →
        z 0+c*z 1+d*z 2≠0) ∧
      (∀ x, x∈base ↔ (eval x (φ N)=0 ∧ eval x (φ L)=0) ∨ ∀ t,eval x (φ (B t))=0) ∧
      (∀ x, x∈moving ↔ x∉base ∧ eval x U=0 ∧ eval x V=0) ∧ IsRelPrime U V ∧
      (∀ x ∈ base, let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
        Ideal.span {algebraMap _ S U,algebraMap _ S V} =
          Ideal.span (Set.range (fun t => algebraMap _ S (φ (B t))))) ∧
      (∑ x ∈ moving,planeAffinePointLength x U V)+12*(min v 2 : ℕ)=((6*l+12 : ℕ) : ℕ∞) := by
  intro B
  let n := min v 2
  let h := (B 0).totalDegree
  have four := planePencilLineDegree N L a Q θ lDeg positive proper distinct lines prime separate position root
  have degree : n<g := by change 4*n≤g at four; omega
  have member (i) : N-C (θ i)*L≠0 := by
    intro zero
    have eqn := sub_eq_zero.mp zero
    have unit := proper (show L∣N from eqn ▸ dvd_mul_left _ _) (dvd_refl L)
    have dz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp unit).2
    rw [lDeg.totalDegree unit.ne_zero] at dz
    omega
  have ⟨deg,mixed,_⟩ := planePencilNetIdentity a Q θ N L g l v I nDeg lDeg lines
    (fun i => (prime i).ne_zero) member root projected
  change h+5*n=g+8 at mixed
  have cap : n≤2 := min_le_right ..
  have ph : 0<h := by omega
  have qDeg (t) : (Q t).IsHomogeneous (g-n) := by
    apply planeHomogeneousQuotient (pow_ne_zero _ (prime t).ne_zero)
      (show (a t^n).IsHomogeneous n by simpa using (lines t).pow n)
    rw [show a t^n*Q t=_ from root t]; exact nDeg.sub (lDeg.C_mul _)
  have hom (t) : (B t).IsHomogeneous h := by
    have prod := MvPolynomial.IsHomogeneous.prod (univ.erase t) (fun j => a j^(2-n))
      (fun _ => 2-n) (fun j _ => by simpa using (lines j).pow (2-n))
    have pair := (qDeg t).mul prod
    simp only [sum_const,card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin,nsmul_eq_mul] at pair
    convert pair using 1; omega
  obtain ⟨c,d,pts,inside,cover,zero,one,high⟩ := baseChart N L a Q θ nDeg lDeg degree live proper
    distinct lines prime separate exactOrder position root
  obtain ⟨u,w,moving,_,_,sections,insideUV,localEq,away,total⟩ :=
    planeResidualMovingSections ph N L a Q θ v distinct root position c d pts hom
      (fun z nz hz => inside z nz (Or.inr hz))
  let φ := planeBezoutChart c d
  let U := φ (∑ i,u i • B i)
  let V := φ (∑ i,w i • B i)
  let b := ∑ x ∈ pts, baseLength B c d x
  let m := ∑ x ∈ moving, planeAffinePointLength x U V
  change m+b=((h^2 : ℕ) : ℕ∞) at total
  have finite : m+b≠⊤ := total ▸ ENat.natCast_ne_top _
  have mf : m≠⊤ := fun hm => finite (by rw [hm,top_add])
  have bf : b≠⊤ := fun hb => finite (by rw [hb,add_top])
  have self : m.toNat+b.toNat=h^2 := by
    simpa only [ENat.toNat_add mf bf,ENat.toNat_natCast] using congrArg ENat.toNat total
  have small0 (z : v=0) : b.toNat=g^2+10*g+40 := by
    simpa only [ENat.toNat_natCast] using congrArg ENat.toNat (zero z)
  have small1 (z : v=1) : b.toNat=g^2+15 := by
    simpa only [ENat.toNat_natCast] using congrArg ENat.toNat (one z)
  have large (z : 2≤v) : g^2+40=b.toNat+10*g := by
    have eqn : ((g^2+40 : ℕ) : ℕ∞)=b+((10*g : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using high z
    simpa only [ENat.toNat_add bf (ENat.natCast_ne_top _),ENat.toNat_natCast] using congrArg ENat.toNat eqn
  have value := planeSelfIntersectionFromLengths l g v h m.toNat (g^2) b.toNat deg mixed rfl self small0 small1 large
  refine ⟨c,d,u,w,pts,moving,?_,cover,away,sections,localEq,?_⟩
  · intro z nz hit
    exact hit.elim (fun pen => inside z nz (Or.inl pen)) (fun net => insideUV z nz net.1 net.2)
  · change m+12*(min v 2 : ℕ)=_
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ENat.natCast_toNat mf] using congrArg ((↑) : ℕ → ℕ∞) value

end
end SquareFreeQuintic
