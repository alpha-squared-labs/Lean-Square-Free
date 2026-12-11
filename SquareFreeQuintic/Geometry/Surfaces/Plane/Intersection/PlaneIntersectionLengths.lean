/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- Local intersection length of two equations, including length zero
when either generates the unit ideal. -/
def planeLocalIntersection {R : Type*} [CommRing R] (h f : R) : ℕ∞ :=
  Module.length R (R ⧸ Ideal.span ({h,f} : Set R))

/-- Additivity of the plane intersection i(fg,h). Regularity of g
modulo h is expressed by cancellation of principal divisibility. -/
theorem planeLocalIntersectionProduct {R : Type*} [CommRing R] (h f g : R)
    (regular : ∀ z, h ∣ g*z → h ∣ z) :
    planeLocalIntersection h (f*g) = planeLocalIntersection h f + planeLocalIntersection h g := by
  let I (t : R) := Ideal.span ({h,t} : Set R)
  have kernel (x : R) : g*x ∈ I (f*g) ↔ x ∈ I f := by
    change _ ∈ Ideal.span _ ↔ _ ∈ Ideal.span _
    rw [Ideal.mem_span_pair,Ideal.mem_span_pair]
    constructor
    · rintro ⟨a,b,eq⟩
      have div : h ∣ g*(x-b*f) := ⟨a,by linear_combination -eq⟩
      obtain ⟨c,hc⟩ := regular _ div
      exact ⟨c,b,by linear_combination -hc⟩
    · rintro ⟨a,b,rfl⟩; exact ⟨g*a,b,by ring⟩
  let m : R →ₗ[R] R := LinearMap.mulLeft R g
  let inc : R ⧸ I f →ₗ[R] R ⧸ I (f*g) := (I f).mapQ (I (f*g)) m (fun x hx => (kernel x).mpr hx)
  have mul_mk (x : R) : inc ((I f).mkQ x) = (I (f*g)).mkQ (g*x) := rfl
  have le : I (f*g) ≤ I g := by
    intro x hx
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx
    exact Ideal.mem_span_pair.mpr ⟨a,b*f,by ring⟩
  let sur := Submodule.factor le
  have quotient_mk (x : R) : sur ((I (f*g)).mkQ x) = (I g).mkQ x := rfl
  apply Module.length_eq_add_of_exact inc sur
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z zero
    obtain ⟨x,rfl⟩ := (I f).mkQ_surjective z
    rw [mul_mk] at zero
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((kernel x).mp ((Submodule.Quotient.mk_eq_zero _).mp zero))
  · intro z
    obtain ⟨x,rfl⟩ := (I g).mkQ_surjective z
    exact ⟨_,quotient_mk x⟩
  · intro z
    obtain ⟨x,rfl⟩ := (I (f*g)).mkQ_surjective z
    rw [quotient_mk]
    constructor
    · intro mem
      obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp ((Submodule.Quotient.mk_eq_zero _).mp mem)
      refine ⟨(I f).mkQ b,?_⟩
      rw [mul_mk,← sub_eq_zero,← map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact Ideal.mem_span_pair.mpr ⟨-a,0,by ring⟩
    · rintro ⟨y,eq⟩
      obtain ⟨b,rfl⟩ := (I f).mkQ_surjective y
      rw [mul_mk] at eq
      have diff := (Submodule.Quotient.mk_eq_zero _).mp (show (I (f*g)).mkQ (g*b-x)=0 by rw [map_sub,eq,sub_self])
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      have base : g*b ∈ I g := Ideal.mem_span_pair.mpr ⟨0,b,by ring⟩
      simpa only [sub_sub_cancel] using (I g).sub_mem base (le diff)

private theorem intersectionComm {R : Type*} [CommRing R] (f g : R) :
    planeLocalIntersection f g = planeLocalIntersection g f := by
  exact congrArg (fun I : Ideal R => Module.length R (R ⧸ I)) (congrArg Ideal.span (Set.pair_comm f g))

/-- A power in a proper plane pair multiplies its local intersection length. -/
theorem planeLocalIntersectionPower {R : Type*} [CommRing R] [DecompositionMonoid R]
    (h f : R) (coprime : IsRelPrime h f) (a : ℕ) :
    planeLocalIntersection h (f^a) = a • planeLocalIntersection h f := by
  induction a with
  | zero =>
    have top : Ideal.span ({h,1} : Set R) = ⊤ := Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) isUnit_one
    rw [pow_zero,zero_smul]
    exact (congrArg (fun I : Ideal R => Module.length R (R ⧸ I)) top).trans Module.length_eq_zero
  | succ n ih =>
    rw [pow_succ,planeLocalIntersectionProduct _ _ _ (fun _ => coprime.dvd_of_dvd_mul_left),
      ih,succ_nsmul]

/-- The four contributions at a double-line base point. This applies
both to the primitive pencil and to the residual cofactor system,
including exponent zero. The only coprimality assumptions are across
the two equations. -/
theorem planeLocalIntersectionFactors {R : Type*} [CommRing R] [DecompositionMonoid R]
    (x y Q T : R) (a b : ℕ) (xy : IsRelPrime x y) (xt : IsRelPrime x T)
    (qy : IsRelPrime Q y) (qt : IsRelPrime Q T) :
    planeLocalIntersection (x^a*Q) (y^b*T) =
      (a*b) • planeLocalIntersection x y + b • planeLocalIntersection Q y +
      a • planeLocalIntersection x T + planeLocalIntersection Q T := by
  have split (z : R) (xz : IsRelPrime x z) (qz : IsRelPrime Q z) :
      planeLocalIntersection (x^a*Q) z =
        a • planeLocalIntersection x z + planeLocalIntersection Q z := by
    rw [intersectionComm (x^a*Q),planeLocalIntersectionProduct _ _ _ (fun _ => qz.symm.dvd_of_dvd_mul_left),
      planeLocalIntersectionPower _ _ xz.symm,intersectionComm z x,intersectionComm z Q]
  rw [planeLocalIntersectionProduct _ _ _ (fun _ => (xt.pow_left.mul_left qt).dvd_of_dvd_mul_left),
    planeLocalIntersectionPower _ _ (xy.pow_left.mul_left qy),split y xy qy,split T xt qt,smul_add,smul_smul]
  simp only [Nat.mul_comm b a,add_assoc]

/-- At a crossing of two coordinate lines, interchange the two powers
as in the v=0,1 residual pencil. The crossing term is counted
once on each side; the equality also includes local unit ideals. -/
theorem planeTwoLineBaseChange {R : Type*} [CommRing R] [DecompositionMonoid R]
    (x y Q T : R) (v m : ℕ) (xy : IsRelPrime x y) (xq : IsRelPrime x Q)
    (xt : IsRelPrime x T) (yq : IsRelPrime y Q) (yt : IsRelPrime y T) (qt : IsRelPrime Q T) :
    planeLocalIntersection (y^m*Q) (x^m*T) +
      v • (planeLocalIntersection y Q + planeLocalIntersection x T) +
      (v*v) • planeLocalIntersection x y =
    planeLocalIntersection (x^v*Q) (y^v*T) +
      m • (planeLocalIntersection x Q + planeLocalIntersection y T) +
      (m*m) • planeLocalIntersection x y := by
  rw [planeLocalIntersectionFactors _ _ _ _ _ _ xy.symm yt xq.symm qt,
      planeLocalIntersectionFactors _ _ _ _ _ _ xy xt yq.symm qt,
      intersectionComm y x,intersectionComm Q x,intersectionComm Q y,smul_add,smul_add]
  simp only [nsmul_eq_mul,add_comm,add_left_comm,add_assoc]

/-- In the v≥2 case the correction at a crossing is four copies of
i(x,y). On a one-line chart the same identity allows y to be a unit. -/
theorem planeDoubleLinePencilLoss {R : Type*} [CommRing R] [DecompositionMonoid R]
    (x y Q T L : R) (xy : IsRelPrime x y) (xt : IsRelPrime x T)
    (yq : IsRelPrime y Q) (qt : IsRelPrime Q T)
    (onX : Ideal.span ({x,L} : Set R)=Ideal.span {x,y^2*T})
    (onY : Ideal.span ({y,L} : Set R)=Ideal.span {y,x^2*Q}) :
    planeLocalIntersection (x^2*Q) (y^2*T) + 4 • planeLocalIntersection x y =
    planeLocalIntersection Q T + 2 • planeLocalIntersection x L + 2 • planeLocalIntersection y L := by
  have lx : planeLocalIntersection x L = planeLocalIntersection x (y^2*T) :=
    congrArg (fun I : Ideal R => Module.length R (R ⧸ I)) onX
  have ly : planeLocalIntersection y L = planeLocalIntersection y (x^2*Q) :=
    congrArg (fun I : Ideal R => Module.length R (R ⧸ I)) onY
  rw [lx,ly,planeLocalIntersectionProduct _ _ _ (fun _ => xt.dvd_of_dvd_mul_left),
    planeLocalIntersectionProduct _ _ _ (fun _ => yq.dvd_of_dvd_mul_left),
    planeLocalIntersectionPower _ _ xy,planeLocalIntersectionPower _ _ xy.symm,
    planeLocalIntersectionFactors _ _ _ _ _ _ xy xt yq.symm qt,intersectionComm y x,intersectionComm Q y]
  simp only [nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_mul,mul_add]
  ring

/-- Sum the two base schemes over their common finite index set. The
five coordinate lines each have degree g, the ten crossings have total
weight ten. In the v=1 case each line loses four orders on the other
factor. No nonzero length at a point outside the union is needed. -/
theorem planeBaseLengthDifference {P : Type*} [Fintype P] (g v : ℕ)
    (pencil residual own other crossing : P → ℕ)
    (localEq : ∀ p, residual p+v*other p+v^2*crossing p =
      pencil p+(2-v)*own p+(2-v)^2*crossing p)
    (degree : (∑ p, own p)+5*v=5*g) (corners : ∑ p, crossing p=10)
    (remaining : v=1 → (∑ p, other p)+20=5*g) :
    (v=0 → (∑ p, residual p)=(∑ p, pencil p)+10*g+40) ∧
      (v=1 → (∑ p, residual p)=(∑ p, pencil p)+15) := by
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => localEq p)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,corners] at total
  constructor
  · rintro rfl; simp at total degree; omega
  · rintro rfl; have both := remaining rfl; norm_num at total degree; omega

/-- Deduct the base lengths from the squares of the two plane
system degrees. The three possible length differences all
give the same, with the ten double-line points retained. -/
theorem planeSelfIntersectionFromLengths (l g v h d pencil residual : ℕ)
    (degree : g+2=l+3*min v 2) (mixed : h+5*min v 2=g+8)
    (bezout : pencil=g^2) (self : d+residual=h^2)
    (zero : v=0 → residual=pencil+10*g+40)
    (one : v=1 → residual=pencil+15)
    (high : 2 ≤ v → pencil+40=residual+10*g) :
    d+12*min v 2=6*l+12 := by
  rcases v with _|v
  · have change := zero rfl
    simp at degree mixed ⊢
    subst h pencil
    nlinarith
  rcases v with _|v
  · have change := one rfl
    norm_num at degree mixed ⊢
    have eq : h=g+3 := by omega
    subst h pencil
    nlinarith
  · have change := high (by omega)
    have vv : min (v+1+1) 2=2 := min_eq_right (by omega)
    simp only [vv] at degree mixed ⊢
    have eq : g=h+2 := by omega
    subst g pencil
    nlinarith

end
end SquareFreeQuintic
