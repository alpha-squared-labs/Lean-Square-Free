/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowersAtPrime

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutPoints
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import Mathlib.Tactic

/-! Properness for the local computations on the common affine chart. In
particular, a power with exponent zero imposes no coprimality on its base. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

private theorem properOfSpan {R : Type*} [CommRing R] {f g u v : R} (proper : IsRelPrime f g)
    (ident : Ideal.span ({f,g} : Set R) = Ideal.span {u,v}) : IsRelPrime u v := by
  intro c cu cv
  have le : Ideal.span ({u,v} : Set R) ≤ Ideal.span {c} := by
    apply Ideal.span_le.mpr
    rintro z (rfl|mem)
    · exact Ideal.mem_span_singleton.mpr cu
    · exact (Set.mem_singleton_iff.mp mem) ▸ Ideal.mem_span_singleton.mpr cv
  rw [← ident] at le
  exact proper (Ideal.mem_span_singleton.mp (le (Ideal.subset_span (Set.mem_insert _ _))))
    (Ideal.mem_span_singleton.mp (le (Ideal.subset_span (by simp))))

private theorem factorsOfProper {S : Type*} [CommRing S] [DecompositionMonoid S]
    (x y Q T : S) (n : ℕ) (proper : IsRelPrime (x^n*Q) (y^n*T)) :
    planeLocalIntersection (x^n*Q) (y^n*T) =
      (n*n) • planeLocalIntersection x y + n • planeLocalIntersection Q y +
      n • planeLocalIntersection x T + planeLocalIntersection Q T := by
  rcases n with _|n
  · simp
  · have dx := (dvd_pow_self x (Nat.succ_ne_zero n)).trans (dvd_mul_right _ Q)
    have dy := (dvd_pow_self y (Nat.succ_ne_zero n)).trans (dvd_mul_right _ T)
    have left := proper.of_dvd_left dx
    have right := proper.of_dvd_left (dvd_mul_left Q (x^(n+1)))
    exact planeLocalIntersectionFactors _ _ _ _ _ _ (left.of_dvd_right dy)
      (left.of_dvd_right (dvd_mul_left T _)) (right.of_dvd_right dy) (right.of_dvd_right (dvd_mul_left T _))

private theorem lengthComm {S : Type*} [CommRing S] (a b : S) :
    planeLocalIntersection a b = planeLocalIntersection b a :=
  congrArg (fun t : Set S => Module.length S (S ⧸ Ideal.span t)) (Set.pair_comm a b)

private theorem changePowers {S : Type*} [CommRing S] [DecompositionMonoid S]
    (x y Q T : S) (v m : ℕ) (pencil : IsRelPrime (x^v*Q) (y^v*T))
    (net : IsRelPrime (y^m*Q) (x^m*T)) :
    planeLocalIntersection (y^m*Q) (x^m*T) +
      v • (planeLocalIntersection y Q + planeLocalIntersection x T) +
      (v*v) • planeLocalIntersection x y =
    planeLocalIntersection (x^v*Q) (y^v*T) +
      m • (planeLocalIntersection x Q + planeLocalIntersection y T) +
      (m*m) • planeLocalIntersection x y := by
  rw [factorsOfProper _ _ _ _ _ net,factorsOfProper _ _ _ _ _ pencil,
    lengthComm y x,lengthComm Q x,lengthComm Q y]
  simp only [smul_add,add_comm,add_left_comm,add_assoc]

/-- The two local generators of the pencil suffice for the high-order
base loss, even before any residual hyperplanes are chosen. -/
theorem planeHighPointBaseLoss {k : Type*} [Field k] (x : Fin 2 → k)
    (N L : MvPolynomial (Fin 2) k) (a Q : Fin 5 → MvPolynomial (Fin 2) k) (θ : Fin 5 → k)
    (i j : Fin 5) (ij : i ≠ j) (distinct : θ i ≠ θ j) (live : N ≠ 0) (proper : IsRelPrime N L)
    (chart : ∀ t, t ≠ i → t ≠ j → eval x (a t) ≠ 0)
    (root : ∀ t, a t^2*Q t = N-C (θ t)*L) :
    let S := Localization.AtPrime (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
    let φ := algebraMap (MvPolynomial (Fin 2) k) S
    let I := planeAffinePointLength x
    I N L + 4 • I (a i) (a j) = Module.length S (S ⧸ Ideal.span (Set.range (φ ∘ Q))) +
      2 • I (a i) L + 2 • I (a j) L := by
  intro S φ I
  let P := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
  let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization P.primeCompl S
  let A := φ ∘ a
  let T := φ ∘ Q
  let θ' := φ ∘ C ∘ θ
  have diff : IsUnit (θ' i-θ' j) := by
    change IsUnit (φ (C (θ i))-φ (C (θ j)))
    rw [← map_sub,← map_sub]; exact ((sub_ne_zero.mpr distinct).isUnit.map C).map φ
  have units (t) (hi : t ≠ i) (hj : t ≠ j) : IsUnit (A t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S P _).mpr (fun mem =>
      chart t hi hj ((mem_vanishingIdeal_singleton_iff _ _).mp mem))
  have eqns (t) : A t^2*T t = φ N-θ' t*φ L := by
    simpa [A,T,θ'] using congrArg φ (root t)
  have ids := (planeCoordinateBaseIdeals (φ N) (φ L) A θ' T 2 0 i j ij diff units eqns).1
  have rp := properOfSpan (planePairRelPrimeAtPrime P live proper) ids
  have xi : A i ∣ A i^2*T i := (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right _ _)
  have yj : A j ∣ A j^2*T j := (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right _ _)
  have left := rp.of_dvd_left xi
  have right := rp.of_dvd_left (dvd_mul_left (T i) _)
  exact planeHighLocalBaseLoss (φ N) (φ L) A θ' T i j ij diff units eqns
    (left.of_dvd_right yj) (left.of_dvd_right (dvd_mul_left (T j) _))
    (right.of_dvd_right yj).symm (right.of_dvd_right (dvd_mul_left (T j) _))

/-- At an actual point of the common affine chart the original proper
pairs imply all cancellations needed for the base-length differences.
Only equality of the selected residual pair's ideal with the full local
net and the coordinate-line incidences must be supplied at that point. -/
theorem planeChartLocalBaseChanges {k : Type*} [Field k] (x : Fin 2 → k)
    (N L U V : MvPolynomial (Fin 2) k) (a Q : Fin 5 → MvPolynomial (Fin 2) k)
    (θ : Fin 5 → k) (v : ℕ) (i j : Fin 5) (ij : i ≠ j) (distinct : θ i ≠ θ j)
    (live : N ≠ 0) (proper : IsRelPrime N L) (selected : U ≠ 0) (sections : IsRelPrime U V)
    (chart : ∀ t, t ≠ i → t ≠ j → eval x (a t) ≠ 0)
    (root : ∀ t, a t^(min v 2)*Q t = N-C (θ t)*L) :
    let P := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
    let S := Localization.AtPrime P
    let φ := algebraMap (MvPolynomial (Fin 2) k) S
    let B := fun t => Q t * ∏ s ∈ univ.erase t, a s^(2-min v 2)
    Ideal.span ({φ U,φ V} : Set S) = Ideal.span (Set.range (φ ∘ B)) →
      let I := fun a b => planeAffinePointLength x a b
      (v ≤ 1 → I U V + v • (I (a j) (Q i)+I (a i) (Q j)) + (v*v) • I (a i) (a j) =
        I N L + (2-v) • (I (a i) (Q i)+I (a j) (Q j)) + ((2-v)*(2-v)) • I (a i) (a j)) ∧
      (2 ≤ v → I N L + 4 • I (a i) (a j) = I U V + 2 • I (a i) L + 2 • I (a j) L) := by
  intro P S φ B generate I
  let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization P.primeCompl S
  let A := φ ∘ a
  let T := φ ∘ Q
  let θ' (t : Fin 5) := φ (C (θ t))
  let n := min v 2
  let m := 2-n
  have diff : IsUnit (θ' i-θ' j) := by
    change IsUnit (φ (C (θ i))-φ (C (θ j)))
    rw [← map_sub,← map_sub]; exact ((sub_ne_zero.mpr distinct).isUnit.map C).map φ
  have units (t) (hi : t ≠ i) (hj : t ≠ j) : IsUnit (A t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S P _).mpr (fun mem =>
      chart t hi hj ((mem_vanishingIdeal_singleton_iff _ _).mp mem))
  have eqns (t) : A t^n*T t = φ N-θ' t*φ L := by
    simpa [A,T,θ',n] using congrArg φ (root t)
  obtain ⟨ids,bases,_⟩ := planeCoordinateBaseIdeals (φ N) (φ L) A θ' T n m i j ij diff units eqns
  have comp : Ideal.span ({φ U,φ V} : Set S) = Ideal.span {A j^m*T i,A i^m*T j} :=
    generate.trans (by simpa only [B,m,n,A,T,Function.comp_def,map_mul,map_pow,map_prod] using bases)
  have rp := properOfSpan (planePairRelPrimeAtPrime P live proper) ids
  have rb := properOfSpan (planePairRelPrimeAtPrime P selected sections) comp
  let len (J : Ideal S) := Module.length S (S ⧸ J)
  have pencil : I N L = planeLocalIntersection (A i^n*T i) (A j^n*T j) := congrArg len ids
  have net : I U V = planeLocalIntersection (A j^m*T i) (A i^m*T j) := congrArg len comp
  constructor
  · intro small
    have hn : n=v := min_eq_left (by omega)
    have hm : m=2-v := by simp only [m,hn]
    have eqn := changePowers _ _ _ _ _ _ rp rb
    rw [← net,← pencil,hm,hn] at eqn
    exact eqn
  · intro high
    have hn : n=2 := min_eq_right high
    have hm : m=0 := by simp [m,hn]
    have eqn := planeHighPointBaseLoss x N L a Q θ i j ij distinct live proper chart
      (fun t => by simpa only [show min v 2=2 from hn] using root t)
    have ideal : Ideal.span ({φ U,φ V} : Set S) = Ideal.span (Set.range T) := by
      simpa only [B,show 2-min v 2=0 from hm,pow_zero,prod_const_one,mul_one,T] using generate
    change _ = len _ + _ + _ at eqn
    rw [← ideal] at eqn
    exact eqn

/-- For v=0,1 the full residual ideal has a local length formula
using only the pencil, the two line restrictions of their own Q's, and
the line crossing. For v=1 the two restrictions of L account for the
other Q at the point, including a simple zero at a crossing. -/
theorem planeSmallPointBaseLength {k : Type*} [Field k] (x : Fin 2 → k)
    (N L : MvPolynomial (Fin 2) k) (a Q : Fin 5 → MvPolynomial (Fin 2) k) (θ : Fin 5 → k)
    (v : ℕ) (i j : Fin 5) (ij : i ≠ j) (distinct : θ i ≠ θ j)
    (live : N ≠ 0) (proper : IsRelPrime N L) (lineLive : ∀ t, a t ≠ 0)
    (own : ∀ t, IsRelPrime (a t) (Q t)) (xy : IsRelPrime (a i) (a j))
    (outside : ∀ t, t ≠ i → t ≠ j → eval x (a t) ≠ 0)
    (root : ∀ t, a t^v*Q t = N-C (θ t)*L) :
    let P := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
    let S := Localization.AtPrime P
    let φ := algebraMap (MvPolynomial (Fin 2) k) S
    let B := fun t => Q t * ∏ s ∈ univ.erase t, a s^(2-v)
    let base := Module.length S (S ⧸ Ideal.span (Set.range (φ ∘ B)))
    let I := planeAffinePointLength x
    (v=0 → base = I N L + 2*(I (a i) (Q i)+I (a j) (Q j)) + 4*I (a i) (a j)) ∧
    (v=1 → base + (I (a i) L + I (a j) L) =
      I N L + (I (a i) (Q i)+I (a j) (Q j)) + 2*I (a i) (a j)) := by
  intro P S φ B base I
  let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization P.primeCompl S
  let A := φ ∘ a
  let T := φ ∘ Q
  let c := φ ∘ C ∘ θ
  have diff : IsUnit (c i-c j) := by
    change IsUnit (φ (C (θ i))-φ (C (θ j)))
    rw [← map_sub,← map_sub]
    exact ((sub_ne_zero.mpr distinct).isUnit.map C).map φ
  have units (t) (hi : t ≠ i) (hj : t ≠ j) : IsUnit (A t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S P _).mpr (fun mem =>
      outside t hi hj ((mem_vanishingIdeal_singleton_iff _ _).mp mem))
  have eqns (t) : A t^v*T t = φ N-c t*φ L := by
    simpa [A,T,c] using congrArg φ (root t)
  obtain ⟨ids,bases,_⟩ := planeCoordinateBaseIdeals (φ N) (φ L) A c T v (2-v) i j ij diff units eqns
  have rp := properOfSpan (planePairRelPrimeAtPrime P live proper) ids
  have qq : IsRelPrime (T i) (T j) :=
    (rp.of_dvd_left (dvd_mul_left _ _)).of_dvd_right (dvd_mul_left _ _)
  have pair : IsRelPrime (A i) (A j) := planePairRelPrimeAtPrime P (lineLive i) xy
  have each (t) : IsRelPrime (A t) (T t) := planePairRelPrimeAtPrime P (lineLive t) (own t)
  let len (J : Ideal S) := Module.length S (S ⧸ J)
  have pencil : I N L = planeLocalIntersection (A i^v*T i) (A j^v*T j) := congrArg len ids
  have net : base = planeLocalIntersection (A j^(2-v)*T i) (A i^(2-v)*T j) := by
    apply congrArg len
    simpa only [B,A,T,Function.comp_def,map_mul,map_prod,map_pow] using bases
  rw [net,pencil]
  have netFactors (m : ℕ) := planeLocalIntersectionFactors (A j) (A i) (T i) (T j) m m
    pair.symm (each j) (each i).symm qq
  constructor
  · rintro rfl
    rw [netFactors,lengthComm (A j) (A i),lengthComm (T i) (A i)]
    simp only [Nat.sub_zero,pow_zero,one_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    change _ = _ + 2*(planeLocalIntersection (A i) (T i)+planeLocalIntersection (A j) (T j)) +
      4*planeLocalIntersection (A i) (A j)
    ring
  · rintro rfl
    have line (t w : Fin 5) (unit : IsUnit (c t-c w)) (cop : IsRelPrime (A t) (A w)) :
        I (a t) L = planeLocalIntersection (A t) (A w) + planeLocalIntersection (A t) (T w) := by
      have diffEq : T w*A w = (c t-c w)*φ L + A t*T t := by
        have h := eqns w; have h' := eqns t
        simp only [pow_one] at h h'
        linear_combination h-h'
      have eqIdeal : Ideal.span ({A t,φ L} : Set S) = Ideal.span {A t,T w*A w} := by
        rw [diffEq,Ideal.span_pair_add_left_mul,Ideal.span_insert,Ideal.span_insert,
          Ideal.span_singleton_mul_left_unit unit]
      exact (congrArg len eqIdeal).trans <| (planeLocalIntersectionProduct _ _ _ (fun _ => cop.dvd_of_dvd_mul_left)).trans (add_comm ..)
    have reverse : IsUnit (c j-c i) := by simpa only [neg_sub] using diff.neg
    have ai : A i ∣ A i^1*T i := by simp
    have aj : A j ∣ A j^1*T j := by simp
    have penFactors := planeLocalIntersectionFactors (A i) (A j) (T i) (T j) 1 1
      pair ((rp.of_dvd_left ai).of_dvd_right (dvd_mul_left _ _))
      ((rp.of_dvd_left (dvd_mul_left _ _)).of_dvd_right aj) qq
    rw [netFactors,penFactors,line i j diff pair,line j i reverse pair.symm,
      lengthComm (A j) (A i),lengthComm (T i) (A i),lengthComm (T i) (A j)]
    norm_num only [Nat.reduceSub,Nat.reduceMul,one_smul]
    change _ = _ + (planeLocalIntersection (A i) (T i)+planeLocalIntersection (A j) (T j)) +
      2*planeLocalIntersection (A i) (A j)
    ring

/-- At an intersection with another coordinate line, the restriction of
L to the first line vanishes to at least the common pencil order v. -/
theorem planeRootLineLengthLe {k : Type*} [Field k] (x : Fin 2 → k)
    (a b Q T L : MvPolynomial (Fin 2) k) (c : k) (v : ℕ) (positive : 0<v)
    (live : a ≠ 0) (cop : IsRelPrime a b) (cn : c≠0) (root : b^v*T=C c*L+a^v*Q) :
    v • planeAffinePointLength x a b ≤ planeAffinePointLength x a L := by
  let P := (vanishingIdeal k {x} : Ideal (MvPolynomial (Fin 2) k))
  let S := Localization.AtPrime P
  let f := algebraMap (MvPolynomial (Fin 2) k) S
  let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization P.primeCompl S
  have relation := congrArg f root
  simp only [map_add,map_mul,map_pow] at relation
  let J := Ideal.span ({f a,f b^v} : Set S)
  have sc : IsUnit (f (C c)) := ((cn.isUnit).map C).map f
  have contain : Ideal.span ({f a,f L} : Set S) ≤ J := by
    apply Ideal.span_le.mpr
    rintro z (rfl|mem)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    change z=f L at mem
    subst z
    apply (J.unit_mul_mem_iff_mem sc).mp
    have left : f b^v*f T ∈ J := J.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have right : f a^v*f Q ∈ J := J.mul_mem_right _ (J.pow_mem_of_mem (Ideal.subset_span (Set.mem_insert _ _)) v positive)
    rw [relation] at left
    exact (J.add_mem_iff_left right).mp left
  change v • planeLocalIntersection (f a) (f b) ≤ planeLocalIntersection (f a) (f L)
  rw [← planeLocalIntersectionPower _ _ (planePairRelPrimeAtPrime P live cop)]
  exact Module.length_le_of_surjective (Submodule.factor contain) (Submodule.factor_surjective contain)

end
end SquareFreeQuintic
