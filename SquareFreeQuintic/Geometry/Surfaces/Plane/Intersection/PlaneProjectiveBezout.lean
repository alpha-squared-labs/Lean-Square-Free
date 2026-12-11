/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionChart
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic

/-! Scheme-theoretic Bézout for two coprime homogeneous plane equations
of positive degrees. We exhibit one affine plane containing every point
and compute their local intersection lengths there. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]

/-- Binary forms with no common zero away from the origin have no common factor. -/
theorem planeBinaryRelPrimeOfCommonOrigin [IsAlgClosed k] {P Q : MvPolynomial (Fin 2) k}
    (avoid : ∀ x : Fin 2 → k, eval x P = 0 → eval x Q = 0 → x = 0) : IsRelPrime P Q := by
  rintro c ⟨p,hp⟩ ⟨q,hq⟩
  let I := Ideal.span ({c} : Set (MvPolynomial (Fin 2) k))
  have power (i : Fin 2) : ∃ n : ℕ, c ∣ (X i)^n := by
    have mem : X i ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro x hx
      have zero : eval x c = 0 := hx _ (Ideal.subset_span (Set.mem_singleton c))
      have xz := avoid x (by rw [hp,map_mul,zero,zero_mul]) (by rw [hq,map_mul,zero,zero_mul])
      simp [xz]
    exact (Ideal.mem_radical_iff.mp mem).imp fun _ h => Ideal.mem_span_singleton.mp h
  obtain ⟨n,hn⟩ := power 0
  obtain ⟨m,hm⟩ := power 1
  have disjoint : IsRelPrime (X 0 : MvPolynomial (Fin 2) k) (X 1) :=
    prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (by simp)
  exact disjoint.pow_left.pow_right hn hm

/-- The affine chart x₀ + a x₁ + b x₂ = 1, with x₁ and x₂ as its coordinates. -/
def planeBezoutChart (a b : k) : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![1-C a*X 0-C b*X 1,X 0,X 1]

private def direction (a b : k) (x : Fin 2 → k) : Fin 3 → k :=
  ![-a*x 0-b*x 1,x 0,x 1]

private theorem chartTop {F : MvPolynomial (Fin 3) k} {d : ℕ} (deg : F.IsHomogeneous d)
    (a b : k) (x : Fin 2 → k) :
    eval x (homogeneousComponent d (planeBezoutChart a b F)) = eval (direction a b x) F := by
  let P := Polynomial k
  let origin : Fin 3 → k := ![1,0,0]
  let line (j : Fin 2) : P := Polynomial.C (x j)*Polynomial.X
  let traced (i : Fin 3) : P := Polynomial.C (origin i)+Polynomial.C (direction a b x i)*Polynomial.X
  have same : (aeval line).comp (planeBezoutChart a b) = aeval traced := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [planeBezoutChart,traced,line,direction,origin,P,Polynomial.algebraMap_eq]
    ring
  rw [← coeff_aeval_C_mul_X]
  have h := DFunLike.congr_fun same F
  change aeval line (planeBezoutChart a b F) = aeval traced F at h
  rw [show (fun j => Polynomial.C (x j)*Polynomial.X) = line from rfl,h]
  exact coeff_aeval_C_add_C_mul_X_of_isHomogeneous deg origin (direction a b x)

theorem planeBezoutChartDegreeLe {F : MvPolynomial (Fin 3) k} {d : ℕ} (deg : F.IsHomogeneous d)
    (a b : k) : (planeBezoutChart a b F).totalDegree ≤ d := by
  apply (totalDegree_aeval_le (D := 1) F ?_).trans (by simpa using deg.totalDegree_le)
  intro i _
  fin_cases i
  · change (1-C a*X (0 : Fin 2)-C b*X 1).totalDegree ≤ 1
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le (by simp)
      exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  · simp
  · simp

private theorem chartDegree {d e : ℕ} {F G : MvPolynomial (Fin 3) k} (a b : k)
    (df : F.IsHomogeneous d) (positive : 0 < e)
    (rel : IsRelPrime (homogeneousComponent d (planeBezoutChart a b F))
      (homogeneousComponent e (planeBezoutChart a b G))) : (planeBezoutChart a b F).totalDegree = d := by
  apply le_antisymm (planeBezoutChartDegreeLe df a b)
  by_contra! lt
  have van := homogeneousComponent_eq_zero d _ lt
  rw [van,isRelPrime_zero_left] at rel
  have zero := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp rel).2
  rw [(homogeneousComponent_isHomogeneous e _).totalDegree rel.ne_zero] at zero
  omega

/-- In any chart containing the entire proper intersection, both affine
degrees and coprimality of the highest forms follow from the homogeneous equations. -/
theorem planePairAtInfinity [IsAlgClosed k] {d e : ℕ} {F G : MvPolynomial (Fin 3) k}
    (a b : k) (df : F.IsHomogeneous d) (dg : G.IsHomogeneous e) (hd : 0<d) (he : 0<e)
    (nonzero : ∀ v : Fin 3 → k, v≠0 → eval v F=0 → eval v G=0 → v 0+a*v 1+b*v 2≠0) :
    (planeBezoutChart a b F).totalDegree=d ∧ (planeBezoutChart a b G).totalDegree=e ∧
    IsRelPrime (homogeneousComponent d (planeBezoutChart a b F)) (homogeneousComponent e (planeBezoutChart a b G)) := by
  have rel : IsRelPrime (homogeneousComponent d (planeBezoutChart a b F))
      (homogeneousComponent e (planeBezoutChart a b G)) := by
    apply planeBinaryRelPrimeOfCommonOrigin
    intro x fx gx
    rw [chartTop df] at fx
    rw [chartTop dg] at gx
    by_contra xn
    have live : direction a b x ≠ 0 := by
      intro van
      apply xn
      funext j
      fin_cases j
      · exact congrFun van 1
      · exact congrFun van 2
    apply nonzero _ live fx gx
    dsimp [direction]; ring
  exact ⟨chartDegree a b df he rel,chartDegree a b dg hd rel.symm,rel⟩

/-- For a finite family of proper projective pairs one chart contains all
intersections and preserves all degrees. The leading binary forms of each
pair are relatively prime in this same chart. -/
theorem planeProjectiveBezoutChart [IsAlgClosed k] {ι : Type*} [Finite ι]
    {d e : ι → ℕ} {F G : ι → MvPolynomial (Fin 3) k}
    (df : ∀ i, (F i).IsHomogeneous (d i)) (dg : ∀ i, (G i).IsHomogeneous (e i))
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (hf : ∀ i, F i ≠ 0)
    (proper : ∀ i, IsRelPrime (F i) (G i)) :
    ∃ a b : k, ∀ i, (∀ v : Fin 3 → k, v ≠ 0 → eval v (F i) = 0 → eval v (G i) = 0 →
        v 0+a*v 1+b*v 2 ≠ 0) ∧
      (planeBezoutChart a b (F i)).totalDegree = d i ∧ (planeBezoutChart a b (G i)).totalDegree = e i ∧
      IsRelPrime (homogeneousComponent (d i) (planeBezoutChart a b (F i)))
        (homogeneousComponent (e i) (planeBezoutChart a b (G i))) := by
  classical
  obtain ⟨L,nz,avoids⟩ := planeIntersectionAvoidingLine df dg hf proper
  let c (i : Fin 3) := L (Pi.single i 1)
  let a := c 1 / c 0
  let b := c 2 / c 0
  have nz0 : c 0 ≠ 0 := nz
  have row (v : Fin 3 → k) : L v = c 0 * (v 0 + a*v 1 + b*v 2) := by
    have split : v = v 0 • Pi.single (0 : Fin 3) 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [split,map_add,map_add,map_smul,map_smul,map_smul]
    change v 0*c 0+v 1*c 1+v 2*c 2 = _
    dsimp only [a,b]; field_simp
  refine ⟨a,b,fun i => ?_⟩
  have nonzero (v : Fin 3 → k) (hv : v ≠ 0) (fz : eval v (F i) = 0) (gz : eval v (G i) = 0) :
      v 0+a*v 1+b*v 2 ≠ 0 := fun z => avoids i v hv fz gz (by rw [row,z,mul_zero])
  exact ⟨nonzero,planePairAtInfinity a b (df i) (dg i) (hd i) (he i) nonzero⟩

/-- Every projective intersection lies in the exhibited affine
chart, where the sum of the local scheme lengths equals d*e. -/
theorem planeProjectiveBezout [IsAlgClosed k] {d e : ℕ} {F G : MvPolynomial (Fin 3) k}
    (df : F.IsHomogeneous d) (dg : G.IsHomogeneous e) (hd : 0 < d) (he : 0 < e)
    (hf : F ≠ 0) (proper : IsRelPrime F G) :
    ∃ a b : k, (∀ v : Fin 3 → k, v ≠ 0 → eval v F = 0 → eval v G = 0 →
        v 0+a*v 1+b*v 2 ≠ 0) ∧
      let f := planeBezoutChart a b F
      let g := planeBezoutChart a b G
      let I := Ideal.span ({f,g} : Set (MvPolynomial (Fin 2) k))
      ∃ pts : Finset (PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ I)), (∀ p, p ∈ pts) ∧
        ((d*e : ℕ) : ℕ∞) = ∑ p ∈ pts,
          let S := Localization.AtPrime (p.asIdeal.comap (Ideal.Quotient.mk I))
          planeLocalIntersection (algebraMap _ S f) (algebraMap _ S g) := by
  obtain ⟨a,b,charts⟩ := planeProjectiveBezoutChart (fun _ : Unit => df) (fun _ => dg)
    (fun _ => hd) (fun _ => he) (fun _ => hf) (fun _ => proper)
  obtain ⟨inside,df',dg',rel⟩ := charts ()
  refine ⟨a,b,inside,?_⟩
  have live : planeBezoutChart a b F ≠ 0 := by intro z; rw [z,totalDegree_zero] at df'; omega
  rw [← df',← dg'] at rel ⊢
  exact planeBezoutLocalSum live rel

/-- If the line at infinity misses the base of a homogeneous system, its
leading binary forms generate a primitive system. Any two combinations
with coprime leading forms retain the prescribed degree in this chart. -/
theorem planeChartNetAtInfinity [IsAlgClosed k] {h : ℕ} (positive : 0<h) (a b : k)
    (B : Fin 5 → MvPolynomial (Fin 3) k) (degree : ∀ i, (B i).IsHomogeneous h)
    (inside : ∀ z : Fin 3 → k, z ≠ 0 → (∀ i, eval z (B i)=0) → z 0+a*z 1+b*z 2 ≠ 0) :
    let φ := planeBezoutChart a b
    let G := fun i => homogeneousComponent h (φ (B i))
    (∃ i, G i ≠ 0) ∧ (∀ c, (∀ i, c ∣ G i) → IsUnit c) ∧
    ∀ u w : Fin 5 → k, IsRelPrime (∑ i, u i • G i) (∑ i, w i • G i) →
      let U := φ (∑ i, u i • B i)
      let V := φ (∑ i, w i • B i)
      U.totalDegree=h ∧ V.totalDegree=h ∧
        IsRelPrime (homogeneousComponent U.totalDegree U) (homogeneousComponent V.totalDegree V) ∧
        ∀ z : Fin 3 → k, z ≠ 0 → eval z (∑ i,u i • B i)=0 → eval z (∑ i,w i • B i)=0 →
          z 0+a*z 1+b*z 2 ≠ 0 := by
  intro φ G
  classical
  have noBase (x : Fin 2 → k) (all : ∀ i, eval x (G i)=0) : x=0 := by
    by_contra ne
    let z := direction a b x
    have zn : z ≠ 0 := by
      intro van
      apply ne
      funext j
      fin_cases j
      · exact congrFun van 1
      · exact congrFun van 2
    have atZero := inside z zn (fun i => (chartTop (degree i) a b x) ▸ all i)
    apply atZero
    dsimp [z,direction]; ring
  refine ⟨?_,?_,?_⟩
  · by_contra! zero
    have van := noBase ![1,0] (by simp [zero])
    simpa using congrFun van 0
  · intro c divides
    let I := Ideal.span ({c} : Set (MvPolynomial (Fin 2) k))
    have power (j : Fin 2) : ∃ n : ℕ, c ∣ (X j)^n := by
      have mem : X j ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
        intro x hit
        have zero : eval x c=0 := hit _ (Ideal.subset_span (Set.mem_singleton c))
        have van := noBase x (fun i => by
          obtain ⟨D,eqn⟩ := divides i
          rw [eqn,map_mul,zero,zero_mul])
        simp [van]
      exact (Ideal.mem_radical_iff.mp mem).imp fun _ H => Ideal.mem_span_singleton.mp H
    obtain ⟨n,hn⟩ := power 0
    obtain ⟨m,hm⟩ := power 1
    have pair : IsRelPrime (X 0 : MvPolynomial (Fin 2) k) (X 1) :=
      prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (by simp)
    exact pair.pow_left.pow_right hn hm
  · intro u w rel U V
    have deg (t : Fin 5 → k) : (∑ i, t i • B i).IsHomogeneous h :=
      (homogeneousSubmodule _ k h).sum_mem (fun i _ => (homogeneousSubmodule _ k h).smul_mem _ (degree i))
    have leading (t : Fin 5 → k) : homogeneousComponent h (φ (∑ i,t i • B i))=∑ i,t i • G i := by
      simp only [map_sum,map_smul,G]
    have tops : IsRelPrime (homogeneousComponent h U) (homogeneousComponent h V) := by
      simpa only [U,V,leading] using rel
    have du := chartDegree a b (deg u) positive tops
    have dw := chartDegree a b (deg w) positive tops.symm
    refine ⟨du,dw,?_,?_⟩
    · rw [show U.totalDegree=h from du,show V.totalDegree=h from dw]
      exact tops
    · intro z zn uz wz onLine
      let x : Fin 2 → k := ![z 1,z 2]
      have lift : direction a b x=z := by
        funext t
        fin_cases t
        · change -a*z 1-b*z 2=z 0; linear_combination -onLine
        · rfl
        · rfl
      have liveU : U ≠ 0 := by intro zero; rw [show φ (∑ i,u i • B i)=0 from zero,totalDegree_zero] at du; omega
      have topLive : homogeneousComponent h U ≠ 0 := by
        rw [← (show U.totalDegree=h from du)]; exact planeTopFormNeZero liveU
      have xz := planeBinaryCommonOrigin (homogeneousComponent_isHomogeneous _ _)
        (homogeneousComponent_isHomogeneous _ _) topLive tops x
        ((chartTop (deg u) a b x).trans (lift ▸ uz)) ((chartTop (deg w) a b x).trans (lift ▸ wz))
      apply zn
      rw [← lift,xz]
      ext t
      fin_cases t <;> simp [direction]

end
end SquareFreeQuintic
