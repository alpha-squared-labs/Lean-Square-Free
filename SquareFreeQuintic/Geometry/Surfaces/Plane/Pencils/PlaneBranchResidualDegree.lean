/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneProjectedNetDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchCommonOrder
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneNetDegrees
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutFiltration

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Every retained cofactor tuple, including all five coordinates, is represented
by homogeneous forms of the stated common degree and by one nonzero generic scale. -/
theorem planeResidualPresentation (D : Branch K) (full : fullProjections D 2)
    (I₀ : Fin 3 ↪ Fin 5) {r : ℕ} (I : Fin r ↪ Fin 5) {g v : ℕ}
    (N L : MvPolynomial (Fin 3) ℂ) (a Q : Fin 5 → MvPolynomial (Fin 3) ℂ)
    (dn : N.IsHomogeneous g) (dl : L.IsHomogeneous g)
    (live : aeval (D.a ∘ I₀) L ≠ 0) (ratio : aeval (D.a ∘ I₀) N = D.n*aeval (D.a ∘ I₀) L)
    (linear : ∀ i,(a i).IsHomogeneous 1) (prime : ∀ i,Prime (a i))
    (coords : ∀ i,aeval (D.a ∘ I₀) (a i)=D.a i)
    (root : ∀ i,a i^(min v 2)*Q i=N-C (D.θ i)*L) :
    let k := min v 2
    let m := 2-k
    let B (i : Fin r) := Q (I i)*∏ j ∈ univ.erase i,a (I j)^m
    (∀ i,(B i).IsHomogeneous (g-k+(r-1)*m)) ∧
      ∃ s : K, s≠0 ∧ ∀ i,aeval (D.a ∘ I₀) (B i)=s*D.b (I i) := by
  classical
  intro k m B
  let x := D.a ∘ I₀
  let e := aeval (R := ℂ) x
  let T (i : Fin r) := a (I i)
  let θ (i : Fin r) : MvPolynomial (Fin 3) ℂ := C (D.θ (I i))
  have eqn (i) : T i^k*Q (I i)=N-θ i*L := root _
  have qdeg (i) : (Q (I i)).IsHomogeneous (g-k) := by
    have d : (T i^k).IsHomogeneous k := by simpa using (linear (I i)).pow k
    exact planeHomogeneousQuotient (pow_ne_zero _ (prime _).ne_zero) d
      ((eqn i).symm ▸ dn.sub (dl.C_mul _))
  have degree (i) : (B i).IsHomogeneous ((g-k)+(r-1)*m) := by
    apply (qdeg i).mul
    convert IsHomogeneous.prod (univ.erase i) (fun j => T j^m) (fun _ => m)
      (fun j _ => by simpa using (linear (I j)).pow m) using 1
    simp
  refine ⟨degree,?_⟩
  let u : K := D.n-algebraMap ℂ K (D.θ 0)
  have un : u≠0 := fun z => full.2.2.2 (sub_eq_zero.mp z ▸ isAlgebraic_algebraMap _)
  let W := ∏ j : Fin r,T j^m
  let s := e W * e L * u
  have xn (i) : D.a (I i)≠0 := (D.unitCoords (I i)).1
  have wn : e W≠0 := by
    simp only [W,map_prod,map_pow]
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (coords (I j) ▸ xn j)
  refine ⟨s,mul_ne_zero (mul_ne_zero wn live) un,?_⟩
  intro i
  have factor : T i^2*B i = W*(N-θ i*L) := by
    dsimp only [B,W]
    rw [←eqn,←mul_prod_erase univ (fun j => T j^m) (mem_univ i),
      show (2:ℕ)=k+m by dsimp [k,m]; omega,pow_add]
    ring
  have actual := congrArg e factor
  change e (T i^2*B i) = _ at actual
  simp only [map_mul,map_pow,map_sub,θ] at actual
  rw [show e N = D.n*e L from ratio,show e (C (D.θ (I i))) = _ from aeval_C x (D.θ (I i))] at actual
  have tx : e (T i)=D.a (I i) := coords _
  rw [tx] at actual
  have inc : u*(D.a (I i))^2*D.b (I i)=D.n-algebraMap ℂ K (D.θ (I i)) := D.incidence _
  apply mul_left_cancel₀ (pow_ne_zero 2 (xn i))
  dsimp only [s]
  linear_combination actual - e W * e L * inc


/-- The residual triple, after capping the five line orders at
two, is a primitive polynomial presentation of the actual
right coordinates. Its degree on the parameter plane is λ + 2. -/
theorem planeBranchResidualDegree (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    {l g v : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l 1)
    (N L : MvPolynomial (Fin 3) ℂ) (a Q : Fin 5 → MvPolynomial (Fin 3) ℂ)
    (dn : N.IsHomogeneous g) (dl : L.IsHomogeneous g) (cop : IsRelPrime N L)
    (live : aeval (D.a ∘ I) L ≠ 0) (ratio : aeval (D.a ∘ I) N = D.n*aeval (D.a ∘ I) L)
    (linear : ∀ i,(a i).IsHomogeneous 1) (prime : ∀ i,Prime (a i))
    (separate : Pairwise fun i j => ¬ a i ∣ a j) (coords : ∀ i,aeval (D.a ∘ I) (a i)=D.a i)
    (root : ∀ i,a i^(min v 2)*Q i=N-C (D.θ i)*L) (exactOrder : v<2 → ∀ i,¬a i∣Q i) :
    (Q (I 0)*∏ j ∈ univ.erase (0:Fin 3),a (I j)^(2-min v 2)).totalDegree=l+2 := by
  classical
  let k := min v 2
  let m := 2-k
  let T (i : Fin 3) := a (I i)
  let B (i : Fin 3) := Q (I i)*∏ j ∈ univ.erase i,T j^m
  let θ (i : Fin 3) : MvPolynomial (Fin 3) ℂ := C (D.θ (I i))
  have eqn (i) : T i^k*Q (I i)=N-θ i*L := root _
  have delta : IsUnit (θ 0-θ 1) := by
    change IsUnit (C (D.θ (I 0))-C (D.θ (I 1)) : MvPolynomial (Fin 3) ℂ)
    rw [←map_sub]
    exact (sub_ne_zero.mpr ((D.distinct.comp I.injective).ne (by decide : (0:Fin 3) ≠ 1))).isUnit.map _
  have proper := planeResidualCoordinatesPrimitive T θ (Q ∘ I) N L k m 0 1 delta cop
    (fun i => prime _) (fun _ _ ne => separate (I.injective.ne ne))
    (fun nz i => exactOrder (by dsimp [m,k] at nz; omega) _) eqn
  obtain ⟨degree,s,nz,rep⟩ := planeResidualPresentation D full I I N L a Q dn dl live ratio linear prime coords root
  exact planeBranchProjectedNetDegree D full I hp B degree proper s nz rep

end
end SquareFreeQuintic
