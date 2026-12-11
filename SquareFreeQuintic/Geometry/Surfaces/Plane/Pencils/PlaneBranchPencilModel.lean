/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencil
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutFiltration

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- A right-linear equation on a retained triple represents time by coprime
ternary forms of equal positive degree at most λ + 4. -/
theorem rightLinearPrimitiveTimePencil (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l 1) :
    ∃ (g : ℕ) (N L : MvPolynomial (Fin 3) ℂ), 0 < g ∧ g ≤ l+4 ∧
      N.IsHomogeneous g ∧ L.IsHomogeneous g ∧ IsRelPrime N L ∧
      aeval (D.a ∘ I) L ≠ 0 ∧ aeval (D.a ∘ I) N = D.n * aeval (D.a ∘ I) L := by
  classical
  let U := planeSectionWeight P (D.θ ∘ I)
  let V := planeSectionWeight P (fun _ => 1)
  let e := aeval (R := ℂ) (D.a ∘ I)
  let : GCDMonoid (MvPolynomial (Fin 3) ℂ) := UniqueFactorizationMonoid.toGCDMonoid _
  let G := GCDMonoid.gcd U V
  obtain ⟨du,dv,live,ratio⟩ := planeBranchRawPencil D full I hp
  change U.IsHomogeneous (l+4) at du
  change V.IsHomogeneous (l+4) at dv
  change e V ≠ 0 at live
  change e U = D.n * e V at ratio
  obtain ⟨N,L,hn,hl',cop⟩ := extract_gcd U V
  change U = G*N at hn
  change V = G*L at hl'
  rw [hl',map_mul] at live ratio
  rw [hn,map_mul] at ratio
  have gn := left_ne_zero_of_mul live
  have ln := right_ne_zero_of_mul live
  have glive : G ≠ 0 := fun z => gn (by rw [z,map_zero])
  have llive : L ≠ 0 := fun z => ln (by rw [z,map_zero])
  have degg : G.IsHomogeneous G.totalDegree := (hl' ▸ dv).of_mul_left llive
  let g := l+4-G.totalDegree
  have degn : N.IsHomogeneous g := planeHomogeneousQuotient glive degg (hn ▸ du)
  have degl : L.IsHomogeneous g := planeHomogeneousQuotient glive degg (hl' ▸ dv)
  have val : e N = D.n*e L := mul_left_cancel₀ gn (by rw [ratio]; ring)
  refine ⟨g,N,L,?_,Nat.sub_le ..,degn,degl,gcd_isUnit_iff_isRelPrime.mp cop,ln,val⟩
  by_contra! zero
  have hzero : g=0 := by omega
  have constant {Q : MvPolynomial (Fin 3) ℂ} (h : Q.IsHomogeneous g) :
      e Q = algebraMap ℂ K (Q.coeff 0) := by
    have deg : Q.totalDegree=0 := Nat.eq_zero_of_le_zero (hzero ▸ h.totalDegree_le)
    exact (congrArg e (totalDegree_eq_zero_iff_eq_C.mp deg)).trans (aeval_C _ _)
  have t : D.n = algebraMap ℂ K (N.coeff 0 / L.coeff 0) := by
    rw [map_div₀,← constant degn,← constant degl]
    exact (eq_div_iff ln).mpr val.symm
  exact full.2.2.2 (t ▸ isAlgebraic_algebraMap _)

/-- On any retained triple the actual time function is a quotient of
coprime ternary forms of equal positive degree, at most λ + 4. -/
theorem planeBranchPrimitivePencil (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (unit : d 0 = 1) (I : Fin 3 ↪ Fin 5) :
    ∃ (l : ℕ) (P : BiPoly 3), 0 < l ∧ birationalSection D I P l 1 ∧
      ∃ (g : ℕ) (N L : MvPolynomial (Fin 3) ℂ), 0 < g ∧ g ≤ l+4 ∧
        N.IsHomogeneous g ∧ L.IsHomogeneous g ∧ IsRelPrime N L ∧
        aeval (D.a ∘ I) L ≠ 0 ∧ aeval (D.a ∘ I) N = D.n * aeval (D.a ∘ I) L := by
  obtain ⟨l,P,hl,hp⟩ := planeUnitIntersectionProjection D full mixed unit I
  exact ⟨l,P,hl,hp,rightLinearPrimitiveTimePencil D full I hp.1⟩

/-- In the unit-intersection case the two affine direction ratios of any triple
generate the entire branch function field. -/
theorem planeBranchDirectionField (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (unit : d 0 = 1) (I : Fin 3 ↪ Fin 5) :
    IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => D.a (I i.succ)/D.a (I 0))) = ⊤ := by
  obtain ⟨_,_,_,hp,g,N,L,_,_,dn,dl,_,live,ratio⟩ := planeBranchPrimitivePencil D full mixed unit I
  let x := D.a ∘ I
  let a (i : Fin 3) := x i / x 0
  let E := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => a i.succ))
  have xn i : x i ≠ 0 := (D.unitCoords _).1
  have am (i) : a i ∈ E := by
    refine Fin.cases ?_ (fun j => IntermediateField.subset_adjoin ℂ _ ⟨j,rfl⟩) i
    simp [a,xn]
  have vmem (f : MvPolynomial (Fin 3) ℂ) : aeval a f ∈ E := by
    let v (i) : E := ⟨a i,am i⟩
    have h := comp_aeval_apply v E.val f
    exact h ▸ (aeval v f).property
  have scale {f : MvPolynomial (Fin 3) ℂ} (df : f.IsHomogeneous g) :
      aeval a f = (x 0)⁻¹^g * aeval x f := by
    simpa only [Pi.smul_def,smul_eq_mul,a,div_eq_inv_mul] using df.aeval_smul_of_algebra x (x 0)⁻¹
  have nv : aeval a L ≠ 0 := by rw [scale dl]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (xn 0))) live
  have value : D.n = aeval a N / aeval a L := by
    apply (eq_div_iff nv).mpr
    rw [scale dn,scale dl,ratio]; ring
  have nmem : D.n ∈ E := value ▸ E.div_mem (vmem N) (vmem L)
  have ar (i j : Fin 3) : x i/x j ∈ E := by
    have eqn : a i/a j = x i/x j := by dsimp [a]; field_simp [xn]
    exact eqn ▸ E.div_mem (am i) (am j)
  let t (i : Fin 5) := D.n-algebraMap ℂ K (D.θ i)
  have tn (i) : t i ≠ 0 := fun z => full.2.2.2 (sub_eq_zero.mp z ▸ isAlgebraic_algebraMap _)
  have tm (i) : t i ∈ E := E.sub_mem nmem (E.algebraMap_mem _)
  apply top_unique
  rw [← hp.2]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
  · exact ar i j
  · have rel (i : Fin 3) : t 0*x i^2*D.b (I i) = t (I i) := D.incidence _
    have eqn : D.b (I i)/D.b (I j) = t (I i)/t (I j)*(x j/x i)^2 := by
      rw [← rel i,← rel j]
      field_simp [tn,xn,(D.unitCoords _).2]
    exact eqn ▸ E.mul_mem (E.div_mem (tm _) (tm _)) (E.toSubalgebra.pow_mem (ar j i) 2)

end
end SquareFreeQuintic
