/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic

/-! A hyperplane cutting a family of projective lines over a function field.
The same constant coefficients must give a nonzero section at every place. -/

@[expose] public section
namespace SquareFreeQuintic
open TauCeti TauCeti.AlgebraicGeometry Finset Polynomial Filter
open scoped Topology Pointwise
noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

private theorem notMemSmaller (Δ : Divisor ℂ F) (P : Place ℂ F) {z : F}
    (nz : z ≠ 0) (tight : P.ord z = -Δ.coeff P) :
    z ∉ riemannRochSpace (Δ-WeilDivisor.ofPoint P) := by
  intro hz
  have h := (mem_riemannRochSpace_iff_neg_le_ord nz).mp hz P
  rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_ofPoint_self] at h
  omega

/-- A constant linear combination of the sections is primitive at every
place of the rank-two system. Further finitely many proper linear conditions
can be avoided by the same choice. The bilinear form is the row determinant. -/
theorem rulingRegularSection {V J : Type*} [AddCommGroup V] [Module ℂ V] [Finite J]
    (hF : IsFunctionField ℂ F) (Δ : Divisor ℂ F) (b : V →ₗ[ℂ] V →ₗ[ℂ] F)
    (alt : ∀ u, b u u = 0) (rankTwo : ∃ u v, b u v ≠ 0)
    (bound : ∀ u v, b u v ∈ riemannRochSpace Δ)
    (attain : ∀ P : Place ℂ F, ∃ u v, b u v ≠ 0 ∧ P.ord (b u v) = -Δ.coeff P)
    (extra : J → Submodule ℂ V) (proper : ∀ j, extra j ≠ ⊤) :
    ∃ w : V, (∀ j, w ∉ extra j) ∧
      ∀ P : Place ℂ F, ∃ v, b w v ≠ 0 ∧ P.ord (b w v) = -Δ.coeff P := by
  classical
  let bad (P : Place ℂ F) : Submodule ℂ V :=
    ⨅ v : V, (riemannRochSpace (Δ-WeilDivisor.ofPoint P)).comap (b.flip v)
  have bad_iff (P) (u : V) :
      u ∈ bad P ↔ ∀ v, b u v ∈ riemannRochSpace (Δ-WeilDivisor.ofPoint P) := Submodule.mem_iInf _
  have bad_proper (P) : bad P ≠ ⊤ := by
    obtain ⟨u,v,nz,ord⟩ := attain P
    exact fun top => notMemSmaller Δ P nz ord ((bad_iff P u).mp (top ▸ Submodule.mem_top) v)
  let exc (x : F) := Δ.support ∪ (Place.finite_setOf_ord_ne_zero hF x).toFinset
  have outside (x : F) (P : Place ℂ F) (out : P ∉ exc x) : P.ord x = 0 ∧ Δ.coeff P = 0 := by
    have ⟨d,o⟩ := not_or.mp (fun h => out (Finset.mem_union.mpr h))
    exact ⟨by simpa using o, Finsupp.notMem_support_iff.mp d⟩
  obtain ⟨u₀,v₀,nz₀⟩ := rankTwo
  let first : Option J → Submodule ℂ V
    | none => LinearMap.ker (b.flip v₀)
    | some j => extra j
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top first (fun i => by
    cases i with
    | none => exact fun h => nz₀ (show u₀ ∈ first none from h ▸ Submodule.mem_top)
    | some j => exact proper j)
  have un : b u v₀ ≠ 0 := hu none
  let S := exc (b u v₀)
  let second : Option S → Submodule ℂ V
    | none => LinearMap.ker (b u)
    | some P => bad P.val
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top second (fun i => by
    cases i with
    | none => exact fun h => un (show v₀ ∈ second none from h ▸ Submodule.mem_top)
    | some P => exact bad_proper P.val)
  have vn : b u v ≠ 0 := hv none
  have cover (P : Place ℂ F) : u ∉ bad P ∨ v ∉ bad P := by
    by_cases h : P ∈ S
    · exact Or.inr (hv (some ⟨P,h⟩))
    · obtain ⟨ord,zero⟩ := outside (b u v₀) P h
      exact Or.inl (fun m => notMemSmaller Δ P un (by omega) ((bad_iff P u).mp m v₀))
  let T := exc (b u v)
  let pencil : ℂ × ℂ →ₗ[ℂ] V :=
    (LinearMap.id.smulRight u).comp (LinearMap.fst ℂ ℂ ℂ) +
    (LinearMap.id.smulRight v).comp (LinearMap.snd ℂ ℂ ℂ)
  have atU : pencil (1,0) = u := by simp [pencil]
  have atV : pencil (0,1) = v := by simp [pencil]
  let avoid : Option (J ⊕ T) → Submodule ℂ (ℂ × ℂ)
    | none => LinearMap.ker (LinearMap.fst ℂ ℂ ℂ)
    | some (.inl j) => (extra j).comap pencil
    | some (.inr P) => (bad P.val).comap pencil
  obtain ⟨c,hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid (fun i => by
    intro h
    have all (a : ℂ × ℂ) : a ∈ avoid i := h ▸ Submodule.mem_top
    cases i with
    | none => exact one_ne_zero (show (1:ℂ) = 0 from all (1,0))
    | some i =>
      cases i with
      | inl j => exact hu (some j) (atU ▸ (show pencil (1,0) ∈ extra j from all (1,0)))
      | inr P =>
        rcases cover P with h|h
        · exact h (atU ▸ (show pencil (1,0) ∈ bad P from all (1,0)))
        · exact h (atV ▸ (show pencil (0,1) ∈ bad P from all (0,1))))
  refine ⟨pencil c, fun j => hc (some (.inl j)), fun P => ?_⟩
  by_cases hP : P ∈ T
  · have no : pencil c ∉ bad P := hc (some (.inr ⟨P,hP⟩))
    obtain ⟨w,hw⟩ := not_forall.mp (no ∘ (bad_iff P (pencil c)).mpr)
    exact ⟨w,fun h => hw (h ▸ Submodule.zero_mem _),
      Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint (bound _ _) hw⟩
  · obtain ⟨ord,zero⟩ := outside (b u v) P hP
    have non : c.1 ≠ 0 := hc none
    have mult : b (pencil c) v = algebraMap ℂ F c.1 * b u v := by simp [pencil,alt,Algebra.smul_def]
    rw [← map_ne_zero (algebraMap ℂ F)] at non
    refine ⟨v, mult ▸ mul_ne_zero non vn,?_⟩
    rw [mult,P.ord_mul non vn,P.ord_algebraMap,ord,zero]
    simp

/-- The alternating determinant of the two coefficients of ruling coordinates. -/
def rulingDet : F[X] →ₗ[ℂ] F[X] →ₗ[ℂ] F := by
  have scaling (c : ℂ) (p : F[X]) (i : ℕ) : (c • p).coeff i = c • p.coeff i := rfl
  apply LinearMap.mk₂ ℂ (fun p q : F[X] => p.coeff 1*q.coeff 0 - q.coeff 1*p.coeff 0)
  all_goals intros
  all_goals simp only [coeff_add,scaling]
  all_goals try simp only [Algebra.smul_def]
  all_goals ring

/-- A hyperplane meeting each ruling line in one point. It has nonzero
leading coefficient and is independent over F from every given row. -/
theorem rulingSectionMinors {ι : Type*} [Finite ι] (hF : IsFunctionField ℂ F)
    (f : ι → F[X]) (Δ : Divisor ℂ F) (slope : ∃ i, (f i).coeff 1 ≠ 0)
    (rank : ∀ i, ∃ j, rulingDet (f j) (f i) ≠ 0)
    (orders : ∀ P : Place ℂ F, IsLeast
      {z : ℤ | ∃ i j, rulingDet (f i) (f j) ≠ 0 ∧ P.ord (rulingDet (f i) (f j)) = z} (-Δ.coeff P)) :
    ∃ w ∈ Submodule.span ℂ (Set.range f), w.coeff 1 ≠ 0 ∧
      (∀ i, rulingDet w (f i) ≠ 0 ∧ rulingDet w (f i) ∈ riemannRochSpace Δ) ∧
      ∀ P : Place ℂ F, ∃ i, P.ord (rulingDet w (f i)) = -Δ.coeff P := by
  classical
  let W := Submodule.span ℂ (Set.range f)
  let lift (i) : W := ⟨f i,Submodule.subset_span ⟨i,rfl⟩⟩
  let B := (rulingDet (F := F)).compl₁₂ W.subtype W.subtype
  have extend (L : F[X] →ₗ[ℂ] F) (T : Submodule ℂ F) (all : ∀ i, L (f i) ∈ T)
      (x : W) : L x ∈ T :=
    (show W ≤ T.comap L from Submodule.span_le.mpr (Set.range_subset_iff.mpr all)) x.property
  have bound (u v : W) : B u v ∈ riemannRochSpace Δ := by
    apply extend (rulingDet.flip (v:F[X]))
    intro i
    apply extend (rulingDet (f i))
    intro j
    by_cases z : rulingDet (f i) (f j) = 0
    · rw [z]; exact Submodule.zero_mem _
    · exact (mem_riemannRochSpace_iff_neg_le_ord z).mpr fun P => (orders P).2 ⟨i,j,z,rfl⟩
  let extra : Option ι → Submodule ℂ W
    | none => LinearMap.ker (((lcoeff F 1).restrictScalars ℂ).comp W.subtype)
    | some i => LinearMap.ker (B.flip (lift i))
  obtain ⟨i,hi⟩ := slope
  obtain ⟨j,hj⟩ := rank i
  obtain ⟨w,hw,tight⟩ := rulingRegularSection hF Δ B (fun x => by
      exact sub_self ((x:F[X]).coeff 1 * (x:F[X]).coeff 0)) ⟨lift j,lift i,hj⟩ bound
    (fun P => by
      obtain ⟨p,q,nz,eqn⟩ := (orders P).1
      exact ⟨lift p,lift q,nz,eqn⟩) extra (fun s => by
      intro eqn
      have all (x : W) : x ∈ extra s := eqn ▸ Submodule.mem_top
      cases s with
      | none => exact hi (all (lift i))
      | some i => obtain ⟨j,hj⟩ := rank i; exact hj (all (lift j)))
  refine ⟨w,w.property,hw none,fun i => ⟨hw (some i),bound w (lift i)⟩,fun P => ?_⟩
  obtain ⟨v,nz,ord⟩ := tight P
  have h : ∃ i, rulingDet (w:F[X]) (f i) ∉ riemannRochSpace (Δ-WeilDivisor.ofPoint P) := by
    by_contra! all
    exact notMemSmaller Δ P nz ord (extend (rulingDet w.val) _ all v)
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint (bound w (lift i)) hi⟩

/-- For linear ruling rows the chosen hyperplane vanishes at x on the
generic fibre. Evaluation there is its row determinant divided by a single
nonzero leading coefficient. -/
theorem rulingRestrictionData {ι : Type*} [Finite ι] (hF : IsFunctionField ℂ F)
    (f : ι → F[X]) (small : ∀ i, (f i).natDegree ≤ 1) (Δ : Divisor ℂ F)
    (slope : ∃ i, (f i).coeff 1 ≠ 0) (rank : ∀ i, ∃ j, rulingDet (f j) (f i) ≠ 0)
    (orders : ∀ P : Place ℂ F, IsLeast
      {z : ℤ | ∃ i j, rulingDet (f i) (f j) ≠ 0 ∧ P.ord (rulingDet (f i) (f j)) = z} (-Δ.coeff P)) :
    ∃ w ∈ Submodule.span ℂ (Set.range f), ∃ x : F, w.coeff 1 ≠ 0 ∧ w.eval x = 0 ∧
      (∀ i, rulingDet w (f i) = w.coeff 1 * (f i).eval x) ∧
      (∀ i, rulingDet w (f i) ≠ 0 ∧ rulingDet w (f i) ∈ riemannRochSpace Δ) ∧
      ∀ P : Place ℂ F, ∃ i, P.ord (rulingDet w (f i)) = -Δ.coeff P := by
  obtain ⟨w,hw,lead,non,tight⟩ := rulingSectionMinors hF f Δ slope rank orders
  let x := -w.coeff 0 / w.coeff 1
  have inc : Submodule.span ℂ (Set.range f) ≤ (degreeLE F 1).restrictScalars ℂ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i => mem_degreeLE.mpr (degree_le_of_natDegree_le (small i))))
  have low : w.natDegree ≤ 1 := natDegree_le_of_degree_le (mem_degreeLE.mp (inc hw))
  have ev (p : F[X]) (hp : p.natDegree ≤ 1) : p.eval x = p.coeff 1 * x + p.coeff 0 := by
    simpa using congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hp)
  refine ⟨w,hw,x,lead,?_,?_,non,tight⟩
  · rw [ev w low]
    dsimp only [x]
    field_simp
    ring
  · intro i
    rw [ev _ (small i)]
    change w.coeff 1 * (f i).coeff 0 - (f i).coeff 1 * w.coeff 0 = _
    dsimp only [x]
    field_simp
    ring

end
end SquareFreeQuintic
