/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezout
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic

/-! Finiteness of the projective base loci and simultaneous choice of
an affine chart containing the entire proper plane intersection. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]

/-- A pair without a common homogeneous component remains relatively
prime in every standard affine chart. Degrees may drop in that chart. -/
theorem planeDehomogenizedRelPrime {n d e : ℕ} {F G : MvPolynomial (Fin (n+1)) k}
    (df : F.IsHomogeneous d) (dg : G.IsHomogeneous e)
    (proper : IsRelPrime F G) (i : Fin (n+1)) :
    IsRelPrime (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G) := by
  rintro q ⟨a,fa⟩ ⟨b,gb⟩
  obtain ⟨Q,hQ,restrictQ⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (p := q) le_rfl
  have liftFactor {m : ℕ} {H : MvPolynomial (Fin (n+1)) k} (deg : H.IsHomogeneous m)
      (u : MvPolynomial (Fin n) k) (rep : TauCeti.dehomogenize i H = q*u) : Q ∣ H := by
    by_cases hz : H = 0
    · simp [hz]
    have nz := TauCeti.dehomogenize_ne_zero_of_isHomogeneous i deg hz
    rw [rep,mul_ne_zero_iff] at nz
    have bound := (TauCeti.totalDegree_dehomogenize_le i H).trans deg.totalDegree_le
    rw [rep,totalDegree_mul_of_isDomain nz.1 nz.2] at bound
    obtain ⟨U,hU,restrictU⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (p := u)
      (by omega : u.totalDegree ≤ m-q.totalDegree)
    refine ⟨U,TauCeti.dehomogenize_injOn i m deg ?_ ?_⟩
    · change (Q*U).IsHomogeneous m
      simpa only [show q.totalDegree+(m-q.totalDegree) = m by omega] using hQ.mul hU
    · rw [map_mul,restrictQ,restrictU,rep]
  have unit := (proper (liftFactor df a fa) (liftFactor dg b gb)).map (TauCeti.dehomogenize i)
  rwa [restrictQ] at unit

private theorem finiteAffineZeros {f g : MvPolynomial (Fin 2) k} (hf : f ≠ 0) (proper : IsRelPrime f g) :
    Finite {x : Fin 2 → k // eval x f = 0 ∧ eval x g = 0} := by
  let I := Ideal.span ({f,g} : Set (MvPolynomial (Fin 2) k))
  let A := MvPolynomial (Fin 2) k ⧸ I
  let _ := (planeAffineBezoutBound hf proper).1
  let φ (x : {x : Fin 2 → k // eval x f = 0 ∧ eval x g = 0}) : A →ₐ[k] k :=
    Ideal.Quotient.liftₐ I (aeval x.val) (by
      change I ≤ RingHom.ker _
      apply Ideal.span_le.mpr
      rintro p (rfl|mem)
      · exact x.property.1
      · exact (Set.mem_singleton_iff.mp mem) ▸ x.property.2)
  apply Finite.of_injective φ
  intro x y eqn
  apply Subtype.ext; funext i
  have val := DFunLike.congr_fun eqn (Ideal.Quotient.mk I (X i))
  change aeval x.val (X i) = aeval y.val (X i) at val
  simpa using val

/-- Over an infinite field a proper homogeneous intersection in the
affine binary plane cannot contain a nonzero vector and its scalar line. -/
theorem planeBinaryCommonOrigin [Infinite k] {f g : MvPolynomial (Fin 2) k} {d e : ℕ}
    (df : f.IsHomogeneous d) (dg : g.IsHomogeneous e) (live : f ≠ 0) (proper : IsRelPrime f g)
    (x : Fin 2 → k) (fx : eval x f=0) (gx : eval x g=0) : x=0 := by
  by_contra ne
  let Z := {z : Fin 2 → k // eval z f=0 ∧ eval z g=0}
  let _ : Finite Z := finiteAffineZeros live proper
  let line (c : k) : Z := ⟨c • x,by simp only [df.eval_smul,dg.eval_smul,fx,gx,mul_zero,and_self]⟩
  exact not_injective_infinite_finite line (fun c t h =>
    smul_left_injective k ne (congrArg Subtype.val h))

/-- Coprime homogeneous equations have finitely many common projective
points, including points on the coordinate lines. -/
theorem planeProjectiveIntersectionFinite {d e : ℕ} {F G : MvPolynomial (Fin 3) k}
    (df : F.IsHomogeneous d) (dg : G.IsHomogeneous e) (hf : F ≠ 0) (proper : IsRelPrime F G) :
    Finite {p : Projectivization k (Fin 3 → k) // eval p.rep F = 0 ∧ eval p.rep G = 0} := by
  classical
  let Z (i : Fin 3) := {x : Fin 2 → k // eval x (TauCeti.dehomogenize i F) = 0 ∧
    eval x (TauCeti.dehomogenize i G) = 0}
  let _ (i : Fin 3) : Finite (Z i) := finiteAffineZeros
    (TauCeti.dehomogenize_ne_zero_of_isHomogeneous i df hf) (planeDehomogenizedRelPrime df dg proper i)
  let point (s : (i : Fin 3) × Z i) : Projectivization k (Fin 3 → k) :=
    Projectivization.mk k (s.1.insertNth 1 s.2.val) (by
      intro eqn
      have := congrFun eqn s.1
      simp at this)
  let points := Set.range point
  have cover : {p : Projectivization k (Fin 3 → k) | eval p.rep F = 0 ∧ eval p.rep G = 0} ⊆ points := by
    intro p hp
    obtain ⟨i,hi⟩ : ∃ i, p.rep i ≠ 0 := by
      by_contra! zero
      exact p.rep_ne_zero (funext zero)
    let x (j : Fin 2) := p.rep (i.succAbove j) / p.rep i
    let hx : Z i := ⟨x,by rw [TauCeti.eval_dehomogenize_div i df _ hi,hp.1,mul_zero],
      by rw [TauCeti.eval_dehomogenize_div i dg _ hi,hp.2,mul_zero]⟩
    refine ⟨⟨i,hx⟩,?_⟩
    rw [← Projectivization.mk_rep p]
    apply (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr
    exact ⟨(p.rep i)⁻¹,(Fin.insertNth_one_div_eq_inv_smul i p.rep hi).symm⟩
  exact ((Set.finite_range point).subset cover).to_subtype

/-- A single affine chart contains every common point of every pair
in a finite family, including the pencil and the residual section pair. -/
theorem planeIntersectionAvoidingLine [Infinite k] {ι : Type*} [Finite ι]
    {d e : ι → ℕ} {F G : ι → MvPolynomial (Fin 3) k}
    (df : ∀ i, (F i).IsHomogeneous (d i)) (dg : ∀ i, (G i).IsHomogeneous (e i))
    (hf : ∀ i, F i ≠ 0) (proper : ∀ i, IsRelPrime (F i) (G i)) :
    ∃ L : Module.Dual k (Fin 3 → k), L (Pi.single 0 1) ≠ 0 ∧
      ∀ i (v : Fin 3 → k), v ≠ 0 → eval v (F i) = 0 → eval v (G i) = 0 → L v ≠ 0 := by
  classical
  let Z (i : ι) := {p : Projectivization k (Fin 3 → k) // eval p.rep (F i) = 0 ∧ eval p.rep (G i) = 0}
  let _ (i : ι) : Finite (Z i) := planeProjectiveIntersectionFinite (df i) (dg i) (hf i) (proper i)
  let vectors : Option ((i : ι) × Z i) → Fin 3 → k :=
    Option.elim' (Pi.single 0 1) (fun p => p.2.val.rep)
  have live (z : Option ((i : ι) × Z i)) : vectors z ≠ 0 := by
    cases z with
    | none => simp [vectors]
    | some p => exact p.2.val.rep_ne_zero
  obtain ⟨L,avoids⟩ := Module.exists_dual_forall_apply_ne_zero (K := k) vectors live
  refine ⟨L,avoids none,?_⟩
  intro i v hv fz gz vanished
  let p := Projectivization.mk k v hv
  obtain ⟨c,rep⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv
  change (c : k) • v = p.rep at rep
  let z : Z i := ⟨p,by rw [← rep,(df i).eval_smul,fz,mul_zero],by rw [← rep,(dg i).eval_smul,gz,mul_zero]⟩
  apply avoids (some ⟨i,z⟩)
  change L p.rep = 0
  rw [← rep,map_smul,vanished,smul_zero]

end
end SquareFreeQuintic
