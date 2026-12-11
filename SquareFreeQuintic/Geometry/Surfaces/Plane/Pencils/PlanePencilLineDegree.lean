/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneHighBaseSum
import Mathlib.Tactic

/-! Degree of the pencil restricted to one of the
five coordinate lines, immediately following. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k] [IsAlgClosed k]

/-- The four distinct crossings on a coordinate line each consume at least
v of the degree of L restricted to that line. This works with the actual
common power v, as well as with its cap at two. -/
theorem planePencilLineDegree {g v : ℕ} (N L : MvPolynomial (Fin 3) k)
    (a Q : Fin 5 → MvPolynomial (Fin 3) k) (θ : Fin 5 → k)
    (lDeg : L.IsHomogeneous g) (positive : 0<g) (proper : IsRelPrime N L)
    (distinct : Function.Injective θ) (lines : ∀ i, (a i).IsHomogeneous 1)
    (prime : ∀ i, Prime (a i)) (separate : Pairwise fun i j => ¬a i ∣ a j)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0)
    (root : ∀ t, a t^v*Q t=N-C (θ t)*L) : 4*v ≤ g := by
  classical
  by_cases nz : v=0
  · simp [nz]
  have copL : IsRelPrime (a 0) L := by
    apply (prime 0).irreducible.isRelPrime_iff_not_dvd.mpr
    intro divides
    have diff : a 0 ∣ N-C (θ 0)*L := root 0 ▸ (dvd_pow_self _ nz).trans (dvd_mul_right _ _)
    have dn : a 0 ∣ N := by
      convert dvd_add diff (dvd_mul_of_dvd_right divides (C (θ 0))) using 1; ring
    exact (prime 0).not_isUnit (proper dn divides)
  let F := fun _ : Option (Fin 4) => a 0
  let G := Option.elim' L (fun t : Fin 4 => a t.succ)
  let e := Option.elim' g (fun _ : Fin 4 => 1)
  have dg (t) : (G t).IsHomogeneous (e t) := by
    cases t with
    | none => exact lDeg
    | some t => exact lines t.succ
  have he (t) : 0<e t := by cases t <;> simp [e,positive]
  have rel (t) : IsRelPrime (F t) (G t) := by
    cases t with
    | none => exact copL
    | some t => exact (prime 0).irreducible.isRelPrime_iff_not_dvd.mpr (separate (Fin.succ_ne_zero t).symm)
  obtain ⟨a₀,b₀,pts,_,_,totals⟩ := planeCommonBezoutPoints (F := F) (d := fun _ => 1)
    (fun _ => lines 0) dg (fun _ => by decide) he (fun _ => (prime 0).ne_zero) rel
  let φ := planeBezoutChart a₀ b₀
  let A := φ ∘ a
  let cross (x : Fin 2 → k) (t : Fin 4) := planeAffinePointLength x (A 0) (A t.succ)
  let line (x : Fin 2 → k) := planeAffinePointLength x (A 0) (φ L)
  have bound (x : Fin 2 → k) : v • (∑ t,cross x t) ≤ line x := by
    by_cases hit : ∃ t, eval x (A 0)=0 ∧ eval x (A (Fin.succ t))=0
    · obtain ⟨t,h0,ht⟩ := hit
      obtain ⟨i,j,ij,others⟩ := planeChartLinePosition a a₀ b₀ position x
      have only (w : Fin 5) (zero : eval x (A w)=0) : w=i ∨ w=j := by
        by_contra! miss
        exact others w miss.1 miss.2 zero
      have neither (w : Fin 4) (ne : w≠t) : eval x (A w.succ) ≠ 0 := by
        intro zw
        have tw : w.succ≠t.succ := Fin.succ_injective _ |>.ne ne
        have t0 := Fin.succ_ne_zero t
        have w0 := Fin.succ_ne_zero w
        rcases only 0 h0 with hi|hi <;> rcases only t.succ ht with hj|hj <;>
          rcases only w.succ zw with hw|hw <;> simp_all
      have sum : (∑ w,cross x w) = cross x t := by
        apply sum_eq_single t
        · exact fun w _ ne => planeAffinePointLengthOff (fun z => neither w ne z.2)
        · simp
      rw [sum]
      have difference : A t.succ^v*φ (Q t.succ) = C (θ 0-θ t.succ)*φ L + A 0^v*φ (Q 0) := by
        have eqn (s) : A s^v*φ (Q s)=φ N-C (θ s)*φ L := by simpa [A] using congrArg φ (root s)
        rw [eqn,eqn,map_sub]; ring
      have cop := totals (some t)
      exact planeRootLineLengthLe x (A 0) (A t.succ) _ _ (φ L) _ v (Nat.pos_of_ne_zero nz)
        cop.1 cop.2.1 (sub_ne_zero.mpr (distinct.ne (Fin.succ_ne_zero t).symm)) difference
    · have zero (t) : cross x t=0 := planeAffinePointLengthOff (fun z => hit ⟨t,z⟩)
      simp [zero]
  have all := sum_le_sum (s := pts) (f := fun x => v • ∑ t,cross x t) (g := line) (fun x _ => bound x)
  have whole : (∑ x ∈ pts,line x)=(g : ℕ∞) := by
    simpa only [one_mul] using (show (∑ x ∈ pts,line x)=((1*g : ℕ) : ℕ∞) from (totals none).2.2.1.symm)
  have single (t : Fin 4) : (∑ x ∈ pts,cross x t)=1 := (totals (some t)).2.2.1.symm
  rw [← smul_sum,sum_comm (f := cross),whole] at all
  have cast : (4 : ℕ∞)*v ≤ g := by simpa [single,nsmul_eq_mul,mul_comm] using all
  exact_mod_cast cast

end
end SquareFreeQuintic
