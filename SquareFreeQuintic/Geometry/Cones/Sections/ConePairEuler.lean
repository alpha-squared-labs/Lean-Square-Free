/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeSubquotientRay
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSubquotientCut
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeEuler
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import Mathlib.Tactic

/-! Local length expression for the two cuts after the first regular incidence equation. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Signed local coefficient for (g,f) on R/J. At a minimal prime of
J+(g,f) all four lengths are finite. -/
def conePairLocalEuler {R : Type*} [CommRing R] (J : Ideal R) (g f : R) (p : PrimeSpectrum R) : ℤ :=
  let M := J ⊔ Ideal.span {g}
  let N := M ⊔ Ideal.span {f}
  let C := J.colon {g}
  ((coneLocalQuotientLength N p).toNat : ℤ) -
    (coneLocalSubquotientLength M (M.colon {f}) p).toNat -
    (coneLocalSubquotientLength (J ⊔ Ideal.span {f}*C) C p).toNat +
    (coneLocalSubquotientLength J ((J.colon {f})⊓C) p).toNat

private theorem spanKillsColon {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    Ideal.span {x} * I.colon {x} ≤ I :=
  Ideal.span_singleton_mul_le_iff.mpr fun z hz => mul_comm z x ▸ Submodule.mem_colon_singleton.mp hz

private theorem pairSupport {R : Type*} [CommRing R] (J : Ideal R) (g f : R) :
    let M := J⊔Ideal.span {g}
    let N := M⊔Ideal.span {f}
    let C := J.colon {g}
    let T := J⊔Ideal.span {f}*C
    let E := (J.colon {f})⊓C
    M≤M.colon {f} ∧ N*(M.colon {f})≤M ∧ T≤C ∧ N*C≤T ∧ J≤E ∧ N*E≤J := by
  intro M N C T E
  have killed : M*C≤J := by
    rw [show M=J⊔Ideal.span {g} from rfl,Ideal.sup_mul]
    exact sup_le Ideal.mul_le_left (spanKillsColon J g)
  have distribute (L : Ideal R) : N*L=M*L ⊔ Ideal.span {f}*L := Ideal.sup_mul ..
  refine ⟨Ideal.le_colon,?_,sup_le Ideal.le_colon Ideal.mul_le_right,?_,le_inf Ideal.le_colon Ideal.le_colon,?_⟩
  · rw [distribute]; exact sup_le Ideal.mul_le_left (spanKillsColon M f)
  · rw [distribute]; exact sup_le (killed.trans le_sup_left) le_sup_right
  · rw [distribute]
    exact sup_le ((Ideal.mul_mono_right (show E≤C from inf_le_right)).trans killed)
      ((Ideal.mul_mono_right (show E≤J.colon {f} from inf_le_left)).trans (spanKillsColon J f))

/-- Finiteness before converting the local lengths defining the Euler coefficient to integers. -/
theorem conePairLocalLengthsFinite {h : ℕ} (J : Ideal (BiPoly h)) (hj : J.IsHomogeneous (coneDegreeSpace h))
    {g f : BiPoly h} {u : ℤ × ℤ} (hg : g∈coneDegreeSpace h u) (hf : f∈coneDegreeSpace h u)
    (p : PrimeSpectrum (BiPoly h)) :
    let M := J⊔Ideal.span {g}
    let N := M⊔Ideal.span {f}
    let C := J.colon {g}
    p.asIdeal∈N.minimalPrimes →
      coneLocalQuotientLength N p≠⊤ ∧ coneLocalSubquotientLength M (M.colon {f}) p≠⊤ ∧
      coneLocalSubquotientLength (J⊔Ideal.span {f}*C) C p≠⊤ ∧ coneLocalSubquotientLength J ((J.colon {f})⊓C) p≠⊤ := by
  classical
  intro M N C minimal
  have spanHom {z : BiPoly h} (hz : z∈coneDegreeSpace h u) : (Ideal.span {z}).IsHomogeneous (coneDegreeSpace h) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨u,hz⟩)
  have hm := hj.sup (spanHom hg)
  have hn := hm.sup (spanHom hf)
  have hc := colonHomogeneous hj hg
  obtain ⟨l₁,k₁,l₂,k₂,l₃,k₃⟩ := pairSupport J g f
  obtain ⟨L,_,_,count⟩ := coneMinimalPrimeFactors N hn
  exact ⟨by rw [count p minimal]; exact ENat.natCast_ne_top _,
    coneSubquotientFiniteAtMinimal _ _ _ l₁ hm (colonHomogeneous hm hf) k₁ p minimal,
    coneSubquotientFiniteAtMinimal _ _ _ l₂ (hj.sup ((spanHom hf).mul hc)) hc k₂ p minimal,
    coneSubquotientFiniteAtMinimal _ _ _ l₃ hj ((colonHomogeneous hj hf).inf hc) k₃ p minimal⟩

/-- After correction for both multiplication kernels the coefficient sum involves
only minimal primes of the final intersection. The input on each prime is its
ordinary unshifted Hilbert limit. -/
theorem conePairEulerCycle {h : ℕ} (J : Ideal (BiPoly h)) (hj : J.IsHomogeneous (coneDegreeSpace h))
    {g f : BiPoly h} {u : ℤ × ℤ} (hg : g∈coneDegreeSpace h u) (hf : f∈coneDegreeSpace h u)
    (A B : ℕ) (ha : 0<A) (hb : 0<B) (r : ℕ) (v : PrimeSpectrum (BiPoly h) → ℝ) :
    let M := J⊔Ideal.span {g}
    let N := M⊔Ideal.span {f}
    let d (n : ℕ) : ℤ × ℤ := ((n:ℤ)*A,(n:ℤ)*B)
    (∀ p ∈ coneMinimalComponents N, Tendsto (fun n => conePieceDimension p.asIdeal (d n)/(n:ℝ)^r) atTop (𝓝 (v p))) →
    Tendsto (fun n => (conePieceDimension N (d n)-coneAnnihilatorPiece M f (d n-u) -
      (coneAnnihilatorPiece J g (d n-u)-coneAnnihilatorPiece J g (d n-u-u)))/(n:ℝ)^r) atTop
      (𝓝 (∑ p ∈ coneMinimalComponents N, (conePairLocalEuler J g f p : ℝ)*v p)) := by
  intro M N d piece
  let C := J.colon {g}
  let T := J⊔Ideal.span {f}*C
  let E := (J.colon {f})⊓C
  have spanHom {z : BiPoly h} (hz : z∈coneDegreeSpace h u) : (Ideal.span {z}).IsHomogeneous (coneDegreeSpace h) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨u,hz⟩)
  have hm : M.IsHomogeneous (coneDegreeSpace h) := hj.sup (spanHom hg)
  have hn : N.IsHomogeneous (coneDegreeSpace h) := hm.sup (spanHom hf)
  have hc : C.IsHomogeneous (coneDegreeSpace h) := colonHomogeneous hj hg
  obtain ⟨l₁,k₁,l₂,k₂,l₃,k₃⟩ := pairSupport J g f
  have total := coneQuotientIntegralRayCycle N hn A B ha hb r v piece 0
  have one := coneSubquotientIntegralRayCycle M _ N l₁ hm (colonHomogeneous hm hf) hn k₁ A B ha hb r v piece u
  have two := coneSubquotientIntegralRayCycle T C N l₂ (hj.sup ((spanHom hf).mul hc)) hc hn k₂ A B ha hb r v piece u
  have three := coneSubquotientIntegralRayCycle J E N l₃ hj ((colonHomogeneous hj hf).inf hc) hn k₃ A B ha hb r v piece (u+u)
  have result := ((total.sub one).sub two).add three
  simp only [conePairLocalEuler,Int.cast_add,Int.cast_sub,Int.cast_natCast,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  apply result.congr
  intro n
  have cut := coneSubquotientCut J C hj hc hf (d n-u)
  simp only [coneAnnihilatorPieceDimension,sub_zero,←sub_sub,←sub_div,←add_div]
  apply congrArg (· / (n:ℝ)^r)
  change _ = conePieceDimension N (d n) - (conePieceDimension M (d n-u)-conePieceDimension (M.colon {f}) (d n-u)) -
    ((conePieceDimension J (d n-u)-conePieceDimension C (d n-u))-(conePieceDimension J (d n-u-u)-conePieceDimension C (d n-u-u)))
  linear_combination cut

end
end SquareFreeQuintic
