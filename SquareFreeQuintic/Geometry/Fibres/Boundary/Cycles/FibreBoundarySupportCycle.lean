/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeContributors
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCoordinateCone
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeContributors
import Mathlib.Tactic

/-! Separate the original branch and sum the other cubic terms once per contained support. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset OAI.QuarticPowerFree
open scoped Topology
noncomputable section

/-- The generic point of the global complementary coordinate product. -/
def fibreBoundarySupportPoint (S : Finset (Fin 5)) : PrimeSpectrum (BiPoly 5) :=
  ⟨fibreBoundaryCoordinateCone S,span_X_image_isPrime _⟩

private theorem supportPointInj : Function.Injective fibreBoundarySupportPoint :=
  fun _ _ eqn => fibreBoundaryCoordinateConeInjective (congrArg PrimeSpectrum.asIdeal eqn)

/-- Six times the cubic ray coefficient of a contained coordinate support
in terms of its cardinality, independent of the affine chart. -/
theorem fibreBoundarySupportRayDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (mem : S∈fibreBoundaryConeSupports x)
    (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    6*fibreBoundaryConeRayDegree A B (fibreBoundarySupportPoint S)=
      if S.card=1 then (B:ℝ)^3 else 3*(A:ℝ)*B^2 := by
  classical
  obtain ⟨_,_,p,hp,q,hq,contains⟩ := mem_filter.mp mem
  let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let Q := fibreBoundaryCoordinateProductPrime S p q idx
  let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
  let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
  have ⟨pr,high,sub⟩ := fibreBoundaryCoordinateProductOccurs x D.θ p q idx S hp hq contains d
  let _ : Q.IsPrime := pr
  have closure := (fibreBoundaryCoordinateConeChart S p q idx hp hq).2.2
  have live (i) : i∈S ↔ Y i∉Q := by
    have bridge := (closureVariables p q idx Q i).1
    rw [closure,variableMem] at bridge
    simpa only [deadCoordinates,Set.mem_ofPred_eq,Sum.elim_inl,not_not] using not_congr bridge
  have support : fibreBoundaryLiveSupport (aeval (genericPoint Q) ∘ Y)=S := by
    ext i
    simpa only [fibreBoundaryLiveSupport,mem_filter,mem_univ,true_and,Function.comp_apply,ne_eq,
      aeval_genericPoint_eq_zero_iff] using (live i).symm
  have boundary : ∃ i,Y i∈Q ∨ Z i∈Q := ⟨q,Or.inl (not_not.mp fun ne => hq ((live q).mpr ne))⟩
  have orient := side.imp (fun s => And.intro s.1 s.2.1) (fun s => And.intro s.1 s.2.1)
  have limit := fibreBoundaryConeStratumDegree D x d orient e surface p q idx Q sub high.ge boundary A B
  rw [support,closure] at limit
  have minP := fibreBoundaryCoordinateConeMinimal D x d h e side surface S p q hp hq contains
  have lim := (fibreBoundaryConeComponentLimits D x d h e side surface A B ha hb (fibreBoundarySupportPoint S)
    (by simpa [coneMinimalComponents,fibreBoundarySupportPoint] using minP)).const_mul 6
  have point : (fibreBoundarySupportPoint S).asIdeal=fibreBoundaryCoordinateCone S := rfl
  exact tendsto_nhds_unique (by simpa only [point,←mul_div_assoc] using lim) limit

/-- The whole signed cubic sum is the branch mixed degree plus the contributions
indexed by distinct contained base vertices and lines. The two real weights are
B³ and 3AB² in base-first order. -/
theorem fibreBoundarySupportCycle {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x z : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) (surface : projectedDegree x 2 e)
    (degrees : ℕ → ℕ) (mixed : MixedDegrees D 3 degrees) (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    let f := fibreBoundaryConeRelation D.θ d h
    let J := fibreBoundaryProductCone x⊔Ideal.span {f 2}
    let w (P : PrimeSpectrum (BiPoly 5)) := (conePairLocalEuler J (f 3) (f 4) P : ℝ)
    let N := fibreBoundaryProductCone x ⊔ fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    6*(∑ P∈coneMinimalComponents N,w P*fibreBoundaryConeRayDegree A B P) =
      (if d=2 then mixedVolume 3 degrees A B else mixedVolume 3 degrees B A) +
      ∑ S∈fibreBoundaryConeSupports x,w (fibreBoundarySupportPoint S)*(if S.card=1 then (B:ℝ)^3 else 3*(A:ℝ)*B^2) := by
  classical
  intro f J w N
  let P₀ : PrimeSpectrum (BiPoly 5) := ⟨RingHom.ker (coneScaleEval x z),RingHom.ker_isPrime _⟩
  let U := coneMinimalComponents N
  let H := fibreBoundaryConeSupports x
  let V := H.image fibreBoundarySupportPoint
  let term (P : PrimeSpectrum (BiPoly 5)) := w P*(6*fibreBoundaryConeRayDegree A B P)
  have orient := side.imp (fun s => And.intro s.1 s.2.2) (fun s => And.intro s.1 s.2.2)
  have coef : w P₀=1 := by
    change ((conePairLocalEuler J (f 3) (f 4) P₀ : ℤ):ℝ)=1
    rw [show conePairLocalEuler J (f 3) (f 4) P₀=1 from fibreBoundaryInteriorEuler D x z d h side dim]
    norm_num
  have min₀ : P₀∈U := by simpa [U,coneMinimalComponents,P₀] using (fibreBoundaryInteriorConeMultiplicity D x z d h side dim).1
  have units (i) : x i≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords i).1; exact (D.unitCoords i).2
  have neq : P₀∉V := by
    rintro mem
    obtain ⟨S,hs,eqn⟩ := mem_image.mp mem
    obtain ⟨_,_,_,_,q,hq,_⟩ := mem_filter.mp hs
    have belongs : X (.inl q)∈(fibreBoundarySupportPoint S).asIdeal := (variableMem S _).mpr hq
    rw [eqn] at belongs
    change coneScaleEval x z (X (.inl q))=0 at belongs
    simp [coneScaleEval,units q,MvPolynomial.X_ne_zero] at belongs
  have incl : insert P₀ V⊆U := by
    apply insert_subset min₀
    intro P mem
    obtain ⟨S,hs,rfl⟩ := mem_image.mp mem
    obtain ⟨_,_,p,hp,q,hq,contains⟩ := mem_filter.mp hs
    simpa [U,coneMinimalComponents,fibreBoundarySupportPoint] using
      fibreBoundaryCoordinateConeMinimal D x d h e orient surface S p q hp hq contains
  have sumEq := sum_subset (f := term) incl (by
    intro P hP out
    have none : fibreBoundaryConeRayDegree A B P=0 := by
      by_contra nonzero
      rcases fibreBoundaryConeContributors D x z d h e side dim surface A B ha hb P hP nonzero with orig|⟨S,hs,eqn⟩
      · have eqn : P=P₀ := PrimeSpectrum.ext orig
        exact out (eqn ▸ mem_insert_self _ _)
      · exact out (mem_insert_of_mem (mem_image.mpr ⟨S,hs,(PrimeSpectrum.ext eqn).symm⟩))
    simp [term,none])
  have swap (i j : ℕ) : biHilbert D.b D.a i j=biHilbert D.a D.b j i := by
    rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,mul_comm]
  have branch : Tendsto (fun n : ℕ => 6*conePieceDimension P₀.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3)
      atTop (𝓝 (if d=2 then mixedVolume 3 degrees A B else mixedVolume 3 degrees B A)) := by
    rcases side with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · simpa only [P₀,←Nat.cast_mul,coneScaleKernelDimension,ite_true,show (3:ℕ).factorial=6 from rfl,Nat.cast_ofNat,
        Nat.mul_comm A,Nat.mul_comm B] using mixed A B ha hb
    · simpa only [P₀,←Nat.cast_mul,coneScaleKernelDimension,ite_eq_right (by decide : (1:ℕ)≠2),swap,
        show (3:ℕ).factorial=6 from rfl,Nat.cast_ofNat,Nat.mul_comm A,Nat.mul_comm B] using mixed B A hb ha
  have branchVal : term P₀=(if d=2 then mixedVolume 3 degrees A B else mixedVolume 3 degrees B A) := by
    change w P₀*(6*fibreBoundaryConeRayDegree A B P₀)=_
    rw [coef,one_mul]
    exact tendsto_nhds_unique (by simpa only [←mul_div_assoc] using
      (fibreBoundaryConeComponentLimits D x d h e orient surface A B ha hb P₀ min₀).const_mul 6) branch
  calc
    _ = ∑ P∈U,term P := by rw [Finset.mul_sum]; exact sum_congr rfl fun P _ => by dsimp [term]; ring
    _ = ∑ P∈insert P₀ V,term P := sumEq.symm
    _ = _ := by
      rw [sum_insert neq,branchVal,show V=H.image fibreBoundarySupportPoint from rfl,sum_image (fun _ _ _ _ eqn => supportPointInj eqn)]
      exact congrArg (_+·) (sum_congr rfl fun S hs => congrArg (w _*·) (fibreBoundarySupportRayDegree D x d h e orient surface S hs A B ha hb))

end
end SquareFreeQuintic
