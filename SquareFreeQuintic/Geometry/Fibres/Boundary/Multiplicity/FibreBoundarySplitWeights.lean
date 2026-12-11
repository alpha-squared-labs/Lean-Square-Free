/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVertexSplit
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryLineSplit
import Mathlib.Tactic

/-! Parameter multiplicities of the three original equations at the labelled boundary primes. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
/-- Transport the full three-equation ideal from the polynomial chart using
its two projective coordinate blocks. -/
theorem fibreBoundarySplitIncidence {K T : Type} [Field K] [Algebra ℂ K] [CommRing T] [Algebra ℂ T]
    (x : Fin 5 → K) (θ : Fin 5 → ℂ) (p q : Fin 5) (s : Set (Fin 4))
    (contains : fibreBoundaryContainsAt x p s) (n d : ℕ) :
    let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal
    letI : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
    let R := Localization.AtPrime (fibreBoundaryOppositePrime L (Fin n))
    ∀ (F : MvPolynomial (Fin 4) L →ₐ[ℂ] T) (k : R →ₐ[ℂ] T) (y : Fin 5 → T),
      (∀ c : L,F (C c)=k (algebraMap L R c)) → F ∘ q.insertNth 1 X=y →
      (fibreBoundarySupportPolynomialIdeal x θ p q s contains d).map F.toRingHom=
        fibreBoundaryIncidenceAt θ (k ∘ fibreBoundaryBaseTuple x p s contains n) y d := by
  intro L R F k y coeff opp
  let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let v (i : Fin 4) := algebraMap (MvPolynomial (Fin 4) ℂ ⧸ I) L (Ideal.Quotient.mk I (X i))
  let u : Fin 5 → MvPolynomial (Fin 4) L := p.insertNth (1:MvPolynomial (Fin 4) L) (fun i => C (v i))
  have base : F ∘ u=k ∘ fibreBoundaryBaseTuple x p s contains n := by
    funext i
    cases i using Fin.succAboveCases p with
    | x => simp [u,fibreBoundaryBaseTuple]
    | p j => simpa only [Function.comp_apply,u,fibreBoundaryBaseTuple,Fin.insertNth_apply_succAbove] using coeff (v j)
  change (fibreBoundaryIncidenceAt θ u (q.insertNth 1 X) d).map F.toRingHom=_
  rw [fibreBoundaryIncidenceAtMap,base,opp]

set_option backward.isDefEq.respectTransparency.types false in
/-- A presentation of the labelled prime identifies its signed coefficient
with the multiplicity of the image ideal via equality of every power colength. -/
theorem fibreBoundaryPresentedWeight {K T : Type} [Field K] [Algebra ℂ K] [CommRing T] [Algebra ℂ T]
    (D : Branch K) (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (size : S.card=1 ∨ S.card=2)
    (p q : Fin 5) (hp : p∈S) (hq : q∉S) (s : Set (Fin 4)) (hs : s={i | p.succAbove i∉S})
    (contains : fibreBoundaryContainsAt x p s) (N : ℕ) :
    let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal
    letI : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s contains).asIdeal))
    ∀ (Q : PrimeSpectrum (MvPolynomial (Fin 4) L)) (F : MvPolynomial (Fin 4) L →ₐ[ℂ] T),
      Q.asIdeal=(maximalIdeal L).map C ⊔ Ideal.span (X '' {i | q.succAbove i∈S}) →
      fibreBoundaryPresentsStalk F.toRingHom Q →
      fibreBoundaryParameterWeight ((fibreBoundarySupportPolynomialIdeal x D.θ p q s contains d).map F.toRingHom) 3 N →
      fibreBoundarySignedWeight x D.θ d h S=(N:ℤ) := by
  subst s
  intro L Q F cen pres wt
  let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p _ contains).asIdeal))
  let G := fibreBoundarySupportPolynomialIdeal x D.θ p q _ contains d
  obtain ⟨P,hP,_,lim⟩ := fibreBoundarySupportPolynomialLimit D x d h e side surface S size p q finSumFinEquiv hp hq contains
  have ident : P=Q := PrimeSpectrum.ext (hP.trans cen.symm)
  subst P
  have lens (n : ℕ) : coneLocalQuotientLength (G^n) Q=Module.length T (T ⧸ (G.map F.toRingHom)^n) := by
    rw [fibreBoundaryPresentedLength F.toRingHom Q pres,Ideal.map_pow]
  have lim' := lim.congr' (Eventually.of_forall fun (n : ℕ) => congrArg (fun a : ℕ∞ => (a.toNat:ℝ)/(n:ℝ)^3) (lens n))
  have same : (fibreBoundarySignedWeight x D.θ d h S:ℝ)/6=(N:ℝ)/6 :=
    tendsto_nhds_unique lim' (by simpa only [fibreBoundaryParameterWeight,show (3:ℕ).factorial=6 by decide,Nat.cast_ofNat] using wt)
  exact_mod_cast (by linarith : (fibreBoundarySignedWeight x D.θ d h S:ℝ)=(N:ℝ))

set_option backward.isDefEq.respectTransparency.types false in
/-- For a vertex the signed coefficient equals its one-variable chart
multiplicity, with zero contribution when the vertex is absent. -/
theorem fibreBoundaryVertexSignedWeight {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (p : Fin 5) (N : ℕ) (wt : fibreBoundaryVertexComponentWeight x D.θ p d N) :
    fibreBoundarySignedWeight x D.θ d h {p}=(N:ℤ) := by
  classical
  let s : Set (Fin 4) := Set.univ
  have hs : s={i | p.succAbove i∉({p}:Finset (Fin 5))} := by ext i; simp [s,Fin.succAbove_ne]
  by_cases hit : fibreBoundaryContainsAt x p s
  · let v := (0:Fin 4)
    let q := p.succAbove v
    let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s hit).asIdeal
    let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s hit).asIdeal))
    let R := Localization.AtPrime (fibreBoundaryOppositePrime L (Fin 3))
    let U := fibreBoundarySupportLocalRing R
    let k := Algebra.algHom ℂ R U
    let coords := (Equiv.Set.univ (Fin 4)).symm
    let ι := fibreBoundaryOmittedEmbedding p coords
    let b := fibreBoundaryRatioTuple x p s hit v
    let y := Function.extend ι (k ∘ b) (fun _ => fibreBoundarySupportVariable R)
    obtain ⟨Q,F,cen,pres,base,opp⟩ := fibreBoundaryVertexSplit L p v
    apply fibreBoundaryPresentedWeight D x d h e side surface {p} (by simp) p q (by simp)
      (by simp [q]) s hs hit N Q F (by simpa only [Finset.mem_singleton] using cen) pres
    rw [fibreBoundarySplitIncidence x D.θ p q s hit 3 d F k y base opp]
    exact wt.1 hit v
  · have absent : ({p}:Finset (Fin 5))∉fibreBoundaryConeSupports x := by
      intro mem
      obtain ⟨_,r,hr,q,_,hc⟩ := (Finset.mem_filter.mp mem).2
      obtain rfl : r=p := Finset.mem_singleton.mp hr
      exact hit (hs.symm ▸ hc)
    simp [fibreBoundarySignedWeight,absent,wt.2 hit]

/-- A component that occurs in one chart is contained in the base at every
eligible base pivot. This also identifies absent lines in the weight comparison. -/
theorem fibreBoundarySupportContains {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (mem : S∈fibreBoundaryConeSupports x)
    (p : Fin 5) (hp : p∈S) : fibreBoundaryContainsAt x p {i | p.succAbove i∉S} := by
  classical
  obtain ⟨_,a,ha,q,hq,hit⟩ := (Finset.mem_filter.mp mem).2
  let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let J := fibreBoundaryCoordinateProductPrime S p q idx
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
  let j := rename (R := ℂ) (idx ∘ Sum.inl)
  let H : Ideal (MvPolynomial (Fin 4) ℂ) := Ideal.span (X '' {i | p.succAbove i∉S})
  have minP := fibreBoundaryCoordinateConeMinimal D x d h e side surface S a q ha hq hit
  have inside : fibreBoundaryProductCone x ≤ fibreBoundaryCoordinateCone S := le_sup_left.trans minP.le
  have xp : x p≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords p).1; exact (D.unitCoords p).2
  have ij : I.map j.toRingHom≤J := by
    have transported := Ideal.map_mono (f := (coneAffineDehom p q idx).toRingHom) inside
    rw [fibreBoundaryProductConeChart x p q idx xp,(fibreBoundaryCoordinateConeChart S p q idx hp hq).2.1] at transported
    exact transported
  let t (i : Fin 8) : MvPolynomial (Fin 4) ℂ := (idx.symm i).elim X (fun _ => 0)
  let f := aeval (R := ℂ) t
  have fj : f.comp j=AlgHom.id ℂ _ := by
    apply algHom_ext
    intro i
    simp [f,j,t]
  have kill : J≤H.comap f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change f (X i)∈H
    obtain ⟨i|i,rfl⟩ := idx.surjective i
    · have dead : p.succAbove i∉S := by simpa [fibreBoundaryLiveLabel] using hi
      simpa [f,t] using (Ideal.subset_span (s := X '' {u : Fin 4 | p.succAbove u∉S}) ⟨i,dead,rfl⟩ : (X i : MvPolynomial (Fin 4) ℂ)∈H)
    · simp [f,t]
  intro b hb
  have hb' : f (j b)∈H := kill (ij (Ideal.mem_map_of_mem _ hb))
  rwa [show f (j b)=b from DFunLike.congr_fun fj b] at hb'

set_option backward.isDefEq.respectTransparency.types false in
/-- For a line the signed coefficient equals the two-variable chart
multiplicity, including zero for a line absent from the base. -/
theorem fibreBoundaryLineSignedWeight {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (p r : Fin 5) (pr : p≠r) (N : ℕ)
    (wt : fibreBoundaryLineComponentWeight x D.θ p r d N) : fibreBoundarySignedWeight x D.θ d h {p,r}=(N:ℤ) := by
  classical
  let s := {i : Fin 4 | p.succAbove i≠r}
  have hs : s={i | p.succAbove i∉({p,r}:Finset (Fin 5))} := by ext i; simp [s,Fin.succAbove_ne]
  by_cases hit : fibreBoundaryContainsAt x p s
  · obtain ⟨coords,weight⟩ := wt.1
    let ι := fibreBoundaryOmittedEmbedding p coords
    have hp : p∉Set.range ι := fun ⟨j,hj⟩ => p.succAbove_ne _ hj
    have hr : r∉Set.range ι := fun ⟨j,hj⟩ => (coords j).property hj
    let v := (0:Fin 3)
    let q := ι v
    have hq : q∉({p,r}:Finset (Fin 5)) := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
        (show q≠p ∧ q≠r from ⟨fun h => hp ⟨v,h⟩,fun h => hr ⟨v,h⟩⟩)
    let L := Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s hit).asIdeal
    let _ : CommRing L := inferInstanceAs (CommRing (Localization.AtPrime (fibreBoundaryBaseStratumPoint x p s hit).asIdeal))
    let R := Localization.AtPrime (fibreBoundaryOppositePrime L (Fin 2))
    let U := fibreBoundarySupportLocalRing R
    let V := fibreBoundarySupportLocalRing U
    let k := Algebra.algHom ℂ R U
    let l := Algebra.algHom ℂ U V
    let b := fibreBoundaryRatioTuple x p s hit v
    let y := Function.extend ι ((l.comp k) ∘ b) (fun i => if i=p then l (fibreBoundarySupportVariable R) else fibreBoundarySupportVariable U)
    obtain ⟨Q,F,cen,pres,base,opp⟩ := fibreBoundaryLineSplit L p r pr ι hp hr v
    apply fibreBoundaryPresentedWeight D x d h e side surface {p,r} (Or.inr (Finset.card_pair pr)) p q (by simp)
      hq s hs hit N Q F (by simpa only [Finset.mem_insert,Finset.mem_singleton] using cen) pres
    rw [fibreBoundarySplitIncidence x D.θ p q s hit 2 d F (l.comp k) y base opp]
    exact weight hit v
  · have absent : ({p,r}:Finset (Fin 5))∉fibreBoundaryConeSupports x := fun mem =>
      hit (hs.symm ▸ fibreBoundarySupportContains D x d h e side surface {p,r} mem p (by simp))
    simp [fibreBoundarySignedWeight,absent,wt.2 hit]

/-- Both integral-ray, with all vertex and line coefficients
computed from their actual incidence ideals. -/
theorem fibreBoundarySurfaceRays {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (degrees : ℕ → ℕ) (mixed : MixedDegrees D 3 degrees) (dim : Algebra.trdeg ℂ K=3) (left : Bool) (e : ℕ)
    (surface : projectedDegree (if left then D.a else D.b) 2 e) :
    ∃ μ L : ℕ, μ≤e/2 ∧ 3*L≤5*e ∧ fibreBoundaryRayContribution D left μ L 1 ∧ fibreBoundaryRayContribution D left μ L 2 := by
  let x := if left then D.a else D.b
  let d : ℕ := if left then 2 else 1
  let h : ℕ := if left then 1 else 2
  have side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2) := by cases left <;> simp [x,d,h]
  exact fibreBoundaryRaysOfParameterComparison D degrees mixed dim left e surface
    (fibreBoundaryVertexSignedWeight D x d h e side surface)
    (fibreBoundaryLineSignedWeight D x d h e side surface)

/-- The volume lower bounds for every nonnegative real
slope on a three-dimensional branch. Each surface
assumption uses its own vertex and line multiplicities. -/
theorem fibreBoundarySurfaceVolumeBounds {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K=3) (mixed : MixedDegrees D 3 d) (t : ℝ) (ht : 0≤t) :
    (projectedDegree D.a 2 e → (e:ℝ)*(2*t^3+8*t^2+3*t) ≤ mixedVolume 3 d 1 t) ∧
    (projectedDegree D.b 2 e → (e:ℝ)*(1+16*t+24*t^2) ≤ mixedVolume 3 d 1 t) := by
  constructor
  · intro surface
    obtain ⟨μ,L,v,l,one,two⟩ := fibreBoundarySurfaceRays D d mixed dim true e surface
    exact (fibreBoundaryTwoRayBounds D e d dim mixed μ L v l t ht).1 surface one two
  · intro surface
    obtain ⟨μ,L,v,l,one,two⟩ := fibreBoundarySurfaceRays D d mixed dim false e surface
    exact (fibreBoundaryTwoRayBounds D e d dim mixed μ L v l t ht).2 surface one two

end
end SquareFreeQuintic
