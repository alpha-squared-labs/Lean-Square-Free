/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulMultiplicity
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryBranchIncidence
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySupportCycle
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeEuler
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import Mathlib.Tactic

/-! Identify the cubic parameter multiplicity with the Koszul Euler characteristic. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial IsLocalRing
open scoped Topology
noncomputable section

private theorem cubicLimit (L : ℕ → ℕ) (c : ℤ)
    (diff : ∀ᶠ n : ℕ in atTop, (L (n+3):ℤ)-3*L (n+2)+3*L (n+1)-L n=c) :
    Tendsto (fun n : ℕ => (L n:ℝ)/(n:ℝ)^3) atTop (𝓝 ((c:ℝ)/6)) := by
  obtain ⟨N,later⟩ := eventually_atTop.mp diff
  let d := (c:ℚ)/6
  let z (k : ℕ) : ℚ := L k-d*(k:ℚ)^3
  let a := (z (N+2)-2*z (N+1)+z N)/2
  let b := z (N+1)-z N-a*(2*N+1)
  let s := z N-a*(N:ℚ)^2-b*N
  let P := monomial 0 s + monomial 1 b + monomial 2 a + monomial 3 d
  have ev (t : ℚ) : P.eval t=s+b*t+a*t^2+d*t^3 := by simp [P,eval_monomial]
  let agrees (k : ℕ) := P.eval (k:ℚ)=(L k:ℚ)
  have seed : agrees N ∧ agrees (N+1) ∧ agrees (N+2) := by
    dsimp only [agrees]; simp only [ev,s,b,a,z]; push_cast; refine ⟨?_,?_,?_⟩ <;> ring
  have step (k : ℕ) (hk : N≤k) (h₀ : agrees k) (h₁ : agrees (k+1)) (h₂ : agrees (k+2)) : agrees (k+3) := by
    have eqn : (L (k+3):ℚ)-3*L (k+2)+3*L (k+1)-L k=c := by exact_mod_cast later k hk
    dsimp only [agrees] at *
    rw [←h₀,←h₁,←h₂] at eqn
    simp only [ev,d,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at eqn ⊢
    linarith only [eqn]
  have all (k : ℕ) : agrees (N+k) ∧ agrees (N+k+1) ∧ agrees (N+k+2) := by
    induction k with
    | zero => exact seed
    | succ k ih => exact ⟨ih.2.1,ih.2.2,step (N+k) (Nat.le_add_right _ _) ih.1 ih.2.1 ih.2.2⟩
  have deg : P.natDegree≤3 := by
    dsimp only [P]
    apply natDegree_add_le_of_degree_le _ (natDegree_monomial_le _)
    apply natDegree_add_le_of_degree_le _ ((natDegree_monomial_le a).trans (by decide : 2≤3))
    exact natDegree_add_le_of_degree_le ((natDegree_monomial_le s).trans (by decide : 0≤3))
      ((natDegree_monomial_le b).trans (by decide : 1≤3))
  have coeff : P.coeff 3=d := by simp [P,coeff_monomial]
  have limit := polynomial_coefficient_limit P 3 deg
  rw [coeff] at limit
  have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  have realLimit := cont.continuousAt.tendsto.comp limit
  rw [show (d:ℝ)=(c:ℝ)/6 by simp [d]] at realLimit
  apply realLimit.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have eqn : P.eval ((N+k:ℕ):ℚ)=(L (N+k):ℚ) := (all k).1
  simp only [Function.comp_apply,eqn,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]

/-- For any three parameters with finite power colengths the normalized
Hilbert–Samuel limit equals one sixth of the signed Koszul length. -/
theorem fibreBoundaryKoszulSamuelLimit {R : Type} [CommRing R] [IsNoetherianRing R]
    (φ : Module.Dual R (Fin 3 → R)) (finite : ∀ n : ℕ, Module.length R (R ⧸ (φ.range^n : Ideal R))≠⊤) :
    let H (i : ℕ) := ((fibreBoundaryKoszulHomologyLength φ i).toNat : ℤ)
    Tendsto (fun n : ℕ => ((Module.length R (R ⧸ (φ.range^n : Ideal R))).toNat : ℝ)/(n:ℝ)^3)
      atTop (𝓝 (((H 0-H 1+H 2-H 3 : ℤ):ℝ)/6)) :=
  cubicLimit _ _ (fibreBoundaryKoszulThirdDifference φ finite)

/-- The parameter weight used in the vertex and line charts determines the
alternating Koszul length even at a singular local base. -/
theorem fibreBoundaryParameterKoszulEuler {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (φ : Module.Dual R (Fin 3 → R)) (N : ℕ) (primary : maximalIdeal R≤Ideal.radical φ.range)
    (weight : fibreBoundaryParameterWeight φ.range 3 N) :
    let H (i : ℕ) := ((fibreBoundaryKoszulHomologyLength φ i).toNat : ℤ)
    H 0-H 1+H 2-H 3=N := by
  intro H
  have limit := fibreBoundaryKoszulSamuelLimit φ (fibreBoundaryParameterPowersFinite _ primary)
  have eqn := tendsto_nhds_unique limit weight
  change (((H 0-H 1+H 2-H 3 : ℤ):ℝ)/6)=(N:ℝ)/6 at eqn
  apply Int.cast_injective (α := ℝ)
  push_cast at eqn ⊢
  linarith only [eqn]

/-- Koszul Euler characteristic of the three actual rows in the localized
base quotient, before imposing those rows. -/
def fibreBoundaryLocalKoszulEuler {A : Type} [CommRing A] (I : Ideal A) (v : Fin 3 → A) (P : PrimeSpectrum A) : ℤ :=
  let S := Localization.AtPrime P.asIdeal
  let ρ := algebraMap A S
  let J := I.map ρ
  let T := S ⧸ J
  let φ := Fintype.linearCombination T (fun i => Ideal.Quotient.mk J (ρ (v i)))
  let H (i : ℕ) := ((fibreBoundaryKoszulHomologyLength φ i).toNat : ℤ)
  H 0-H 1+H 2-H 3

/-- At a minimal component the powers of the three-row ideal have finite
colength on the base. Their normalized limit computes the Euler characteristic
in precisely this local ring. -/
theorem fibreBoundaryLocalKoszulPowers {A : Type} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (v : Fin 3 → A) (P : PrimeSpectrum A) :
    let F := Ideal.span (Set.range v)
    P.asIdeal∈(I⊔F).minimalPrimes →
      (∀ n : ℕ,coneLocalQuotientLength (I⊔F^n) P≠⊤) ∧
      Tendsto (fun n : ℕ => ((coneLocalQuotientLength (I⊔F^n) P).toNat:ℝ)/(n:ℝ)^3) atTop
        (𝓝 ((fibreBoundaryLocalKoszulEuler I v P:ℝ)/6)) := by
  intro F minimal
  let S := Localization.AtPrime P.asIdeal
  let ρ := algebraMap A S
  let J := I.map ρ
  let G := F.map ρ
  let T := S ⧸ J
  let q := Ideal.Quotient.mk J
  let φ := Fintype.linearCombination T (fun i => q (ρ (v i)))
  have generators : φ.range=G.map q := by
    change (Fintype.linearCombination T _).range=((Ideal.span (Set.range v)).map ρ).map q
    rw [Fintype.range_linearCombination,Ideal.map_map,Ideal.map_span,←Set.range_comp]
    rfl
  have primary : maximalIdeal S≤(J⊔G).radical := by
    have eqn := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S P.asIdeal (I⊔F) minimal
    rw [Ideal.map_sup,IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal S] at eqn
    exact eqn.ge
  have lens (n : ℕ) : Module.length T (T ⧸ (φ.range^n : Ideal T))=coneLocalQuotientLength (I⊔F^n) P := by
    rw [generators,←Ideal.map_pow]
    change _=Module.length S (S ⧸ (I⊔F^n).map ρ)
    rw [Ideal.map_sup,Ideal.map_pow ρ F n]
    rw [←Module.length_eq_of_surjective (S := S) (R := T) (M := T ⧸ (G^n).map q) Ideal.Quotient.mk_surjective]
    exact (DoubleQuot.quotQuotEquivQuotSupₐ S J (G^n)).toLinearEquiv.length_eq
  have finite (n : ℕ) : coneLocalQuotientLength (I⊔F^n) P≠⊤ := by
    change Module.length S (S ⧸ (I⊔F^n).map ρ)≠⊤
    rw [Ideal.map_sup,Ideal.map_pow]
    change Module.length S (S ⧸ (J⊔G^n))≠⊤
    cases n with
    | zero => simp
    | succ k =>
      have eqn : (J⊔G^(k+1)).radical=(J⊔G).radical := by
        rw [Ideal.radical_sup,Ideal.radical_pow G (Nat.succ_ne_zero k),←Ideal.radical_sup]
      have fin := fibreBoundaryParameterPowersFinite (J⊔G^(k+1)) (eqn.symm ▸ primary) 1
      exact (congrArg (fun D : Ideal S => Module.length S (S ⧸ D)≠⊤) (pow_one (J⊔G^(k+1)))).mp fin
  refine ⟨finite,?_⟩
  have limit := fibreBoundaryKoszulSamuelLimit φ (fun n => (lens n).symm ▸ finite n)
  simpa only [lens,fibreBoundaryLocalKoszulEuler,φ,q,T,J,ρ,S] using limit

private theorem threeRowSpan (θ : Fin 5 → ℂ) (separate : θ 1≠θ 0) (d h : ℕ)
    (orientation : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    let f := fibreBoundaryConeRelation θ d h
    let v : Fin 3 → BiPoly 5 := ![f 2,f 3,f 4]
    fibreBoundaryIncidenceAt θ (fun i => (MvPolynomial.X (.inl i) : BiPoly 5)) (fun i => MvPolynomial.X (.inr i)) d =
      Ideal.span (Set.range v) := by
  intro f v
  have vals : Set.range v={f 2,f 3,f 4} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp [v]
    · rintro (rfl|rfl|rfl)
      exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
  rw [vals,Ideal.span_insert,Ideal.span_insert,←sup_assoc]
  exact fibreBoundaryConeRelationIdeal θ separate d h orientation

/-- On each contained coordinate component, the three rows in the original
order have finite local power colengths and the indicated Koszul multiplicity. -/
theorem fibreBoundaryCoordinateKoszulPowers {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (mem : S∈fibreBoundaryConeSupports x) :
    let I := fibreBoundaryProductCone x
    let f := fibreBoundaryConeRelation D.θ d h
    let v : Fin 3 → BiPoly 5 := ![f 2,f 3,f 4]
    let F := fibreBoundaryIncidenceAt D.θ (fun i => (MvPolynomial.X (.inl i) : BiPoly 5)) (fun i => MvPolynomial.X (.inr i)) d
    let P := fibreBoundarySupportPoint S
    (∀ n : ℕ,coneLocalQuotientLength (I⊔F^n) P≠⊤) ∧
      Tendsto (fun n : ℕ => ((coneLocalQuotientLength (I⊔F^n) P).toNat : ℝ)/(n:ℝ)^3) atTop
        (𝓝 ((fibreBoundaryLocalKoszulEuler I v P:ℝ)/6)) := by
  classical
  intro I f v F P
  obtain ⟨_,_,p,hp,q,hq,contains⟩ := Finset.mem_filter.mp mem
  have minimal := fibreBoundaryCoordinateConeMinimal D x d h e side surface S p q hp hq contains
  have rel : F=Ideal.span (Set.range v) := threeRowSpan D.θ (D.distinct.ne (by decide)) d h (side.imp And.right And.right)
  rw [rel]
  exact fibreBoundaryLocalKoszulPowers I v P (rel ▸ minimal)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Passing from a contained coordinate component of the cone to any affine
chart meeting it preserves each parameter-power colength and hence the Koszul
Euler characteristic, with all three dehomogenized equations in their original order. -/
theorem fibreBoundarySupportChartKoszul {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (hp : p∈S) (hq : q∉S) (contains : fibreBoundaryContainsAt x p {k : Fin 4 | p.succAbove k∉S}) :
    let δ := (coneAffineDehom p q idx).toRingHom
    let f := fibreBoundaryConeRelation D.θ d h
    let v : Fin 3 → BiPoly 5 := ![f 2,f 3,f 4]
    let I := fibreBoundaryProductCone x
    let B := (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map (MvPolynomial.rename (idx ∘ Sum.inl)).toRingHom
    let Q : PrimeSpectrum (MvPolynomial (Fin 8) ℂ) := ⟨fibreBoundaryCoordinateProductPrime S p q idx,MvPolynomial.span_X_image_isPrime _⟩
    let P := fibreBoundarySupportPoint S
    (∀ n : ℕ,coneLocalQuotientLength (I⊔(Ideal.span (Set.range v))^n) P =
      coneLocalQuotientLength (B⊔(Ideal.span (Set.range (δ ∘ v)))^n) Q) ∧
      fibreBoundaryLocalKoszulEuler I v P = fibreBoundaryLocalKoszulEuler B (δ ∘ v) Q := by
  intro δ f v I B Q P
  let F := Ideal.span (Set.range v)
  let G := Ideal.span (Set.range (δ ∘ v))
  let _ : Q.asIdeal.IsPrime := Q.isPrime
  have xp : x p≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords p).1; exact (D.unitCoords p).2
  have base : I.map δ=B := fibreBoundaryProductConeChart x p q idx xp
  have rows : F.map δ=G := by rw [Ideal.map_span,←Set.range_comp]
  have eqP : (⟨coneAffineClosure p q idx Q.asIdeal,coneAffineClosurePrime p q idx Q.asIdeal⟩ : PrimeSpectrum (BiPoly 5))=P :=
    PrimeSpectrum.ext (fibreBoundaryCoordinateConeChart S p q idx hp hq).2.2
  have first := (fibreBoundaryProductConePieces x).2.1
  have homogeneous : F.IsHomogeneous (coneDegreeSpace 5) := Ideal.homogeneous_span _ _ (by
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> exact ⟨_,relationDegree ..⟩)
  have powers (n : ℕ) : (F^n).IsHomogeneous (coneDegreeSpace 5) := by
    induction n with
    | zero => simp [Ideal.IsHomogeneous.top]
    | succ n ih => rw [pow_succ]; exact ih.mul homogeneous
  have lengths (n : ℕ) : coneLocalQuotientLength (I⊔F^n) P=coneLocalQuotientLength (B⊔G^n) Q := by
    have h := coneAffineQuotientLength p q idx Q (I⊔F^n) (first.sup (powers n))
    rw [eqP,Ideal.map_sup,Ideal.map_pow,base,rows] at h
    exact h
  refine ⟨lengths,?_⟩
  have orient := side.imp (fun s => And.intro s.1 s.2.1) (fun s => And.intro s.1 s.2.1)
  have rel := threeRowSpan D.θ (D.distinct.ne (by decide)) d h (side.imp And.right And.right)
  have cone := fibreBoundaryCoordinateConeMinimal D x d h e side surface S p q hp hq contains
  rw [rel] at cone
  have chart := ((fibreBoundaryCoordinateComponents D x d orient e surface p q idx).2 S hp hq contains).1
  rw [←fibreBoundaryIncidenceConeChart x p q idx xp D.θ d,rel] at chart
  change Q.asIdeal∈((I⊔F).map δ).minimalPrimes at chart
  rw [Ideal.map_sup,base,rows] at chart
  have left := (fibreBoundaryLocalKoszulPowers I v P cone).2
  have right := (fibreBoundaryLocalKoszulPowers B (δ ∘ v) Q chart).2
  have eqn := tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n => by rw [lengths n])) right
  apply Int.cast_injective (α := ℝ)
  linarith only [eqn]

end
end SquareFreeQuintic
