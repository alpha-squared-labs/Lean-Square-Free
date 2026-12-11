/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorFibreRing
public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorSurface
public import SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertCount
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
public import SquareFreeQuintic.Geometry.Cones.Charts.ConeChartImage
public import SquareFreeQuintic.Arithmetic.Basic
public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearLaurentRows
public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearSurface
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbert
public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearSurfacePencil
public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearSurfaceOrders
public import SquareFreeQuintic.Geometry.Branches.CoordinateRank
public import SquareFreeQuintic.Geometry.Sections.SectionPlaces
public import SquareFreeQuintic.Geometry.Sections.SectionField
public import SquareFreeQuintic.Geometry.Sections.Quadratic.QuadraticSlices
public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceOrdering
public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceRamification
public import SquareFreeQuintic.Geometry.Sections.SectionRelations
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PairAlgebras
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Minor.Restrict

/-! Generic-point descriptions of the biprojective branches. Separate scaling
variables retain the two gradings when taking the ideal of a projected image. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial
open scoped BigOperators Topology PowerSeries
noncomputable section

/-- The coordinate matroid has rank k and is invariant under the five-cycle. -/
def CyclicRank (P : Finset (Fin 5) → Prop) (k : ℕ) : Prop :=
  (∃ s, P s ∧ s.card = k) ∧ (∀ s, P s → s.card ≤ k) ∧
    ∀ s, P (s.image fun i => i + 1) ↔ P s

/-- Translate the five conjugate indices by a power of their five-cycle. -/
def rotateFive (s : Finset (Fin 5)) (a : Fin 5) := s.image fun i => i+a

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Finite basis-exchange certificate for the two pentagon orbits. In the
second case every allowed exchange lands in the target orbit. -/
theorem fiveOrbitExchange : ∀ s t : Finset (Fin 5), s.card = t.card →
    (∃ a, rotateFive s a = t) ∨ ∃ a b : Fin 5, ∃ e ∈ rotateFive s a, e ∉ rotateFive s b ∧
      ∀ f ∈ rotateFive s b, f ∉ rotateFive s a →
        ∃ c, rotateFive (insert f ((rotateFive s a).erase e)) c = t := by decide

open Fin.NatCast in
/-- A hereditary independence system with augmentation and a five-cycle is
uniform on its bases. This applies to algebraic and linear independence. -/
theorem fiveIndependentBases {P : Finset (Fin 5) → Prop} {k : ℕ} (h : CyclicRank P k)
    (sub : ∀ {s t}, s ⊆ t → P t → P s)
    (augment : ∀ {s t}, P s → P t → s.card < t.card → ∃ f ∈ t, f ∉ s ∧ P (insert f s)) :
    ∀ t : Finset (Fin 5), t.card = k → P t := by
  have iterate (s : Finset (Fin 5)) (hs : P s) (n : ℕ) : P (rotateFive s n) := by
    induction n with
    | zero => simpa [rotateFive] using hs
    | succ n ih =>
      have step := (h.2.2 _).mpr ih
      simpa only [rotateFive, Finset.image_image, Function.comp_def, Nat.cast_succ, add_assoc] using step
  have rot (s : Finset (Fin 5)) (hs : P s) (a : Fin 5) : P (rotateFive s a) := by
    simpa using iterate s hs a.val
  have size (s : Finset (Fin 5)) (a : Fin 5) : (rotateFive s a).card = s.card :=
    Finset.card_image_of_injective _ (add_left_injective a)
  obtain ⟨s,hs,hk⟩ := h.1
  intro t ht
  rcases fiveOrbitExchange s t (hk.trans ht.symm) with ⟨a,rfl⟩ | ⟨a,b,e,hea,heb,hex⟩
  · exact rot s hs a
  · have herase := sub (Finset.erase_subset e (rotateFive s a)) (rot s hs a)
    have hlt : ((rotateFive s a).erase e).card < (rotateFive s b).card := by
      rw [size s b, ← size s a]
      exact Finset.card_erase_lt_of_mem hea
    obtain ⟨f,hfb,hfa,hEx⟩ := augment herase (rot s hs b) hlt
    have hnot : f ∉ rotateFive s a := fun hf => hfa (Finset.mem_erase.mpr ⟨fun h => heb (h ▸ hfb),hf⟩)
    obtain ⟨c,rfl⟩ := hex f hfb hnot
    exact rot _ hEx c

/-- The rank of the affine cone is one more than the projective dimension. -/
theorem fiveCoordinates {K : Type*} [CommRing K] [IsDomain K] [Algebra ℂ K] (x : Fin 5 → K) (k : ℕ)
    (h : CyclicRank (fun s => AlgebraicIndependent ℂ (fun i : s => x i)) k) :
    ∀ s : Finset (Fin 5), s.card = k → AlgebraicIndependent ℂ (fun i : s => x i) := by
  let M := (AlgebraicIndependent.matroid ℂ K).comap x
  have indep (s : Finset (Fin 5)) :
      M.Indep s ↔ AlgebraicIndependent ℂ (fun i : s => x i) := by
    rw [Matroid.comap_indep_iff,AlgebraicIndependent.matroid_indep_iff,Set.image_eq_range]
    constructor
    · rintro ⟨hr,hi⟩
      exact (algebraicIndependent_subtype_range (Set.injOn_iff_injective.mp hi)).mp hr
    · intro hi
      exact ⟨hi.to_subtype_range,Set.injOn_iff_injective.mpr hi.injective⟩
  apply fiveIndependentBases h
  · intro s t hst ht
    exact (indep s).mp (((indep t).mpr ht).subset hst)
  · intro s t hs ht hlt
    obtain ⟨e,he,he',hi⟩ := ((indep s).mpr hs).augment_finset ((indep t).mpr ht) hlt
    exact ⟨e,he,he',(indep _).mp (by simpa using hi)⟩

theorem fiveLinearCoordinates {V : Type*} [AddCommGroup V] [Module ℂ V] (x : Fin 5 → V) (k : ℕ)
    (h : CyclicRank (fun s => LinearIndependent ℂ (fun i : s => x i)) k) :
    ∀ s : Finset (Fin 5), s.card = k → LinearIndependent ℂ (fun i : s => x i) := by
  classical
  apply fiveIndependentBases h
  · intro s t hst ht
    exact (show LinearIndepOn ℂ x (t : Set (Fin 5)) from ht).mono hst
  · intro s t hs ht hlt
    let U := Submodule.span ℂ (x '' (s : Set (Fin 5)))
    have hdim (a : Finset (Fin 5)) (ha : LinearIndependent ℂ (fun i : a => x i)) :
        Module.finrank ℂ (Submodule.span ℂ (x '' (a : Set (Fin 5)))) = a.card := by
      rw [Set.image_eq_range]
      simpa using finrank_span_eq_card ha
    have : ∃ f ∈ t, x f ∉ U := by
      by_contra! hall
      have hspan : Submodule.span ℂ (x '' (t : Set (Fin 5))) ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        exact hall i hi
      have hfinite : Module.Finite ℂ U := Module.Finite.of_fg (Submodule.fg_span (s.finite_toSet.image x))
      have hle := Submodule.finrank_mono hspan
      rw [hdim t ht,show Module.finrank ℂ U = s.card from hdim s hs] at hle
      omega
    obtain ⟨f,hft,hf⟩ := this
    have hfs : f ∉ s := fun h => hf (Submodule.subset_span ⟨f,h,rfl⟩)
    refine ⟨f,hft,hfs,?_⟩
    change LinearIndepOn ℂ x ((insert f s : Finset (Fin 5)) : Set (Fin 5))
    rw [Finset.coe_insert]
    exact (linearIndepOn_insert hfs).mpr ⟨hs,hf⟩

/-- The special fibre at L₀ = 0 is defined by equality of the products. -/
def boundaryIdeal (h : ℕ) : Ideal (BiPoly h) :=
  Ideal.span {P | ∃ i j : Fin h, P = productCoordinate i - productCoordinate j}

/-- For three, four or five pairs, the equal-product ideal is prime by
the equal-parameter case of `OAI.QuarticPowerFree.pair_ideal_isPrime` at
power two. On the torus the common scalar is the second projective scale. -/
theorem boundaryIntegral (h : ℕ) (hh : h ∈ ([3, 4, 5] : List ℕ)) :
    (boundaryIdeal h).IsPrime ∧ ∀ a b : Fin h → ℂ, (∀ i, a i ≠ 0 ∧ b i ≠ 0) →
      ((∀ i j, a i ^ 2 * b i = a j ^ 2 * b j) ↔
       ∃ c : ℂ, c ≠ 0 ∧ ∀ i, b i = c / a i ^ 2) := by
  classical
  have hpos : 0 < h := by simp at hh; omega
  let o : Fin h := ⟨0,hpos⟩
  let q := fun _ : Fin h => (Polynomial.X : ℂ[X])
  let I := Ideal.span (Set.range (OAI.QuarticPowerFree.pairRelation 2 q))
  let inc := MvPolynomial.map (Polynomial.C : ℂ →+* ℂ[X]) (σ := Fin h ⊕ Fin h)
  let subst := MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (productCoordinate o))
    (MvPolynomial.X : Fin h ⊕ Fin h → BiPoly h)
  have leftInv : subst.comp inc = RingHom.id (BiPoly h) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [subst,inc]
    · intro i; simp [subst,inc]
  have hspan : boundaryIdeal h = I.comap inc := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,j,rfl⟩
      have mem (k : Fin h) : OAI.QuarticPowerFree.pairRelation 2 q k ∈ I :=
        Ideal.subset_span ⟨k,rfl⟩
      have he := I.sub_mem (mem i) (mem j)
      change inc (productCoordinate i - productCoordinate j) ∈ I
      simpa [OAI.QuarticPowerFree.pairRelation,productCoordinate,inc,q,sub_sub_sub_cancel_right] using he
    · have hsub : I ≤ (boundaryIdeal h).comap subst := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change subst (OAI.QuarticPowerFree.pairRelation 2 q i) ∈ boundaryIdeal h
        simpa [subst,OAI.QuarticPowerFree.pairRelation,q,productCoordinate,boundaryIdeal] using
          (Ideal.subset_span (show productCoordinate i - productCoordinate o ∈
              {P | ∃ i j : Fin h, P = productCoordinate i - productCoordinate j} from ⟨i,o,rfl⟩))
      intro P hP
      have hback : subst (inc P) ∈ boundaryIdeal h := hsub hP
      rwa [← RingHom.comp_apply, leftInv, RingHom.id_apply] at hback
  constructor
  · rw [hspan]
    exact (OAI.QuarticPowerFree.pair_ideal_isPrime 2 q (fun _ => Polynomial.X_ne_zero)).comap inc
  · intro a b hu
    constructor
    · intro he
      refine ⟨a o ^ 2 * b o, mul_ne_zero (pow_ne_zero _ (hu o).1) (hu o).2, fun i => ?_⟩
      rw [eq_div_iff (pow_ne_zero _ (hu i).1),mul_comm]
      exact he i o
    · rintro ⟨c,_,hc⟩ i j
      rw [hc i,hc j,mul_div_cancel₀ _ (pow_ne_zero _ (hu i).1),
        mul_div_cancel₀ _ (pow_ne_zero _ (hu j).1)]

/-- Once the products lie on their prescribed two-plane, imposing the
vanishing of one pivot difference imposes equality of all products. -/
theorem ambientBoundaryIdeal {h : ℕ} (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5)
    (o j : Fin h) (hne : θ (ι j) ≠ θ (ι o)) :
    ambientIdeal θ ι ⊔ Ideal.span {productCoordinate j - productCoordinate o} = boundaryIdeal h := by
  classical
  let t := θ ∘ ι
  let U := productCoordinate (h := h)
  let z := U j-U o
  let w := incidenceWeight t o j
  let F := incidenceRelation t o j
  let S := (Finset.univ.erase o).erase j
  let I := partialIncidenceIdeal t o j S
  have nz : t j - t o ≠ 0 := sub_ne_zero.mpr hne
  have ident (k : Fin h) : F k = (U k-U o)-MvPolynomial.C (w k)*z := by
    simp only [F,incidenceRelation,w,z,U,map_sub,map_one]; ring
  have inBoundary (i k : Fin h) : U i-U k ∈ boundaryIdeal h := Ideal.subset_span ⟨i,k,rfl⟩
  rw [ambientIdeal_pivots θ ι o j hne]
  change I ⊔ Ideal.span {z} = boundaryIdeal h
  apply le_antisymm
  · apply sup_le _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (inBoundary j o)))
    apply Ideal.span_le.mpr
    rintro _ ⟨k,_,rfl⟩
    rw [show incidenceRelation t o j k = _ from ident k]
    exact (boundaryIdeal h).sub_mem (inBoundary k o) ((boundaryIdeal h).mul_mem_left _ (inBoundary j o))
  · let J := I ⊔ Ideal.span {z}
    have zm : z ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)
    have diff (k : Fin h) : U k-U o ∈ J := by
      have rel : F k ∈ I := by
        by_cases ko : k = o
        · simp [ko,F,incidenceRelation,incidenceWeight]
        by_cases kj : k = j
        · simp [kj,F,incidenceRelation,incidenceWeight,nz]
        exact Ideal.subset_span ⟨k,by simp [S,ko,kj],rfl⟩
      have eqn : (U k-U o) = F k+MvPolynomial.C (w k)*z := by rw [ident]; abel
      rw [eqn]
      exact J.add_mem (Ideal.mem_sup_left rel) (J.mul_mem_left _ zm)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,k,rfl⟩
    have eqn : U i-U k = (U i-U o)-(U k-U o) := by abel
    exact eqn ▸ J.sub_mem (diff i) (diff k)

/-- The pivot difference, a nonzero constant multiple of L₀, is a prime
element of the ambient ring, including along the zero-product fibre. -/
theorem ambientBoundaryPrime {h : ℕ} (hh : h ∈ ([3,4,5] : List ℕ))
    (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5) (o j : Fin h) (hne : θ (ι j) ≠ θ (ι o)) :
    Prime (Ideal.Quotient.mk (ambientIdeal θ ι) (productCoordinate j-productCoordinate o)) := by
  let I := ambientIdeal θ ι
  let z := productCoordinate j-productCoordinate o
  let ev := MvPolynomial.eval (Sum.elim (fun _ : Fin h => (1:ℂ)) (θ ∘ ι))
  have inc : I ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c,_,ht,rfl⟩
    change ev _ = 0
    simpa [ev,productCoordinate] using ht
  have nz : Ideal.Quotient.mk I z ≠ 0 := by
    intro bad
    have contra : ev z = 0 := inc (Ideal.Quotient.eq_zero_iff_mem.mp bad)
    exact (sub_ne_zero.mpr hne) (by simpa [z,ev,productCoordinate] using contra)
  have : (I ⊔ Ideal.span {z}).IsPrime := ambientBoundaryIdeal θ ι o j hne ▸ (boundaryIntegral h hh).1
  have pq := Ideal.isPrime_map_quotientMk_of_isPrime (I := I) (p := I ⊔ Ideal.span {z}) le_sup_left
  apply (Ideal.span_singleton_prime nz).mp
  simpa only [Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_span,Set.image_singleton] using pq

open scoped Classical in
/-- Saturation for all inverted left coordinates and L₀ together. A
numerator representing a principal equation on this open set
descends after just the indicated prime factors have been cancelled. -/
theorem ambientSaturatedFactor {h : ℕ} (hh : h ∈ ([3,4,5] : List ℕ))
    (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5) (distinct : Function.Injective θ)
    (o j : Fin h) (ne : j ≠ o) :
    let I := ambientIdeal θ ι
    let q := Ideal.Quotient.mk I
    let T := insert (q (productCoordinate j-productCoordinate o))
      (Finset.univ.image (fun i : Fin h => q (MvPolynomial.X (.inl i))))
    let S := Submonoid.closure (T : Set (BiPoly h ⧸ I))
    ∀ F : BiPoly h ⧸ I, F ≠ 0 → ∃ e ∈ S, ∃ G, G ≠ 0 ∧ F = e*G ∧ (∀ x ∈ T, ¬ x ∣ G) ∧
      Ideal.comap (algebraMap _ (Localization S))
        ((Ideal.span {F}).map (algebraMap _ (Localization S))) = Ideal.span {G} := by
  classical
  intro I q T S F hn
  have hne := distinct.ne (ι.injective.ne ne)
  have : I.IsPrime := by
    rw [show I = _ from ambientIdeal_pivots θ ι o j hne]
    apply partialIncidencePrime <;> simp
  apply contractPrincipalAfterCancellation T _ F hn
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ambientBoundaryPrime hh θ ι o j hne
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases eqn : k = o
    · exact ambientLeftPrime θ ι distinct k j (eqn ▸ ne)
    · exact ambientLeftPrime θ ι distinct k o (Ne.symm eqn)

/-- Generic point of a geometrically integral branch defined over ℚ in conjugate coordinates.
The two projective representatives are normalized at index 0. -/
structure Branch (K : Type*) [Field K] [Algebra ℂ K] where
  f : IntPoly
  quintic : IrreducibleQuintic f
  θ : Fin 5 → ℂ
  distinct : Function.Injective θ
  roots : ∀ i, f.eval₂ (Int.castRingHom ℂ) (θ i) = 0
  a : Fin 5 → K
  b : Fin 5 → K
  n : K
  unitCoords : ∀ i, a i ≠ 0 ∧ b i ≠ 0
  normalized : a 0 = 1 ∧ b 0 = 1
  incidence : ∀ i, (n - algebraMap ℂ K (θ 0)) * a i ^ 2 * b i = n - algebraMap ℂ K (θ i)
  generated : IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b) = ⊤
  descent : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5), ∃ τ : K ≃+* K,
    (∀ z, τ (algebraMap ℂ K z) = algebraMap ℂ K (σ z)) ∧ τ n = n ∧
    ∀ i, σ (θ i) = θ (π i) ∧ τ (a i) = a (π i) / a (π 0) ∧ τ (b i) = b (π i) / b (π 0)

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Specialize TauCeti's prime-degree root cycle to the five distinct
complex roots. Descend that automorphism to the branch, fixing time and
renormalizing each of the two projective blocks at its moved pivot. -/
theorem branchFiveCycle {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)),
      (∀ i, π (ρ i) = ρ (i+1)) ∧
      (∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
      ∀ i, σ (D.θ i) = D.θ (π i) ∧ τ (D.a i) = D.a (π i)/D.a (π 0) ∧
        τ (D.b i) = D.b (π i)/D.b (π 0) := by
  classical
  let A := algebraicClosure ℚ ℂ
  let p := rationalPolynomial D.f
  have hir : Irreducible p := D.quintic.2
  have deg : p.natDegree = 5 := by
    rw [show p = D.f.map (Int.castRingHom ℚ) from rfl,
      natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),D.quintic.1]
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let : Fact ((p.map (algebraMap ℚ A)).Splits) := ⟨IsAlgClosed.splits _⟩
  obtain ⟨e,g,hg⟩ := TauCeti.exists_algEquiv_apply_rootSet_numbering_eq_numbering_finRotate
    A hir.separable hir deg (by decide)
  obtain ⟨σ,hσ⟩ := g.exists_algEquiv_apply_algebraMap (Ω := ℂ)
  have hθ (i : Fin 5) : aeval (D.θ i) p = 0 := by
    rw [aeval_def,show p = D.f.map (Int.castRingHom ℚ) from rfl,eval₂_map]
    exact D.roots i
  let r (i : Fin 5) : A := ⟨D.θ i,mem_algebraicClosure_iff.mpr ⟨p,hir.ne_zero,hθ i⟩⟩
  let roots (i : Fin 5) : p.rootSet A := ⟨r i,mem_rootSet.mpr ⟨hir.ne_zero,by
    apply (algebraMap A ℂ).injective
    rw [map_zero,← aeval_algebraMap_apply]
    exact hθ i⟩⟩
  have hi : Function.Injective (e ∘ roots) := e.injective.comp fun _ _ he =>
    D.distinct (congrArg (fun x : p.rootSet A => ((x.val : A) : ℂ)) he)
  let numbering := Equiv.ofBijective (e ∘ roots) ⟨hi,Finite.surjective_of_injective hi⟩
  let ρ := numbering.symm
  have row (i : Fin 5) : roots (ρ i) = e.symm i := by
    apply e.injective
    change numbering (numbering.symm i) = e (e.symm i)
    simp
  obtain ⟨π,τ,hc,hn,hπ⟩ := D.descent σ
  refine ⟨ρ,σ,τ,π,fun i => D.distinct ?_,hc,hn,hπ⟩
  rw [← (hπ (ρ i)).1]
  change σ (algebraMap A ℂ (roots (ρ i)).val) = algebraMap A ℂ (roots (ρ (i+1))).val
  rw [row,row,hσ,hg,finRotate_apply]

/-- Ideal of the image in the multihomogeneous coordinate ring. -/
def imageIdeal (D : Branch K) {h : ℕ} (ι : Fin h ↪ Fin 5) : Ideal (BiPoly h) :=
  RingHom.ker (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℂ K))
    (Sum.elim (fun i => MvPolynomial.C (D.a (ι i)) * MvPolynomial.X false)
              (fun i => MvPolynomial.C (D.b (ι i)) * MvPolynomial.X true)))

/-- Taking a fixed bidegree in the two-scale image ring recovers the
dimension of the monomials at the normalized generic point. -/
theorem branchConePieceDimension (D : Branch K) {h : ℕ} (ι : Fin h ↪ Fin 5) (a b : ℕ) :
    conePieceDimension (imageIdeal D ι) (a,b) = (biHilbert (D.a ∘ ι) (D.b ∘ ι) a b : ℝ) := by
  exact coneScaleKernelDimension (D.a ∘ ι) (D.b ∘ ι) a b

def sectionEquation (D : Branch K) {h : ℕ} (ι : Fin h ↪ Fin 5) (P : BiPoly h) (l s : ℕ) : Prop :=
  bidegree P l s ∧ P ∉ ambientIdeal D.θ ι ∧
  imageIdeal D ι = ambientIdeal D.θ ι ⊔ Ideal.span {P}

def pairedField (D : Branch K) {h : ℕ} (ι : Fin h ↪ Fin 5) : IntermediateField ℂ K :=
  IntermediateField.adjoin ℂ
    ({x | ∃ i j, x = D.a (ι i) / D.a (ι j)} ∪ {x | ∃ i j, x = D.b (ι i) / D.b (ι j)})

/-- Ratios within the chosen tuple make the degree-one test projectively invariant. -/
def birationalSection (D : Branch K) {h : ℕ} (ι : Fin h ↪ Fin 5) (P : BiPoly h) (l s : ℕ) : Prop :=
  sectionEquation D ι P l s ∧ pairedField D ι = ⊤

open Fin.NatCast in
/-- A power of the five-cycle carries any prescribed omitted root to any other. -/
theorem branchRootTransport (D : Branch K) (u w : Fin 5) :
    ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 5)) (τ : K ≃+* K), π u = w ∧
      (∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
      ∀ i, σ (D.θ i) = D.θ (π i) ∧ τ (D.a i) = D.a (π i)/D.a (π 0) ∧
        τ (D.b i) = D.b (π i)/D.b (π 0) := by
  obtain ⟨ρ,g,_,φ,hr,_,_,hθ⟩ := branchFiveCycle D
  have it (i : Fin 5) (m : ℕ) : (g^m) (D.θ (ρ i)) = D.θ (ρ (i+(m : Fin 5))) := by
    induction m with
    | zero => simp
    | succ n hn =>
      rw [pow_succ',AlgEquiv.mul_apply,hn,(hθ _).1,hr,Nat.cast_succ,add_assoc]
  let m := (ρ.symm w - ρ.symm u).val
  obtain ⟨π,τ,hc,hn,hπ⟩ := D.descent (g^m)
  refine ⟨_,π,τ,D.distinct ?_,hc,hn,hπ⟩
  rw [← (hπ u).1]
  simpa [m] using it (ρ.symm u) m

/-- A semilinear change of constants on the branch transports its generated
paired field, even though the coordinates are only defined up to rescaling. -/
theorem pairedFieldConjugateTop (D : Branch K) {h : ℕ} (ι : Fin h ↪ Fin 5)
    (π : Equiv.Perm (Fin 5)) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K)
    (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (ha : ∀ i, τ (D.a i) = D.a (π i)/D.a (π 0)) (hb : ∀ i, τ (D.b i) = D.b (π i)/D.b (π 0))
    (top : pairedField D ι = ⊤) : pairedField D (ι.trans π.toEmbedding) = ⊤ := by
  let E := pairedField D (ι.trans π.toEmbedding)
  let T : IntermediateField ℂ K := {
    E.toSubfield.comap τ.toRingHom with
    algebraMap_mem' := fun c => by change τ _ ∈ E; rw [hc]; exact E.algebraMap_mem _ }
  have ratios (x : Fin 5 → K) (hx : ∀ i, τ (x i) = x (π i) / x (π 0))
      (hn : x (π 0) ≠ 0) (i j : Fin h) :
      τ (x (ι i) / x (ι j)) = x (π (ι i)) / x (π (ι j)) := by rw [map_div₀,hx,hx,div_div_div_cancel_right₀ hn]
  have le : pairedField D ι ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro t (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
    · change τ _ ∈ E
      rw [ratios _ ha (D.unitCoords _).1]
      exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,j,rfl⟩)
    · change τ _ ∈ E
      rw [ratios _ hb (D.unitCoords _).2]
      exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,j,rfl⟩)
  apply top_unique
  intro t _
  obtain ⟨x,rfl⟩ := τ.surjective t
  exact le (top ▸ show x ∈ (⊤ : IntermediateField ℂ K) from trivial)

theorem branchImageIdealTransport (D : Branch K) {h : ℕ} (I : Fin h ↪ Fin 5) (π : Equiv.Perm (Fin 5))
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (η : Equiv.Perm (Fin h))
    (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (ha : ∀ i, τ (D.a i) = D.a (π i)/D.a (π 0)) (hb : ∀ i, τ (D.b i) = D.b (π i)/D.b (π 0)) :
    (imageIdeal D I).map (conjugateBiSection σ η).toRingHom =
      imageIdeal D (η.toEmbedding.trans (I.trans π.toEmbedding)) := by
  classical
  let J := η.toEmbedding.trans (I.trans π.toEmbedding)
  let g := conjugateBiSection σ η
  let inc : ℂ →+* MvPolynomial Bool K := MvPolynomial.C.comp (algebraMap ℂ K)
  let eval (L : Fin h ↪ Fin 5) := MvPolynomial.eval₂Hom inc
    (Sum.elim (fun i => MvPolynomial.C (D.a (L i))*MvPolynomial.X false)
              (fun i => MvPolynomial.C (D.b (L i))*MvPolynomial.X true))
  let scale (f : Bool → K) : MvPolynomial Bool K →+* MvPolynomial Bool K := MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (f i)*MvPolynomial.X i)
  let u (b : Bool) := if b then D.b (π 0) else D.a (π 0)
  have unit (b : Bool) : u b ≠ 0 := by cases b <;> simp [u,D.unitCoords]
  have left : (scale (fun i => (u i)⁻¹)).comp (scale u) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scale,MvPolynomial.eval₂Hom_C]
    · intro i
      simp only [scale,RingHom.comp_apply,RingHom.id_apply,MvPolynomial.eval₂Hom_X',map_mul,MvPolynomial.eval₂Hom_C]
      rw [← mul_assoc,← MvPolynomial.C_mul,mul_inv_cancel₀ (unit i),map_one,one_mul]
  let T := (scale u).comp (MvPolynomial.map τ.toRingHom (σ := Bool))
  have inj : Function.Injective T := by
    have e : Function.Injective (scale u) := Function.Injective.of_comp (f := scale (fun i => (u i)⁻¹))
      (show Function.Injective ((scale (fun i => (u i)⁻¹)).comp (scale u)) by rw [left]; exact Function.injective_id)
    exact e.comp (MvPolynomial.map_injective _ τ.injective)
  have eqn : T.comp (eval I) = (eval J).comp g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,T,scale,eval,inc,g,conjugateBiSection,hc]
    · intro i
      cases i with
      | inl i =>
        simp [MvPolynomial.eval₂Hom_X',MvPolynomial.map_X,T,scale,eval,inc,g,conjugateBiSection,J,ha,u,
          ← mul_assoc,← MvPolynomial.C_mul,D.unitCoords]
      | inr i =>
        simp [MvPolynomial.eval₂Hom_X',MvPolynomial.map_X,T,scale,eval,inc,g,conjugateBiSection,J,hb,u,
          ← mul_assoc,← MvPolynomial.C_mul,D.unitCoords]
  ext p
  obtain ⟨q,rfl⟩ := g.surjective p
  rw [Ideal.mem_map_iff_of_surjective g.toRingHom g.surjective]
  change (∃ u, u ∈ imageIdeal D I ∧ g u = g q) ↔ eval J (g q) = 0
  rw [← show T (eval I q) = eval J (g q) from DFunLike.congr_fun eqn q,(map_eq_zero_iff T inj)]
  exact ⟨fun ⟨p,hp,e⟩ => g.injective e ▸ hp,fun h => ⟨q,h,rfl⟩⟩

/-- Transport of the ambient incidence ideal, whose rows are the linear
relations annihilating both the constant vector and the root vector. -/
private theorem ambientTransport (D : Branch K) {h : ℕ} (I : Fin h ↪ Fin 5) (π : Equiv.Perm (Fin 5))
    (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin h)) (hr : ∀ i, σ (D.θ i) = D.θ (π i)) :
    (ambientIdeal D.θ I).map (conjugateBiSection σ η).toRingHom =
      ambientIdeal D.θ (η.toEmbedding.trans (I.trans π.toEmbedding)) := by
  let J := η.toEmbedding.trans (I.trans π.toEmbedding)
  let g := conjugateBiSection σ η
  let row (c : Fin h → ℂ) := ∑ i, MvPolynomial.C (c i)*productCoordinate i
  let re (c : Fin h → ℂ) (i : Fin h) := σ (c (η i))
  have sum (c : Fin h → ℂ) : ∑ i, re c i = σ (∑ i, c i) := by
    rw [map_sum]; exact Equiv.sum_comp η (fun i => σ (c i))
  have wt (c : Fin h → ℂ) : ∑ i, re c i*D.θ (J i) = σ (∑ i, c i*D.θ (I i)) := by
    simp only [map_sum,map_mul,hr]; exact Equiv.sum_comp η (fun i => σ (c i)*D.θ (π (I i)))
  have maprow (c : Fin h → ℂ) : g (row c) = row (re c) := by
    simp only [row,map_sum,map_mul]
    rw [← Equiv.sum_comp η (fun i => g (MvPolynomial.C (c i))*g (productCoordinate i))]
    apply Finset.sum_congr rfl
    intro i _
    simp [re,g,conjugateBiSection,productCoordinate]
  rw [ambientIdeal,Ideal.map_span,ambientIdeal]
  apply congrArg Ideal.span
  ext p
  change (∃ q ∈ {Q | ∃ c, ∑ i, c i = 0 ∧ ∑ i, c i*D.θ (I i) = 0 ∧ Q = row c}, g q = p) ↔
    ∃ c, ∑ i, c i = 0 ∧ ∑ i, c i*D.θ (J i) = 0 ∧ p = row c
  constructor
  · rintro ⟨q,⟨c,h,k,rfl⟩,rfl⟩
    exact ⟨re c,by rw [sum,h,map_zero],by rw [wt,k,map_zero],maprow c⟩
  · rintro ⟨d,h,k,rfl⟩
    let c i := σ.symm (d (η.symm i))
    have eqn : re c = d := by funext i; simp [c,re]
    exact ⟨row c,⟨c,(map_eq_zero_iff σ σ.injective).mp (by rw [← sum,eqn]; exact h),
      (map_eq_zero_iff σ σ.injective).mp (by rw [← wt,eqn]; exact k),rfl⟩,by rw [maprow,eqn]⟩

/-- The conjugate equation still generates the selected image ideal over its ambient
incidence ideal, at arbitrary finite projection degree. -/
theorem conjugateSectionEquation (D : Branch K) {h l s : ℕ} (I : Fin h ↪ Fin 5) (P : BiPoly h)
    (hp : sectionEquation D I P l s) (π : Equiv.Perm (Fin 5)) (η : Equiv.Perm (Fin h))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (roots : ∀ i, σ (D.θ i) = D.θ (π i))
    (ha : ∀ i, τ (D.a i) = D.a (π i)/D.a (π 0)) (hb : ∀ i, τ (D.b i) = D.b (π i)/D.b (π 0)) :
    sectionEquation D (η.toEmbedding.trans (I.trans π.toEmbedding)) (conjugateBiSection σ.toRingEquiv η P) l s := by
  let g := conjugateBiSection σ.toRingEquiv η
  have ambient := ambientTransport D I π σ.toRingEquiv η roots
  have im := branchImageIdealTransport D I π σ.toRingEquiv τ η hc ha hb
  refine ⟨conjugateBiSection_degree σ.toRingEquiv η P hp.1,?_,?_⟩
  · rw [← ambient,Ideal.mem_map_iff_of_surjective g.toRingHom g.surjective]
    exact fun ⟨p,hp',eqn⟩ => hp.2.1 (g.injective eqn ▸ hp')
  · rw [← im,hp.2.2,Ideal.map_sup,ambient,Ideal.map_span,Set.image_singleton]
    rfl

theorem conjugateBirationalSection (D : Branch K) {h l s : ℕ} (I : Fin h ↪ Fin 5) (P : BiPoly h)
    (hp : birationalSection D I P l s) (π : Equiv.Perm (Fin 5)) (η : Equiv.Perm (Fin h))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (roots : ∀ i, σ (D.θ i) = D.θ (π i))
    (ha : ∀ i, τ (D.a i) = D.a (π i)/D.a (π 0)) (hb : ∀ i, τ (D.b i) = D.b (π i)/D.b (π 0)) :
    birationalSection D (η.toEmbedding.trans (I.trans π.toEmbedding)) (conjugateBiSection σ.toRingEquiv η P) l s := by
  refine ⟨conjugateSectionEquation D I P hp.1 π η σ τ hc roots ha hb,?_⟩
  have ht := pairedFieldConjugateTop D I π σ τ hc ha hb hp.2
  apply top_unique
  rw [← ht]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
  · exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨η.symm i,η.symm j,by simp⟩)
  · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨η.symm i,η.symm j,by simp⟩)

/-- Replace precisely the added index (position one) in a birational
four-tuple. The shared three coordinates stay in their original positions.
The conjugating permutation and the reindexing are retained. -/
theorem complementaryPairedField (D : Branch K) (ι : Fin 4 ↪ Fin 5) (ℓ : Fin 5)
    (hℓ : ℓ ∉ Set.range ι) (htop : pairedField D ι = ⊤) :
    ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)) (η : Equiv.Perm (Fin 4)),
      (∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
      (∀ i, σ (D.θ i) = D.θ (π i) ∧ τ (D.a i) = D.a (π i)/D.a (π 0) ∧
        τ (D.b i) = D.b (π i)/D.b (π 0)) ∧
      π (ι (η 1)) = ℓ ∧ (∀ i ≠ 1, π (ι (η i)) = ι i) ∧
      pairedField D (η.toEmbedding.trans (ι.trans π.toEmbedding)) = ⊤ := by
  classical
  obtain ⟨σ,π,τ,hm,hc,hn,hπ⟩ := branchRootTransport D ℓ (ι 1)
  let J := ι.trans π.toEmbedding
  have rangeI : ∀ i, i ≠ ℓ → i ∈ Set.range ι := by
    let T := Finset.univ.map ι
    have nt : ℓ ∉ T := by simpa [T,Set.mem_range] using hℓ
    have all : insert ℓ T = Finset.univ := Finset.eq_univ_of_card _ (by simp [nt,T])
    intro i hi
    have mem : i ∈ insert ℓ T := all ▸ Finset.mem_univ i
    simpa [T,hi,Set.mem_range] using mem
  let new (i : Fin 4) := if i = 1 then ℓ else ι i
  have inj : Function.Injective new := by
    intro i j eqn
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp_all [new]
  have inJ (i : Fin 4) : ∃ j, J j = new i := by
    have nne : new i ≠ ι 1 := by
      by_cases he : i = 1
      · simpa only [new,ite_eq_left he] using (fun h => hℓ ⟨1,Eq.symm h⟩ : ℓ ≠ ι 1)
      · simp [new,he]
    have hpre : π.symm (new i) ≠ ℓ := fun h => nne (by rw [← hm,← h,π.apply_symm_apply])
    obtain ⟨j,hj⟩ := rangeI _ hpre
    exact ⟨j,by change π (ι j) = _; rw [hj,π.apply_symm_apply]⟩
  choose f hf using inJ
  have fi : Function.Injective f := fun i j e => inj ((hf i).symm.trans ((congrArg J e).trans (hf j)))
  let η := Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩
  have ht := pairedFieldConjugateTop D ι π σ τ hc (fun i => (hπ i).2.1) (fun i => (hπ i).2.2) htop
  refine ⟨σ,τ,π,η,hc,hn,hπ,?_,?_,?_⟩
  · change J (f 1) = ℓ
    simpa [new] using hf 1
  · intro i hi
    change J (f i) = ι i
    simpa [new,hi] using hf i
  apply top_unique
  rw [← ht]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
  · exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨η.symm i,η.symm j,by simp⟩)
  · exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨η.symm i,η.symm j,by simp⟩)

/-- Common projective scalars in the a and b blocks. -/
theorem bidegreeEvalScale {h l s : ℕ} (P : BiPoly h) (hP : bidegree P l s)
    (x y : Fin h → K) (u v : K) :
    MvPolynomial.aeval (Sum.elim (fun i => u*x i) (fun i => v*y i)) P =
      u^l*v^s*MvPolynomial.aeval (Sum.elim x y) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,(hP m hm).1,(hP m hm).2]
  ring

/-- A biform of second degree one evaluates linearly in its second block. -/
theorem sectionEvalPencil {h l : ℕ} (P : BiPoly h) (hP : bidegree P l 1) (x y w : Fin h → K) (t : K) :
    MvPolynomial.aeval (Sum.elim x (fun i => y i+t*w i)) P =
      MvPolynomial.aeval (Sum.elim x y) P + t*MvPolynomial.aeval (Sum.elim x w) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  let d : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m (.inr i))
  have hd : d.sum (fun _ n => n) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (hP m hm).2
  obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff d).mp hd
  have row (f : Fin h → K) : (∏ j, f j ^ m (.inr j)) = f i := by
    change ∏ j, f j ^ d j = _
    rw [hi]
    simp [Finsupp.single_apply]
  simp only [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,row]
  ring

/-- The generic point satisfies its chosen equation after evaluating the two
independent scalar variables of the affine cones at one. -/
theorem sectionAtGenericPoint (D : Branch K) {h l s : ℕ} (ι : Fin h ↪ Fin 5) (P : BiPoly h)
    (hp : sectionEquation D ι P l s) : MvPolynomial.aeval (Sum.elim (D.a ∘ ι) (D.b ∘ ι)) P = 0 := by
  have hm : P ∈ imageIdeal D ι := hp.2.2 ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton P))
  change MvPolynomial.eval₂Hom _ _ P = 0 at hm
  have ev := congrArg (MvPolynomial.eval (fun _ : Bool => (1:K))) hm
  rw [map_zero,MvPolynomial.map_eval₂Hom] at ev
  rw [MvPolynomial.aeval_eq_eval₂Hom]
  refine Eq.trans ?_ ev
  apply MvPolynomial.eval₂Hom_congr
  · exact RingHom.ext fun c => by simp
  · funext i
    cases i <;> simp [Function.comp_def]
  · rfl

/-- Transport of the section itself to the birational complementary projection.
In particular, a nonzero row at the new y-axis makes the all-one denominator
a unit at its origin. -/
theorem conjugateSectionRows (D : Branch K) (ι : Fin 4 ↪ Fin 5) (P : BiPoly 4)
    (hp : sectionEquation D ι P 4 1) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K)
    (π : Equiv.Perm (Fin 5)) (η : Equiv.Perm (Fin 4))
    (hc : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (ha : ∀ i, τ (D.a i) = D.a (π i)/D.a (π 0))
    (hb : ∀ i, τ (D.b i) = D.b (π i)/D.b (π 0))
    (rows : ∀ i : Fin 4, ∃ m ∈ P.support, m (.inr i) = 1 ∧ m (.inl i) = 0) :
    let J := η.toEmbedding.trans (ι.trans π.toEmbedding)
    ∃ H : BiPoly 4, bidegree H 4 1 ∧
      MvPolynomial.aeval (Sum.elim (D.a ∘ J) (D.b ∘ J)) H = 0 ∧
      ∀ (z : Fin 4 → ℂ) (s : ℂ), (∀ i, z i ≠ 0) → s ≠ 0 →
        (externalParameterPolynomial H z (fun _ => 1) s).coeff 0 ≠ 0 := by
  classical
  intro J
  let ψ := Equiv.sumCongr η.symm η.symm
  let H := MvPolynomial.rename ψ (MvPolynomial.map σ.toRingHom P)
  have support : H.support = P.support.image (Finsupp.mapDomain ψ) := by
    rw [show H = _ from rfl,MvPolynomial.support_rename_of_injective ψ.injective,
      MvPolynomial.support_map_of_injective P σ.injective]
  have idx (d : (Fin 4 ⊕ Fin 4) →₀ ℕ) (i : Fin 4 ⊕ Fin 4) :
      d.mapDomain ψ i = d (ψ.symm i) := by
    change d.mapDomain ψ.toEmbedding i = _
    rw [← Finsupp.embDomain_eq_mapDomain ψ.toEmbedding]
    simpa using Finsupp.embDomain_apply_self ψ.toEmbedding d (ψ.symm i)
  have hH : bidegree H 4 1 := by
    intro m hm
    rw [support] at hm
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
    simp only [idx]
    change (∑ i, d (.inl (η i))) = 4 ∧ (∑ i, d (.inr (η i))) = 1
    simpa only [Equiv.sum_comp η (fun i => d (.inl i)),Equiv.sum_comp η (fun i => d (.inr i))]
      using hp.1 d hd
  refine ⟨H,hH,?_,fun z s hz hs => complementaryDenominatorUnit H hH z hz s hs ?_⟩
  · let x := D.a ∘ J
    let y := D.b ∘ J
    let u := (D.a (π 0))⁻¹
    let v := (D.b (π 0))⁻¹
    have eqn := congrArg τ.toRingHom (sectionAtGenericPoint D ι P hp)
    rw [map_zero,MvPolynomial.map_aeval] at eqn
    have co : τ.toRingHom.comp (algebraMap ℂ K) = (algebraMap ℂ K).comp σ.toRingHom := RingHom.ext hc
    have changeVars : (Sum.elim (fun i => u*x i) (fun i => v*y i)) ∘ ψ =
        fun i => τ (Sum.elim (D.a ∘ ι) (D.b ∘ ι) i) := by
      funext i
      cases i with
      | inl i => simpa [u,x,J,ψ,div_eq_mul_inv,mul_comm] using (ha (ι i)).symm
      | inr i => simpa [v,y,J,ψ,div_eq_mul_inv,mul_comm] using (hb (ι i)).symm
    have zero : MvPolynomial.aeval (Sum.elim (fun i => u*x i) (fun i => v*y i)) H = 0 := by
      rw [MvPolynomial.aeval_eq_eval₂Hom,show H = _ from rfl,MvPolynomial.eval₂Hom_rename,
        MvPolynomial.eval₂Hom_map_hom,changeVars,← co]
      exact eqn
    rw [bidegreeEvalScale H hH] at zero
    exact (mul_eq_zero.mp zero).resolve_left
      (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (D.unitCoords _).1))
        (pow_ne_zero _ (inv_ne_zero (D.unitCoords _).2)))
  · obtain ⟨m,hm,hm₁,hm₀⟩ := rows (η 1)
    refine ⟨m.mapDomain ψ,support ▸ Finset.mem_image_of_mem _ hm,?_,?_⟩
    · rw [idx]; exact hm₁
    · rw [idx]; exact hm₀

/-- For a right-linear section vanishing at the branch point, evaluation
on the weights T−θ factors as T−n times evaluation on all-one weights. -/
theorem branchPencilValue (D : Branch K) {h l : ℕ} (ι : Fin h ↪ Fin 5) (P : BiPoly h)
    (hp : bidegree P l 1) (hzero : MvPolynomial.aeval (Sum.elim (D.a ∘ ι) (D.b ∘ ι)) P = 0) (T : ℂ) :
    let eval (w : Fin h → K) := MvPolynomial.aeval (Sum.elim (D.a ∘ ι)
      (fun i => w i/(D.a (ι i))^2)) P
    eval (fun i => algebraMap ℂ K (T-D.θ (ι i))) =
      (algebraMap ℂ K T-D.n)*eval (fun _ => 1) := by
  intro ev
  let d := D.n - algebraMap ℂ K (D.θ 0)
  let t := algebraMap ℂ K T - D.n
  have b (i : Fin h) : algebraMap ℂ K (T-D.θ (ι i))/(D.a (ι i))^2 =
      d*D.b (ι i) + t*((1:K)/(D.a (ι i))^2) := by
    rw [map_sub]
    field_simp [(D.unitCoords (ι i)).1]
    dsimp only [d,t]
    linear_combination -(D.incidence (ι i))
  unfold ev
  simp_rw [b]
  rw [sectionEvalPencil P hp]
  have r := bidegreeEvalScale P hp (D.a ∘ ι) (D.b ∘ ι) 1 d
  rw [hzero,mul_zero] at r
  simp only [one_mul,Function.comp_def] at r ⊢
  rw [r,zero_add]

/-- In either chart the quotient of the external equation by the all-one
equation represents θ−n wherever the denominator is nonzero. This
cross-multiplied identity works before the chart has been identified with
a rational function field. Position two is the projective reference. -/
theorem branchChartPencil (D : Branch K) {l : ℕ} (ι : Fin 4 ↪ Fin 5) (P : BiPoly 4)
    (hp : bidegree P l 1) (hzero : MvPolynomial.aeval (Sum.elim (D.a ∘ ι) (D.b ∘ ι)) P = 0)
    (z : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0)
    (s θ : ℂ) :
    let φ := algebraMap ℂ K
    let k := φ (z 2)/D.a (ι 2)
    let u (i : Fin 4) := k * D.a (ι i)/φ (z i)
    let v := eval₂RingHom (eval₂RingHom (eval₂RingHom φ (u 0)) (u 3)) (u 1)
    v (externalParameterPolynomial P z (fun i => θ-D.θ (ι i)) s l) =
      (φ θ - D.n) * v (externalParameterPolynomial P z (fun _ => 1) s l) := by
  intro φ k u v
  have nz (i : Fin 4) : φ (z i) ≠ 0 := (map_ne_zero φ).mpr (hz i)
  have kn : k ≠ 0 := div_ne_zero (nz 2) (D.unitCoords _).1
  have un (i : Fin 4) : u i ≠ 0 := div_ne_zero (mul_ne_zero kn (D.unitCoords _).1) (nz i)
  have u2 : u 2 = 1 := by simp [u,k,(D.unitCoords _).1,nz]
  have coords : (![u 0,u 1,1,u 3] : Fin 4 → K) = u := by
    funext i; fin_cases i <;> simp [u2]
  let atA (w : Fin 4 → K) := MvPolynomial.aeval (Sum.elim (D.a ∘ ι)
    (fun i => w i/(D.a (ι i))^2)) P
  let c := u 3^2*u 0^2*u 1^2*φ s*(k^l*(k^2)⁻¹)
  have eval (q : Fin 4 → ℂ) : v (externalParameterPolynomial P z q s l) = c*atA (φ ∘ q) := by
    change Polynomial.eval₂ _ _ _ = _
    rw [externalParameterPolynomial_eval₂ φ P hp z q hz s _ _ _ (un 0) (un 1) (un 3)]
    simp only [coords]
    have a (i : Fin 4) : φ (z i)*u i = k*D.a (ι i) := by
      dsimp only [u]; field_simp [nz i]
    have b (i : Fin 4) : φ (q i)/(φ (z i)*u i)^2 = (k^2)⁻¹*(φ (q i)/(D.a (ι i))^2) := by
      rw [a,mul_pow]; ring
    simp_rw [b,a]
    have scale := bidegreeEvalScale P hp (D.a ∘ ι) (fun i => φ (q i)/(D.a (ι i))^2) k (k^2)⁻¹
    change _ * MvPolynomial.aeval _ P = _
    simp only [Function.comp_def,pow_one] at scale
    rw [scale]
    dsimp only [c,atA,Function.comp_def]
    ring
  rw [eval,eval]
  have hpencil := branchPencilValue D ι P hp hzero θ
  change atA _ = (φ θ-D.n)*atA _ at hpencil
  rw [show φ ∘ (fun _ : Fin 4 => 1) = fun _ => 1 by funext i; exact map_one φ]
  rw [show atA (φ ∘ fun i => θ-D.θ (ι i)) = _ from hpencil]
  ring

def blockField (x : Fin 5 → K) := IntermediateField.adjoin ℂ (Set.range x)

/-- On either projected image, a new scaling variable restores
the affine cone after normalization at coordinate zero. -/
theorem branchCoordinates (D : Branch K) (x : Fin 5 → K) (hx : x = D.a ∨ x = D.b)
    (d : ℕ) (hd : Algebra.trdeg ℂ (blockField x) = d) :
    (∀ s : Finset (Fin 5), s.card = d+1 →
      AlgebraicIndependent ℂ (fun i : s => Polynomial.C (x i) * Polynomial.X)) ∧
    (∀ s : Finset (Fin 5), s.card = Module.finrank ℂ (Submodule.span ℂ (Set.range x)) →
      LinearIndependent ℂ (fun i : s => x i)) := by
  classical
  obtain ⟨ρ,σ,τ,π,hr,hc,_,hπ⟩ := branchFiveCycle D
  have hp (i : Fin 5) : τ (x i) = x (π i) / x (π 0) := by
    rcases hx with rfl | rfl
    · exact (hπ i).2.1
    · exact (hπ i).2.2
  have xo : x 0 = 1 := hx.elim (fun h => h ▸ D.normalized.1) (fun h => h ▸ D.normalized.2)
  have nz : x (π 0) ≠ 0 := hx.elim (fun h => h ▸ (D.unitCoords _).1) (fun h => h ▸ (D.unitCoords _).2)
  let r := x ∘ ρ
  have range : Set.range r = Set.range x := EquivLike.range_comp x ρ
  let l := Module.finrank ℂ (Submodule.span ℂ (Set.range x))
  have deg : Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range r)) = d := range ▸ hd
  obtain ⟨abase,acap⟩ := normalizedConeRank r (ρ.symm 0) (by simpa [r] using xo) d deg
  obtain ⟨lbase,lcap⟩ := finiteLinearCoordinateRank (F := ℂ) r
  rw [range] at lbase lcap
  let step : Fin 5 ↪ Fin 5 := ⟨fun i => i+1,add_left_injective 1⟩
  have shift (s : Finset (Fin 5)) :
      (AlgebraicIndependent ℂ (fun i : s.map step => C (r i)*X) ↔
        AlgebraicIndependent ℂ (fun i : s => C (r i)*X)) ∧
      (LinearIndependent ℂ (fun i : s.map step => r i) ↔ LinearIndependent ℂ (fun i : s => r i)) := by
    let e := Finset.equivMap step s
    have h := projectiveCoordinateTransport (fun i : s => r i) (fun i => r (step i)) σ.toRingEquiv τ hc
      (x (π 0)) nz (fun i => by change τ (x (ρ i)) = x (ρ (i.val+1))/x (π 0); rw [hp,hr])
    exact ⟨(algebraicIndependent_equiv e).symm.trans h.1.symm,
      (linearIndependent_equiv e).symm.trans h.2.symm⟩
  have arank : CyclicRank (fun s => AlgebraicIndependent ℂ (fun i : s => C (r i)*X)) (d+1) :=
    ⟨abase,acap,fun s => Finset.map_eq_image step s ▸ (shift s).1⟩
  have linear := fiveLinearCoordinates r l ⟨lbase,lcap,fun s => Finset.map_eq_image step s ▸ (shift s).2⟩
  constructor
  · intro s hs
    let e := Finset.equivMap ρ.symm.toEmbedding s
    have h := fiveCoordinates (fun i => C (r i)*X) (d+1) arank (s.map ρ.symm.toEmbedding) (by simpa using hs)
    have he (i : s) : r (e i) = x i := by change x (ρ (ρ.symm i)) = _; rw [ρ.apply_symm_apply]
    simpa only [Function.comp_def,he] using h.comp e e.injective
  · intro s hs
    let e := Finset.equivMap ρ.symm.toEmbedding s
    have h := linear (s.map ρ.symm.toEmbedding) (by simpa [l] using hs)
    have he (i : s) : r (e i) = x i := by change x (ρ (ρ.symm i)) = _; rw [ρ.apply_symm_apply]
    simpa only [Function.comp_def,he] using h.comp e e.injective

open Fin.NatCast in
/-- A single retained direction is transcendental over ℂ(n). One algebraic
ratio would propagate along the five-cycle to all coordinates. -/
theorem branchRatioTranscendental (D : Branch K) (hn : Transcendental ℂ D.n)
    (hdim : 2 ≤ Algebra.trdeg ℂ K) (i j : Fin 5) (hne : i ≠ j) :
    Transcendental (IntermediateField.adjoin ℂ {D.n}) (D.a i / D.a j) := by
  classical
  let E := IntermediateField.adjoin ℂ {D.n}
  let T := algebraicClosure E K
  have nm : D.n ∈ E := IntermediateField.subset_adjoin ℂ _ rfl
  obtain ⟨ρ,σ,τ,π,hπ,hc,fixN,hact⟩ := branchFiveCycle D
  let U : IntermediateField ℂ K := { E.toSubfield.comap τ.toRingHom with
    algebraMap_mem' := fun c => by change τ _ ∈ E; rw [hc]; exact E.algebraMap_mem _ }
  have stable : E ≤ U := IntermediateField.adjoin_simple_le_iff.mpr (show τ D.n ∈ E from by rwa [fixN])
  let τE : E →+* E := (τ.toRingHom.comp E.subtype).codRestrict E.toSubring (fun v => stable v.property)
  have step (a : K) (ha : a ∈ T) : τ a ∈ T := by
    have h := mem_algebraicClosure_iff.mp ha
    exact mem_algebraicClosure_iff.mpr (h.ringHom_of_comp_eq τE τ.toRingHom τE.injective rfl)
  let a (v : Fin 5) := D.a (ρ v)
  have nz (v : Fin 5) : a v ≠ 0 := (D.unitCoords _).1
  have rotate (u v : Fin 5) (g : a u/a v ∈ T) : a (u+1)/a (v+1) ∈ T := by
    have h := step _ g
    simp only [map_div₀,a,(hact _).2.1,hπ,div_div_div_cancel_right₀ (D.unitCoords _).1] at h
    exact h
  have translate (u v : Fin 5) (g : a u/a v ∈ T) (l : ℕ) : a (u+(l:Fin 5))/a (v+(l:Fin 5)) ∈ T := by
    induction l with
    | zero => simpa using g
    | succ n ih => simpa only [Nat.cast_succ,← add_assoc] using rotate _ _ ih
  intro alg
  let u := ρ.symm i
  let v := ρ.symm j
  let d := u-v
  have dn : d ≠ 0 := sub_ne_zero.mpr (fun eqn => hne (ρ.symm.injective eqn))
  have orig : a u/a v ∈ T := by
    apply mem_algebraicClosure_iff.mpr
    simpa only [a,u,v,Equiv.apply_symm_apply] using alg
  have edges (s : Fin 5) : a (s+d)/a s ∈ T := by
    have h := translate u v orig (s-v).val
    have e1 : u+((s-v).val:Fin 5) = s+d := by simp [d]; abel
    have e2 : v+((s-v).val:Fin 5) = s := by simp
    simpa only [e1,e2] using h
  have path (s : Fin 5) (n : ℕ) : a (s+(n:Fin 5)*d)/a s ∈ T := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero,div_self (nz s)] using T.one_mem
    | succ n ih =>
      have h := T.mul_mem (edges (s+(n:Fin 5)*d)) ih
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      simpa only [div_mul_div_cancel₀ (nz _)] using h
  have connected : ∀ (d i j : Fin 5), d ≠ 0 → ∃ n : Fin 5, j+n*d = i := by decide
  have am (k : Fin 5) : D.a k ∈ T := by
    obtain ⟨n,eqn⟩ := connected d (ρ.symm k) (ρ.symm 0) dn
    have h := path (ρ.symm 0) n.val
    simpa [eqn,a,D.normalized.1] using h
  have incl (b : E) : (b : K) ∈ T := T.algebraMap_mem b
  have cm (c : ℂ) : algebraMap ℂ K c ∈ T := incl ⟨_,E.algebraMap_mem c⟩
  have nmem : D.n ∈ T := incl ⟨_,nm⟩
  have bm (k : Fin 5) : D.b k ∈ T := by
    have h := D.incidence k
    let φ := algebraMap ℂ K
    have den : D.n - φ (D.θ 0) ≠ 0 := sub_ne_zero.mpr fun h => hn (h ▸ isAlgebraic_algebraMap _)
    have eqn : D.b k = (D.n - φ (D.θ k)) / ((D.n - φ (D.θ 0))*D.a k^2) :=
      (eq_div_iff (mul_ne_zero den (pow_ne_zero _ (D.unitCoords _).1))).mpr (by rw [mul_comm]; exact h)
    rw [eqn]
    exact T.div_mem (T.sub_mem nmem (cm _)) (T.mul_mem (T.sub_mem nmem (cm _)) (pow_mem (am k) 2))
  let S : IntermediateField ℂ K := { T.toSubfield with algebraMap_mem' := cm }
  have all : ⊤ ≤ S := by
    rw [← D.generated]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨k,rfl⟩ | ⟨k,rfl⟩)
    · exact am k
    · exact bm k
  have : Algebra.IsAlgebraic E K := ⟨fun v => mem_algebraicClosure_iff.mp (all (show v ∈ ⊤ from trivial))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ {D.n}) K := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  have upper := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ ({D.n} : Set K)
  have one := hdim.trans upper
  simp at one


/-- The incidence relations exclude every nonzero bilinear
equation supported on two indices. Clearing the a-coordinates
gives four distinct powers of their ratio over ℂ(n). -/
theorem branchBilinearTwoIndices {K : Type*} [Field K] [Algebra ℂ K]
    (D : Branch K) (hn : Transcendental ℂ D.n) (hdim : 2 ≤ Algebra.trdeg ℂ K)
    (i j : Fin 5) (ne : i ≠ j) (u v w z : ℂ)
    (eqn : algebraMap ℂ K u * D.b i * D.a i + algebraMap ℂ K v * D.b i * D.a j +
      algebraMap ℂ K w * D.b j * D.a i + algebraMap ℂ K z * D.b j * D.a j = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  let E := IntermediateField.adjoin ℂ {D.n}
  let N : E := ⟨D.n,IntermediateField.subset_adjoin ℂ _ rfl⟩
  let t (k : Fin 5) := N - algebraMap ℂ E (D.θ k)
  have nz (k : Fin 5) : t k ≠ 0 := by
    intro e
    have en := congrArg (fun x : E => (x : K)) e
    change D.n - algebraMap ℂ K (D.θ k) = 0 at en
    exact hn ((sub_eq_zero.mp en) ▸ isAlgebraic_algebraMap _)
  let f := algebraMap ℂ E
  let P := bilinearCubic (t j * f w) (t j * f z) (t i * f u) (t i * f v)
  let r := D.a i/D.a j
  have tv (k : Fin 5) : (t k : K) = (D.n-algebraMap ℂ K (D.θ 0))*D.a k^2*D.b k := (D.incidence k).symm
  have root : aeval r P = 0 := by
    simp only [P,bilinearCubic,map_add,map_mul,map_pow,aeval_C,aeval_X]
    change (t j : K)*algebraMap ℂ K w*r^3 + (t j : K)*algebraMap ℂ K z*r^2 +
      (t i : K)*algebraMap ℂ K u*r + (t i : K)*algebraMap ℂ K v = 0
    rw [tv i,tv j]
    dsimp only [r]
    field_simp [(D.unitCoords j).1]
    linear_combination (D.n-algebraMap ℂ K (D.θ 0))*D.a i^2*eqn
  have zero := transcendental_iff.mp (branchRatioTranscendental D hn hdim i j ne) P root
  have cf (k : ℕ) := congrArg (fun q : E[X] => q.coeff k) zero
  have elim (s : Fin 5) (c : ℂ) (h : t s * f c = 0) : c = 0 :=
    (map_eq_zero_iff f f.injective).mp ((mul_eq_zero.mp h).resolve_left (nz s))
  refine ⟨elim i u ?_,elim i v ?_,elim j w ?_,elim j z ?_⟩
  all_goals first
    | simpa [P,bilinearCubic,coeff_X_pow,coeff_X,coeff_C_mul,-map_mul] using cf 1
    | simpa [P,bilinearCubic,coeff_X_pow,coeff_X,coeff_C_mul,-map_mul] using cf 0
    | simpa [P,bilinearCubic,coeff_X_pow,coeff_X,coeff_C_mul,-map_mul] using cf 3
    | simpa [P,bilinearCubic,coeff_X_pow,coeff_X,coeff_C_mul,-map_mul] using cf 2


/-- At the generic point the two homogeneous lists represent
the original direction and cofactor coordinates, with
one common nonzero projective scalar in each block. -/
theorem branchDiagonalParameters (D : Branch K) (hn : Transcendental ℂ D.n) :
    let q i := D.n-algebraMap ℂ K (D.θ i)
    let u i := D.a i*D.b i
    ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧ ∀ i,
      surfaceClearedRatios q u i = s*D.a i ∧
      surfaceClearedRatios (fun j => u j^2) q i = t*D.b i := by
  intro q u
  have qn (i : Fin 5) : q i ≠ 0 := sub_ne_zero.mpr fun h => hn (h ▸ isAlgebraic_algebraMap _)
  have un (i : Fin 5) : u i ≠ 0 := mul_ne_zero (D.unitCoords i).1 (D.unitCoords i).2
  have prod (z : Fin 5 → K) (nz : ∀ i, z i ≠ 0) : ∏ i, z i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)
  refine ⟨q 0 * ∏ j, u j, (∏ j, q j)/q 0, mul_ne_zero (qn 0) (prod u un),
    div_ne_zero (prod q qn) (qn 0),fun i => ?_⟩
  have incid : q 0 * D.a i^2 * D.b i = q i := D.incidence i
  constructor
  · rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),surfaceClearedRatios,← incid]
    dsimp only [u]
    ring
  · rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
    change (D.a i*D.b i)^2*_ = (q i*_)/q 0*D.b i
    field_simp [qn 0]
    rw [← incid]
    ring

/-- Retaining n and the normalized products aᵢbᵢ recovers the full
branch field. In particular these data are birational parameters as soon
as their projective image is known to lie on a line. -/
theorem branchDiagonalGenerated (D : Branch K) (hn : Transcendental ℂ D.n) :
    IntermediateField.adjoin ℂ (insert D.n (Set.range fun i => D.a i*D.b i)) = ⊤ := by
  let u (i : Fin 5) := D.a i*D.b i
  let E := IntermediateField.adjoin ℂ (insert D.n (Set.range u))
  let q (i : Fin 5) := D.n-algebraMap ℂ K (D.θ i)
  have nmem : D.n ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have qm (i : Fin 5) : q i ∈ E := E.sub_mem nmem (E.algebraMap_mem _)
  have um (i : Fin 5) : u i ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have qn : q 0 ≠ 0 := sub_ne_zero.mpr fun h => hn (h ▸ isAlgebraic_algebraMap _)
  have am (i : Fin 5) : D.a i ∈ E := by
    have un : u i ≠ 0 := mul_ne_zero (D.unitCoords i).1 (D.unitCoords i).2
    have eqn : D.a i = q i/(q 0 * u i) := by
      apply (eq_div_iff (mul_ne_zero qn un)).mpr
      change _ * (_ * (D.a i*D.b i)) = _
      linear_combination D.incidence i
    rw [eqn]
    exact E.div_mem (qm i) (E.mul_mem (qm 0) (um i))
  apply top_unique
  rw [← D.generated,IntermediateField.adjoin_le_iff]
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact am i
  · have eqn : u i/D.a i = D.b i := mul_div_cancel_left₀ _ (D.unitCoords i).1
    exact eqn ▸ E.div_mem (um i) (am i)

/-- Two nonzero product coordinates cannot be proportional over ℂ on a
branch of dimension at least two. -/
theorem branchDiagonalProductsDistinct (D : Branch K) (hn : Transcendental ℂ D.n)
    (hdim : 2 ≤ Algebra.trdeg ℂ K) (i j : Fin 5) (ne : i ≠ j) (c : ℂ) :
    D.a i * D.b i ≠ algebraMap ℂ K c * (D.a j * D.b j) := by
  intro eqn
  have zero := (branchBilinearTwoIndices D hn hdim i j ne 1 0 0 (-c) (by
    simp only [map_one,map_zero,map_neg,one_mul,zero_mul,add_zero]
    linear_combination eqn)).1
  exact one_ne_zero zero

/-- The five cyclic diagonal equations present the products as pairwise
independent binary forms in two retained products. The incidence ratios
then recover the whole field from n and the ratio of those two products. -/
theorem branchDiagonalPencil (D : Branch K) (hn : Transcendental ℂ D.n) (hdim : 2 ≤ Algebra.trdeg ℂ K)
    (ρ : Equiv.Perm (Fin 5)) (a b c : Fin 5 → ℂ) (hc : ∀ i, c i ≠ 0) :
    let u (i : Fin 5) := D.a (ρ i)*D.b (ρ i)
    (∀ i, a i • u i + b i • u (i+1) + c i • u (i+2) = 0) →
      (∃ A B : Fin 5 → ℂ, (∀ i, u i = A i • u 0 + B i • u 1) ∧
        ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) ∧
      IntermediateField.adjoin ℂ ({D.n,u 1/u 0} : Set K) = ⊤ := by
  intro u rel
  obtain ⟨A,B,forms⟩ := diagonalSurfaceLinearForms u a b c hc rel
  have un (i) : u i ≠ 0 := mul_ne_zero (D.unitCoords _).1 (D.unitCoords _).2
  have distinct (i j : Fin 5) (ne : i ≠ j) (s : ℂ) : u i ≠ s • u j := by
    simpa only [u,Algebra.smul_def] using branchDiagonalProductsDistinct D hn hdim (ρ i) (ρ j) (ρ.injective.ne ne) s
  refine ⟨⟨A,B,forms,diagonalSurfaceDistinctForms u _ _ A B forms un distinct⟩,?_⟩
  let r := u 1/u 0
  let E := IntermediateField.adjoin ℂ ({D.n,r} : Set K)
  have rm : r ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  have ratios (i : Fin 5) : u i/u 0 ∈ E := by
    have val : u i/u 0 = algebraMap ℂ K (A i)+algebraMap ℂ K (B i)*r := by
      conv_lhs => rw [forms i]
      dsimp only [r]
      simp only [Algebra.smul_def]
      field_simp [un 0]
    rw [val]
    exact E.add_mem (E.algebraMap_mem _) (E.mul_mem (E.algebraMap_mem _) rm)
  have norm : u (ρ.symm 0) = 1 := by simp [u,D.normalized.1,D.normalized.2]
  have inv : (u 0)⁻¹ ∈ E := by simpa only [norm,one_div] using ratios (ρ.symm 0)
  have um (i : Fin 5) : u i ∈ E := by
    have val := E.div_mem (ratios i) inv
    simpa [div_eq_mul_inv,mul_assoc,un 0] using val
  apply top_unique
  rw [← branchDiagonalGenerated D hn,IntermediateField.adjoin_le_iff]
  rintro x (rfl | ⟨j,rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  · change D.a j * D.b j ∈ E
    simpa only [u,Equiv.apply_symm_apply] using um (ρ.symm j)

/-- On a two-dimensional branch the extension of ℂ(n) is a one-variable
algebraic function field. Its finite generation follows from the ten
normalized coordinates already present in the definition of the branch. -/
theorem branchSurfaceFunctionField (D : Branch K) (hn : Transcendental ℂ D.n)
    (hd : Algebra.trdeg ℂ K = 2) : TauCeti.IsFunctionField (IntermediateField.adjoin ℂ {D.n}) K := by
  let E := IntermediateField.adjoin ℂ {D.n}
  have fg : Algebra.EssFiniteType ℂ K := by
    apply IntermediateField.fg_top_iff.mp
    rw [← D.generated]
    exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b))
  let : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp ℂ E K
  apply TauCeti.isFunctionField_iff_trdeg_eq_one.mpr
  have tower := trdeg_add_eq ℂ E (A := K)
  have trE : Algebra.trdeg ℂ E = 1 := Transcendental.trdeg_adjoin_eq_one hn
  rw [trE,hd] at tower
  have small : Algebra.trdeg E K < Cardinal.aleph0 := by
    have le : Algebra.trdeg E K ≤ 1 + Algebra.trdeg E K := le_add_self
    exact (tower ▸ le).trans_lt (Cardinal.natCast_lt_aleph0 (n := 2))
  obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp small
  rw [hm] at tower ⊢
  have num : 1+m = 2 := by exact_mod_cast tower
  norm_cast
  omega

/-- The outer degree used in the tower argument is finite,
positive and preserved on conjugating the adjacent pair. -/
theorem branchSurfaceRatioDegree (D : Branch K) (hn : Transcendental ℂ D.n)
    (hd : Algebra.trdeg ℂ K = 2) (i j : Fin 5) (ne : i ≠ j) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let x := D.a i/D.a j
    let E := IntermediateField.adjoin ℂ {D.n,x}
    Module.Finite E K ∧ 0 < Module.finrank E K ∧
      ∃ π : Equiv.Perm (Fin 5), (∀ r, σ (D.θ r) = D.θ (π r)) ∧
        Module.finrank E K = Module.finrank (IntermediateField.adjoin ℂ {D.n,D.a (π i)/D.a (π j)}) K := by
  intro x E
  let N := IntermediateField.adjoin ℂ {D.n}
  let T := IntermediateField.adjoin N {x}
  have ft : Module.Finite T K := (branchSurfaceFunctionField D hn hd).finiteDimensional_adjoin
    (branchRatioTranscendental D hn hd.ge i j ne)
  have eqn : T.restrictScalars ℂ = E := IntermediateField.adjoin_simple_adjoin_simple ℂ D.n x
  have fin : Module.Finite E K := eqn ▸ (show Module.Finite (T.restrictScalars ℂ) K from ft)
  let : Module.Finite E K := fin
  obtain ⟨π,τ,hc,fixn,act⟩ := D.descent σ
  refine ⟨fin,Module.finrank_pos,π,fun r => (act r).1,?_⟩
  have eqx : τ x = D.a (π i)/D.a (π j) := by
    change τ (D.a i/D.a j) = _
    rw [map_div₀,(act i).2.1,(act j).2.1,div_div_div_cancel_right₀ (D.unitCoords _).1]
  apply (semilinearPairDegree σ.toRingEquiv τ hc D.n x).trans
  apply congrArg (fun V : IntermediateField ℂ K => Module.finrank V K)
  rw [fixn,eqx]

/-- The ratios around any cyclic ordering multiply to one. The pole
argument therefore rules out the degree-two equations on the actual branch. -/
theorem branchBilinearSurfaceTwoPoles (D : Branch K) (hn : Transcendental ℂ D.n)
    (hd : Algebra.trdeg ℂ K = 2) (ρ : Equiv.Perm (Fin 5)) :
    let E := IntermediateField.adjoin ℂ {D.n}
    let z i := D.a (ρ (i+1))/D.a (ρ i)
    ∀ a b c d e : Fin 5 → E, (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0 ∧ d i ≠ 0) →
      (∀ i, algebraMap E K (a i)*z i + algebraMap E K (b i)/z i +
        algebraMap E K (c i)*z (i+1) + algebraMap E K (d i)/z (i+1) + algebraMap E K (e i) = 0) → False := by
  intro E z a b c d e units rows
  have zn (i : Fin 5) : z i ≠ 0 := div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1
  have tr : Transcendental E (z 0) :=
    branchRatioTranscendental D hn (by rw [hd]) _ _ (ρ.injective.ne (by decide))
  have prod : ∏ i, z i = 1 := by
    let g (i : Fin 5) := D.a (ρ i)
    have perm : ∏ i, g (i+1) = ∏ i, g i := Equiv.prod_comp (Equiv.addRight (1 : Fin 5)) g
    simp only [z,Finset.prod_div_distrib]
    change (∏ i, g (i+1))/(∏ i, g i) = 1
    rw [perm,div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => (D.unitCoords _).1))]
  exact bilinearSurfaceTwoPoles (branchSurfaceFunctionField D hn hd) z zn tr prod a b c d e units rows

/-- A genuine section on a branch of dimension at least two cannot
equal the restriction of its matrix to any two-by-two diagonal block. -/
theorem branchBilinearPairImpossible (D : Branch K) (hn : Transcendental ℂ D.n)
    (hdim : 2 ≤ Algebra.trdeg ℂ K) {h : ℕ} (I : Fin h ↪ Fin 5) (P : BiPoly h)
    (hp : sectionEquation D I P 1 1) (i j : Fin h) (hi : i ≠ j) :
    let term (r s : Fin h) := MvPolynomial.C (bilinearSectionCoefficient P (r,s)) *
      MvPolynomial.X (.inl s) * MvPolynomial.X (.inr r)
    P ≠ term i i + term i j + term j i + term j j := by
  intro term form
  dsimp only [term] at form
  let w := bilinearSectionCoefficient P
  have van := sectionAtGenericPoint D I P hp
  rw [form] at van
  simp only [map_add,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply] at van
  obtain ⟨z₁,z₂,z₃,z₄⟩ := branchBilinearTwoIndices D hn hdim (I i) (I j) (I.injective.ne hi)
    (w (i,i)) (w (i,j)) (w (j,i)) (w (j,j)) (by dsimp only [w]; linear_combination van)
  change P = MvPolynomial.C (w (i,i)) * _ * _ + MvPolynomial.C (w (i,j)) * _ * _ +
    MvPolynomial.C (w (j,i)) * _ * _ + MvPolynomial.C (w (j,j)) * _ * _ at form
  have zero : P = 0 := by simpa [z₁,z₂,z₃,z₄] using form
  exact hp.2.1 (zero ▸ Ideal.zero_mem _)

/-- The coefficients of an externally specialized bilinear section on a
genuine branch cannot be supported on two indices. -/
theorem branchBilinearNonpair {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (hn : Transcendental ℂ D.n) (hdim : 2 ≤ Algebra.trdeg ℂ K)
    (I : Fin 4 ↪ Fin 5) (P : BiPoly 4) (hp : sectionEquation D I P 1 1)
    (q : Fin 4 → ℂ) (hq : ∀ i, q i ≠ 0) : ¬ bilinearPairSupport (bilinearSectionRows P q) := by
  intro pair
  obtain ⟨i,hi,form⟩ := bilinearPairSection P hp.1 q hq pair
  exact branchBilinearPairImpossible D hn hdim I P hp i 1 hi form

/-- In the chart with one shared ratio, the incidence relations exclude
a two-index external fibre including the reference coordinate. -/
theorem branchBilinearSurfaceNonpair (D : Branch K) (hn : Transcendental ℂ D.n)
    (hdim : 2 ≤ Algebra.trdeg ℂ K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3)
    (hp : sectionEquation D I P 1 1) (q : Fin 3 → ℂ) (hq : ∀ i, q i ≠ 0) :
    ¬ bilinearPairSupport (bilinearSurfaceRows P q) := by
  intro pair
  obtain ⟨i,hi,form⟩ := bilinearSurfacePairSection P hp.1 q hq pair
  exact branchBilinearPairImpossible D hn hdim I P hp i 1 hi form

/-- The actual coefficient matrix and a choice of nonzero external weights
give a separable polynomial after removing the structural coordinate power. -/
theorem branchBilinearReducedSeparable (D : Branch K)
    (hn : Transcendental ℂ D.n) (hdim : 2 ≤ Algebra.trdeg ℂ K)
    (I : Fin 4 ↪ Fin 5) (P : BiPoly 4) (hp : sectionEquation D I P 1 1)
    (q : Fin 4 → ℂ) (hq : ∀ i, q i ≠ 0) :
    let w := bilinearSectionRows P q
    ((bilinearReducedPencil (bilinearLaurentRow (-2) w.incoming) (bilinearMiddleRow w.shared)
      (AddMonoidAlgebra.single 0 w.diagonal) (bilinearLaurentRow 1 w.outgoing)).map
      (algebraMap _ (FractionRing (TauCeti.LaurentRing ℂ (Fin 2))))).Separable := by
  intro w
  exact bilinearReducedSeparable w.incoming w.outgoing w.shared w.diagonal
    (branchBilinearNonpair D hn hdim I P hp q hq)

/-- The two shared indices are 0 and 2 in the ordered triple. Once n and
their ratio are retained, the added a-ratio generates the branch field. -/
theorem surfacePairedGenerator (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (hn : Transcendental ℂ D.n) (htop : pairedField D I = ⊤) :
    let a (i : Fin 3) := D.a (I i)/D.a (I 2)
    let E := IntermediateField.adjoin ℂ {D.n,a 0}
    IntermediateField.adjoin E {a 1} = ⊤ := by
  intro a E
  let T := IntermediateField.adjoin E {a 1}
  have base {x : K} (hx : x ∈ E) : x ∈ T := T.algebraMap_mem (⟨x,hx⟩ : E)
  have cm (c : ℂ) : algebraMap ℂ K c ∈ T := base (E.algebraMap_mem c)
  have nm : D.n ∈ T := base (IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _))
  have an (i : Fin 3) : D.a (I i) ≠ 0 := (D.unitCoords _).1
  have am (i : Fin 3) : a i ∈ T := by
    fin_cases i
    · exact base (IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl))
    · exact IntermediateField.subset_adjoin E _ rfl
    · simp [a,an]
  have ratio (i j : Fin 3) : D.a (I i)/D.a (I j) ∈ T := by
    simpa only [a,div_div_div_cancel_right₀ (an 2)] using T.div_mem (am i) (am j)
  let diff (i : Fin 5) := D.n-algebraMap ℂ K (D.θ i)
  have dn (i : Fin 5) : diff i ≠ 0 := sub_ne_zero.mpr (fun h => hn (h ▸ isAlgebraic_algebraMap _))
  have dm (i : Fin 5) : diff i ∈ T := T.sub_mem nm (cm _)
  have br (i j : Fin 3) : D.b (I i)/D.b (I j) ∈ T := by
    have eqn : diff (I i)/diff (I j)*(D.a (I j)/D.a (I i))^2 = D.b (I i)/D.b (I j) := by
      have hi := D.incidence (I i)
      have hj := D.incidence (I j)
      change diff 0 * _ * _ = diff (I i) at hi
      change diff 0 * _ * _ = diff (I j) at hj
      rw [← hi,← hj]
      field_simp [dn,an,(D.unitCoords _).2]
    exact eqn ▸ T.mul_mem (T.div_mem (dm _) (dm _)) (pow_mem (ratio j i) 2)
  let S : IntermediateField ℂ K := { T.toSubfield with algebraMap_mem' := cm }
  have all : pairedField D I ≤ S := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
    · exact ratio i j
    · exact br i j
  exact top_unique fun x _ => all (htop ▸ show x ∈ (⊤ : IntermediateField ℂ K) from trivial)

private theorem pencilNumerator {k : Type*} [Field k] {a b n s t m c : k}
    (nm : m ≠ 0) (nc : c ≠ 0) (neq : a ≠ b) (hs : m*s = (n-a)*c) (ht : m*t = (n-b)*c) :
    s-t ≠ 0 ∧ b*s-a*t = n*(s-t) := by
  constructor
  · intro h
    have z : (b-a)*c = 0 := by linear_combination m*h - hs + ht
    exact mul_ne_zero (sub_ne_zero.mpr neq.symm) nc z
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show m*(b*s-a*t-n*(s-t)) = 0 by linear_combination (b-n)*hs - (a-n)*ht)).resolve_left nm

/-- Specialize any relation of the retained y-coordinate over ℂ(n,x).
The section ideal supplies all bihomogeneous equations. Using two free cone
scales lets us transfer arbitrary fractional expressions for n and x. -/
theorem surfaceSectionSpecialization {L : Type*} [Field L] (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (P : BiPoly 3) {l s : ℕ} (hp : sectionEquation D I P l s) (hn : Transcendental ℂ D.n) :
    let x := D.a (I 0)/D.a (I 2)
    let y := D.a (I 1)/D.a (I 2)
    let E := IntermediateField.adjoin ℂ {D.n,x}
    let nE : E := ⟨D.n,IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)⟩
    let xE : E := ⟨x,IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl)⟩
    ∀ (g : E →+* L) (a b : Fin 3 → L), let φ := g.comp (algebraMap ℂ E)
      (∀ i, a i ≠ 0) → a 0/a 2 = g xE →
      (∀ i, a i^2*b i = g nE-φ (D.θ (I i))) →
      MvPolynomial.eval₂Hom φ (Sum.elim a b) P = 0 →
      ∀ p : E[X], p.aeval y = 0 → p.eval₂ g (a 1/a 2) = 0 := by
  intro x y E nE xE g a b φ ha hx hab vanish p py
  let M := MvPolynomial Bool K
  let V := FractionRing M
  let j := algebraMap M V
  let f := j.comp (MvPolynomial.C : K →+* M)
  let inc := (algebraMap ℂ K)
  let w := MvPolynomial.eval₂Hom φ (Sum.elim a b)
  let u := MvPolynomial.eval₂Hom (MvPolynomial.C.comp inc)
    (Sum.elim (fun i => MvPolynomial.C (D.a (I i)) * MvPolynomial.X false)
              (fun i => MvPolynomial.C (D.b (I i)) * MvPolynomial.X true))
  let v := j.comp u
  have hi : Function.Injective j := IsFractionRing.injective _ _
  have vv (c : ℂ) : v (MvPolynomial.C c) = f (inc c) := by simp [v,u,f]
  have ww (c : ℂ) : w (MvPolynomial.C c) = φ c := by simp [w]
  let A := j (MvPolynomial.X false)
  let B := j (MvPolynomial.X true)
  have vn (i : Bool) : j (MvPolynomial.X i) ≠ 0 := fun h =>
    MvPolynomial.X_ne_zero i ((map_eq_zero_iff j hi).mp h)
  let aa (i : Fin 3) : BiPoly 3 := MvPolynomial.X (.inl i)
  have va (i : Fin 3) : v (aa i) = f (D.a (I i))*A := by simp [aa,v,u,f,A]
  have wa (i : Fin 3) : w (aa i) = a i := by simp [aa,w]
  have vp (i : Fin 3) : v (productCoordinate i) =
      f (D.a (I i)^2*D.b (I i)) * (A^2*B) := by
    simp [v,u,f,productCoordinate,A,B]; ring
  have wp (i : Fin 3) : w (productCoordinate i) = g nE-φ (D.θ (I i)) := by
    simpa [w,productCoordinate] using hab i
  have ambient : ambientIdeal D.θ I ≤ RingHom.ker w := by
    apply Ideal.span_le.mpr
    rintro H ⟨c,hc,hθ,rfl⟩
    change w (∑ i, MvPolynomial.C (c i)*productCoordinate i) = 0
    simp only [map_sum,map_mul,ww,wp,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    simp only [← map_mul,← map_sum,hc,hθ,map_zero,zero_mul,sub_self]
  have ker : RingHom.ker v ≤ RingHom.ker w := by
    intro H hk
    have mem : H ∈ imageIdeal D I := (map_eq_zero_iff j hi).mp (show j (u H) = 0 from hk)
    have span : Ideal.span ({P} : Set (BiPoly 3)) ≤ RingHom.ker w := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr vanish)
    rw [hp.2.2] at mem
    exact sup_le ambient span mem
  have ratio (i : Fin 3) : sharedFraction v w (f (D.a (I i)/D.a (I 2))) (a i/a 2) := by
    refine ⟨aa i,aa 2,?_,(wa _).trans_ne (ha _),?_,?_⟩
    · rw [va]; exact mul_ne_zero ((map_ne_zero f).mpr (D.unitCoords _).1) (vn false)
    · rw [va,va,map_div₀,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero f).mpr (D.unitCoords _).1)]
    · rw [wa,wa,div_mul_cancel₀ _ (ha 2)]
  let diff := D.n-inc (D.θ 0)
  have d0 : diff ≠ 0 := sub_ne_zero.mpr fun he => hn (he ▸ isAlgebraic_algebraMap _)
  have inc' (i : Fin 3) : f diff*v (productCoordinate i) =
      (f D.n-f (inc (D.θ (I i))))*(A^2*B) := by
    rw [vp,← mul_assoc,← map_mul,← map_sub]
    exact congrArg (fun t => f t*(A^2*B)) (by simpa only [mul_assoc] using D.incidence (I i))
  have ne : D.θ (I 0) ≠ D.θ (I 2) := fun h => (by decide : (0:Fin 3) ≠ 2) (I.injective (D.distinct h))
  have src := pencilNumerator ((map_ne_zero f).mpr d0) (mul_ne_zero (pow_ne_zero _ (vn false)) (vn true))
    (fun h => ne (inc.injective (f.injective h))) (inc' 0) (inc' 2)
  have dst := pencilNumerator (m := (1:L)) (c := (1:L)) one_ne_zero one_ne_zero
    (fun h => ne (φ.injective h)) (by simpa using wp 0) (by simpa using wp 2)
  have num : sharedFraction v w (f D.n) (g nE) := by
    refine ⟨MvPolynomial.C (D.θ (I 2))*productCoordinate 0 - MvPolynomial.C (D.θ (I 0))*productCoordinate 2,
      productCoordinate 0 - productCoordinate 2,?_,?_,?_,?_⟩
    · simpa only [map_sub] using src.1
    · simpa only [map_sub] using dst.1
    · simpa only [map_sub,map_mul,vv] using src.2
    · simpa only [map_sub,map_mul,ww] using dst.2
  apply specializeAdjoinedRelation (C := ℂ) {D.n,x} v w ker f g _ _ y (a 1/a 2) (ratio 1) p py
  · intro c
    exact ⟨MvPolynomial.C c,1,by simp,by simp,by simp [vv,inc],by rw [ww,map_one,mul_one]; rfl⟩
  · intro t ht
    rcases (Set.mem_insert_iff.mp ht) with rfl | ht
    · exact num
    · obtain rfl := Set.mem_singleton_iff.mp ht
      change sharedFraction v w (f x) (g xE)
      rw [← hx]; exact ratio 0

/-- Coordinates on the shared base of a surface chart. -/
def surfaceBaseField (D : Branch K) (I : Fin 3 ↪ Fin 5) : IntermediateField ℂ K :=
  IntermediateField.adjoin ℂ {D.n,D.a (I 0)/D.a (I 2)}

def surfaceBaseInput (D : Branch K) (I : Fin 3 ↪ Fin 5) : surfaceBaseField D I :=
  ⟨D.n,IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)⟩

def surfaceBaseRatio (D : Branch K) (I : Fin 3 ↪ Fin 5) : surfaceBaseField D I :=
  ⟨D.a (I 0)/D.a (I 2),IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl)⟩

/-- The two free parameters give a fraction-field presentation, with the
input in the inner variable and the direction in the outer variable. -/
private theorem surfaceBasePresentation (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (hn : Transcendental ℂ D.n) (hd : 2 ≤ Algebra.trdeg ℂ K) :
    let E := surfaceBaseField D I
    let ev := eval₂RingHom (eval₂RingHom (algebraMap ℂ E) (surfaceBaseInput D I)) (surfaceBaseRatio D I)
    ∃ e : FractionRing ℂ[X][X] ≃+* E, ∀ p, e (algebraMap ℂ[X][X] _ p) = ev p := by
  intro E ev
  let x := D.a (I 0)/D.a (I 2)
  let N := IntermediateField.adjoin ℂ {D.n}
  let n : N := ⟨D.n,IntermediateField.subset_adjoin ℂ _ rfl⟩
  let i := (aeval n (R := ℂ)).toRingHom
  have ni : Function.Injective i := by
    apply Function.Injective.of_comp (f := N.subtype)
    have eqn : N.subtype.comp i = (aeval D.n (R := ℂ)).toRingHom := by ext <;> simp [i,n] <;> rfl
    change Function.Injective (N.subtype.comp i)
    rw [eqn]; exact transcendental_iff_injective.mp hn
  have xi := transcendental_iff_injective.mp (branchRatioTranscendental D hn hd (I 0) (I 2)
    (fun h => (by decide : (0:Fin 3) ≠ 2) (I.injective h)))
  have comp : E.subtype.comp ev = (aeval (R := N) x).toRingHom.comp (mapRingHom i) := by
    ext <;> simp [ev,i,n,x,surfaceBaseInput,surfaceBaseRatio,E] <;> rfl
  have inj : Function.Injective ev := by
    apply Function.Injective.of_comp (f := E.subtype)
    change Function.Injective (E.subtype.comp ev)
    rw [comp]
    exact xi.comp (Polynomial.map_injective i ni)
  let f : FractionRing ℂ[X][X] →+* E := IsFractionRing.lift inj
  have lift (p : ℂ[X][X]) : f (algebraMap ℂ[X][X] _ p) = ev p := IsFractionRing.lift_algebraMap inj p
  let val := E.subtype.comp f
  have valPoly (p : ℂ[X][X]) : val (algebraMap ℂ[X][X] _ p) = (ev p).val := congrArg Subtype.val (lift p)
  let T : IntermediateField ℂ K := {
    val.fieldRange with
    algebraMap_mem' := fun c => ⟨algebraMap ℂ[X][X] _ (C (C c)), by rw [valPoly]; simp [ev,E]⟩ }
  have contains : E ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro t (rfl | ht)
    · exact ⟨algebraMap ℂ[X][X] _ (C X), by rw [valPoly]; simp [ev,surfaceBaseInput]⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨algebraMap ℂ[X][X] _ X, by rw [valPoly]; simp [ev,surfaceBaseRatio]⟩
  have surj : Function.Surjective f := fun t => by
    obtain ⟨r,hr⟩ := contains t.property
    exact ⟨r,Subtype.ext hr⟩
  exact ⟨RingEquiv.ofBijective f ⟨f.injective,surj⟩,lift⟩

/-- Embed the actual shared field into Laurent series by sending n to θ+t
and a₀/a₂ to the residue-field indeterminate specified by π. -/
theorem surfaceBaseCompletion {k : Type*} [Field k] (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (hn : Transcendental ℂ D.n) (hd : 2 ≤ Algebra.trdeg ℂ K)
    (π : ℂ[X] →+* k) (hi : Function.Injective π) (θ : ℂ) :
    let E := surfaceBaseField D I
    let j := algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
    ∃ g : E →+* FractionRing k⟦X⟧, (∀ c, g (algebraMap ℂ E c) = j (PowerSeries.C (π (C c)))) ∧
      g (surfaceBaseInput D I) = j (PowerSeries.C (π (C θ))+PowerSeries.X) ∧
      g (surfaceBaseRatio D I) = j (PowerSeries.C (π X)) := by
  intro E j
  obtain ⟨e,he⟩ := surfaceBasePresentation D I hn hd
  let shift := taylorEquiv (π (C θ))
  let pol := (shift.toRingHom.comp (mapRingHom π)).comp (Bivariate.swap (R := ℂ)).toRingHom
  let v := (j.comp coeToPowerSeries.ringHom).comp pol
  have pi : Function.Injective pol := (shift.injective.comp (Polynomial.map_injective π hi)).comp Bivariate.swap.injective
  have ci : Function.Injective (coeToPowerSeries.ringHom : k[X] →+* k⟦X⟧) := by
    intro f h he
    ext n
    simpa using congrArg (PowerSeries.coeff n) he
  have vi : Function.Injective v := ((IsFractionRing.injective _ _).comp ci).comp pi
  let lift : FractionRing ℂ[X][X] →+* FractionRing k⟦X⟧ := IsFractionRing.lift vi
  let g := lift.comp e.symm.toRingHom
  let ev := eval₂RingHom (eval₂RingHom (algebraMap ℂ E) (surfaceBaseInput D I)) (surfaceBaseRatio D I)
  have ge (p : ℂ[X][X]) : g (ev p) = v p := by
    change lift (e.symm (ev p)) = _
    rw [← he,e.symm_apply_apply]; exact IsFractionRing.lift_algebraMap vi p
  have sh (p : k[X]) : shift p = taylor (π (C θ)) p := rfl
  refine ⟨g,fun c => ?_,?_,?_⟩
  · simpa [ev,v,pol,sh,Bivariate.swap_C_C] using ge (C (C c))
  · simpa [ev,v,pol,sh,Bivariate.swap_X,taylor_X,add_comm] using ge (C X)
  · simpa [ev,v,pol,sh,Bivariate.swap_Y] using ge X

/-- The polynomial in the unscaled added coordinate a₁/a₂. -/
def surfaceBranchEquation (D : Branch K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) :
    (surfaceBaseField D I)[X] :=
  let φ := algebraMap ℂ (surfaceBaseField D I)
  let b c := boundaryCoefficient P (fun _ => 1) (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
  surfaceFibrePolynomial φ b (fun i => surfaceBaseInput D I-φ (D.θ (I i))) (surfaceBaseRatio D I)

/-- After embedding the shared field, a nonzero root gives an actual point
of the section on the unit torus. -/
private theorem surfaceBranchEval {L : Type*} [Field L] (D : Branch K) (I : Fin 3 ↪ Fin 5)
    (P : BiPoly 3) (hp : bidegree P 1 2) (g : surfaceBaseField D I →+* L) (y : L) (hy : y ≠ 0) :
    let φ := g.comp (algebraMap ℂ (surfaceBaseField D I))
    let x := g (surfaceBaseRatio D I)
    let a := (![x,y,1] : Fin 3 → L)
    let b i := (g (surfaceBaseInput D I)-φ (D.θ (I i)))/(a i)^2
    ((surfaceBranchEquation D I P).map g).eval y =
      x^4*y^4 * MvPolynomial.eval₂Hom φ (Sum.elim a b) P := by
  intro φ x a b
  have hx : x ≠ 0 := (map_ne_zero g).mpr (fun h => div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1
    (congrArg Subtype.val h))
  rw [surfaceBranchEquation,surfaceFibrePolynomial_map]
  have eqn := surfacePencil_eval φ P hp (fun _ => 1) (D.θ ∘ I) (fun _ => one_ne_zero)
    1 (g (surfaceBaseInput D I)) x y hx hy
  simp only [one_mul,map_one,mul_one,Function.comp_def] at eqn
  simpa only [a,b,x,Function.comp_def,map_sub,φ,RingHom.comp_apply] using eqn

/-- The generic point itself is a root, using both projective scales in
the incidence equations before normalizing the reference index. -/
theorem surfaceBranchIsRoot (D : Branch K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3)
    (hp : sectionEquation D I P 1 2) :
    (surfaceBranchEquation D I P).aeval (D.a (I 1)/D.a (I 2)) = 0 := by
  let E := surfaceBaseField D I
  let g := algebraMap E K
  let φ := algebraMap ℂ K
  let y := D.a (I 1)/D.a (I 2)
  let x := D.a (I 0)/D.a (I 2)
  have nonzero (i : Fin 3) := (D.unitCoords (I i)).1
  have yn : y ≠ 0 := div_ne_zero (nonzero 1) (nonzero 2)
  rw [aeval_def,eval₂_eq_eval_map,surfaceBranchEval D I P hp.1 g _ yn]
  let u := (![x,y,1] : Fin 3 → K)
  let v := (D.n-φ (D.θ 0))*D.a (I 2)^2
  have scaleA (i : Fin 3) : u i = (D.a (I 2))⁻¹*D.a (I i) := by
    fin_cases i <;> simp [u,x,y,div_eq_mul_inv,nonzero,mul_comm]
  have scaleB (i : Fin 3) : (D.n-φ (D.θ (I i)))/(u i)^2 = v*D.b (I i) := by
    rw [← D.incidence (I i),scaleA]
    dsimp [v]
    field_simp [nonzero]
    exact mul_comm _ _
  have expr := bidegreeEvalScale P hp.1 (D.a ∘ I) (D.b ∘ I) (D.a (I 2))⁻¹ v
  have val := sectionAtGenericPoint D I P hp
  rw [val,mul_zero] at expr
  change x^4*y^4 * MvPolynomial.eval₂Hom φ (Sum.elim u (fun i => (D.n-φ (D.θ (I i)))/(u i)^2)) P = 0
  simp_rw [scaleB]
  change _ * MvPolynomial.aeval (Sum.elim u (fun i => v * D.b (I i))) P = 0
  have au : u = fun i => (D.a (I 2))⁻¹*(D.a ∘ I) i := funext scaleA
  rw [au]; exact mul_eq_zero_of_right _ expr

/-- For a separable full-width torus equation, its five simple roots really
measure the degree of the projected branch. Primality enters through
specialization of all relations in the section ideal. -/
theorem surfaceBranchExtensionDegree (D : Branch K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3)
    (hp : birationalSection D I P 1 2) (hn : Transcendental ℂ D.n) :
    let E := surfaceBaseField D I
    let F := surfaceBranchEquation D I P
    F.coeff 0 ≠ 0 → F.Separable → F.natDegree = Module.finrank E K := by
  classical
  intro E F bot sep
  let y := D.a (I 1)/D.a (I 2)
  let M := minpoly E y
  have fne : F ≠ 0 := fun h => bot (by simp [h])
  have evalY := surfaceBranchIsRoot D I P hp.1
  have integral : IsIntegral E y := (show IsAlgebraic E y from ⟨F,fne,evalY⟩).isIntegral
  have md : M.natDegree = Module.finrank E K := by
    have gen : IntermediateField.adjoin E {y} = ⊤ := surfacePairedGenerator D I hn hp.2
    rw [← IntermediateField.adjoin.finrank integral,gen]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  let L := AlgebraicClosure E
  let g := algebraMap E L
  let φ := g.comp (algebraMap ℂ E)
  let x := g (surfaceBaseRatio D I)
  have xn : x ≠ 0 := (map_ne_zero g).mpr (fun h => div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1
    (congrArg Subtype.val h))
  have mn : M.map g ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero integral)
  have zero (r : L) (hr : (F.map g).IsRoot r) : (M.map g).IsRoot r := by
    have rn : r ≠ 0 := by
      rintro rfl
      have h := hr
      rw [IsRoot,← coeff_zero_eq_eval_zero,coeff_map] at h
      exact bot ((map_eq_zero_iff g g.injective).mp h)
    let a := (![x,r,1] : Fin 3 → L)
    have an (i : Fin 3) : a i ≠ 0 := by fin_cases i <;> simp [a,xn,rn]
    let b (i : Fin 3) := (g (surfaceBaseInput D I)-φ (D.θ (I i)))/(a i)^2
    have vanish : MvPolynomial.eval₂Hom φ (Sum.elim a b) P = 0 := by
      change ((surfaceBranchEquation D I P).map g).eval r = 0 at hr
      rw [surfaceBranchEval D I P hp.1.1 g r rn] at hr
      exact (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (pow_ne_zero _ xn) (pow_ne_zero _ rn))
    have hh := surfaceSectionSpecialization D I P hp.1 hn g a b an
      (by change x/1 = x; rw [div_one]) (fun i => by dsimp only [b]; field_simp [an i]; rfl) vanish M (minpoly.aeval E y)
    change (M.map g).eval r = 0
    rw [show a 1/a 2 = r by change r/1 = r; rw [div_one]] at hh
    rw [← eval₂_eq_eval_map]
    exact hh
  have le : (F.map g).roots ≤ (M.map g).roots := by
    apply (Multiset.le_iff_subset (nodup_roots (sep.map (f := g)))).mpr
    exact fun r hr => (mem_roots mn).mpr (zero r (isRoot_of_mem_roots hr))
  have upper := Multiset.card_le_card le
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits _),splits_iff_card_roots.mp (IsAlgClosed.splits _),
    natDegree_map,natDegree_map] at upper
  exact (le_antisymm upper (natDegree_le_of_dvd (minpoly.dvd E y evalY) fne)).trans md

/-- In a second birational chart over the same degree-five base, every
nonzero cleared (1,2) equation already has full width and is irreducible. -/
theorem surfaceCompanionWidth (D : Branch K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3)
    (hp : birationalSection D I P 1 2) (hn : Transcendental ℂ D.n) :
    let E := surfaceBaseField D I
    let F := surfaceBranchEquation D I P
    Module.finrank E K = 5 → F ≠ 0 → F.natDegree = 5 ∧ F.coeff 0 ≠ 0 ∧ Irreducible F := by
  intro E F hd fn
  let y := D.a (I 1)/D.a (I 2)
  let M := minpoly E y
  have root := surfaceBranchIsRoot D I P hp.1
  have iy : IsIntegral E y := (show IsAlgebraic E y from ⟨F,fn,root⟩).isIntegral
  have gen : IntermediateField.adjoin E {y} = ⊤ := surfacePairedGenerator D I hn hp.2
  have md : M.natDegree = 5 := by
    rw [← IntermediateField.adjoin.finrank iy,gen,IntermediateField.finrank_top',hd]
  have dvd : M ∣ F := minpoly.dvd E y root
  have deg : F.natDegree ≤ 5 := by
    apply natDegree_sum_le_of_forall_le
    intro c _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (surfaceBoundaryColumn c 1).isLt)
  have le : F.natDegree ≤ M.natDegree := md ▸ deg
  have eqn := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic iy) dvd le
  have mn := minpoly.coeff_zero_ne_zero iy (div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1)
  exact ⟨le_antisymm deg (md ▸ natDegree_le_of_dvd dvd fn),by
    conv_lhs => rw [eqn,coeff_C_mul]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr fn) mn,
    (associated_of_dvd_of_natDegree_le dvd fn le).irreducible (minpoly.irreducible iy)⟩

/-- The (x,y) exponent pair singles out each of the eighteen columns.
The two input weights are monic linear polynomials in n. -/
private theorem surfaceUniversalCoefficient (b : Fin 18 → ℂ) (θ : Fin 3 → ℂ) (c : Fin 18) :
    let scalar := (C : ℂ[X] →+* ℂ[X][X]).comp C
    let f := surfaceFibrePolynomial scalar b (fun i => C (X-C (θ i))) X
    (((f.coeff (surfaceBoundaryColumn c 1).val).coeff (surfaceBoundaryColumn c 0).val).coeff 2) = b c := by
  intro scalar f
  have coeff (d : Fin 18) :
      scalar (b d)*X^(surfaceBoundaryColumn d 0).val*C (X-C (θ (surfaceMonomial d).2.1)) *
          C (X-C (θ (surfaceMonomial d).2.2)) =
        monomial (surfaceBoundaryColumn d 0).val
          (C (b d)*(X-C (θ (surfaceMonomial d).2.1))*(X-C (θ (surfaceMonomial d).2.2))) := by
    rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul,scalar,RingHom.comp_apply]; ring
  simp only [f,surfaceFibrePolynomial,finsetSum_coeff,coeff,coeff_monomial_apply]
  let Xrow (d : Fin 18) := (surfaceBoundaryColumn d 0).val
  let Yrow (d : Fin 18) := (surfaceBoundaryColumn d 1).val
  have uniq : ∀ i j : Fin 18, (Yrow i = Yrow j ∧ Xrow i = Xrow j) ↔ i = j := by decide
  rw [Finset.sum_eq_single c]
  · simp only [ite_true,coeff_monomial_apply]
    simp [coeff_mul,Finset.Nat.antidiagonal_succ,coeff_X,coeff_C]
  · intro d _ hdc
    by_cases h : Yrow d = Yrow c
    · have k : Xrow d ≠ Xrow c := fun k => hdc ((uniq d c).mp ⟨h,k⟩)
      change (surfaceBoundaryColumn d 0).val ≠ (surfaceBoundaryColumn c 0).val at k
      change (surfaceBoundaryColumn d 1).val = (surfaceBoundaryColumn c 1).val at h
      simp [h,k]
    · change (surfaceBoundaryColumn d 1).val ≠ (surfaceBoundaryColumn c 1).val at h
      simp [h]
  · simp

/-- Nonzero section coefficients give a nonzero generic equation, even
when the added coordinate changes. -/
theorem surfaceBranchCoefficients (D : Branch K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3)
    (hn : Transcendental ℂ D.n) (hd : 2 ≤ Algebra.trdeg ℂ K) :
    let F := surfaceBranchEquation D I P
    let b c := boundaryCoefficient P (fun _ => 1) (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    ∀ c : Fin 18, b c ≠ 0 → F.coeff (surfaceBoundaryColumn c 1).val ≠ 0 := by
  intro F b c hc
  let R := ℂ[X][X]
  let E := surfaceBaseField D I
  let ev := eval₂RingHom (eval₂RingHom (algebraMap ℂ E) (surfaceBaseInput D I)) (surfaceBaseRatio D I)
  let scalar := (C : ℂ[X] →+* R).comp C
  let θ := D.θ ∘ I
  let p := surfaceFibrePolynomial scalar b (fun i => C (X-C (θ i))) X
  have eqn : p.map ev = F := by
    dsimp only [p]
    rw [surfaceFibrePolynomial_map]
    unfold F surfaceBranchEquation
    congr 1
    · ext; simp [ev,scalar]
    · funext i; simp [ev,θ,E]
    · simp [ev]
  obtain ⟨e,he⟩ := surfaceBasePresentation D I hn hd
  have inj : Function.Injective ev := by
    intro u v eqn
    apply IsFractionRing.injective R (FractionRing R)
    apply e.injective
    exact (he u).trans (eqn.trans (he v).symm)
  intro zero
  rw [← eqn,coeff_map] at zero
  have h := surfaceUniversalCoefficient b θ c
  change ((p.coeff _).coeff _).coeff 2 = b c at h
  rw [(map_eq_zero_iff ev inj).mp zero,coeff_zero,coeff_zero] at h
  exact hc h.symm

/-- The actual unscaled branch polynomial maps coefficient by coefficient
to the completed equation with uniformizer n−θ. -/
theorem surfaceBranchCompleted {k : Type*} [Field k] (D : Branch K) (I : Fin 3 ↪ Fin 5) (P : BiPoly 3)
    (π : ℂ[X] →+* k) (θ : ℂ) (g : surfaceBaseField D I →+* FractionRing k⟦X⟧)
    (hc : ∀ c, g (algebraMap ℂ _ c) = algebraMap k⟦X⟧ _ (PowerSeries.C (π (C c))))
    (hn : g (surfaceBaseInput D I) = algebraMap k⟦X⟧ _ (PowerSeries.C (π (C θ))+PowerSeries.X))
    (hx : g (surfaceBaseRatio D I) = algebraMap k⟦X⟧ _ (PowerSeries.C (π X))) :
    let b c := boundaryCoefficient P (fun _ => 1) (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
    (surfaceBranchEquation D I P).map g =
      (surfaceCompletedFibre π b (fun i => θ-D.θ (I i))).map (algebraMap k⟦X⟧ _) := by
  intro b
  simp only [surfaceBranchEquation,surfaceFibrePolynomial,surfaceCompletedFibre,Polynomial.map_sum,map_monomial,
    map_mul,map_pow,map_sub,map_add,hc,hn,hx,b]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (monomial _)
  ring

private theorem sharedSplitting {M : Type*} [Field M] (E E' : IntermediateField ℂ K)
    (base : E' = E) (g : E →+* M) (y v : K) (F : E[X]) (G : E'[X])
    (irr : Irreducible F) (irr' : Irreducible G) (fy : aeval y F = 0) (gv : aeval v G = 0)
    (gen : IntermediateField.adjoin E {y} = ⊤) (gen' : IntermediateField.adjoin E' {v} = ⊤)
    (hs : (F.map g).Splits) :
    (G.map (g.comp (IntermediateField.equivOfEq base).toRingHom)).Splits := by
  subst E'
  let := g.toAlgebra
  change (G.map g).Splits
  exact (sharedSurfaceEquations (M := M) y v F G irr irr' fy gv gen gen').2 hs

/-- Two actual birational surface charts cannot have a full separable
outside fibre at the root corresponding to the added index of the other
chart. The two charts use the same ordered pair of shared coordinates. -/
theorem surfaceBranchIncompatible (D : Branch K) (I J : Fin 3 ↪ Fin 5) (P Q : BiPoly 3)
    (hP : birationalSection D I P 1 2) (hQ : birationalSection D J Q 1 2)
    (h0 : J 0 = I 0) (h2 : J 2 = I 2)
    (hn : Transcendental ℂ D.n) (hd : 2 ≤ Algebra.trdeg ℂ K) (z : Fin 3 → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℂ) :
    let q i := D.θ (J 1)-D.θ (I i)
    let f := (surfaceSliceAt C (surfaceSliceWeights P z q s) X).map (algebraMap ℂ[X] (FractionRing ℂ[X]))
    f.natDegree = 5 → f.coeff 0 ≠ 0 → ¬ f.Separable := by
  intro q f df bf sf
  obtain ⟨du,bu,su⟩ := surfaceUnscaledExternal P z q hz s df bf sf
  let k := AlgebraicClosure (FractionRing ℂ[X])
  let π := (algebraMap (FractionRing ℂ[X]) k).comp (algebraMap ℂ[X] (FractionRing ℂ[X]))
  have pi : Function.Injective π := (algebraMap (FractionRing ℂ[X]) k).injective.comp (IsFractionRing.injective _ _)
  let j := algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
  let E := surfaceBaseField D I
  let E' := surfaceBaseField D J
  let F := surfaceBranchEquation D I P
  let G := surfaceBranchEquation D J Q
  let θ := D.θ (J 1)
  obtain ⟨g,hc,hinput,hratio⟩ := surfaceBaseCompletion D I hn hd π pi θ
  have eqF := surfaceBranchCompleted D I P π θ g hc hinput hratio
  have hs := surfaceExternalFibreSplits π pi P hP.1.1 (fun _ => 1) q 1 du su
  have good := surfaceExternalFibreDegree π pi P hP.1.1 (fun _ => 1) q 1 du bu su
  simp only [one_mul] at hs good
  have splitF : (F.map g).Splits := by rw [eqF]; exact hs
  have mapped : (F.map g).natDegree = 5 ∧ (F.map g).coeff 0 ≠ 0 ∧ (F.map g).Separable := by
    rw [eqF]; exact good
  have dF : F.natDegree = 5 := (natDegree_map _).symm.trans mapped.1
  have bF : F.coeff 0 ≠ 0 := fun e => mapped.2.1 (by rw [coeff_map,e,map_zero])
  have sF : F.Separable := (separable_map g).mp mapped.2.2
  have degree : Module.finrank E K = 5 := (surfaceBranchExtensionDegree D I P hP hn bF sF).symm.trans dF
  have Fi : Irreducible F := (surfaceCompanionWidth D I P hP hn degree (fun e => bF (by rw [show F = 0 from e,coeff_zero]))).2.2
  have base : E' = E := by simp only [E',E,surfaceBaseField,h0,h2]
  have deg' : Module.finrank E' K = 5 := (congrArg (fun H : IntermediateField ℂ K => Module.finrank H K) base).trans degree
  let b c := boundaryCoefficient Q (fun _ => 1) (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c))
  have qn : Q ≠ 0 := fun e => hQ.1.2.1 (e ▸ Ideal.zero_mem _)
  obtain ⟨c,bc⟩ := surfaceNonzeroCoefficient Q hQ.1.1 qn
  have Gn : G ≠ 0 := fun e => (surfaceBranchCoefficients D J Q hn hd c bc) (by rw [show surfaceBranchEquation D J Q = 0 from e,coeff_zero])
  obtain ⟨dg,bg,Gi⟩ := surfaceCompanionWidth D J Q hQ hn deg' Gn
  let g' := g.comp (IntermediateField.equivOfEq base).toRingHom
  have hN' : g' (surfaceBaseInput D J) = j (PowerSeries.C (π (C θ))+PowerSeries.X) := hinput
  have hX' : g' (surfaceBaseRatio D J) = j (PowerSeries.C (π X)) := by
    rw [← hratio]
    apply congrArg g
    apply Subtype.ext
    change D.a (J 0)/D.a (J 2) = D.a (I 0)/D.a (I 2)
    rw [h0,h2]
  have eqG := surfaceBranchCompleted D J Q π θ g' hc hN' hX'
  have sg := sharedSplitting E E' base g _ _ F G Fi Gi (surfaceBranchIsRoot D I P hP.1)
    (surfaceBranchIsRoot D J Q hQ.1) (surfacePairedGenerator D I hn hP.2) (surfacePairedGenerator D J hn hQ.2) splitF
  change (G.map g').Splits at sg
  rw [eqG] at sg
  let δ (i : Fin 3) := θ - D.θ (J i)
  have ne (i : Fin 3) (hi : i ≠ 1) : δ i ≠ 0 :=
    sub_ne_zero.mpr (fun e => hi (J.injective (D.distinct e)).symm)
  have row (n : ℕ) (h : G.coeff n ≠ 0) : ∃ c : Fin 18, (surfaceBoundaryColumn c 1).val = n ∧ b c ≠ 0 := by
    by_contra! empty
    apply h
    simp only [G,surfaceBranchEquation,surfaceFibrePolynomial,finsetSum_coeff,coeff_monomial_apply]
    apply Finset.sum_eq_zero
    intro c _
    split_ifs with e
    · simp [show boundaryCoefficient Q (fun _ => 1) (exponent (l := 1) (s := 2) (surfaceBoundaryColumn c)) = 0 from empty c e]
    · rfl
  obtain ⟨c,lo,bc⟩ := row 0 bg
  obtain ⟨d,hi,bd⟩ := row 5 (by rw [← dg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr Gn)
  have low : ∀ c : Fin 18, (surfaceBoundaryColumn c 1).val = 0 → c = 3 ∨ c = 15 := by decide
  have high : ∀ c : Fin 18, (surfaceBoundaryColumn c 1).val = 5 → c = 6 ∨ c = 8 ∨ c = 11 := by decide
  apply surfaceComplementaryFibreNotSplit π pi b δ (ne 0 (by decide)) (sub_self _) (ne 2 (by decide)) _ _ sg
  · rcases low c lo with rfl | rfl <;> tauto
  · rcases high d hi with rfl | rfl | rfl <;> tauto

def fullProjections (D : Branch K) (r : ℕ) : Prop :=
  Algebra.trdeg ℂ K = r ∧ Algebra.trdeg ℂ (blockField D.a) = r ∧
  Algebra.trdeg ℂ (blockField D.b) = r ∧ Transcendental ℂ D.n

/-- The independent cone coordinates in the first block give the
selected ratio field full transcendence degree. Finite
generation then makes the extension of the paired field finite. -/
theorem pairedProjectionFinite (D : Branch K) (r : ℕ) (ι : Fin (r+1) ↪ Fin 5)
    (hd : Algebra.trdeg ℂ K = r) (ha : Algebra.trdeg ℂ (blockField D.a) = r) :
    Module.Finite (pairedField D ι) K := by
  classical
  let E := pairedField D ι
  let s := Finset.univ.map ι
  have size : s.card = r+1 := by simp [s]
  have ind := (branchCoordinates D D.a (Or.inl rfl) r ha).1 s size
  let ref := D.a (ι 0)
  have rn : ref ≠ 0 := (D.unitCoords _).1
  have contains (i : s) : D.a i/ref ∈ E := by
    obtain ⟨j,_,eqn⟩ := Finset.mem_map.mp i.property
    exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨j,0,by rw [eqn]⟩)
  let x (i : s) : E := ⟨D.a i/ref,contains i⟩
  let z (i : s) : E[X] := C (x i)*X
  let f := (Polynomial.aeval (R := K) (C ref * X)).restrictScalars ℂ
  let g := f.comp (Polynomial.mapAlgHom E.val)
  have eqn (i : s) : g (z i) = C (D.a i.val)*X := by
    change aeval (C ref * X) (Polynomial.map E.subtype (C (x i)*X)) = _
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,aeval_mul,aeval_C,aeval_X]
    change C (D.a i/ref)*(C ref*X) = _
    rw [← mul_assoc,← C_mul,div_mul_cancel₀ _ rn]
  have xi : AlgebraicIndependent ℂ z := AlgebraicIndependent.of_comp g (by simpa only [Function.comp_def,eqn] using ind)
  let L := RatFunc E
  let j := IsScalarTower.toAlgHom ℂ E[X] L
  have rank := (xi.map' (f := j) (IsFractionRing.injective _ _)).lift_cardinalMk_le_trdeg
  have : FaithfulSMul ℂ E := (faithfulSMul_iff_algebraMap_injective ℂ E).mpr (algebraMap ℂ E).injective
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have : FaithfulSMul E K := (faithfulSMul_iff_algebraMap_injective E K).mpr (algebraMap E K).injective
  have trOne : Algebra.trdeg E L = 1 := by
    have : Algebra.IsAlgebraic E[X] L := IsLocalization.isAlgebraic L (nonZeroDivisors E[X])
    have h := (IsTranscendenceBasis.polynomial Unit E).algebraMap_comp (A := L)
    simpa using h.lift_cardinalMk_eq_trdeg.symm
  rw [← trdeg_add_eq ℂ E (A := L),trOne,Cardinal.mk_fintype] at rank
  simp only [Fintype.card_coe,size, Nat.cast_add,Nat.cast_one,Cardinal.lift_add,
    Cardinal.lift_natCast,Cardinal.lift_one] at rank
  have tower := trdeg_add_eq ℂ E (A := K)
  rw [hd] at tower
  have small : Algebra.trdeg ℂ E + Algebra.trdeg E K < Cardinal.aleph0 := tower ▸ Cardinal.natCast_lt_aleph0
  obtain ⟨e,he⟩ := Cardinal.lt_aleph0.mp ((self_le_add_right ..).trans_lt small)
  obtain ⟨k,hk⟩ := Cardinal.lt_aleph0.mp ((self_le_add_left ..).trans_lt small)
  rw [he,hk] at tower
  rw [he,Cardinal.lift_natCast] at rank
  have et : e+k = r := by exact_mod_cast tower
  have er : r+1 ≤ e+1 := by exact_mod_cast rank
  have alg : Algebra.IsAlgebraic E K := trdeg_eq_zero_iff.mp (by rw [hk,show k = 0 by omega]; simp)
  have fg : Algebra.EssFiniteType ℂ K := by
    apply IntermediateField.fg_top_iff.mp
    rw [← D.generated]
    exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range D.a).union (Set.finite_range D.b))
  have fg' := IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_comp ℂ E K)
  obtain ⟨S,gen⟩ := fg'
  have fin : Module.Finite E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (alg.1 x).isIntegral
  rw [gen] at fin
  exact Module.Finite.equiv (IntermediateField.topEquiv.toLinearEquiv)


/-- The affine parameter n contributes one algebraic relation to the r+1
independent left cone coordinates. Its irreducible equation generates
the entire polynomial evaluation kernel before the denominators. -/
theorem pairedAffineEquation (D : Branch K) {r : ℕ} (ι : Fin (r+1) ↪ Fin 5)
    (hD : fullProjections D r) :
    let y (i : Fin (r+1)) := C (D.a (ι i))*X
    let z := Fin.cases (C D.n) y
    ∃ Q : MvPolynomial (Fin ((r+1)+1)) ℂ, Irreducible Q ∧ Q.degreeOf 0 ≠ 0 ∧
      ∀ H, MvPolynomial.aeval z H = 0 ↔ Q ∣ H := by
  classical
  intro y z
  let S := Finset.univ.map ι
  have ind := (branchCoordinates D D.a (Or.inl rfl) r hD.2.1).1 S (by simp [S])
  let j (i : Fin (r+1)) : S := ⟨ι i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have ji : Function.Injective j := fun _ _ e => ι.injective (congrArg Subtype.val e)
  apply OAI.QuarticPowerFree.exists_principal_relation_of_dependent _ y (ind.comp j ji)
  intro many
  have rank := many.lift_cardinalMk_le_trdeg
  have tower := trdeg_add_eq ℂ K (A := K[X])
  rw [hD.1,Polynomial.trdeg_of_isDomain] at tower
  rw [← tower,Cardinal.mk_fintype,Fintype.card_fin] at rank
  simp only [Cardinal.lift_natCast,Cardinal.lift_add,Cardinal.lift_one] at rank
  exact (show ¬ ((r+1)+1 ≤ r+1) by omega) (by exact_mod_cast rank)

private theorem pureImageRelation (D : Branch K)
    {r : ℕ} (ι : Fin (r+1) ↪ Fin 5) (P : BiPoly (r+1)) (mem : P ∈ imageIdeal D ι)
    (k : Fin (r+1) → Fin (r+1) ⊕ Fin (r+1)) (ki : Function.Injective k)
    (vars : (P.vars : Set _) ⊆ Set.range k) (x : Fin 5 → K) (hx : x = D.a ∨ x = D.b)
    (hd : Algebra.trdeg ℂ (blockField x) = r)
    (at_k : ∀ i, Sum.elim (D.a ∘ ι) (D.b ∘ ι) (k i) = x (ι i)) : P = 0 := by
  classical
  obtain ⟨Q,rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P k ki vars
  let S := Finset.univ.map ι
  have ind := (branchCoordinates D x hx r hd).1 S (by simp [S])
  let j (i : Fin (r+1)) : S := ⟨ι i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have ji : Function.Injective j := fun _ _ e => ι.injective (congrArg Subtype.val e)
  have indep : AlgebraicIndependent ℂ (fun i => C (x (ι i))*X) := ind.comp j ji
  let e := MvPolynomial.eval₂Hom (Polynomial.C : K →+* K[X]) (fun _ : Bool => (X:K[X]))
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename k Q) = 0 at mem
  have van := congrArg e mem
  rw [map_zero,MvPolynomial.map_eval₂Hom,MvPolynomial.eval₂Hom_rename] at van
  have zero : MvPolynomial.aeval (fun i => C (x (ι i))*X) Q = 0 := by
    refine Eq.trans ?_ van
    rw [MvPolynomial.aeval_eq_eval₂Hom]
    apply MvPolynomial.eval₂Hom_congr
    · ext c
      simp [e,IsScalarTower.algebraMap_apply ℂ K K[X]]
    · funext i
      rw [← at_k]
      cases eqn : k i with
      | inl u => simp [Function.comp_apply,eqn,e]
      | inr u => simp [Function.comp_apply,eqn,e]
    · rfl
  rw [indep (zero.trans (map_zero _).symm),map_zero]

/-- Dominance in both blocks excludes a pure bidegree
for any nonzero equation of the paired image. -/
theorem pairedEquationPositive (D : Branch K)
    {r l s : ℕ} (ι : Fin (r+1) ↪ Fin 5) (hd : fullProjections D r)
    (P : BiPoly (r+1)) (hp : bidegree P l s) (pn : P ≠ 0) (mem : P ∈ imageIdeal D ι) :
    0 < l ∧ 0 < s := by
  constructor
  · apply Nat.pos_of_ne_zero
    rintro rfl
    apply pn
    apply pureImageRelation D ι P mem Sum.inr Sum.inr_injective _ D.b (Or.inr rfl) hd.2.2.1 (fun _ => rfl)
    rintro (i|i) hi
    · obtain ⟨m,hm,hi⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hi
      have bound := Finset.single_le_sum (f := fun i => m (Sum.inl i)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact False.elim ((Finsupp.mem_support_iff.mp hi) (Nat.eq_zero_of_le_zero (bound.trans_eq (hp m hm).1)))
    · exact ⟨i,rfl⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    apply pn
    apply pureImageRelation D ι P mem Sum.inl Sum.inl_injective _ D.a (Or.inl rfl) hd.2.1 (fun _ => rfl)
    rintro (i|i) hi
    · exact ⟨i,rfl⟩
    · obtain ⟨m,hm,hi⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hi
      have bound := Finset.single_le_sum (f := fun i => m (Sum.inr i)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact False.elim ((Finsupp.mem_support_iff.mp hi) (Nat.eq_zero_of_le_zero (bound.trans_eq (hp m hm).2)))

/-- The saturation step for the chosen image divisor. -/
theorem pairedImagePrincipal (D : Branch K) {r : ℕ} (hr : r = 2 ∨ r = 3)
    (hD : fullProjections D r) (ι : Fin (r+1) ↪ Fin 5) :
    ∃ (l s : ℕ) (P : BiPoly (r+1)), sectionEquation D ι P l s := by
  classical
  let o : Fin (r+1) := 0
  let j : Fin (r+1) := ⟨1,by omega⟩
  have ne : j ≠ o := by intro h; have := congrArg Fin.val h; simp [j,o] at this
  have distinct := D.distinct.ne (ι.injective.ne ne)
  let m := D.n-algebraMap ℂ K (D.θ 0)
  have mn : m ≠ 0 := sub_ne_zero.mpr fun he => hD.2.2.2 (he ▸ isAlgebraic_algebraMap _)
  obtain ⟨Q,ir,_,ker⟩ := pairedAffineEquation D ι hD
  obtain ⟨z,zn,openGen⟩ := pairedOpenChartEquation D.θ ι o j distinct (D.a ∘ ι) (D.b ∘ ι)
    D.n m (fun i => (D.unitCoords _).1) mn (fun i => D.incidence (ι i)) Q ir.ne_zero ker
  let I := ambientIdeal D.θ ι
  let q := Ideal.Quotient.mk I
  let S := coneChartSet D.θ ι o j
  let L := coneChartRing D.θ ι o j
  let loc := algebraMap (BiPoly (r+1) ⧸ I) L
  obtain ⟨F,s,hF⟩ := IsLocalization.exists_mk'_eq S z
  have fac : z*loc s = loc F := hF ▸ IsLocalization.mk'_spec L F s
  have unit : IsUnit (loc s) := IsLocalization.map_units L s
  have Fn : F ≠ 0 := by
    rintro rfl
    exact zn (unit.mul_left_eq_zero.mp (fac.trans (map_zero _)))
  have hh : r+1 ∈ ([3,4,5] : List ℕ) := by rcases hr with rfl|rfl <;> decide
  obtain ⟨_,_,g,gn,_,_,contract⟩ := ambientSaturatedFactor hh D.θ ι D.distinct o j ne F Fn
  have equal : Ideal.comap loc (Ideal.span {z}) = Ideal.span {g} := by
    change Ideal.comap loc ((Ideal.span {F}).map loc) = Ideal.span {g} at contract
    rwa [Ideal.map_span,Set.image_singleton,← fac,Ideal.span_singleton_mul_right_unit (α := L) unit z] at contract
  have gen (p : BiPoly (r+1)) : coneScaleEval (D.a ∘ ι) (D.b ∘ ι) p = 0 ↔ g ∣ q p := by
    rw [openGen]
    change z ∣ loc (q p) ↔ g ∣ q p
    rw [← Ideal.mem_span_singleton (x := loc (q p)),← Ideal.mem_span_singleton (x := q p)]
    change q p ∈ (Ideal.span {z}).comap loc ↔ q p ∈ Ideal.span {g}
    rw [equal]
  have prime : I.IsPrime := by
    rw [show I = _ from ambientIdeal_pivots D.θ ι o j distinct]
    apply partialIncidencePrime <;> simp
  obtain ⟨l,s,P,hp,pg⟩ := conePrincipalRepresentative (D.a ∘ ι) (D.b ∘ ι) I prime
    (ambientScaleKernel D.θ ι) g gn gen
  refine ⟨l,s,P,hp,fun mem => gn (pg.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr mem)),?_⟩
  have pre := Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective (Ideal.span {P})
  have bot : Ideal.comap q ⊥ = I := (RingHom.ker_eq_comap_bot q).symm.trans Ideal.mk_ker
  rw [Ideal.map_span,Set.image_singleton,bot,sup_comm,show q P = g from pg] at pre
  rw [← pre]
  exact Ideal.ext fun p => (gen p).trans Ideal.mem_span_singleton.symm

/-- A chosen tuple yields a generically finite projection and a positive-bidegree
equation after saturation. The field degree can exceed one. -/
theorem pairedSectionExists (D : Branch K) {r : ℕ} (hr : r = 2 ∨ r = 3)
    (hD : fullProjections D r) (ι : Fin (r+1) ↪ Fin 5) :
    Module.Finite (pairedField D ι) K ∧
      ∃ (l s : ℕ) (P : BiPoly (r+1)), 0 < l ∧ 0 < s ∧ sectionEquation D ι P l s := by
  refine ⟨pairedProjectionFinite D r ι hD.1 hD.2.1, ?_⟩
  obtain ⟨l,s,P,hp⟩ := pairedImagePrincipal D hr hD ι
  have mem : P ∈ imageIdeal D ι := hp.2.2 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  obtain ⟨hl,hs⟩ := pairedEquationPositive D ι hD P hp.1 (fun e => hp.2.1 (e ▸ Ideal.zero_mem _)) mem
  exact ⟨l,s,P,hl,hs,hp⟩

def mixedVolume (r : ℕ) (d : ℕ → ℕ) (A B : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r+1), (r.choose i : ℝ) * d i * A^(r-i) * B^i

/-- d_i = H^(r-i) J^i, specified by the leading Hilbert coefficients in each ample direction. -/
def MixedDegrees (D : Branch K) (r : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 0 < A → 0 < B →
    Tendsto (fun k : ℕ => (r.factorial : ℝ) * biHilbert D.a D.b (A*k) (B*k) / (k : ℝ)^r)
      atTop (𝓝 (mixedVolume r d A B))

/-- For each fixed positive ray the error is of order one degree
lower. Both its constant and its threshold may depend on the ray. -/
theorem branchHilbertExpansion (D : Branch K) {r : ℕ} (hr : Algebra.trdeg ℂ K = r) :
    ∃ d, MixedDegrees D r d ∧ 0 < mixedVolume r d 1 1 ∧
      ∀ A B : ℕ, 0 < A → 0 < B → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ k : ℕ in atTop,
        |(biHilbert D.a D.b (A*k) (B*k) : ℝ) - (mixedVolume r d A B/r.factorial)*(k:ℝ)^r| ≤
          C₀*((k:ℝ)^r/k) := by
  obtain ⟨M,N,p,q,u,v,cells⟩ := coneHilbertCells D.a D.b
  obtain ⟨P,deg,pos,diag⟩ := diagonalHilbertPolynomial D.a D.b 0 D.normalized hr D.generated
  have counts (a b : ℕ) (ha : M < a) (hb : M < b) :
      biHilbert D.a D.b a b = ∑ i, (a-u i+p i).choose (p i)*(b-v i+q i).choose (q i) := by
    have dim := branchConePieceDimension D (Function.Embedding.refl (Fin 5)) a b
    change (Module.finrank ℂ (coneQuotientPiece (RingHom.ker (coneScaleEval D.a D.b)) (a,b)) : ℝ) =
      (biHilbert D.a D.b a b : ℝ) at dim
    exact (Nat.cast_inj (R := ℝ)).mp dim.symm |>.trans (cells a b ha hb)
  obtain ⟨d,ray,positive⟩ := hilbertCellMixedLimits (biHilbert D.a D.b) M N r p q u v counts P deg pos diag
  exact ⟨d,fun A B ha hb => (ray A B ha hb).1,positive,fun A B ha hb => (ray A B ha hb).2⟩

/-- The top homogeneous part of the Hilbert polynomial on a branch. -/
theorem existsMixedDegrees (D : Branch K) {r : ℕ} (hr : Algebra.trdeg ℂ K = r) :
    ∃ d, MixedDegrees D r d ∧ 0 < mixedVolume r d 1 1 := by
  obtain ⟨d,hd,pos,_⟩ := branchHilbertExpansion D hr
  exact ⟨d,hd,pos⟩

/-- Nonnegative mixed degrees and positivity on the diagonal give positive
volume on every positive real ray. -/
theorem mixedVolume_pos {r : ℕ} {d : ℕ → ℕ} (diag : 0 < mixedVolume r d 1 1)
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B) : 0 < mixedVolume r d A B := by
  unfold mixedVolume at *
  obtain ⟨j,hj,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => by positivity)).mp diag
  apply (Finset.sum_pos_iff_of_nonneg (fun _ _ => by positivity)).mpr
  exact ⟨j,hj,mul_pos (mul_pos (by simpa using hpos) (pow_pos ha _)) (pow_pos hb _)⟩

def projectedDegree (x : Fin 5 → K) (k e : ℕ) : Prop :=
  Algebra.trdeg ℂ (blockField x) = k ∧
  Tendsto (fun m : ℕ => (k.factorial : ℝ) * biHilbert x (fun _ => 1) m 0 / (m : ℝ)^k)
    atTop (𝓝 (e : ℝ))

/-- Bigraded Hilbert series coefficient of the saturated
complete intersection in the r+1 retained coordinate pairs. -/
theorem pairedHilbertFunction (D : Branch K) (r l s : ℕ) (hr : r = 2 ∨ r = 3)
    (ι : Fin (r+1) ↪ Fin 5) (P : BiPoly (r+1)) (hP : sectionEquation D ι P l s) (a b : ℕ) :
    (biHilbert (D.a ∘ ι) (D.b ∘ ι) a b : ℝ) =
      coneCutDifference (coneBoxCount r a b) (pairedCuts r l s) 0 0 := by
  rw [← branchConePieceDimension D ι, hP.2.2]
  rcases hr with rfl | rfl <;>
    rw [incidenceSectionHilbert D.θ ι 0 1 (fun e => (by decide : (1 : Fin _) ≠ 0)
      (ι.injective (D.distinct e))) hP.1 hP.2.1] <;>
    simp [pairedCuts,coneCutDifference,List.replicate_succ,Nat.add_comm,Nat.add_left_comm] <;> ring

theorem pairedHilbert (D : Branch K) (r l s : ℕ) (hr : r = 2 ∨ r = 3)
    (ι : Fin (r+1) ↪ Fin 5) (P : BiPoly (r+1)) (hP : sectionEquation D ι P l s)
    (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun k : ℕ => (r.factorial : ℝ) *
      biHilbert (D.a ∘ ι) (D.b ∘ ι) (k*A) (k*B) / (k : ℝ)^r) atTop
      (𝓝 (pairedVolume r l s A B)) := by
  simp_rw [pairedHilbertFunction D r l s hr ι P hP]
  exact pairedDifferenceLimit r l s A B hr hA hB

private theorem branchFieldContains (D : Branch K) (T : Subfield K)
    (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ T) (ha : ∀ i, D.a i ∈ T) (hb : ∀ i, D.b i ∈ T) :
    ∀ x : K, x ∈ T := by
  let S : IntermediateField ℂ K := { T with algebraMap_mem' := hc }
  have inc : IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range D.b) ≤ S := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ha i
    · exact hb j
  rw [D.generated] at inc
  exact fun x => inc (show x ∈ ⊤ from trivial)

/-- Squared left coordinates on the normalized incidence chart of the branch. -/
theorem branchCofactorSquare (D : Branch K) (i : Fin 5) :
    D.a i^2 = (D.n-algebraMap ℂ K (D.θ i))/((D.n-algebraMap ℂ K (D.θ 0))*D.b i) := by
  have nz : D.n - algebraMap ℂ K (D.θ 0) ≠ 0 := by
    intro z
    have inc := D.incidence 1
    rw [z,zero_mul,zero_mul,sub_eq_zero.mp z] at inc
    exact (by decide : (0:Fin 5) ≠ 1) (D.distinct ((algebraMap ℂ K).injective (sub_eq_zero.mp inc.symm)))
  apply (eq_div_iff (mul_ne_zero nz (D.unitCoords i).2)).mpr
  simpa only [mul_left_comm,mul_assoc,mul_comm] using D.incidence i

/-- If the cofactor projection loses one dimension, the pencil parameter is
transcendental over the function field of that projection. -/
theorem cofactorParameterTranscendental (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K) :
    Transcendental (blockField D.b) D.n := by
  let F := blockField D.b
  let T := algebraicClosure F K
  have bmem (i) : D.b i ∈ F := IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩
  have fm (z : F) : (z:K) ∈ T := T.algebraMap_mem z
  have cm (z : ℂ) : algebraMap ℂ K z ∈ T := fm (algebraMap ℂ F z)
  intro hn
  have nm : D.n ∈ T := mem_algebraicClosure_iff.mpr hn
  have am (i) : D.a i ∈ T := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [branchCofactorSquare]
    exact mem_algebraicClosure_iff.mp (T.div_mem (T.sub_mem nm (cm _))
      (T.mul_mem (T.sub_mem nm (cm _)) (fm ⟨_,bmem i⟩)))
  have all := branchFieldContains D T.toSubfield cm am (fun i => fm ⟨_,bmem i⟩)
  have alg : Algebra.IsAlgebraic F K := ⟨fun x => mem_algebraicClosure_iff.mp (all x)⟩
  have : FaithfulSMul ℂ F := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ F).injective
  have : FaithfulSMul F K := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap F K).injective
  have tower := trdeg_add_eq ℂ F (A := K)
  rw [trdeg_eq_zero_iff.mpr alg,add_zero] at tower
  exact dim.ne tower

/-- The branch field is generated over the cofactor field and
n by four square roots and has relative degree sixteen. -/
theorem branchCofactorRadicalDegree (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K) :
    Module.finrank (IntermediateField.adjoin (blockField D.b) {D.n}) K = 16 := by
  let F := blockField D.b
  let E := IntermediateField.adjoin F {D.n}
  let θ := fun i => algebraMap ℂ F (D.θ i)
  let a := fun i : Fin 4 => D.a i.succ
  have bmem (i) : D.b i ∈ F := IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩
  let b := fun i : Fin 4 => (⟨D.b i.succ,bmem _⟩ : F)
  have bn (i) : b i ≠ 0 := fun eqn => (D.unitCoords _).2 (congrArg Subtype.val eqn)
  have degree := cofactorAdjoinDegree θ ((algebraMap ℂ F).injective.comp D.distinct) b bn
    D.n (cofactorParameterTranscendental D dim) a (fun i => branchCofactorSquare D i.succ)
  let T := IntermediateField.adjoin E (Set.range a)
  have fm (x : F) : (x:K) ∈ T := T.algebraMap_mem (algebraMap F E x)
  have am (i : Fin 5) : D.a i ∈ T := by
    cases i using Fin.cases with
    | zero => rw [D.normalized.1]; exact T.one_mem
    | succ i => exact IntermediateField.subset_adjoin E _ ⟨i,rfl⟩
  have all := branchFieldContains D T.toSubfield (fun z => fm (algebraMap ℂ F z)) am (fun i => fm ⟨_,bmem i⟩)
  have top : T = ⊤ := top_unique (fun x _ => all x)
  change Module.finrank E T = 16 at degree
  rw [top] at degree
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finrank_eq.symm.trans degree

/-- Projection to [a₀:aᵢ] on the generic cofactor fibre has degree eight.
Its squared coordinate and n give the same rational subfield. -/
theorem cofactorFibreProjectionDegree (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K) (i : Fin 5) (hi : i ≠ 0) :
    let F := blockField D.b
    IntermediateField.adjoin F {D.n} = IntermediateField.adjoin F {D.a i^2} ∧
      Transcendental F (D.a i) ∧ Module.finrank (IntermediateField.adjoin F {D.a i}) K = 8 := by
  intro F
  let x := D.a i
  let b : F := ⟨D.b i,IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩⟩
  let z (j : Fin 5) : F := algebraMap ℂ F (D.θ j)
  let E := IntermediateField.adjoin F {D.n}
  let U := IntermediateField.adjoin F {x^2}
  have inc : (D.n - (z 0 : K)) * (x^2*(b:K)) = D.n - (z i : K) := (mul_assoc ..).symm.trans (D.incidence i)
  have neq : (z i : K) ≠ (z 0 : K) := (algebraMap ℂ K).injective.ne (D.distinct.ne hi)
  have den : x^2*(b:K) - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,mul_one] at inc
    exact neq (sub_right_inj.mp inc).symm
  have solve : D.n = ((z 0 : K)*(x^2*(b:K))-(z i : K))/(x^2*(b:K)-1) := by
    apply (eq_div_iff den).mpr
    linear_combination inc
  have hF (T : IntermediateField F K) (v : F) : (v : K) ∈ T := T.algebraMap_mem v
  have nm (T : IntermediateField F K) (h : x^2 ∈ T) : D.n ∈ T := by
    rw [solve]
    have prod := T.mul_mem h (hF T b)
    exact T.div_mem (T.sub_mem (T.mul_mem (hF T _) prod) (hF T _)) (T.sub_mem prod T.one_mem)
  have tr (h : IsAlgebraic F x) : False := cofactorParameterTranscendental D dim
    (mem_algebraicClosure_iff.mp (nm (algebraicClosure F K)
      (pow_mem (mem_algebraicClosure_iff.mpr h) 2)))
  have eqn : E = U := by
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.mpr (nm U (IntermediateField.mem_adjoin_simple_self F (x^2)))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      have dn := cofactorParameterTranscendental D dim
      have nz : D.n-(z 0 : K) ≠ 0 := sub_ne_zero.mpr fun e => dn (e ▸ isAlgebraic_algebraMap (z 0))
      have sqx : x^2 = (D.n-(z i : K))/((D.n-(z 0 : K))*(b:K)) := by
        apply (eq_div_iff (mul_ne_zero nz (D.unitCoords i).2)).mpr
        simpa only [mul_left_comm,mul_assoc] using inc
      rw [sqx]
      have own : D.n ∈ E := IntermediateField.mem_adjoin_simple_self F D.n
      exact E.div_mem (E.sub_mem own (hF E _)) (E.mul_mem (E.sub_mem own (hF E _)) (hF E _))
  have two := Transcendental.relfinrank_adjoin_pow_adjoin tr 2
  have le : U ≤ IntermediateField.adjoin F {x} := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self F x) 2)
  have tower := IntermediateField.relfinrank_mul_finrank_top le
  have deg : Module.finrank E K = 16 := branchCofactorRadicalDegree D dim
  rw [eqn] at deg
  change IntermediateField.relfinrank U _ = 2 at two
  rw [two,deg] at tower
  refine ⟨eqn,tr,?_⟩
  change Module.finrank (IntermediateField.adjoin F {x}) K = 8
  omega

/-- The sixteen parity words give the independent generic-fibre
coordinates used to embed copies of the cofactor Hilbert pieces. -/
theorem cofactorParityIndependent (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K) :
    let F := blockField D.b
    Transcendental F (D.a 1^2) ∧ LinearIndependent (IntermediateField.adjoin F {D.a 1^2})
      (fun s : Finset (Fin 4) => ∏ i ∈ s, D.a i.succ) := by
  classical
  intro F
  obtain ⟨same,tr,_⟩ := cofactorFibreProjectionDegree D dim 1 (by decide)
  have trsq : Transcendental F (D.a 1^2) := fun h => tr (IsAlgebraic.of_pow (by decide : 0 < 2) h)
  refine ⟨trsq,?_⟩
  change IntermediateField.adjoin F {D.n} = IntermediateField.adjoin F {D.a 1^2} at same
  rw [← same]
  let E := IntermediateField.adjoin F {D.n}
  let T := IntermediateField.adjoin E (Set.range (fun i : Fin 4 => D.a i.succ))
  have bm (i) : D.b i ∈ F := IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩
  have fm (z : F) : (z:K) ∈ T := T.algebraMap_mem (algebraMap F E z)
  have am (i : Fin 5) : D.a i ∈ T := by
    cases i using Fin.cases with
    | zero => rw [D.normalized.1]; exact T.one_mem
    | succ j => exact IntermediateField.subset_adjoin E _ ⟨j,rfl⟩
  have gen : T = ⊤ := top_unique (fun z _ => branchFieldContains D T.toSubfield
    (fun c => fm (algebraMap ℂ F c)) am (fun i => fm ⟨_,bm i⟩) z)
  have nm : D.n ∈ E := IntermediateField.mem_adjoin_simple_self F D.n
  have cm (z : ℂ) : algebraMap ℂ K z ∈ E := E.algebraMap_mem (algebraMap ℂ F z)
  have sm (i : Fin 4) : D.a i.succ^2 ∈ E := by
    rw [branchCofactorSquare]
    exact E.div_mem (E.sub_mem nm (cm _)) (E.mul_mem (E.sub_mem nm (cm _)) (E.algebraMap_mem ⟨_,bm _⟩))
  have alg (y) (hy : y ∈ Set.range (fun i : Fin 4 => D.a i.succ)) : IsAlgebraic E y := by
    obtain ⟨i,rfl⟩ := hy
    exact IsAlgebraic.of_pow (by decide : 0 < 2) (isAlgebraic_algebraMap (⟨_,sm i⟩ : E))
  have spans := squareProductsSpan (fun i : Fin 4 => D.a i.succ) (fun i => (⟨_,sm i⟩ : E))
    (fun _ => rfl) ((IntermediateField.adjoin_eq_top_iff_of_isAlgebraic alg).mp gen)
  apply linearIndependent_of_top_le_span_of_card_eq_finrank spans.ge
  rw [branchCofactorRadicalDegree D dim]
  decide

open Finset in
/-- A lower bound for the mixed volume follows from the single
mixed coefficient and nonnegativity of the other coefficients. -/
theorem cofactorMixedTermBound {r e : ℕ} (hr : r = 2 ∨ r = 3) (d : ℕ → ℕ)
    (deg : d (r-1) = 8*e) (t : ℝ) (ht : 0 < t) :
    8*(r:ℝ)*t^(r-1)*e ≤ mixedVolume r d 1 t := by
  unfold mixedVolume
  have mem : r-1 ∈ range (r+1) := mem_range.mpr (by omega)
  have term := single_le_sum (f := fun i => (r.choose i:ℝ)*d i*(1:ℝ)^(r-i)*t^i)
    (fun _ _ => by positivity) mem
  have binom : r.choose (r-1) = r := by rcases hr with rfl|rfl <;> decide
  rw [deg,binom] at term
  convert term using 1
  push_cast
  ring

/-- If the cofactor image has dimension r−1 and degree
e, then J^r vanishes and H J^(r−1) has degree 8e. -/
theorem cofactorFibreMixedDegrees (D : Branch K) (r e : ℕ) (d : ℕ → ℕ) (hr : r = 2 ∨ r = 3)
    (hD : Algebra.trdeg ℂ K = r) (hb : projectedDegree D.b (r-1) e) (hm : MixedDegrees D r d) :
    d r = 0 ∧ d (r-1) = 8*e := by
  have dim : Algebra.trdeg ℂ (blockField D.b) < Algebra.trdeg ℂ K := by
    rw [hb.1,hD]
    rcases hr with rfl|rfl <;> norm_num
  obtain ⟨tr,ind⟩ := cofactorParityIndependent D dim
  have lower := cofactorHilbertLower D.a D.b D.normalized.1 (blockField D.b)
    (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩) tr ind
  let t := (D.n-algebraMap ℂ K (D.θ 0))⁻¹
  have nz : D.n-algebraMap ℂ K (D.θ 0) ≠ 0 := by
    intro h
    exact cofactorParameterTranscendental D dim (sub_eq_zero.mp h ▸
      isAlgebraic_algebraMap (algebraMap ℂ (blockField D.b) (D.θ 0)))
  have square (i : Fin 4) : D.a i.succ^2*D.b i.succ = 1+(D.θ 0-D.θ i.succ) • t := by
    rw [Algebra.smul_def,map_sub]
    dsimp only [t]
    field_simp
    linear_combination D.incidence i.succ
  have upper := cofactorHilbertUpper D.a D.b D.normalized (fun i => (D.unitCoords i).2) t _ square
  have succ : r-1+1 = r := by omega
  have coefficients := cofactorMixedCoefficients (r-1) e d (by
    intro B hB
    have ray := hm 2 B (by decide) hB
    have est := cofactorHilbertRayBounds (biHilbert D.a D.b) (fun j => biHilbert D.b (fun _ => 1) j 0)
      (r-1) e B hB (mixedVolume r d 2 B) hb.2 (by simpa only [succ,Nat.cast_ofNat] using ray) lower upper
    simpa only [succ,mixedVolume] using est)
  simpa only [succ] using coefficients

/-- The mixed intersection number supplies the displayed term in the volume. -/
theorem cofactorFibreDegree (D : Branch K) (r e : ℕ) (d : ℕ → ℕ) (hr : r = 2 ∨ r = 3)
    (hD : Algebra.trdeg ℂ K = r) (hb : projectedDegree D.b (r-1) e) (hm : MixedDegrees D r d) :
    d (r-1) = 8*e ∧ ∀ t : ℝ, 0 < t →
    8 * (r : ℝ) * t^(r-1) * e ≤ mixedVolume r d 1 t := by
  have degree := (cofactorFibreMixedDegrees D r e d hr hD hb hm).2
  exact ⟨degree,fun t ht => cofactorMixedTermBound hr d degree t ht⟩

/-- The self-intersection identity and the sum of vanishing orders on
the normalized base curve give the cofactor surface volume bound. -/
theorem cofactorSurfaceVolumeOfOrders (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (hb : projectedDegree D.b 1 e) (hm : MixedDegrees D 2 d)
    {ι : Type*} (S : Finset ι) (m : ι → Fin 5 → ℕ) (sorted : ∀ P ∈ S, Antitone (m P))
    (minZero : ∀ P ∈ S, m P 4 = 0) (total : ∑ P ∈ S, ∑ i, m P i = 5*e)
    (self : d 0 = 4*((∑ P ∈ S, (m P 0+m P 1))-2*e)) :
    2*e ≤ d 0 ∧ 10*(e:ℝ) ≤ mixedVolume 2 d 1 (1/2) := by
  have lower := cofactorSurfaceOrderBound S m e sorted minZero total
  rw [← self] at lower
  obtain ⟨pure,mix⟩ := cofactorFibreMixedDegrees D 2 e d (Or.inl rfl) hD hb hm
  change d 1 = 8*e at mix
  refine ⟨lower,?_⟩
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,pure,mix]
  have h : 2*(e:ℝ) ≤ d 0 := by exact_mod_cast lower
  linarith

/-- Function field of a one-dimensional coordinate projection, in either block. -/
theorem projectedCurveFunctionField (x : Fin 5 → K) {e : ℕ} (hb : projectedDegree x 1 e) :
    TauCeti.IsFunctionField ℂ (blockField x) := by
  let : Algebra.EssFiniteType ℂ (blockField x) := by
    unfold blockField
    infer_instance
  exact TauCeti.isFunctionField_iff_trdeg_eq_one.mpr (by simpa using hb.1)

/-- A nonzero normalized coordinate in the field of its projection. -/
def projectedCurveCoordinate (x : Fin 5 → K) (nz : ∀ i, x i ≠ 0) (i : Fin 5) : (blockField x)ˣ :=
  Units.mk0 ⟨x i, IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩⟩
    (fun h => nz i (congrArg Subtype.val h))

/-- For either curve projection, the common pole degree and every coordinate
zero degree equal its Hilbert degree, and the five total orders sum to 5e. -/
theorem projectedCurveOrderData (x : Fin 5 → K) (nz : ∀ i, x i ≠ 0) (norm : x 0 = 1) (e : ℕ) (hb : projectedDegree x 1 e) :
    let hF := projectedCurveFunctionField x hb
    let v := projectedCurveCoordinate x nz
    let m := sortedCoordinateOrders hF v
    let S := coordinateZeroSupport hF v
    TauCeti.Divisor.degree (coordinatePoleDivisor hF v) = e ∧
    (∀ i, TauCeti.Divisor.degree (TauCeti.Divisor.principal hF (v i) + coordinatePoleDivisor hF v) = e) ∧
      (∀ P, Antitone (m P)) ∧ (∀ P, m P 4 = 0) ∧
      (∀ P ∉ S, ∀ i, m P i = 0) ∧ (∑ P ∈ S, ∑ i, m P i) = 5*e := by
  intro hF v m S
  let F := blockField x
  let b (i : Fin 5) := (v i : F)
  have one : v 0 = 1 := Units.ext (Subtype.ext norm)
  have gen : IntermediateField.adjoin ℂ (Set.range b) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
    rfl
  have pieces (j : ℕ) : Module.finrank ℂ ((Submodule.span ℂ (Set.range b))^j : Submodule ℂ F) =
      biHilbert x (fun _ => 1) j 0 := by
    have eqn := biHilbertScaledImage F.val F.val.injective b (fun _ => 1) x (fun _ => 1)
      1 1 one_ne_zero one_ne_zero (fun _ => (one_mul _).symm) (fun _ => by simp) j 0
    rwa [biHilbert, biMonomialSpanPowers, pow_zero, mul_one] at eqn
  have slope : Tendsto (fun j : ℕ =>
      (Module.finrank ℂ ((Submodule.span ℂ (Set.range b))^j : Submodule ℂ F) : ℝ) / j)
      atTop (𝓝 (e : ℝ)) := by simpa only [pieces,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using hb.2
  obtain ⟨degree,coordinates,_⟩ := curveCoordinateZeroDivisors hF v one gen e slope
  exact ⟨degree,fun i => (coordinates i).2,
    curveCoordinateOrderSum hF v one gen e slope⟩

/-- The normalization of a one-dimensional cofactor image has the finitely
generated function field generated by the normalized cofactor coordinates. -/
theorem cofactorCurveFunctionField (D : Branch K) {e : ℕ} (hb : projectedDegree D.b 1 e) :
    TauCeti.IsFunctionField ℂ (blockField D.b) :=
  projectedCurveFunctionField D.b hb

/-- The i-th normalized cofactor ratio inside the function field of the image. -/
def cofactorCurveCoordinate (D : Branch K) : Fin 5 → (blockField D.b)ˣ :=
  projectedCurveCoordinate D.b (fun i => (D.unitCoords i).2)

/-- Each actual coordinate section has degree e. The ordered
vanishing multiplicities have finite support and total 5e. -/
theorem cofactorCurveOrderSum (D : Branch K) (e : ℕ) (hb : projectedDegree D.b 1 e) :
    let hF := cofactorCurveFunctionField D hb
    let v := cofactorCurveCoordinate D
    let m := sortedCoordinateOrders hF v
    let S := coordinateZeroSupport hF v
    (∀ i, TauCeti.Divisor.degree (TauCeti.Divisor.principal hF (v i) + coordinatePoleDivisor hF v) = e) ∧
      (∀ P, Antitone (m P)) ∧ (∀ P, m P 4 = 0) ∧
      (∀ P ∉ S, ∀ i, m P i = 0) ∧ (∑ P ∈ S, ∑ i, m P i) = 5*e :=
  (projectedCurveOrderData D.b (fun i => (D.unitCoords i).2) D.normalized.2 e hb).2

/-- For a surface over a cofactor curve of degree `e`, the stated self-intersection
identity gives `d 0 ≥ 2*e` and volume at slope `1/2` at least `10*e`. -/
theorem cofactorSurfaceVolumeOfSelfIntersection (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (hb : projectedDegree D.b 1 e) (hm : MixedDegrees D 2 d)
    (self : let hF := cofactorCurveFunctionField D hb
            let v := cofactorCurveCoordinate D
            let m := sortedCoordinateOrders hF v
            d 0 = 4*((∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1))-2*e)) :
    2*e ≤ d 0 ∧ 10*(e:ℝ) ≤ mixedVolume 2 d 1 (1/2) := by
  obtain ⟨_,sorted,minZero,_,total⟩ := cofactorCurveOrderSum D e hb
  exact cofactorSurfaceVolumeOfOrders D e d hD hb hm _ _ (fun P _ => sorted P)
    (fun P _ => minZero P) total self

/-- Over the field of the shared ratio, the added direction generates a
rational function field. Each chart sends the quotient of the two cubics to
the same element θ−n of the actual branch field. -/
theorem branchBilinearSurfaceChart (D : Branch K) (hD : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D I P 1 1)
    (x : K) (hx : x = D.a (I 0)/D.a (I 2)) (θ : ℂ) :
    let E := IntermediateField.adjoin ℂ {x}
    let ξ := IntermediateField.AdjoinSimple.gen ℂ x
    let q (i : Fin 3) := θ-D.θ (I i)
    let F := bilinearSurfacePolynomial P q ξ
    let B := bilinearSurfacePolynomial P (fun _ => 1) ξ
    let j := algebraMap E[X] (RatFunc E)
    B ≠ 0 → ∃ e : RatFunc E ≃ₐ[E] K, e (j F / j B) = algebraMap ℂ K θ-D.n := by
  intro E ξ q F B j hB
  let a := D.a ∘ I
  let y := a 1/a 2
  let S := Finset.univ.map I
  have independent := (branchCoordinates D D.a (Or.inl rfl) 2 hD.2.1).1 S (by simp [S])
  let idx (i : Fin 3) : S := ⟨I i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have cone := independent.comp idx (fun i l e => I.injective (congrArg Subtype.val e))
  have ty : Transcendental E y := by
    change Transcendental (IntermediateField.adjoin ℂ {x}) y
    rw [hx]
    exact surfaceConeRatios a cone (D.unitCoords _).1
  let T := IntermediateField.adjoin E {y}
  let f := T.val.comp (RatFunc.algEquivOfTranscendental y ty).toAlgHom
  have ev (p : E[X]) : f (j p) = aeval y p := by
    change ((RatFunc.algEquivOfTranscendental y ty (algebraMap E[X] (RatFunc E) p) : T) : K) = _
    simp only [RatFunc.algEquivOfTranscendental_algebraMap]
    exact (Polynomial.aeval_algHom_apply T.val (IntermediateField.AdjoinSimple.gen E y) p).symm
  let v (w : Fin 3 → ℂ) := MvPolynomial.aeval (Sum.elim a
    (fun i => algebraMap ℂ K (w i)/(a i)^2)) P
  have cubic (w : Fin 3 → ℂ) : aeval y (bilinearSurfacePolynomial P w ξ) = y^2 * a 2 * v w := by
    have eqn := bilinearSurfaceEval (k := E) (L := K) E.subtype P hp.1.1 w ξ a
      (fun i => (D.unitCoords _).1) (show E.subtype ξ = a 0/a 2 from hx)
    have comp : E.subtype.comp (algebraMap ℂ E) = algebraMap ℂ K := by ext; rfl
    rw [aeval_def]
    change eval₂ E.subtype (a 1/a 2) _ = _
    simpa only [comp,v,y,MvPolynomial.aeval_eq_eval₂Hom] using eqn
  have pencil : v q = (algebraMap ℂ K θ-D.n)*v (fun _ => 1) := by
    simpa only [v,q,a,Function.comp_apply,map_one] using
      branchPencilValue D I P hp.1.1 (sectionAtGenericPoint D I P hp.1) θ
  have bn : f (j B) ≠ 0 := (map_ne_zero f).mpr (RatFunc.algebraMap_ne_zero hB)
  have value : f (j F/j B) = algebraMap ℂ K θ-D.n := by
    rw [map_div₀,div_eq_iff bn,ev,ev]
    change aeval y (bilinearSurfacePolynomial P q ξ) =
      _ * aeval y (bilinearSurfacePolynomial P _ ξ)
    rw [cubic,cubic,pencil]
    ring
  have nmem : D.n ∈ T := by
    have valueMem : f (j F/j B) ∈ T := ((RatFunc.algEquivOfTranscendental y ty) _).property
    rw [value] at valueMem
    have cm : algebraMap ℂ K θ ∈ T := T.algebraMap_mem (algebraMap ℂ E θ)
    simpa using T.sub_mem cm valueMem
  have xm : x ∈ T := T.algebraMap_mem ξ
  let U : IntermediateField ℂ K := {
    T.toSubfield with algebraMap_mem' := fun c => T.algebraMap_mem (algebraMap ℂ E c) }
  have base : surfaceBaseField D I ≤ U := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | h)
    · exact nmem
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact hx ▸ xm
  let V : IntermediateField (surfaceBaseField D I) K := {
    T.toSubfield with algebraMap_mem' := fun c => base c.property }
  have contains : IntermediateField.adjoin (surfaceBaseField D I) {y} ≤ V :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin E {y} rfl : y ∈ T)
  have gen := surfacePairedGenerator D I hD.2.2.2 hp.2
  change IntermediateField.adjoin (surfaceBaseField D I) {y} = ⊤ at gen
  have all (z : K) : z ∈ T := contains (gen ▸ show z ∈ (⊤ : IntermediateField (surfaceBaseField D I) K) from trivial)
  have onto (z : K) : ∃ t, f t = z := by
    obtain ⟨t,ht⟩ := (RatFunc.algEquivOfTranscendental y ty).surjective (⟨z,all z⟩ : T)
    exact ⟨t,congrArg Subtype.val ht⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,onto⟩,value⟩

/-- Two birational triples with the same ordered shared pair compute the
order of θ−n on the same field. An outgoing row forces order at least two
at the added origin, contradicting the external bound for the other triple. -/
theorem bilinearSurfaceOutgoingImpossible (D : Branch K) (hD : fullProjections D 2)
    (I J : Fin 3 ↪ Fin 5) (P H : BiPoly 3) (hp : birationalSection D I P 1 1)
    (hh : birationalSection D J H 1 1) (h₀ : J 0 = I 0) (h₂ : J 2 = I 2)
    (outside : J 1 ∉ Set.range I)
    (row : bilinearSectionCoefficient H (1,2) ≠ 0 ∨ bilinearSectionCoefficient H (1,0) ≠ 0) : False := by
  let x := D.a (I 0)/D.a (I 2)
  let E := IntermediateField.adjoin ℂ {x}
  let ξ := IntermediateField.AdjoinSimple.gen ℂ x
  let θ := D.θ (J 1)
  let q (i : Fin 3) := θ-D.θ (I i)
  let w (i : Fin 3) := θ-D.θ (J i)
  let u : Fin 3 → ℂ := fun _ => 1
  let F := bilinearSurfacePolynomial P q ξ
  let B := bilinearSurfacePolynomial P u ξ
  let G := bilinearSurfacePolynomial H w ξ
  let A := bilinearSurfacePolynomial H u ξ
  let j := algebraMap E[X] (RatFunc E)
  have nq (i : Fin 3) : q i ≠ 0 := sub_ne_zero.mpr (fun h => outside ⟨i,(D.distinct h).symm⟩)
  have tr : Transcendental ℂ ξ := by
    apply (transcendental_algebraMap_iff (R := ℂ) (A := K) (algebraMap E K).injective).mp
    exact (branchRatioTranscendental D hD.2.2.2 hD.1.ge _ _ (I.injective.ne (by decide : (0 : Fin 3) ≠ 2))).of_tower_top ℂ
  have nonpair := branchBilinearSurfaceNonpair D hD.2.2.2 hD.1.ge I P hp.1
  obtain ⟨den,upper⟩ := bilinearSurfaceExternalOrders P q nq ξ tr (nonpair q nq) (nonpair u fun _ => one_ne_zero)
  obtain ⟨dbl,unit⟩ := bilinearSurfaceComplementary H w (sub_self _) ξ tr row
  have base : A ≠ 0 := fun h => unit (by change A.coeff 0 = 0; rw [h,coeff_zero])
  obtain ⟨f,hf⟩ := branchBilinearSurfaceChart D hD I P hp x rfl θ den
  obtain ⟨g,hg⟩ := branchBilinearSurfaceChart D hD J H hh x (by simp only [x,h₀,h₂]) θ base
  change f (j F/j B) = algebraMap ℂ K θ-D.n at hf
  change g (j G/j A) = algebraMap ℂ K θ-D.n at hg
  have Gn : G ≠ 0 := by
    intro zero
    have nz : algebraMap ℂ K θ ≠ D.n := fun h => hD.2.2.2 (h ▸ isAlgebraic_algebraMap θ)
    apply (sub_ne_zero.mpr nz)
    rw [← hg,zero,map_zero,zero_div,map_zero]
  let e := g.trans f.symm
  have eqn : e (j G/j A) = j F/j B := f.injective ((f.apply_symm_apply (g (j G/j A))).trans (hg.trans hf.symm))
  let p := TauCeti.Place.adicOfIrreducible (irreducible_X (R := E))
  have lo := complementarySectionOrder G A Gn dbl unit
  have hi := upper (p.map e)
  change (p.map e).ord (j F/j B) ≤ 1 at hi
  rw [← eqn,TauCeti.Place.ord_map_apply] at hi
  change 2 ≤ p.ord (j G/j A) at lo
  omega

private theorem conjugateBilinearCoefficient {h : ℕ} (P : BiPoly h) (σ : ℂ ≃+* ℂ)
    (η : Equiv.Perm (Fin h)) (i j : Fin h) :
    bilinearSectionCoefficient (conjugateBiSection σ η P) (i,j) =
      σ (bilinearSectionCoefficient P (η i,η j)) := by
  let ψ := Equiv.sumCongr η.symm η.symm
  have idx : (bilinearMonomial (η i,η j)).mapDomain ψ = bilinearMonomial (i,j) := by
    simp [bilinearMonomial,Finsupp.mapDomain_add,Finsupp.mapDomain_single,ψ]
  change (MvPolynomial.rename ψ (MvPolynomial.map σ.toRingHom P)).coeff (bilinearMonomial (i,j)) = _
  rw [← idx,MvPolynomial.coeff_rename_mapDomain _ ψ.injective,MvPolynomial.coeff_map]
  rfl

open Fin.NatCast in
/-- On either five-cycle orbit of triples only the center row may have
off-diagonal terms. The center and its step are retained in the conclusion. -/
theorem branchBilinearSurfaceEndpoints (D : Branch K) (hD : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D I P 1 1) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (σ : ℂ ≃ₐ[ℚ] ℂ) (κ : Equiv.Perm (Fin 3)) (d : Fin 5),
      (∀ i, σ (D.θ (ρ i)) = D.θ (ρ (i+1))) ∧ d ≠ 0 ∧
      ρ.symm (I (κ 0))+d = ρ.symm (I (κ 1)) ∧ ρ.symm (I (κ 1))+d = ρ.symm (I (κ 2)) ∧
      ∀ r ≠ κ 1, ∀ s ≠ r, bilinearSectionCoefficient P (r,s) = 0 := by
  obtain ⟨ρ,σ,_,π₀,step,_,_,roots⟩ := branchFiveCycle D
  have move (i) : σ (D.θ (ρ i)) = D.θ (ρ (i+1)) := ((roots _).1).trans (congrArg D.θ (step i))
  obtain ⟨κ,d,nd,left,right,swaps⟩ := bilinearSurfaceOrbit ρ I
  refine ⟨ρ,σ,κ,d,move,nd,left,right,?_⟩
  intro r nr s ns
  by_contra nz
  obtain ⟨η,ν,b,which,out,h₀,h₂⟩ := swaps r nr
  have iter (j : Fin 5) (m : ℕ) : (σ^m) (D.θ (ρ j)) = D.θ (ρ (j+(m:Fin 5))) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,ih,move,Nat.cast_succ,add_assoc]
  obtain ⟨π,τ,hc,_,act⟩ := D.descent (σ^b.val)
  have rot (i : Fin 5) : π i = ρ (ρ.symm i+b) := by
    apply D.distinct
    rw [← (act i).1]
    simpa using iter (ρ.symm i) b.val
  let J := η.toEmbedding.trans I
  let H := conjugateBiSection (RingEquiv.refl ℂ) η P
  let I' := ν.toEmbedding.trans (I.trans π.toEmbedding)
  let Q := conjugateBiSection (σ^b.val).toRingEquiv ν P
  have hh : birationalSection D J H 1 1 := conjugateBirationalSection D I P hp (Equiv.refl _) η
    (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) (RingEquiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp [D.normalized.1]) (fun i => by simp [D.normalized.2])
  have hq : birationalSection D I' Q 1 1 := conjugateBirationalSection D I P hp π ν
    (σ^b.val) τ hc (fun i => (act i).1) (fun i => (act i).2.1) (fun i => (act i).2.2)
  have x : I' 0 = J 0 := (rot _).trans h₀
  have ref : I' 2 = J 2 := (rot _).trans h₂
  have new : I' 1 ∉ Set.range I := by change π _ ∉ _; rwa [rot]
  have missing : J 1 ∉ Set.range I' := by
    rintro ⟨k,he⟩
    fin_cases k
    · exact J.injective.ne (by decide : (0:Fin 3) ≠ 1) (x.symm.trans he)
    · exact new ⟨η 1,he.symm⟩
    · exact J.injective.ne (by decide : (2:Fin 3) ≠ 1) (ref.symm.trans he)
  apply bilinearSurfaceOutgoingImpossible D hD I' J Q H hq hh x.symm ref.symm missing
  have n : bilinearSectionCoefficient H (1,η.symm s) ≠ 0 := by
    simpa only [H,conjugateBilinearCoefficient,which,η.apply_symm_apply,RingEquiv.refl_apply] using nz
  have k : η.symm s ≠ 1 := fun h => ns ((η.apply_symm_apply s).symm.trans ((congrArg η h).trans which))
  have indices : ∀ i : Fin 3, i ≠ 1 → i = 2 ∨ i = 0 := by decide
  rcases indices _ k with h | h
  · exact Or.inl (h ▸ n)
  · exact Or.inr (h ▸ n)

open Fin.NatCast in
/-- Put the five surviving coefficient slots in cyclic order. The row
at each translate is obtained by the corresponding action on the constants,
so its zero pattern is independent of the translate. -/
theorem branchBilinearSurfaceCycle (D : Branch K) (hD : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D I P 1 1) :
    ∃ (R : Equiv.Perm (Fin 5)) (w : Fin 5 → Fin 5 → ℂ),
      (∀ i k, w i k = 0 ↔ w 0 k = 0) ∧
      (w 0 0 ≠ 0 ∨ w 0 1 ≠ 0) ∧ (w 0 2 ≠ 0 ∨ w 0 3 ≠ 0) ∧
      ∀ i, let a j := D.a (R j)
           let b j := D.b (R j)
           let φ := algebraMap ℂ K
           φ (w i 0)*a i*b i + φ (w i 1)*a i*b (i+1) +
             φ (w i 2)*a (i+2)*b (i+1) + φ (w i 3)*a (i+2)*b (i+2) +
               φ (w i 4)*a (i+1)*b (i+1) = 0 := by
  classical
  obtain ⟨ρ,σ,κ,d,move,nd,left,right,off⟩ := branchBilinearSurfaceEndpoints D hD I P hp
  let J := κ.toEmbedding.trans I
  let Q := conjugateBiSection (RingEquiv.refl ℂ) κ P
  have sectionQ : birationalSection D J Q 1 1 := conjugateBirationalSection D I P hp (Equiv.refl _) κ
    (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) (RingEquiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp [D.normalized.1]) (fun i => by simp [D.normalized.2])
  let C₀ (r s : Fin 3) := bilinearSectionCoefficient Q (r,s)
  have zeros (r s : Fin 3) (hr : r ≠ 1) (hs : s ≠ r) : C₀ r s = 0 := by
    change bilinearSectionCoefficient (conjugateBiSection _ _ _) _ = 0
    rw [conjugateBilinearCoefficient,RingEquiv.refl_apply,off _ (κ.injective.ne hr) _ (κ.injective.ne hs)]
  let coeff : Fin 5 → ℂ := ![C₀ 0 0,C₀ 1 0,C₀ 1 2,C₀ 2 2,C₀ 1 1]
  have side (r : Fin 3) (hr : r ≠ 1) : C₀ r r ≠ 0 ∨ C₀ 1 r ≠ 0 := by
    by_contra! bad
    obtain ⟨h₁,h₂⟩ := bad
    let t : Fin 3 := if r = 0 then 2 else 0
    have nt : t ≠ 1 := by dsimp [t]; split <;> decide
    apply branchBilinearPairImpossible D hD.2.2.2 hD.1.ge J Q sectionQ.1 t 1 nt
    apply bilinearSectionRestrictPair Q sectionQ.1.1 t 1 nt
    intro i j outside
    change C₀ i j = 0
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      norm_num [t] at outside <;> norm_num at hr <;> first | exact h₁ | exact h₂ | apply zeros <;> decide
  let o := ρ.symm (J 0)
  let index (i : Fin 5) := o + i*d
  have inj : Function.Injective index := by
    have table : ∀ o d : Fin 5, d ≠ 0 → Function.Injective (fun i : Fin 5 => o+i*d) := by decide
    exact table o d nd
  let R := (Equiv.ofBijective index ⟨inj,Finite.surjective_of_injective inj⟩).trans ρ
  have coord (k : Fin 3) : ρ.symm (J k) = o+(k.val : Fin 5)*d := by
    fin_cases k
    · simp [o]
    · simpa [o,J] using left.symm
    · change ρ.symm (I (κ 2)) = o+2*d
      rw [← right,← left]; simp only [o,J,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,show (2 : Fin 5)*d = d+d from (by fin_cases d <;> decide),add_assoc]
  let γ (i : Fin 5) := σ^(i*d).val
  let w (i : Fin 5) (k : Fin 5) := γ i (coeff k)
  have w₀ (k : Fin 5) : w 0 k = coeff k := by simp [w,γ]
  refine ⟨R,w,fun i k => (map_eq_zero_iff (γ i) (γ i).injective).trans ((congrArg (· = 0) (w₀ k)).symm.to_iff),?_,?_,?_⟩
  · simpa only [w₀,coeff,Matrix.cons_val_zero,Matrix.cons_val_one] using side 0 (by decide)
  · rw [w₀,w₀]
    exact (side 2 (by decide)).symm
  have iter (j : Fin 5) (m : ℕ) : (σ^m) (D.θ (ρ j)) = D.θ (ρ (j+(m:Fin 5))) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,ih,move,Nat.cast_succ,add_assoc]
  intro i
  obtain ⟨π,τ,hc,_,act⟩ := D.descent (γ i)
  have label (k : Fin 3) : π (J k) = R (i+(k.val : Fin 5)) := by
    apply D.distinct
    rw [← (act _).1]
    change (σ^(i*d).val) (D.θ (J k)) = D.θ (ρ (o+(i+(k.val : Fin 5))*d))
    have hh := iter (ρ.symm (J k)) (i*d).val
    simp only [Equiv.apply_symm_apply,Fin.cast_val_eq_self] at hh
    rw [hh,coord,add_mul]
    abel_nf
  have base := sectionAtGenericPoint D J Q sectionQ.1
  rw [bilinearSectionExpansion Q sectionQ.1.1] at base
  simp only [map_add,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,Fintype.sum_prod_type,Fin.sum_univ_three] at base
  have zero (r s : Fin 3) (hr : r ≠ 1) (hs : s ≠ r) : bilinearSectionCoefficient Q (r,s) = 0 := zeros r s hr hs
  rw [zero 0 1 (by decide) (by decide),zero 0 2 (by decide) (by decide),
    zero 2 0 (by decide) (by decide),zero 2 1 (by decide) (by decide)] at base
  simp only [map_zero,zero_mul,add_zero,zero_add] at base
  have eqn := congrArg τ base
  simp only [map_add,map_mul,map_zero,hc,fun j => (act j).2.1,fun j => (act j).2.2,label] at eqn
  change _ = 0
  have l₀ : (0 : Fin 3).val = 0 := rfl
  have l₁ : (1 : Fin 3).val = 1 := rfl
  have l₂ : (2 : Fin 3).val = 2 := rfl
  simp only [l₀,l₁,l₂,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero] at eqn
  field_simp [(D.unitCoords (π 0)).1,(D.unitCoords (π 0)).2] at eqn
  simp [w,coeff,C₀]
  linear_combination eqn

/-- Both signs in the same outgoing center row would give a linear relation
on three independent cone coordinates after dividing by the center b. -/
private theorem surfaceCenterRowImpossible (D : Branch K) (hD : fullProjections D 2)
    (R : Equiv.Perm (Fin 5)) (p q r : ℂ) (hp : p ≠ 0)
    (row : algebraMap ℂ K p*D.a (R 0) + algebraMap ℂ K q*D.a (R 1) +
      algebraMap ℂ K r*D.a (R 2) = 0) : False := by
  let J : Fin 3 ↪ Fin 5 := (Fin.castLEEmb (by decide : 3 ≤ 5)).trans R.toEmbedding
  let S := Finset.univ.map J
  let idx (i : Fin 3) : S := ⟨J i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have ind := (branchCoordinates D D.a (Or.inl rfl) 2 hD.2.1).1 S (by simp [S])
  have lin := (ind.comp idx (fun i j h => J.injective (congrArg Subtype.val h))).linearIndependent
  let w : Fin 3 → ℂ := ![p,q,r]
  have rel : (∑ i : Fin 3, w i • (C (D.a (J i))*X : K[X])) = 0 := by
    have sum : (∑ i : Fin 3, algebraMap ℂ K (w i)*D.a (J i)) = 0 := by
      simpa [Fin.sum_univ_three,w,J] using row
    have result := congrArg (fun v : K => C v*X) sum
    simpa only [Algebra.smul_def,IsScalarTower.algebraMap_eq ℂ K K[X],RingHom.comp_apply,
      algebraMap_eq,map_sum,map_mul,Finset.sum_mul,mul_assoc,map_zero,zero_mul] using result
  exact hp ((Fintype.linearIndependent_iff.mp lin w rel) 0)

/-- The actual orbit has five diagonal recurrences, all with three nonzero
coefficients. The two signs left by the valuation argument are distinguished
using the independent a-coordinates on the original branch. -/
theorem branchBilinearSurfaceDiagonal (D : Branch K) (hD : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D I P 1 1) :
    ∃ (R : Equiv.Perm (Fin 5)) (a b c : Fin 5 → ℂ), (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
      let u (i : Fin 5) := D.a (R i)*D.b (R i)
      ∀ i, a i • u i + b i • u (i+1) + c i • u (i+2) = 0 := by
  obtain ⟨R,w,pattern,left,right,rows⟩ := branchBilinearSurfaceCycle D hD I P hp
  let E := IntermediateField.adjoin ℂ {D.n}
  let n := IntermediateField.AdjoinSimple.gen ℂ D.n
  let Q (i : Fin 5) : E := n-algebraMap ℂ E (D.θ (R i))
  have qn (i) : Q i ≠ 0 := by
    intro h
    change n - algebraMap ℂ E (D.θ (R i)) = 0 at h
    have eqn := congrArg (fun v : E => (v : K)) (sub_eq_zero.mp h)
    change D.n = algebraMap ℂ K (D.θ (R i)) at eqn
    exact hD.2.2.2 (eqn ▸ isAlgebraic_algebraMap (R := ℂ) (A := K) (D.θ (R i)))
  let W (i j k : Fin 5) := algebraMap ℂ E (w i j) * Q k
  have wz (i j k : Fin 5) : W i j k = 0 ↔ w i j = 0 := by simp [W,qn]
  let a (i : Fin 5) := D.a (R i)
  let b (i : Fin 5) := D.b (R i)
  let z (i : Fin 5) := a (i+1)/a i
  have an (i) : a i ≠ 0 := (D.unitCoords _).1
  have bn (i) : b i ≠ 0 := (D.unitCoords _).2
  have zn (i) : z i ≠ 0 := div_ne_zero (an _) (an _)
  have tr : Transcendental E (z 0) := branchRatioTranscendental D hD.2.2.2 hD.1.ge _ _ (R.injective.ne (by decide : (0:Fin 5)+1 ≠ 0))
  have prod : ∏ i, z i = 1 := by
    have perm : (∏ i, a (i+1)) = ∏ i, a i := Equiv.prod_comp (Equiv.addRight (1:Fin 5)) a
    simp only [z,Finset.prod_div_distrib,perm]
    exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => an i)
  let U := D.n-algebraMap ℂ K (D.θ 0)
  have inc (i : Fin 5) : (Q i : K) = U*a i^2*b i := (D.incidence _).symm
  have wt (i j k : Fin 5) : algebraMap E K (W i j k) = algebraMap ℂ K (w i j)*(U*a k^2*b k) := by
    change E.subtype (algebraMap ℂ E (w i j)*Q k) = _
    rw [map_mul]; exact congrArg _ (inc k)
  have zz (i : Fin 5) : i+1+1 = i+2 := by fin_cases i <;> decide
  have eqn (i : Fin 5) :
      algebraMap E K (W i 0 i)*z i + algebraMap E K (W i 1 (i+1))/z i +
      algebraMap E K (W i 2 (i+1))*z (i+1) + algebraMap E K (W i 3 (i+2))/z (i+1) +
      algebraMap E K (W i 4 (i+1)) = 0 := by
    simp only [wt,z,zz]
    have r := rows i
    change algebraMap ℂ K (w i 0)*a i*b i + _ + _ + _ + _ = 0 at r
    field_simp [an]
    dsimp only [a,b] at r ⊢
    linear_combination U*D.a (R (i+1)) * r
  have signs := bilinearSurfaceOppositeSigns (branchSurfaceFunctionField D hD.2.2.2 hD.1) z zn tr prod
    (fun i => W i 0 i) (fun i => W i 1 (i+1)) (fun i => W i 2 (i+1))
    (fun i => W i 3 (i+2)) (fun i => W i 4 (i+1))
    (by intro i; simp [wz,pattern i]) (by simpa only [ne_eq,wz] using left) eqn
  simp only [wz] at signs
  rcases signs with ⟨h₁,h₂⟩ | ⟨h₀,h₃⟩
  · have a₀ := left.resolve_right (not_not.mpr h₁)
    have a₃ := right.resolve_left (not_not.mpr h₂)
    let u (i) := a i*b i
    have diagonal (i : Fin 5) :
        w i 0 • u i + w i 4 • u (i+1) + w i 3 • u (i+2) = 0 := by
      have r := rows i
      simp only [(pattern i 1).mpr h₁,(pattern i 2).mpr h₂,map_zero,zero_mul,add_zero] at r
      simp only [Algebra.smul_def,u,a,b]
      linear_combination r
    refine ⟨R,(fun i => w i 0),(fun i => w i 4),(fun i => w i 3),?_,diagonal⟩
    intro i
    have live := (pattern i 0).not.mpr a₀
    refine ⟨live,?_,(pattern i 3).not.mpr a₃⟩
    intro z₄
    have r := diagonal i
    simp only [z₄,Algebra.smul_def,map_zero,zero_mul,add_zero] at r
    have distinct : R i ≠ R (i+2) := R.injective.ne (by fin_cases i <;> decide)
    apply branchDiagonalProductsDistinct D hD.2.2.2 hD.1.ge (R i) (R (i+2)) distinct (-(w i 3)/(w i 0))
    change u i = _ * u (i+2)
    rw [map_div₀,map_neg]
    field_simp [(map_ne_zero (algebraMap ℂ K)).mpr live]
    linear_combination r
  · exfalso
    have r := rows 0
    simp only [h₀,h₃,map_zero,zero_mul,zero_add,add_zero] at r
    apply surfaceCenterRowImpossible D hD R (w 0 1) (w 0 4) (w 0 2) (left.resolve_left (not_not.mpr h₀))
    apply (mul_eq_zero.mp (show _ * D.b (R 1) = 0 from ?_)).resolve_right (D.unitCoords _).2
    linear_combination r

/-- The parameter line is the actual projective pencil of the five
products. Its affine coordinate together with n generates the branch
field, and is transcendental over ℂ(n). -/
theorem branchBilinearSurfaceParameters (D : Branch K) (hD : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D I P 1 1) :
    ∃ (v : K) (A B : Fin 5 → ℂ) (s t : K), s ≠ 0 ∧ t ≠ 0 ∧
      Transcendental (IntermediateField.adjoin ℂ {D.n}) v ∧
      IntermediateField.adjoin ℂ {D.n,v} = ⊤ ∧
      (∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) ∧
      let q i := D.n-algebraMap ℂ K (D.θ i)
      let u i := algebraMap ℂ K (A i) + algebraMap ℂ K (B i)*v
      ∀ i, surfaceClearedRatios q u i = s*D.a i ∧
        surfaceClearedRatios (fun j => u j^2) q i = t*D.b i := by
  obtain ⟨R,a,b,c,units,rows⟩ := branchBilinearSurfaceDiagonal D hD I P hp
  obtain ⟨⟨A,B,forms,det⟩,gen⟩ := branchDiagonalPencil D hD.2.2.2 hD.1.ge R a b c (fun i => (units i).2.2) rows
  let h (i : Fin 5) := D.a i*D.b i
  let H := h (R 0)
  let v := h (R 1)/H
  have hn : H ≠ 0 := mul_ne_zero (D.unitCoords _).1 (D.unitCoords _).2
  let E := IntermediateField.adjoin ℂ {D.n}
  have tr : Transcendental E v := by
    intro alg
    let T := algebraicClosure E K
    let S := T.restrictScalars ℂ
    have sub : IntermediateField.adjoin ℂ {D.n,v} ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (rfl | h)
      · exact T.algebraMap_mem (IntermediateField.AdjoinSimple.gen ℂ D.n)
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact mem_algebraicClosure_iff.mpr alg
    have z := branchRatioTranscendental D hD.2.2.2 hD.1.ge 0 1 (by decide)
    apply z
    apply mem_algebraicClosure_iff.mp
    exact sub (gen ▸ show D.a 0/D.a 1 ∈ (⊤ : IntermediateField ℂ K) from trivial)
  let A' (i : Fin 5) := A (R.symm i)
  let B' (i : Fin 5) := B (R.symm i)
  let u (i : Fin 5) := algebraMap ℂ K (A' i)+algebraMap ℂ K (B' i)*v
  have val (i : Fin 5) : u i = h i/H := by
    apply (eq_div_iff hn).mpr
    have e := forms (R.symm i)
    simp only [Equiv.apply_symm_apply,Algebra.smul_def] at e
    dsimp only [u,v,A',B']
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn]
    exact e.symm
  obtain ⟨s,t,sn,tn,blocks⟩ := branchDiagonalParameters D hD.2.2.2
  refine ⟨v,A',B',s/H^4,t/H^2,div_ne_zero sn (pow_ne_zero _ hn),div_ne_zero tn (pow_ne_zero _ hn),
    tr,gen,fun i j ne => det _ _ (R.symm.injective.ne ne),?_⟩
  intro q u' i
  have count : (Finset.univ.erase i).card = 4 := by simp
  have prodr : (∏ j ∈ Finset.univ.erase i, u j) = (∏ j ∈ Finset.univ.erase i, h j)/H^4 := by
    simp only [val,Finset.prod_div_distrib,Finset.prod_const,count]
  have eq₁ := (blocks i).1
  have eq₂ := (blocks i).2
  change q i*(∏ j ∈ Finset.univ.erase i, h j) = s*D.a i at eq₁
  change (h i)^2*(∏ j ∈ Finset.univ.erase i, q j) = t*D.b i at eq₂
  change q i*(∏ j ∈ Finset.univ.erase i, u j) = _ ∧ (u i)^2*(∏ j ∈ Finset.univ.erase i, q j) = _
  rw [prodr,val]
  constructor
  · field_simp [hn]; linear_combination eq₁
  · field_simp [hn]; linear_combination eq₂

/-- For every bidegree, the actual branch Hilbert function equals the one
computed with the two five-tuples of bivariate polynomials on the parameter
surface. -/
theorem branchBilinearSurfaceHilbert (D : Branch K) (hD : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D I P 1 1) :
    ∃ A B : Fin 5 → ℂ, (∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0) ∧
      let S := diagonalSurfaceSections D.θ A B
      ∀ l s, biHilbert D.a D.b l s = biHilbert S.1 S.2 l s := by
  obtain ⟨v,A,B,u,w,un,wn,tr,_,det,blocks⟩ := branchBilinearSurfaceParameters D hD I P hp
  obtain ⟨f,fi,fn,fv⟩ := diagonalSurfaceEvaluation D.n v hD.2.2.2 tr
  have const (c : ℂ) : f (C (C c)) = algebraMap ℂ K c := f.commutes c
  refine ⟨A,B,det,fun l s => ?_⟩
  symm
  apply biHilbertScaledImage f fi _ _ _ _ u w un wn _ _ l s
  · intro i
    simpa only [diagonalSurfaceSections,surfaceClearedRatios,map_mul,map_prod,map_sub,fn,const,map_add,fv]
      using (blocks i).1
  · intro i
    simpa only [diagonalSurfaceSections,surfaceClearedRatios,map_mul,map_prod,map_sub,fn,const,map_add,fv,map_pow]
      using (blocks i).2

/-- On the surface, one retained triple and its cyclic orbit suffice for the bilinear section argument. -/
theorem bilinearSurface (D : Branch K) (d : ℕ → ℕ) (h : fullProjections D 2)
    (hm : MixedDegrees D 2 d) (ι : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : birationalSection D ι P 1 1) :
    d 0 = 3 ∧ d 1 = 13 ∧ d 2 = 6 ∧ 4*d 0 + 4*d 1 + d 2 = 70 := by
  obtain ⟨A,B,det,model⟩ := branchBilinearSurfaceHilbert D h ι P hp
  have degree (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
      mixedVolume 2 d r s = 3*(r:ℝ)^2+26*r*s+6*(s:ℝ)^2 := by
    apply tendsto_nhds_unique (hm r s hr hs)
    simpa only [show (2:ℕ).factorial = 2 by decide,Nat.cast_ofNat,model] using
      diagonalSurfaceHilbertLimit D.θ A B D.distinct det r s hr hs
  have one := degree 1 1 (by decide) (by decide)
  have two := degree 2 1 (by decide) (by decide)
  have three := degree 1 2 (by decide) (by decide)
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose] at one two three
  have h₀ : (d 0 : ℝ) = 3 := by linarith
  have h₁ : (d 1 : ℝ) = 13 := by linarith
  have h₂ : (d 2 : ℝ) = 6 := by linarith
  exact_mod_cast (show (d 0 : ℝ) = 3 ∧ (d 1 : ℝ) = 13 ∧ (d 2 : ℝ) = 6 ∧
    4*(d 0 : ℝ)+4*(d 1 : ℝ)+(d 2 : ℝ) = 70 from ⟨h₀,h₁,h₂,by rw [h₀,h₁,h₂]; norm_num⟩)

/- The classification is proved in `SquareFreeQuintic.MinimalCubicSurface`
(declaration `minimalCubicSurface`). Its inner
projection argument uses the affine cone, incidence,
and Chow degree results downstream of this module. It
constructs the two quadrics from the original dimension,
degree, and linear independence hypotheses, then
recovers the two charts over the given ambient field. -/

/-- Nonzero coefficient limits of rescaled boundary restrictions for the same roots and
a fixed paired projection. The function field may vary along the sequence. -/
def ContactBound.{u} (r h l s order : ℕ) : Prop :=
  ∀ (K : ℕ → Type u) [∀ t, Field (K t)] [∀ t, Algebra ℂ (K t)]
    (D : ∀ t, Branch (K t)) (ι : Fin h ↪ Fin 5) (P : ℕ → BiPoly h)
    (z : ℕ → Fin h → ℂ) (scale : ℕ → ℂ) (v : ExponentBox h l s → ℂ),
    (∀ t, (D t).θ = (D 0).θ ∧ fullProjections (D t) r ∧ birationalSection (D t) ι (P t) l s) →
    (∃ B : ℝ, 0 < B ∧ ∀ t i, 1/B ≤ ‖z t i‖ ∧ ‖z t i‖ ≤ B) →
    (∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := l) (s := s) e)) atTop (𝓝 (v e))) → v ≠ 0 → HasJet (l := l) (s := s) v order

/-- The three affine directions of a four-tuple use position two as reference. -/
def branchDirection (D : Branch K) (I : Fin 4 ↪ Fin 5) (z : Fin 4 → ℂ) (i : Fin 4) : K :=
  (algebraMap ℂ K (z 2)/D.a (I 2)) * D.a (I i)/algebraMap ℂ K (z i)

/-- A birational paired projection and a nonvanishing pencil denominator
identify the whole branch field with the field of its three directions. -/
theorem branchSectionField (D : Branch K) (I : Fin 4 ↪ Fin 5) (z : Fin 4 → ℂ)
    (hz : ∀ i, z i ≠ 0) (ha : AlgebraicIndependent ℂ (fun i => C (D.a (I i))*X))
    (htop : pairedField D I = ⊤) (hn : Transcendental ℂ D.n)
    (F B : ℂ[X][X][X]) (hB : B ≠ 0) (θ : ℂ) :
    let φ := algebraMap ℂ K
    let u := branchDirection D I z
    let v := sectionChartEval φ (u 0) (u 3) (u 1)
    v F = (φ θ-D.n)*v B →
      ∃ e : RatFunc (FractionRing ℂ[X][X]) ≃+* K,
        e.toRingHom.comp sectionChartPolynomial = v ∧
        e (sectionChartPolynomial F / sectionChartPolynomial B) = φ θ-D.n := by
  intro φ u v hp
  have vi : Function.Injective v := sectionChartEval_injective _ ha z hz (D.unitCoords _).1
  obtain ⟨f,hf⟩ := sectionChartLift φ (u 0) (u 3) (u 1) vi
  have ev (p) : f (sectionChartPolynomial p) = v p := DFunLike.congr_fun hf p
  have const (c : ℂ) : φ c ∈ Set.range f := by
    refine ⟨sectionChartPolynomial (C (C (C c))),?_⟩
    rw [ev]; simp [v,sectionChartEval]
  let E : IntermediateField ℂ K := { RingHom.fieldRange (K := RatFunc (FractionRing ℂ[X][X])) f with algebraMap_mem' := const }
  have image (p) : v p ∈ E := ⟨_,ev p⟩
  have bne : v B ≠ 0 := fun he => hB (vi (he.trans (map_zero v).symm))
  have ratio : v F/v B = φ θ-D.n := (div_eq_iff bne).mpr hp
  have nm : D.n ∈ E := by
    have he := E.sub_mem (const θ) (E.div_mem (image F) (image B))
    rwa [ratio,sub_sub_cancel] at he
  have neq (c : ℂ) : D.n-φ c ≠ 0 := sub_ne_zero.mpr fun h =>
    hn (h ▸ isAlgebraic_algebraMap c)
  have um (i : Fin 4) : u i ∈ E := by
    have ref : u 2 = 1 := by simp [u,branchDirection,(D.unitCoords _).1,(map_ne_zero φ).mpr (hz 2),φ]
    fin_cases i
    · simpa [v,sectionChartEval] using image (C (C X))
    · simpa [v,sectionChartEval] using image X
    · exact ref ▸ E.one_mem
    · simpa [v,sectionChartEval] using image (C X)
  have an (i : Fin 4) := (D.unitCoords (I i)).1
  have zn (i : Fin 4) : φ (z i) ≠ 0 := (map_ne_zero φ).mpr (hz i)
  have am (i j : Fin 4) : D.a (I i)/D.a (I j) ∈ E := by
    have eqn : u i * φ (z i)/(u j * φ (z j)) = D.a (I i)/D.a (I j) := by
      change (_ * _ / _)*_ / ((_ * _ / _)*_) = _
      rw [div_mul_cancel₀ _ (zn i),div_mul_cancel₀ _ (zn j),mul_div_mul_left _ _ (div_ne_zero (zn 2) (an 2))]
    exact eqn ▸ E.div_mem (E.mul_mem (um i) (const _)) (E.mul_mem (um j) (const _))
  have bm (i j : Fin 4) : D.b (I i)/D.b (I j) ∈ E := by
    let diff (i : Fin 5) := D.n-φ (D.θ i)
    have eqn : diff (I i)/diff (I j)*(D.a (I j)/D.a (I i))^2 = D.b (I i)/D.b (I j) := by
      have hi := D.incidence (I i)
      have hj := D.incidence (I j)
      change diff 0 * _ * _ = diff (I i) at hi
      change diff 0 * _ * _ = diff (I j) at hj
      rw [← hi,← hj]
      field_simp [diff,neq,an,(D.unitCoords _).2]
    rw [← eqn]
    exact E.mul_mem (E.div_mem (E.sub_mem nm (const _)) (E.sub_mem nm (const _))) (pow_mem (am j i) 2)
  have all : pairedField D I ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro p (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
    · exact am i j
    · exact bm i j
  have surj : Function.Surjective f := fun k => all (htop ▸ show k ∈ (⊤ : IntermediateField ℂ K) from trivial)
  let k := FractionRing ℂ[X][X]
  have injective {L : Type} [Field L] (j : L →+* K) : Function.Injective j := j.injective
  refine ⟨RingEquiv.ofBijective f ⟨injective (L := RatFunc k) f,surj⟩,hf,?_⟩
  change f (_ / _) = _
  exact (map_div₀ (G₀ := RatFunc k) (G₀' := K) f _ _).trans ((congrArg₂ _ (ev F) (ev B)).trans ratio)

/-- Compare the two rational presentations on the actual branch, retaining
the upper-order and lower-order tests as separate inputs. -/
theorem branchContactTransition {l : ℕ} (D : Branch K) (hD : fullProjections D 3)
    (I J : Fin 4 ↪ Fin 5) (P H : BiPoly 4) (hP : sectionEquation D I P l 1)
    (hI : pairedField D I = ⊤) (hd : bidegree H l 1)
    (hvan : MvPolynomial.aeval (Sum.elim (D.a ∘ J) (D.b ∘ J)) H = 0) (hJ : pairedField D J = ⊤)
    (shared : ∀ i ≠ 1, J i = I i) (z : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℂ)
    (hden : (externalParameterPolynomial H z (fun _ => 1) 1 l).coeff 0 ≠ 0) :
    let θ := D.θ (J 1)
    let q (i : Fin 4) := θ-D.θ (I i)
    let m := algebraMap ℂ[X][X] (FractionRing ℂ[X][X])
    let F := externalParameterPolynomial P z q s l
    let B := externalParameterPolynomial P z (fun _ => 1) s l
    let w (i : Fin 4) := θ-D.θ (J i)
    let G := externalParameterPolynomial H z w 1 l
    let E := externalParameterPolynomial H z (fun _ => 1) 1 l
    let k := FractionRing ℂ[X][X]
    B.map m ≠ 0 → ∃ e : RatFunc k ≃ₐ[k] RatFunc k,
      e (sectionChartPolynomial G / sectionChartPolynomial E) =
        sectionChartPolynomial F / sectionChartPolynomial B ∧
      G.map m ≠ 0 ∧ X^2 ∣ G.map m ∧ (E.map m).coeff 0 ≠ 0 := by
  intro θ q m F B w G E k base
  have cones (T : Fin 4 ↪ Fin 5) : AlgebraicIndependent ℂ (fun i => C (D.a (T i))*X) := by
    let S := Finset.univ.map T
    have hi := (branchCoordinates D D.a (Or.inl rfl) 3 hD.2.1).1 S (by simp [S])
    let j (i : Fin 4) : S := ⟨T i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    exact hi.comp j fun i l e => T.injective (congrArg Subtype.val e)
  have hB : B ≠ 0 := fun h => base (by simp [h])
  have hE : E ≠ 0 := fun h => hden (by change E.coeff 0 = 0; rw [h,coeff_zero])
  obtain ⟨f,ef,vf⟩ := branchSectionField D I z hz (cones I) hI hD.2.2.2 F B hB θ
    (branchChartPencil D I P hP.1 (sectionAtGenericPoint D I P hP) z hz s θ)
  obtain ⟨g,eg,vg⟩ := branchSectionField D J z hz (cones J) hJ hD.2.2.2 G E hE θ
    (branchChartPencil D J H hd hvan z hz 1 θ)
  have dir (i : Fin 4) (hi : i ≠ 1) : branchDirection D J z i = branchDirection D I z i := by
    simp only [branchDirection,shared 2 (by decide),shared i hi]
  rw [dir 0 (by decide),dir 3 (by decide)] at eg
  obtain ⟨e,ep⟩ := sectionChartTransition _ _ _ _ _ f g ef eg
  have qeq : e (sectionChartPolynomial G / sectionChartPolynomial E) =
      sectionChartPolynomial F / sectionChartPolynomial B := f.injective ((ep _).trans (vg.trans vf.symm))
  have nonzero : algebraMap ℂ K θ - D.n ≠ 0 := sub_ne_zero.mpr fun h => hD.2.2.2 (h ▸ isAlgebraic_algebraMap θ)
  have hG : G.map m ≠ 0 := by
    intro zero
    apply nonzero
    rw [← vg]
    change g (algebraMap k[X] (RatFunc k) (G.map m) / _) = 0
    rw [zero,map_zero (algebraMap k[X] (RatFunc k))]
    exact (congrArg g (zero_div (sectionChartPolynomial E))).trans (map_zero g)
  refine ⟨e,qeq,hG,?_,?_⟩
  · simpa using Polynomial.map_dvd m (complementarySectionDoubleZero H hd z w (sub_self _) 1)
  · rw [coeff_map]
    exact ((injective_iff_map_eq_zero' m).mp (IsFractionRing.injective _ _) _).not.mpr hden

/-- Both charts compute the orders of θ−n over the same two shared directions.
This comparison only uses a pole at the origin of the actual complementary row. -/
theorem branchContactIncompatible {l : ℕ} (D : Branch K) (hD : fullProjections D 3)
    (I J : Fin 4 ↪ Fin 5) (P H : BiPoly 4) (hP : sectionEquation D I P l 1)
    (hI : pairedField D I = ⊤) (hd : bidegree H l 1)
    (hvan : MvPolynomial.aeval (Sum.elim (D.a ∘ J) (D.b ∘ J)) H = 0) (hJ : pairedField D J = ⊤)
    (shared : ∀ i ≠ 1, J i = I i) (z : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℂ)
    (hden : (externalParameterPolynomial H z (fun _ => 1) 1 l).coeff 0 ≠ 0) :
    let θ := D.θ (J 1)
    let q (i : Fin 4) := θ-D.θ (I i)
    let m := algebraMap ℂ[X][X] (FractionRing ℂ[X][X])
    let F := externalParameterPolynomial P z q s l
    let B := externalParameterPolynomial P z (fun _ => 1) s l
    (F.map m).Separable → (B.map m).natDegree ≤ (F.map m).natDegree+1 →
    (B.map m).coeff 0 ≠ 0 → False := by
  intro θ q m F B sep deg bot
  have base : B.map m ≠ 0 := fun zero => bot (by rw [zero,coeff_zero])
  obtain ⟨e,eqn,hn,dvd,unit⟩ := branchContactTransition D hD I J P H hP hI hd hvan hJ shared z hz s hden base
  exact incompatibleSectionCharts e _ _ _ _ sep deg base hn dvd unit eqn

/-- Semilinear permutation transports the single pole row selected for the
complementary coordinate. It suffices to know a monomial in that one row. -/
private theorem conjugatePoleRow (σ : ℂ ≃+* ℂ) (η : Equiv.Perm (Fin 4)) (P : BiPoly 4)
    (row : ∃ m ∈ P.support, m (.inr (η 1)) = 1 ∧ m (.inl (η 1)) = 0) :
    ∃ n ∈ (conjugateBiSection σ η P).support, n (.inr 1) = 1 ∧ n (.inl 1) = 0 := by
  let ψ := Equiv.sumCongr η.symm η.symm
  change ∃ n ∈ (MvPolynomial.rename ψ (MvPolynomial.map σ.toRingHom P)).support, _
  rw [MvPolynomial.support_rename_of_injective ψ.injective,MvPolynomial.support_map_of_injective P σ.injective]
  obtain ⟨m,hm,hb,ha⟩ := row
  have idx (i : Fin 4 ⊕ Fin 4) : m.mapDomain ψ i = m (ψ.symm i) := by
    change m.mapDomain ψ.toEmbedding i = _
    rw [← Finsupp.embDomain_eq_mapDomain ψ.toEmbedding]
    simpa using Finsupp.embDomain_apply_self ψ.toEmbedding m (ψ.symm i)
  exact ⟨_,Finset.mem_image_of_mem _ hm,(idx (.inr 1)).trans hb,(idx (.inl 1)).trans ha⟩

/-- An outgoing b-row ramifies the chart at its own missing root. Its
conjugate chart has the same three shared positions and is unramified at
that external value. -/
theorem bilinearOutgoingImpossible (D : Branch K) (hD : fullProjections D 3)
    (J : Fin 4 ↪ Fin 5) (P : BiPoly 4) (hp : birationalSection D J P 1 1)
    (row : ∃ m ∈ P.support, m (.inr 1) = 1 ∧ m (.inl 1) = 0) : False := by
  classical
  obtain ⟨o,om⟩ : ∃ o, o ∉ Set.range J := by
    by_contra! h
    exact (by decide : ¬ Fintype.card (Fin 5) ≤ Fintype.card (Fin 4)) (Fintype.card_le_of_surjective J h)
  obtain ⟨σ,τ,π,η,hc,_,act,axis,shared,htop⟩ := complementaryPairedField D J o om hp.2
  let I := η.toEmbedding.trans (J.trans π.toEmbedding)
  let Q := conjugateBiSection σ.toRingEquiv η P
  have hQ : birationalSection D I Q 1 1 := conjugateBirationalSection D J P hp π η σ τ hc
    (fun i => (act i).1) (fun i => (act i).2.1) (fun i => (act i).2.2)
  let q (i : Fin 4) := D.θ (J 1)-D.θ (I i)
  have hq (i : Fin 4) : q i ≠ 0 := by
    apply sub_ne_zero.mpr
    apply D.distinct.ne
    by_cases hi : i = 1
    · subst i
      change J 1 ≠ π (J (η 1))
      rw [axis]
      exact fun h => om ⟨1,h⟩
    · change J 1 ≠ π (J (η i))
      rw [shared i hi]
      exact J.injective.ne (Ne.symm hi)
  have dim : 2 ≤ Algebra.trdeg ℂ K := by rw [hD.1]; norm_num
  have N := branchBilinearNonpair D hD.2.2.2 dim I Q hQ.1
  obtain ⟨den,upper⟩ := bilinearExternalOrders Q hQ.1.1 q hq (N q hq) (N _ (fun _ => one_ne_zero))
  have bottom := complementaryDenominatorUnit P hp.1.1 (fun _ => 1) (fun _ => one_ne_zero) 1 one_ne_zero row
  obtain ⟨e,eqn,ng,dbl,unit⟩ := branchContactTransition D hD I J Q P hQ.1 htop hp.1.1
    (sectionAtGenericPoint D J P hp.1) hp.2 (fun i hi => (shared i hi).symm) _ (fun _ => one_ne_zero) 1 bottom den
  let k := FractionRing ℂ[X][X]
  let p := TauCeti.Place.adicOfIrreducible (irreducible_X (R := k))
  have low := complementarySectionOrder _ _ ng dbl unit
  have up := upper (p.map e)
  change (p.map e).ord (sectionChartPolynomial _ / sectionChartPolynomial _) ≤ 1 at up
  rw [← eqn,TauCeti.Place.ord_map_apply] at up
  change 2 ≤ p.ord (sectionChartPolynomial _ / sectionChartPolynomial _) at low
  omega

/-- On the threefold, the boundary restriction is a sum of inverse coordinates. -/
theorem bilinearThreefold (D : Branch K) (h : fullProjections D 3)
    (ι : Fin 4 ↪ Fin 5) (P : BiPoly 4) (hp : birationalSection D ι P 1 1) :
    ∃ c : Fin 4 → ℂ, P = ∑ i, MvPolynomial.C (c i) * MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i) := by
  classical
  let w := bilinearSectionCoefficient P
  have off (i j : Fin 4) (ne : i ≠ j) : w (i,j) = 0 := by
    by_contra nz
    let η := Equiv.swap (1 : Fin 4) i
    have atOne : η 1 = i := Equiv.swap_apply_left ..
    let σ := AlgEquiv.refl (R := ℚ) (A₁ := ℂ)
    let π := Equiv.refl (Fin 5)
    let τ := RingEquiv.refl K
    have moved := conjugateBirationalSection D ι P hp π η σ τ (fun _ => rfl) (fun _ => rfl)
      (fun k => by simp [τ,π,D.normalized.1]) (fun k => by simp [τ,π,D.normalized.2])
    apply bilinearOutgoingImpossible D h _ _ moved
    apply conjugatePoleRow
    refine ⟨bilinearMonomial (i,j),MvPolynomial.mem_support_iff.mpr nz,?_,?_⟩
    · simp [bilinearMonomial,atOne]
    · simp [bilinearMonomial,atOne,ne.symm]
  refine ⟨fun i => w (i,i),?_⟩
  rw [bilinearSectionExpansion P hp.1.1,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_eq_single i (fun j _ ne => by simp [show bilinearSectionCoefficient P (i,j) = 0 from off i j ne.symm]) (by simp)

theorem bilinearBoundaryContact : ContactBound 3 4 1 1 1 := by
  intro K _ _ D ι P z scale v hD _ hlim hv
  choose c hc using fun t => bilinearThreefold (D t) (hD t).2.1 ι (P t) (hD t).2.2
  exact diagonalBoundaryJet P c hc z scale v hlim hv

open Fin.NatCast in
/-- Every nonzero normalized moving (2,1) threefold section has a
nonzero boundary Taylor coefficient of total order at most four. -/
theorem quadraticBoundaryContact : ContactBound 3 4 2 1 4 := by
  intro K _ _ D I P z s v data bounds lim hv
  by_contra noJet
  have bideg (t) := (data t).2.2.1.1
  obtain ⟨d,dn,edges⟩ := quadraticBoundaryExceptionalForm P bideg z s v lim hv noJet
  obtain ⟨ρ,σ,_,_,step,_,_,root⟩ := branchFiveCycle (D 0)
  obtain ⟨η,ν,a,edge,⟨k,otherRow⟩,outside,shared⟩ := quadraticOrbitCharts ρ I d dn
  let I' := η.toEmbedding.trans I
  let H t := conjugateBiSection (RingEquiv.refl ℂ) η (P t)
  let z' t := z t ∘ η
  let ℓ := ρ (ρ.symm (I (ν 1))+a)
  let q (i : Fin 4) := (D 0).θ ℓ - (D 0).θ (I' i)
  have nq (i) : q i ≠ 0 := sub_ne_zero.mpr (fun h => outside ⟨η i,((D 0).distinct h).symm⟩)
  have actual (t : ℕ) : birationalSection (D t) I' (H t) 2 1 :=
    conjugateBirationalSection (D t) I (P t) (data t).2.2 (Equiv.refl _) η
      (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) (RingEquiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun i => by simp [(D t).normalized.1]) (fun i => by simp [(D t).normalized.2])
  obtain ⟨limits,d',nonzero,form⟩ := quadraticReorderedLimit P bideg z s η v d lim edges edge noJet
  have good (u : Fin 4 → ℂ) (hu : u 0 ≠ 0 ∧ u 1 ≠ 0) :=
    quadraticExternalGeneric H (fun t => (actual t).1.1) z' u hu s _ d' nonzero limits form
  have pole := quadraticPoleRow P bideg z s v d lim edges otherRow
  obtain ⟨t,hF,hB,pole⟩ := ((good q ⟨nq 0,nq 1⟩).and ((good (fun _ => 1) ⟨one_ne_zero,one_ne_zero⟩).and pole)).exists
  let A := D t
  have iter (j : Fin 5) (m : ℕ) : (σ^m) ((D 0).θ (ρ j)) = (D 0).θ (ρ (j+(m:Fin 5))) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,ih,(root _).1,step,Nat.cast_succ,add_assoc]
  obtain ⟨π,τ,hc,_,act⟩ := A.descent (σ^a.val)
  have rot (i : Fin 5) : π i = ρ (ρ.symm i+a) := by
    apply A.distinct
    rw [← (act i).1]
    change (σ^a.val) ((D t).θ i) = (D t).θ _
    rw [(data t).1]
    simpa using iter (ρ.symm i) a.val
  let J := ν.toEmbedding.trans (I.trans π.toEmbedding)
  let Q := conjugateBiSection (σ^a.val).toRingEquiv ν (P t)
  have comp : birationalSection A J Q 2 1 := conjugateBirationalSection A I (P t) (data t).2.2 π ν
    (σ^a.val) τ hc (fun i => (act i).1) (fun i => (act i).2.1) (fun i => (act i).2.2)
  obtain ⟨B,hBpos,zb⟩ := bounds
  have nz (i) : z' t i ≠ 0 := by
    intro he
    have bound := (zb t (η i)).1
    change z t (η i) = 0 at he
    rw [he,norm_zero] at bound
    exact (not_lt_of_ge bound) (one_div_pos.mpr hBpos)
  have den := complementaryDenominatorUnit Q comp.1.1 (z' t) nz 1 one_ne_zero
    (conjugatePoleRow (σ^a.val).toRingEquiv ν (P t) pole)
  have eq : (fun i => A.θ (J 1)-A.θ (I' i)) = q := by
    change (fun i => (D t).θ (π (I (ν 1))) - (D t).θ (I' i)) = _
    rw [rot,(data t).1]
  have obstruction := branchContactIncompatible A (data t).2.1 I' J (H t) Q (actual t).1 (actual t).2
    comp.1.1 (sectionAtGenericPoint A J Q comp.1) comp.2 (fun i hi => (rot _).trans (shared i hi))
    (z' t) nz (s t) den
  dsimp only at obstruction hF hB
  rw [eq] at obstruction
  exact obstruction hF.2.2 (by rw [hF.1,hB.1]; decide) hB.2.1

/-- The exceptional seven-jet cannot occur on a moving birational (4,1)
section. The two charts give conflicting orders for the same function. -/
theorem quarticBoundaryContact : ContactBound 3 4 4 1 7 := by
  intro K _ _ D ι P z scale v hD hz hlim hv
  by_contra h
  obtain ⟨a,ha,hline⟩ := (quarticBoundaryLimitJets P (fun t => (hD t).2.2.1.1)
    z scale v hlim hv).2 h
  have outside : ¬ Function.Surjective ι := fun h =>
    (by decide : ¬ Fintype.card (Fin 5) ≤ Fintype.card (Fin 4)) (Fintype.card_le_of_surjective _ h)
  obtain ⟨ℓ,hℓ⟩ := Classical.not_forall.mp outside
  let q (i : Fin 4) := (D 0).θ ℓ - (D 0).θ (ι i)
  have hq (i : Fin 4) : q i ≠ 0 :=
    sub_ne_zero.mpr (fun he => hℓ ⟨i,((D 0).distinct he).symm⟩)
  have hgen := exceptionalExternalGeneric P (fun t => (hD t).2.2.1.1) z q
    ⟨hq 0,hq 1⟩ scale v ha hlim hline
  have hone := exceptionalExternalGeneric P (fun t => (hD t).2.2.1.1) z (fun _ => 1)
    ⟨one_ne_zero,one_ne_zero⟩ scale v ha hlim hline
  have hrows := exceptionalFourPoleRows P (fun t => (hD t).2.2.1.1) z scale v ha hlim hline
  obtain ⟨B,hB,hzB⟩ := hz
  have hz0 (t i) : z t i ≠ 0 := by
    intro zero
    have bound := (hzB t i).1
    rw [zero,norm_zero] at bound
    exact (not_lt_of_ge bound) (one_div_pos.mpr hB)
  obtain ⟨t,hf,hb,hr⟩ := (hgen.and (hone.and hrows)).exists
  have hp := (hD t).2.2.1
  obtain ⟨σ,τ,π,η,hc,_,hπ,hnew,hshared,hfield⟩ := complementaryPairedField
    (D t) ι ℓ hℓ (hD t).2.2.2
  let J := η.toEmbedding.trans (ι.trans π.toEmbedding)
  obtain ⟨H,hd,hvan,hunit⟩ := conjugateSectionRows (D t) ι (P t) hp σ τ π η hc
    (fun i => (hπ i).2.1) (fun i => (hπ i).2.2) hr
  have eq : (fun i => (D t).θ (J 1)-(D t).θ (ι i)) = q := by
    change (fun i => (D t).θ (π (ι (η 1))) - (D t).θ (ι i)) = _
    rw [hnew,(hD t).1]
  have obstruction := branchContactIncompatible (D t) (hD t).2.1 ι J (P t) H hp (hD t).2.2.2 hd hvan
    hfield hshared (z t) (hz0 t) (scale t) (hunit (z t) 1 (hz0 t) one_ne_zero)
  dsimp only at obstruction hf hb
  rw [eq] at obstruction
  exact obstruction hf.2.2.2 (by have := hf.1; have := hb.2.1; omega) hb.2.2.1

open Fin.NatCast in
/-- Every nonzero normalized moving (1,2) surface section
has a nonzero Taylor coefficient of order at most four. -/
theorem surfaceBoundaryContact : ContactBound 2 3 1 2 4 := by
  intro K _ _ D I P z scale v data bounds lim hv
  by_contra noJet
  obtain ⟨d,dn,edge⟩ := surfaceBoundaryExceptionalForm P (fun t => (data t).2.2.1.1)
    z scale v lim hv noJet
  obtain ⟨ρ,σ,_,π₀,step,_,_,root⟩ := branchFiveCycle (D 0)
  obtain ⟨η,ν,a,shape,xpos,refpos,outside⟩ := surfaceOrbitCharts ρ I d dn
  let I' := η.toEmbedding.trans I
  let H (t : ℕ) := conjugateBiSection (RingEquiv.refl ℂ) η (P t)
  let z' (t : ℕ) := z t ∘ η
  let ℓ := ρ (ρ.symm (I (ν 1))+a)
  let q (i : Fin 3) := (D 0).θ ℓ - (D 0).θ (I' i)
  have nq (i : Fin 3) : q i ≠ 0 := sub_ne_zero.mpr (fun h => outside ⟨η i,((D 0).distinct h).symm⟩)
  have diffq : q 1 ≠ q 2 := fun h => (by decide : (1:Fin 3) ≠ 2)
    (I'.injective ((D 0).distinct (sub_right_injective h)))
  have actual (t : ℕ) : birationalSection (D t) I' (H t) 1 2 := by
    have h := conjugateBirationalSection (D t) I (P t) (data t).2.2 (Equiv.refl _) η
      (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) (RingEquiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun i => by simp [(D t).normalized.1]) (fun i => by simp [(D t).normalized.2])
    exact h
  obtain ⟨limits,d',edges,pattern⟩ := surfaceReorderedLimit P z scale v d η lim edge shape
  have good := surfaceExternalGeneric H (fun t => (actual t).1.1) z' q nq diffq scale _ d' limits edges pattern
  obtain ⟨t,deg,bot,sep⟩ := good.exists
  let A := D t
  have iter (j : Fin 5) (m : ℕ) : (σ^m) ((D 0).θ (ρ j)) = (D 0).θ (ρ (j+(m:Fin 5))) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',AlgEquiv.mul_apply,ih,(root _).1,step,Nat.cast_succ,add_assoc]
  obtain ⟨π,τ,hc,_,act⟩ := A.descent (σ^a.val)
  have rot (i : Fin 5) : π i = ρ (ρ.symm i+a) := by
    apply A.distinct
    rw [← (act i).1]
    change (σ^a.val) ((D t).θ i) = (D t).θ _
    rw [(data t).1]
    simpa using iter (ρ.symm i) a.val
  let J := ν.toEmbedding.trans (I.trans π.toEmbedding)
  let Q := conjugateBiSection (σ^a.val).toRingEquiv ν (P t)
  have comp : birationalSection A J Q 1 2 := conjugateBirationalSection A I (P t) (data t).2.2 π ν
    (σ^a.val) τ hc (fun i => (act i).1) (fun i => (act i).2.1) (fun i => (act i).2.2)
  have jx : J 0 = I' 0 := (rot _).trans xpos
  have jr : J 2 = I' 2 := (rot _).trans refpos
  have w : (fun i => A.θ (J 1)-A.θ (I' i)) = q := by
    change (fun i => (D t).θ (π (I (ν 1)))-(D t).θ (I' i)) = _
    rw [(data t).1,rot]
  obtain ⟨B,hB,hbound⟩ := bounds
  have hunit (i : Fin 3) : z' t i ≠ 0 := by
    intro zero
    have h := (hbound t (η i)).1
    change z t (η i) = 0 at zero
    rw [zero,norm_zero] at h
    exact (one_div_pos.mpr hB).not_ge h
  have bad := surfaceBranchIncompatible A I' J (H t) Q (actual t) comp jx jr (data t).2.1.2.2.2
    ((data t).2.1.1.ge) (z' t) hunit (scale t)
  rw [w] at bad
  exact bad deg bot sep

/-- Contact bounds for the four low-bidegree section families, including their normalized moving limits. -/
theorem lowBidegreeContact : ContactBound 3 4 1 1 1 ∧ ContactBound 3 4 2 1 4 ∧
    ContactBound 2 3 1 2 4 ∧ ContactBound 3 4 4 1 7 := by
  exact ⟨bilinearBoundaryContact, quadraticBoundaryContact, surfaceBoundaryContact, quarticBoundaryContact⟩

end
end SquareFreeQuintic
