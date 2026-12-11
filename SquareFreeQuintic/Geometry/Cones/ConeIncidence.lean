/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.MovingBoundary
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.LaurentCoordinates
import Mathlib.Tactic

/-! The incidence ideals, with two pivot product coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

def productCoordinate {h : ℕ} (i : Fin h) : BiPoly h :=
  MvPolynomial.X (.inl i) ^ 2 * MvPolynomial.X (.inr i)

/-- All linear relations cutting the product vector down to the span of 1 and θ. -/
def ambientIdeal (θ : Fin 5 → ℂ) {h : ℕ} (ι : Fin h ↪ Fin 5) : Ideal (BiPoly h) :=
  Ideal.span {P | ∃ c : Fin h → ℂ, (∑ i, c i) = 0 ∧ (∑ i, c i * θ (ι i)) = 0 ∧
    P = ∑ i, MvPolynomial.C (c i) * productCoordinate i}

/-- Affine interpolation in the two pivot coordinates. -/
def incidenceWeight {h : ℕ} (θ : Fin h → ℂ) (o j i : Fin h) : ℂ :=
  (θ i-θ o)/(θ j-θ o)

/-- Solve Uᵢ = aᵢ²bᵢ as a linear combination of Uₒ and Uⱼ. -/
def incidenceRelation {h : ℕ} (θ : Fin h → ℂ) (o j i : Fin h) : BiPoly h :=
  productCoordinate i - C (1-incidenceWeight θ o j i)*productCoordinate o -
    C (incidenceWeight θ o j i)*productCoordinate j

def partialIncidenceIdeal {h : ℕ} (θ : Fin h → ℂ) (o j : Fin h) (s : Finset (Fin h)) :
    Ideal (BiPoly h) := Ideal.span (incidenceRelation θ o j '' (s : Set (Fin h)))

theorem ambientIdeal_pivots (θ : Fin 5 → ℂ) {h : ℕ} (ι : Fin h ↪ Fin 5)
    (o j : Fin h) (hne : θ (ι j) ≠ θ (ι o)) :
    ambientIdeal θ ι = partialIncidenceIdeal (θ ∘ ι) o j ((univ.erase o).erase j) := by
  classical
  let t := θ ∘ ι
  let w := incidenceWeight t o j
  have nz : t j-t o ≠ 0 := sub_ne_zero.mpr hne
  let F := incidenceRelation t o j
  let s := (univ.erase o).erase j
  let I := partialIncidenceIdeal t o j s
  have pivO : F o = 0 := by simp [F,incidenceRelation,incidenceWeight]
  have pivJ : F j = 0 := by simp [F,incidenceRelation,incidenceWeight,nz]
  have mem (i : Fin h) : F i ∈ I := by
    by_cases h : i = o
    · simp [h,pivO]
    by_cases g : i = j
    · simp [g,pivJ]
    exact Ideal.subset_span ⟨i,by simp [s,h,g],rfl⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨c,h₀,hθ,rfl⟩
    have weights : ∑ i, c i*w i = 0 := by
      simp only [w,incidenceWeight,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,h₀,zero_mul]
      simp [t,hθ]
    have sumRel := I.sum_mem (t := univ) (fun i _ => I.mul_mem_left (C (c i)) (mem i))
    have eqn : (∑ i, C (c i)*F i) = ∑ i, C (c i)*productCoordinate i := by
      dsimp only [w] at weights
      simp only [F,incidenceRelation,mul_sub,
        ← mul_assoc,← map_mul,sum_sub_distrib,← sum_mul,← map_sum,weights,h₀,zero_mul,sub_self,map_zero,sub_zero]
    exact eqn ▸ sumRel
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    let c := Pi.single (M := fun _ : Fin h => ℂ) i (1:ℂ) - Pi.single (M := fun _ : Fin h => ℂ) o (1-w i) - Pi.single (M := fun _ : Fin h => ℂ) j (w i)
    have eval {R : Type} [CommRing R] [Algebra ℂ R] (v : Fin h → R) :
        (∑ k, algebraMap ℂ R (c k)*v k) =
          v i - algebraMap ℂ R (1-w i)*v o - algebraMap ℂ R (w i)*v j := by
      classical
      have one (k : Fin h) (x : ℂ) :
          (∑ m, algebraMap ℂ R (Pi.single (M := fun _ : Fin h => ℂ) k x m)*v m) = algebraMap ℂ R x * v k := by
        rw [sum_eq_single k (fun m _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
        simp
      simp only [c,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib,one,map_one,one_mul]
    apply Ideal.subset_span
    refine ⟨c,?_,?_,?_⟩
    · simpa using eval (R := ℂ) (fun _ => 1)
    · have lin := eval (R := ℂ) t
      change ∑ k, c k*t k = _
      rw [show (∑ k, c k*t k) = t i-(1-w i)*t o-w i*t j from lin]
      dsimp [w,incidenceWeight]; field_simp; ring
    · exact (eval (R := BiPoly h) productCoordinate).symm

private abbrev productValueRing (h : ℕ) := MvPolynomial (Fin h) ℂ

private def productValue {h : ℕ} (θ : Fin h → ℂ) (o j : Fin h) (s : Finset (Fin h))
    (i : Fin h) : productValueRing h :=
  if i ∈ s then C (1-incidenceWeight θ o j i)*X o+C (incidenceWeight θ o j i)*X j else X i

private abbrev extendCoefficients (h : ℕ) :=
  MvPolynomial.map (C : ℂ →+* productValueRing h) (σ := Fin h ⊕ Fin h)

/-- Introducing free product coordinates and eliminating them preserves the
ideal after adjoining any further equations in the original variables. -/
private theorem incidenceContract {h : ℕ} (θ : Fin h → ℂ) (o j : Fin h) (s : Finset (Fin h))
    (ho : o ∉ s) (hj : j ∉ s) (A : Ideal (BiPoly h)) :
    partialIncidenceIdeal θ o j s ⊔ A =
      (Ideal.span (Set.range (OAI.QuarticPowerFree.pairRelation 2 (productValue θ o j s))) ⊔
        A.map (extendCoefficients h)).comap (extendCoefficients h) := by
  classical
  let q := productValue θ o j s
  let w := incidenceWeight θ o j
  let rel := OAI.QuarticPowerFree.pairRelation 2 q
  let J := Ideal.span (Set.range rel)
  let inc := extendCoefficients h
  let back := MvPolynomial.eval₂Hom (MvPolynomial.aeval (R := ℂ) productCoordinate).toRingHom
    (X : Fin h ⊕ Fin h → BiPoly h)
  have leftInv : back.comp inc = RingHom.id (BiPoly h) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [back,inc,extendCoefficients]
    · intro i; simp [back,inc,extendCoefficients]
  let I := partialIncidenceIdeal θ o j s
  have pivot (i : Fin h) : rel i ∈ J := Ideal.subset_span ⟨i,rfl⟩
  have forward : I ≤ J.comap inc := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have m := J.sub_mem (J.sub_mem (pivot i) (J.mul_mem_left (C (C (1-w i))) (pivot o)))
      (J.mul_mem_left (C (C (w i))) (pivot j))
    change inc _ ∈ J
    convert m using 1
    simp [inc,extendCoefficients,incidenceRelation,productCoordinate,rel,
      OAI.QuarticPowerFree.pairRelation,q,productValue,show i ∈ s from hi,ho,hj,w]; ring
  have backward : J ≤ I.comap back := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change back (rel i) ∈ I
    by_cases hi : i ∈ s
    · have mem : incidenceRelation θ o j i ∈ I := Ideal.subset_span ⟨i,hi,rfl⟩
      simpa [back,rel,OAI.QuarticPowerFree.pairRelation,q,productValue,hi,productCoordinate,
        incidenceRelation,sub_add_eq_sub_sub] using mem
    · simp [back,rel,OAI.QuarticPowerFree.pairRelation,q,productValue,hi,productCoordinate]
  change I ⊔ A = (J ⊔ A.map inc).comap inc
  apply le_antisymm (sup_le (forward.trans (Ideal.comap_mono le_sup_left))
    ((Ideal.le_comap_map).trans (Ideal.comap_mono le_sup_right)))
  have sub : J ⊔ A.map inc ≤ (I ⊔ A).comap back := by
    apply sup_le (backward.trans (Ideal.comap_mono le_sup_left))
    rw [Ideal.map_le_iff_le_comap,Ideal.comap_comap,leftInv,Ideal.comap_id]
    exact le_sup_right
  intro p hp
  have m : back (inc p) ∈ I ⊔ A := sub hp
  rwa [← RingHom.comp_apply,leftInv,RingHom.id_apply] at m

/-- Every subset of the nonpivot equations is prime. This uses the pair
ideal theorem of OpenAI Math at power two with nonzero polynomial
parameters, specialized to the linear interpolation of the two pivots. -/
theorem partialIncidencePrime {h : ℕ} (θ : Fin h → ℂ) (o j : Fin h) (s : Finset (Fin h))
    (ho : o ∉ s) (hj : j ∉ s) : (partialIncidenceIdeal θ o j s).IsPrime := by
  have gen := incidenceContract θ o j s ho hj ⊥
  simp only [Ideal.map_bot,sup_bot_eq] at gen
  rw [gen]
  refine Ideal.IsPrime.comap _ (hK := ?_)
  apply OAI.QuarticPowerFree.pair_ideal_isPrime
  intro i eqn
  have atOne := congrArg (MvPolynomial.eval (fun _ : Fin h => (1:ℂ))) eqn
  by_cases hi : i ∈ s <;> simp [productValue,hi] at atOne

/-- The left coordinate boundary is prime, including over the zero-product
locus. The pair-ideal boundary theorem of OpenAI Math is used at power two
in the polynomial parameter ring with the selected left coordinate set to zero. -/
theorem ambientCoordinateBoundaryPrime {h : ℕ} (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5)
    (distinct : Function.Injective θ) (i j : Fin h) (ne : j ≠ i) :
    (ambientIdeal θ ι ⊔ Ideal.span {X (.inl i)}).IsPrime := by
  classical
  let t := θ ∘ ι
  let S := (univ.erase i).erase j
  have hi : i ∉ S := by simp [S]
  have hj : j ∉ S := by simp [S]
  have ti : Function.Injective t := distinct.comp ι.injective
  rw [ambientIdeal_pivots θ ι i j (ti.ne ne),incidenceContract t i j S hi hj]
  refine Ideal.IsPrime.comap _ (hK := ?_)
  rw [Ideal.map_span,Set.image_singleton,show extendCoefficients h (X (.inl i)) = X (.inl i) from MvPolynomial.map_X ..]
  let B : Ideal (productValueRing h) := Ideal.span {X i}
  have : B.IsPrime := (Ideal.span_singleton_prime (X_ne_zero i)).mpr prime_X
  apply OAI.QuarticPowerFree.pair_boundary_ideal_isPrime (by decide : 0 < 2)
    (productValue t i j S) (Ideal.Quotient.mk B) i
  · simp [productValue,hi,Ideal.mk_ker,B]
  · intro k hk hz
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    let ev := MvPolynomial.eval (fun u : Fin h => if u = i then (0:ℂ) else 1)
    have zero := congrArg ev hv
    have wt : incidenceWeight t i j k ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (ti.ne hk)) (sub_ne_zero.mpr (ti.ne ne))
    by_cases mem : k ∈ S <;> simp [ev,productValue,mem,ne,hk,wt] at zero

/-- Each left coordinate is a prime element in the ambient ring. -/
theorem ambientLeftPrime {h : ℕ} (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5)
    (distinct : Function.Injective θ) (i j : Fin h) (ne : j ≠ i) :
    Prime (Ideal.Quotient.mk (ambientIdeal θ ι) (X (.inl i))) := by
  let I := ambientIdeal θ ι
  let q := Ideal.Quotient.mk I
  let a : BiPoly h := X (.inl i)
  let ev := MvPolynomial.eval (fun _ : Fin h ⊕ Fin h => (1:ℂ))
  have le : I ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c,hc,_,rfl⟩
    change ev _ = 0
    simpa [ev,productCoordinate] using hc
  have nz : q a ≠ 0 := by
    intro bad
    have contra : ev a = 0 := le (Ideal.Quotient.eq_zero_iff_mem.mp bad)
    simp [ev,a] at contra
  have : (I ⊔ Ideal.span {a}).IsPrime := ambientCoordinateBoundaryPrime θ ι distinct i j ne
  have pq := Ideal.isPrime_map_quotientMk_of_isPrime (I := I) (p := I ⊔ Ideal.span {a}) le_sup_left
  apply (Ideal.span_singleton_prime nz).mp
  simpa only [Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_span,Set.image_singleton] using pq

/-- After cancelling the prime factors that have been inverted, the
principal ideal of the remaining factor is already saturated. -/
theorem contractPrincipalAfterCancellation {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    (T : Finset R) (prime : ∀ x ∈ T, Prime x) (F : R) (hn : F ≠ 0) :
    let S := Submonoid.closure (T : Set R)
    ∃ e ∈ S, ∃ G : R, G ≠ 0 ∧ F = e*G ∧ (∀ x ∈ T, ¬ x ∣ G) ∧
      Ideal.comap (algebraMap R (Localization S))
        ((Ideal.span {F}).map (algebraMap R (Localization S))) = Ideal.span {G} := by
  intro S
  obtain ⟨e,he,G,gn,fac,reduced⟩ := OAI.QuarticPowerFree.extract_finite_nonunit_factors T
    (fun x hx => (prime x hx).not_isUnit) hn
  refine ⟨e,he,G,gn,fac,reduced,?_⟩
  have unit := IsLocalization.map_units (Localization S) (⟨e,he⟩ : S)
  rw [fac,Ideal.map_span,Set.image_singleton,map_mul,Ideal.span_singleton_mul_left_unit unit,
    ← Set.image_singleton,← Ideal.map_span]
  exact OAI.QuarticPowerFree.principal_under_map_coordinates (S := Localization S) (T : Set R) G prime reduced

/-- Setting all a-coordinates to one and only bᵢ to one separates the
next nonpivot relation from the ideal of all preceding relations. -/
theorem incidenceRelation_notMem {h : ℕ} (θ : Fin h → ℂ) (o j i : Fin h) (s : Finset (Fin h))
    (hi : i ∉ s) (ho : i ≠ o) (hj : i ≠ j) : incidenceRelation θ o j i ∉ partialIncidenceIdeal θ o j s := by
  classical
  let f := MvPolynomial.eval (Sum.elim (fun _ : Fin h => (1:ℂ)) (Pi.single (M := fun _ : Fin h => ℂ) i (1:ℂ)))
  have value (k : Fin h) : f (productCoordinate k) = Pi.single (M := fun _ : Fin h => ℂ) i 1 k := by simp [f,productCoordinate]
  have pivO : (Pi.single (M := fun _ : Fin h => ℂ) i (1:ℂ)) o = 0 := Pi.single_eq_of_ne ho.symm _
  have pivJ : (Pi.single (M := fun _ : Fin h => ℂ) i (1:ℂ)) j = 0 := Pi.single_eq_of_ne hj.symm _
  have relation (k : Fin h) : f (incidenceRelation θ o j k) = Pi.single (M := fun _ : Fin h => ℂ) i 1 k := by
    simp only [incidenceRelation,map_sub,map_mul,value,pivO,pivJ,mul_zero,sub_zero]
  have sub : partialIncidenceIdeal θ o j s ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact (relation k).trans (Pi.single_eq_of_ne (fun (e : k = i) => hi (e ▸ (show k ∈ s from hk))) _)
  intro mem
  have bad : f (incidenceRelation θ o j i) = 0 := sub mem
  simp [relation] at bad

end
end SquareFreeQuintic
