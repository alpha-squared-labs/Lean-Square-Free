/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSpecialization
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftSection
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! A pair of linear forms in all three retained coordinates of a centre cut. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

private def centreCombination (I : Fin 3 ↪ Fin 5) (c : Fin 6 → ℂ) : Fin 2 → A :=
  ![C (c 0)*X (I 0) + C (c 1)*X (I 1) + C (c 2)*X (I 2),
    C (c 3)*X (I 0) + C (c 4)*X (I 1) + C (c 5)*X (I 2)]

private def centrePairFamily (I : Fin 3 ↪ Fin 5) : Fin 2 → MvPolynomial (Fin 6) A :=
  ![C (X (I 0))*X 0 + C (X (I 1))*X 1 + C (X (I 2))*X 2,
    C (X (I 0))*X 3 + C (X (I 1))*X 4 + C (X (I 2))*X 5]

private theorem centreCombinationValue (I : Fin 3 ↪ Fin 5) (c : Fin 6 → ℂ) (j : Fin 2) :
    eval (algebraMap ℂ A ∘ c) (centrePairFamily I j) = centreCombination I c j := by
  fin_cases j <;> simp [centrePairFamily,centreCombination,mul_comm,algebraMap_eq]

private def centrePairMinor {R : Type*} [CommRing R] (c : Fin 6 → R) : R := c 1*c 5-c 2*c 4

private def centrePairNumerators {R : Type*} [CommRing R] (c : Fin 6 → R) : Fin 2 → R :=
  ![c 2*c 3-c 5*c 0,c 4*c 0-c 1*c 3]

private def centrePairTarget (c : Fin 6 → ℂ) (i : Fin 2) :=
  centrePairNumerators c i / centrePairMinor c

private theorem centreCombinationIdeal (I : Fin 3 ↪ Fin 5) (c : Fin 6 → ℂ)
    (live : centrePairMinor c ≠ 0) :
    let s := centrePairTarget c
    Ideal.span {centreCombination I c 0,centreCombination I c 1} =
      Ideal.span {tripleFibreHyperplane I s 0,tripleFibreHyperplane I s 1} := by
  intro s
  let g := tripleFibreHyperplane I s 0
  let f := tripleFibreHyperplane I s 1
  let a := centreCombination I c 0
  let b := centreCombination I c 1
  have h₀ : c 0 = -(c 1*s 0+c 2*s 1) := by
    simp only [s,centrePairTarget,centrePairNumerators,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp [live]
    unfold centrePairMinor
    ring
  have h₁ : c 3 = -(c 4*s 0+c 5*s 1) := by
    simp only [s,centrePairTarget,centrePairNumerators,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp [live]
    unfold centrePairMinor
    ring
  have row₀ : a = C (c 1)*g+C (c 2)*f := by
    change C (c 0)*X (I 0) + C (c 1)*X (I 1) + C (c 2)*X (I 2) = _
    rw [h₀,map_neg,map_add,map_mul,map_mul]
    simp only [g,f,tripleFibreHyperplane,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
    ring
  have row₁ : b = C (c 4)*g+C (c 5)*f := by
    change C (c 3)*X (I 0) + C (c 4)*X (I 1) + C (c 5)*X (I 2) = _
    rw [h₁,map_neg,map_add,map_mul,map_mul]
    simp only [g,f,tripleFibreHyperplane,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
    ring
  let L := Ideal.span ({a,b} : Set A)
  let M := Ideal.span ({g,f} : Set A)
  have ain : a ∈ L := Ideal.subset_span (by simp)
  have bin : b ∈ L := Ideal.subset_span (by simp)
  have gin : g ∈ M := Ideal.subset_span (by simp)
  have fin : f ∈ M := Ideal.subset_span (by simp)
  change L = M
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|rfl)
    · rw [row₀]
      exact M.add_mem (M.mul_mem_left _ gin) (M.mul_mem_left _ fin)
    · rw [row₁]
      exact M.add_mem (M.mul_mem_left _ gin) (M.mul_mem_left _ fin)
  · have unit : IsUnit (C (σ := Fin 5) (centrePairMinor c)) := (isUnit_iff_ne_zero.mpr live).map C
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl)
    · apply (L.mul_unit_mem_iff_mem unit).mp
      have eq : g*C (centrePairMinor c) = C (c 5)*a-C (c 2)*b := by
        rw [row₀,row₁]
        simp only [centrePairMinor,map_sub,map_mul]
        ring
      rw [eq]
      exact L.sub_mem (L.mul_mem_left _ ain) (L.mul_mem_left _ bin)
    · apply (L.mul_unit_mem_iff_mem unit).mp
      have eq : f*C (centrePairMinor c) = C (c 1)*b-C (c 4)*a := by
        rw [row₀,row₁]
        simp only [centrePairMinor,map_sub,map_mul]
        ring
      rw [eq]
      exact L.sub_mem (L.mul_mem_left _ bin) (L.mul_mem_left _ ain)

private theorem centrePairTargetOpen (d : MvPolynomial (Fin 2) ℂ) (nd : d ≠ 0) :
    ∃ D : MvPolynomial (Fin 6) ℂ, D ≠ 0 ∧ ∀ c : Fin 6 → ℂ, aeval c D ≠ 0 →
      centrePairMinor c ≠ 0 ∧ aeval (centrePairTarget c) d ≠ 0 := by
  obtain ⟨H,degree,drop⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin 3) (p := d) le_rfl
  let m : MvPolynomial (Fin 6) ℂ := centrePairMinor X
  let v : Fin 3 → MvPolynomial (Fin 6) ℂ := (0 : Fin 3).insertNth m (centrePairNumerators X)
  let D : MvPolynomial (Fin 6) ℂ := m * aeval v H
  have value (c : Fin 6 → ℂ) : aeval c D =
      centrePairMinor c * aeval ((0 : Fin 3).insertNth (centrePairMinor c) (centrePairNumerators c)) H := by
    have mval : aeval c m = centrePairMinor c := by simp [m,centrePairMinor]
    have vval : (fun i => aeval c (v i)) = (0 : Fin 3).insertNth (centrePairMinor c) (centrePairNumerators c) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [v,Fin.insertNth_zero',Fin.cons_zero] using mval
      · simp only [v,Fin.insertNth_zero',Fin.cons_succ]
        fin_cases j <;> simp [centrePairNumerators]
    rw [show D = m * aeval v H from rfl,map_mul,mval,comp_aeval_apply,vval]
  have target (c : Fin 6 → ℂ) (mc : centrePairMinor c ≠ 0) : aeval c D =
      centrePairMinor c * (centrePairMinor c ^ d.totalDegree * aeval (centrePairTarget c) d) := by
    have scaled : (0 : Fin 3).insertNth (centrePairMinor c) (centrePairNumerators c) =
        centrePairMinor c • (0 : Fin 3).insertNth 1 (centrePairTarget c) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_zero',Fin.cons_zero,Pi.smul_apply,smul_eq_mul,mul_one]
      · simp only [Fin.insertNth_zero',Fin.cons_succ,Pi.smul_apply,smul_eq_mul,centrePairTarget]
        rw [mul_comm,div_mul_cancel₀ _ mc]
    rw [value,scaled,degree.aeval_smul_of_algebra,smul_eq_mul,←TauCeti.aeval_dehomogenize,drop]
  have hasValue : ∃ s : Fin 2 → ℂ, aeval s d ≠ 0 := by
    by_contra! van
    exact nd (MvPolynomial.funext fun s => by simpa only [aeval_eq_eval,map_zero] using van s)
  obtain ⟨s,hs⟩ := hasValue
  let c : Fin 6 → ℂ := ![-s 0,1,0,-s 1,0,1]
  have cm : centrePairMinor c = 1 := by simp [c,centrePairMinor]
  have ct : centrePairTarget c = s := by
    funext j
    fin_cases j <;> simp [centrePairTarget,cm,c,centrePairNumerators]
  have witness : aeval c D ≠ 0 := by
    have mc : centrePairMinor c ≠ 0 := by rw [cm]; exact one_ne_zero
    rwa [target c mc,cm,ct,one_pow,one_mul,one_mul]
  refine ⟨D,fun eq => witness (by rw [eq,map_zero]),fun u hu => ?_⟩
  have mu : centrePairMinor u ≠ 0 := (mul_ne_zero_iff.mp ((value u) ▸ hu)).1
  exact ⟨mu,fun van => hu (by rw [target u mu,van,mul_zero,mul_zero])⟩

private def centreCoordinatePair (k : Fin 3) : Fin 6 → ℂ :=
  let e (j l : Fin 3) : ℂ := if j = l then 1 else 0
  ![e 0 (k.succAbove 0),e 1 (k.succAbove 0),e 2 (k.succAbove 0),
    e 0 (k.succAbove 1),e 1 (k.succAbove 1),e 2 (k.succAbove 1)]

private theorem centreCoordinatePairValue (I : Fin 3 ↪ Fin 5) (k : Fin 3) (j : Fin 2) :
    centreCombination I (centreCoordinatePair k) j = X (I (k.succAbove j)) := by
  fin_cases k <;> fin_cases j <;> simp [centreCombination,centreCoordinatePair,Fin.succAbove]

/-- One proper general cut through a centre has local Euler numbers at
its prescribed centre points bounded by those of each coordinate pair. -/
theorem tripleFibreSpecialization (J : Ideal A) (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (I : Fin 3 ↪ Fin 5) (T : Finset V) (d : MvPolynomial (Fin 2) ℂ) (nd : d ≠ 0) :
    let P (z : V) : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal z,inferInstance⟩
    (∀ z ∈ T, z ≠ 0 ∧ z ∈ zeroLocus ℂ J ∧ ∀ i, z (I i) = 0) →
    (∀ z ∈ T, ∀ k : Fin 3, (P z).asIdeal ∈
      (J ⊔ Ideal.span {X (I (k.succAbove 0)),X (I (k.succAbove 1))}).minimalPrimes) →
    (∀ s, aeval s d ≠ 0 → ∀ z ∈ T, (P z).asIdeal ∈ (tripleFibreSection J I s).minimalPrimes) →
    ∃ s : Fin 2 → ℂ, aeval s d ≠ 0 ∧ ∀ z ∈ T, ∀ k : Fin 3,
      conePairLocalEuler J (tripleFibreHyperplane I s 0) (tripleFibreHyperplane I s 1) (P z) ≤
        conePairLocalEuler J (X (I (k.succAbove 0))) (X (I (k.succAbove 1))) (P z) := by
  intro P points special general
  obtain ⟨D,nD,openTarget⟩ := centrePairTargetOpen d nd
  let v := centreCombination I
  have vhom (s : Fin 6 → ℂ) (j : Fin 2) : (v s j).IsHomogeneous 1 := by
    fin_cases j
    · exact ((isHomogeneous_C_mul_X ..).add (isHomogeneous_C_mul_X ..)).add (isHomogeneous_C_mul_X ..)
    · exact ((isHomogeneous_C_mul_X ..).add (isHomogeneous_C_mul_X ..)).add (isHomogeneous_C_mul_X ..)
  have van (z : V) (hz : z ∈ T) (s : Fin 6 → ℂ) : J ⊔ Ideal.span {v s 0,v s 1} ≤ (P z).asIdeal := by
    obtain ⟨_,on,zero⟩ := points z hz
    have mem (j : Fin 2) : v s j ∈ fibreCentreSurfaceIdeal z := by
      rw [fibreCentreSurfaceEquation _ _ (vhom s j)]
      fin_cases j <;> simp [v,centreCombination,zero]
    refine sup_le ((fibreCentreConePointIdeal J hom z).mpr on) (Ideal.span_le.mpr ?_)
    rintro _ (rfl|rfl) <;> exact mem _
  have row (s : Fin 6 → ℂ) (ms : centrePairMinor s ≠ 0) :
      J ⊔ Ideal.span {v s 0,v s 1} = tripleFibreSection J I (centrePairTarget s) := by
    rw [centreCombinationIdeal I s ms,tripleFibreSection,Ideal.span_insert,sup_assoc]
  have gen (s : Fin 6 → ℂ) (ns : aeval s D ≠ 0) (z : V) (hz : z ∈ T) :
      (P z).asIdeal ∈ (J ⊔ Ideal.span {v s 0,v s 1}).minimalPrimes := by
    obtain ⟨ms,ok⟩ := openTarget s ns
    rw [row s ms]
    exact general _ ok z hz
  have spec (z : V) (hz : z ∈ T) (k : Fin 3) :
      (P z).asIdeal ∈ (J ⊔ Ideal.span {v (centreCoordinatePair k) 0,v (centreCoordinatePair k) 1}).minimalPrimes := by
    simpa only [v,centreCoordinatePairValue] using special z hz k
  obtain ⟨c,nc,cmp⟩ := fibreCentrePairSpecialization J hom (centrePairFamily I) T centreCoordinatePair D nD
    (by simpa only [centreCombinationValue] using vhom)
    (by simpa only [centreCombinationValue] using fun z hz => ⟨(points z hz).1,van z hz⟩)
    (by simpa only [centreCombinationValue] using spec)
    (by simpa only [centreCombinationValue] using gen)
  obtain ⟨m,good⟩ := openTarget c nc
  refine ⟨centrePairTarget c,good,fun z hz k => ?_⟩
  have moved := conePairLocalEulerAnti J (v c 0) (v c 1)
    (tripleFibreHyperplane I (centrePairTarget c) 0) (tripleFibreHyperplane I (centrePairTarget c) 1)
    (P z) (centreCombinationIdeal I c m).le (gen c nc z hz)
    (by simpa only [tripleFibreSection,Ideal.span_insert,sup_assoc] using general _ good z hz)
  exact moved.trans (by simpa only [centreCombinationValue,centreCoordinatePairValue] using cmp z hz k)

end
end SquareFreeQuintic
