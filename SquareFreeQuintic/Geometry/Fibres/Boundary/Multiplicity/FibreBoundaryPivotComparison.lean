/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryChartOverlap
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySamuel

/-! Lookup of a weighted boundary point on the original dehomogenized base chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

private theorem comparisonTrans {K E ι κ σ : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    {a : ι → K × E} {b : κ → K × E} {c : σ → K × E}
    (ab : fibreBoundaryChartComparison a b) (bc : fibreBoundaryChartComparison b c) :
    fibreBoundaryChartComparison a c := by
  refine ⟨ab.1.trans bc.1,fun ha hc => ?_⟩
  let hb := ab.1.mp ha
  obtain ⟨f⟩ := ab.2 ha hb
  obtain ⟨g⟩ := bc.2 hb hc
  exact ⟨f.trans g⟩

/-- On the common weighted affine chart, change to a specified nonzero
coordinate and drop this pivot; the two evaluation kernels describe the
same stratum and their local rings are isomorphic. -/
theorem fibreBoundaryWeightedPivotChart {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    {n : ℕ} (x : Fin (n+1) → K) (y : Fin (n+1) → E) (c : Fin (n+1) → ℂ)
    (p : Fin (n+1)) (xp : x p ≠ 0) (yp : y p ≠ 0)
    (scale : ∑ i, algebraMap ℂ K (c i)*x i ≠ 0) (norm : ∑ i, algebraMap ℂ E (c i)*y i = 1) :
    fibreBoundaryChartComparison (fun i => (x i / ∑ j, algebraMap ℂ K (c j)*x j, y i))
      (fun i => (x (p.succAbove i)/x p,y (p.succAbove i)/y p)) := by
  classical
  let z (i : Fin (n+1)) : K × E := (x i,y i)
  let d : Fin (n+1) → ℂ := Pi.single p 1
  let L (c : Fin (n+1) → ℂ) := ∑ i, c i • z i
  have weighted : L c = (∑ i, algebraMap ℂ K (c i)*x i,1) := by
    apply Prod.ext
    · simp [L,z,Prod.fst_sum,Algebra.smul_def]
    · simpa [L,z,Prod.snd_sum,Algebra.smul_def] using norm
  have pivot : L d = (x p,y p) := by
    rw [show L d = ∑ i, d i • z i from rfl,Finset.sum_eq_single p]
    · simp [z,d]
    · intro j _ nej; simp [d,Pi.single_eq_of_ne nej]
    · simp
  have c₁ : (L c).1 ≠ 0 := by rw [weighted]; exact scale
  have c₂ : (L c).2 ≠ 0 := by rw [weighted]; exact one_ne_zero
  have d₁ : (L d).1 ≠ 0 := by rw [pivot]; exact xp
  have d₂ : (L d).2 ≠ 0 := by rw [pivot]; exact yp
  have compare := fibreBoundaryChartOverlap z c d c₁ c₂ d₁ d₂
  change fibreBoundaryChartComparison (fun i => ((x i)/(L c).1,(y i)/(L c).2))
    (fun i => ((x i)/(L d).1,(y i)/(L d).2)) at compare
  simp only [weighted,pivot,div_one] at compare
  let b (i : Fin (n+1)) := (x i/x p,y i/y p)
  have one : b p = 1 := Prod.ext (div_self xp) (div_self yp)
  exact comparisonTrans compare (fibreBoundaryOmitPivot b p one)

/-- The ideal of the omitted coordinates is precisely the kernel of
evaluation at a stratum with algebraically independent remaining ratios. -/
theorem fibreBoundaryCoordinateKernel {E σ : Type} [Field E] [Algebra ℂ E]
    (y : σ → E) (s : Set σ) (zero : ∀ i ∈ s, y i = 0)
    (ind : AlgebraicIndependent ℂ (fun i : {j : σ // j ∉ s} => y i.val)) :
    RingHom.ker (aeval (R := ℂ) y).toRingHom = Ideal.span ((X : σ → MvPolynomial σ ℂ) '' s) := by
  classical
  let J := Ideal.span ((X : σ → MvPolynomial σ ℂ) '' s)
  let q := Ideal.Quotient.mkₐ ℂ J
  let r := aeval (R := ℂ) (fun i : σ => if h : i ∈ s then 0 else X (R := ℂ) (⟨i,h⟩ : {j : σ // j ∉ s}))
  let g := rename (R := ℂ) (Subtype.val : {j : σ // j ∉ s} → σ)
  let f := aeval (R := ℂ) (fun i : {j : σ // j ∉ s} => y i.val)
  have restore : (q.comp g).comp r = q := by
    apply algHom_ext
    intro i
    by_cases h : i ∈ s
    · have qi : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,h,rfl⟩)
      simp [r,h,qi]
    · simp [r,g,h]
  have evaluate : f.comp r = aeval y := by
    apply algHom_ext
    intro i
    by_cases h : i ∈ s <;> simp [r,f,h,zero]
  apply le_antisymm
  · intro P hz
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    change q P = 0
    rw [←restore]
    have vanished : f (r P) = 0 := (DFunLike.congr_fun evaluate P).trans hz
    rw [AlgHom.comp_apply,ind (vanished.trans (map_zero f).symm),map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change aeval y (X i) = 0
    rw [aeval_X,zero i hi]

private theorem pivotEvaluationKernel {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (p : Fin 5) :
    RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom =
      RingHom.ker (aeval (R := ℂ) (fun i => x (p.succAbove i)/x p)).toRingHom := by
  let F := blockField x
  let f := fibreBoundaryBaseEvaluation x p
  have eqn : F.val.comp f = aeval (R := ℂ) (fun i => x (p.succAbove i)/x p) := by
    apply algHom_ext; intro i; simp [f,fibreBoundaryBaseEvaluation]
  ext P
  change f P = 0 ↔ _
  rw [←eqn]
  exact (F.val.injective.eq_iff' (map_zero F.val)).symm

private theorem chartPointIdeal {K E σ : Type} [Field K] [CommRing E] [IsDomain E] [Algebra ℂ K] [Algebra ℂ E]
    (v : σ → K) (w : σ → E) (live : RingHom.ker (aeval (R := ℂ) v).toRingHom ≤ RingHom.ker (aeval (R := ℂ) w).toRingHom) :
    let I := RingHom.ker (aeval (R := ℂ) v).toRingHom
    (fibreBoundaryChartPointAt v w live).asIdeal = (RingHom.ker (aeval (R := ℂ) w).toRingHom).map (Ideal.Quotient.mk I) := by
  intro I
  let P := (fibreBoundaryChartPointAt v w live).asIdeal
  let q := Ideal.Quotient.mk I
  have com : P.comap q = RingHom.ker (aeval (R := ℂ) w).toRingHom := by ext t; rfl
  exact (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective P).symm.trans (congrArg (Ideal.map q) com)

private theorem sameLocalIdeals {R : Type} [CommRing R] {I J I' J' : Ideal R}
    (source : I = I') (center : J = J') (p : PrimeSpectrum (R ⧸ I)) (q : PrimeSpectrum (R ⧸ I'))
    (hp : p.asIdeal = J.map (Ideal.Quotient.mk I)) (hq : q.asIdeal = J'.map (Ideal.Quotient.mk I')) :
    Nonempty (Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal) := by
  subst I' J'
  have eqn : p = q := PrimeSpectrum.ext (hp.trans hq.symm)
  subst q
  exact ⟨RingEquiv.refl _⟩

/-- The precise local ring used for the pivot parameter equations is the
one used for the weighted surface multiplicity. The coordinates on the
stratum outside its vanishing set must be independent over ℂ. -/
theorem fibreBoundaryPivotLocalComparison {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (y : Fin 5 → E) (c : Fin 5 → ℂ) (p : Fin 5)
    (xp : x p ≠ 0) (yp : y p ≠ 0) (scale : ∑ i, algebraMap ℂ K (c i)*x i ≠ 0)
    (norm : ∑ i, algebraMap ℂ E (c i)*y i = 1) (s : Set (Fin 4))
    (zero : ∀ i ∈ s, y (p.succAbove i)/y p = 0)
    (ind : AlgebraicIndependent ℂ (fun i : {j : Fin 4 // j ∉ s} => y (p.succAbove i.val)/y p)) :
    let z (i : Fin 5) := x i / ∑ j, algebraMap ℂ K (c j)*x j
    let C := RingHom.ker (aeval (R := ℂ) z).toRingHom ≤ RingHom.ker (aeval (R := ℂ) y).toRingHom
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let J := Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)
    (C ↔ I ≤ J) ∧ ∀ (h : C) (hs : I ≤ J),
      let P := J.map (Ideal.Quotient.mk I)
      letI : P.IsPrime := (fibreBoundaryChartStratum I s hs).1
      Nonempty (Localization.AtPrime (fibreBoundaryChartPointAt z y h).asIdeal ≃+* Localization.AtPrime P) := by
  intro z C I J
  let v (i : Fin 4) := x (p.succAbove i)/x p
  let w (i : Fin 4) := y (p.succAbove i)/y p
  have kerV : RingHom.ker (aeval (R := ℂ) v).toRingHom = I := (pivotEvaluationKernel x p).symm
  have kerW : RingHom.ker (aeval (R := ℂ) w).toRingHom = J := fibreBoundaryCoordinateKernel w s zero ind
  have comp := fibreBoundaryWeightedPivotChart x y c p xp yp scale norm
  have middle : (RingHom.ker (aeval (R := ℂ) v).toRingHom ≤ RingHom.ker (aeval (R := ℂ) w).toRingHom) ↔ I ≤ J := by rw [kerV,kerW]
  refine ⟨comp.1.trans middle,fun h hs => ?_⟩
  let hv := middle.mpr hs
  let q : PrimeSpectrum (MvPolynomial (Fin 4) ℂ ⧸ I) := ⟨J.map (Ideal.Quotient.mk I),(fibreBoundaryChartStratum I s hs).1⟩
  obtain ⟨f⟩ := comp.2 h hv
  obtain ⟨g⟩ := sameLocalIdeals kerV kerW (fibreBoundaryChartPointAt v w hv) q (chartPointIdeal v w hv) rfl
  exact ⟨f.trans g⟩

end
end SquareFreeQuintic
