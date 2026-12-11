/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeSection
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeLinearHilbert
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientRay
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertCoordinates
import Mathlib.Tactic

/-! Left degree of the fixed and moving components of the time section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Submodule
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The base ideal is defined using all five products. In the actual
coordinate ring these products span the same pencil as the two time forms. -/
def branchTimeBase {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F) : Ideal (BiPoly 5) :=
  RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span (Set.range productCoordinate)

/-- The two interpolated time forms and the five original product coordinates
generate the same ideal modulo the equations of the branch. -/
theorem branchTimeBaseEqPencil {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (time : Transcendental ℂ D.n) :
    branchTimeBase D = RingHom.ker (coneScaleEval D.a D.b) ⊔
      Ideal.span {(branchTimePencil D.θ).1,(branchTimePencil D.θ).2} := by
  let I := RingHom.ker (coneScaleEval D.a D.b)
  let N := (branchTimePencil D.θ).1
  let L := (branchTimePencil D.θ).2
  let B := branchTimeBase D
  let Q := I ⊔ Ideal.span {N,L}
  change B = Q
  have Fmem (i : Fin 5) : productCoordinate i ∈ B :=
    Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
  have lm : L ∈ B := B.mul_mem_left _ (B.sub_mem (Fmem 0) (Fmem 1))
  have nm : N ∈ B := B.add_mem (Fmem 0) (B.mul_mem_left _ lm)
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have rel : branchTimeSection D.θ (D.θ i)-productCoordinate i ∈ Q :=
      Ideal.mem_sup_left (branchTimeSectionAtRoot D time i)
    have f : branchTimeSection D.θ (D.θ i) ∈ Q := by
      change N-C (D.θ i)*L ∈ Q
      exact Q.sub_mem (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
        (Q.mul_mem_left _ (Ideal.mem_sup_right (Ideal.subset_span (by simp))))
    change productCoordinate i ∈ Q
    simpa only [sub_sub_cancel] using Q.sub_mem f rel
  · apply sup_le le_sup_left
    exact Ideal.span_le.mpr (by rintro _ (rfl|rfl); exacts [nm,lm])

/-- Off the fixed scheme a prime can lie on at most one scalar member of the
time pencil. -/
theorem branchTimeSectionOffBase {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (time : Transcendental ℂ D.n) (P : Ideal (BiPoly 5))
    (branch : RingHom.ker (coneScaleEval D.a D.b) ≤ P) (off : ¬branchTimeBase D ≤ P) :
    {z : ℂ | branchTimeSection D.θ z ∈ P}.Finite := by
  apply Set.Subsingleton.finite
  intro s hs t ht
  by_contra ne
  let L := (branchTimePencil D.θ).2
  let N := (branchTimePencil D.θ).1
  have diff : branchTimeSection D.θ s-branchTimeSection D.θ t = C (t-s)*L := by
    simp only [branchTimeSection,L,map_sub]; ring
  have unit : IsUnit (C (t-s) : BiPoly 5) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (show s ≠ t from ne)))).map C
  have lm : L ∈ P := (P.unit_mul_mem_iff_mem unit).mp (diff ▸ P.sub_mem hs ht)
  have nm : N ∈ P := by
    have h := P.add_mem hs (P.mul_mem_left (C s) lm)
    simpa only [branchTimeSection,L,N,sub_add_cancel] using h
  apply off
  rw [branchTimeBaseEqPencil D time]
  exact sup_le branch (Ideal.span_le.mpr (by rintro _ (rfl|rfl); exacts [nm,lm]))

private theorem vanishingLeftDegree {h : ℕ} {P : Ideal (BiPoly h)} {l r : ℕ}
    (linear : coneLinearHilbert P l r)
    (const : ∀ a b : ℕ, 0<a → 0<b →
      conePieceDimension P (a+1,b) = conePieceDimension P (a,b)) : l = 0 := by
  obtain ⟨M,C,value⟩ := linear
  let n := M.natAbs+1
  have lt : M < (n:ℤ) := by dsimp [n]; omega
  have pos : 0<n := by dsimp [n]; omega
  have eq := const n n pos pos
  rw [←Nat.cast_add_one (R := ℤ),value _ _ (by omega) lt,value _ _ lt lt] at eq
  push_cast at eq
  exact_mod_cast (show (l:ℝ) = 0 by linarith only [eq])

private theorem leftDegreeZeroOnMissingBlock {h : ℕ} {P : Ideal (BiPoly h)} {l r : ℕ}
    (linear : coneLinearHilbert P l r)
    (zero : (∀ i, X (.inl i) ∈ P) ∨ (∀ i, X (.inr i) ∈ P)) : l = 0 :=
  vanishingLeftDegree linear (fun a b ha hb =>
    (zeroBlockPiece (by omega : 0<a+1) hb zero).trans (zeroBlockPiece ha hb zero).symm)

private theorem constantLeftRatios {F : Type*} [Field F] [Algebra ℂ F]
    (x y : Fin 5 → F) (p : Fin 5) (hp : x p ≠ 0)
    (scalar : ∀ i, IsAlgebraic ℂ (x i/x p)) {l r : ℕ}
    (linear : coneLinearHilbert (RingHom.ker (coneScaleEval x y)) l r) : l = 0 := by
  let w (i : Fin 5) := x i/x p
  have wp : w p = 1 := div_self hp
  have one : Submodule.span ℂ (Set.range w) = 1 := by
    apply le_antisymm _ (Submodule.one_le.mpr (wp ▸ subset_span (Set.mem_range_self p)))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    apply Submodule.mem_one.mpr
    let A := algebraicClosure ℂ F
    have eq : A = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
    exact IntermediateField.mem_bot.mp (eq ▸ mem_algebraicClosure_iff.mpr (scalar i))
  have hilbert (a b : ℕ) : biHilbert x y a b = biHilbert w y 0 b := by
    rw [biHilbertScaledImage (AlgHom.id ℂ F) Function.injective_id x y w y (x p) 1 hp one_ne_zero
      (fun i => (mul_div_cancel₀ _ hp).symm) (fun i => (one_mul _).symm),
      biHilbert,biMonomialSpanPowers,biHilbert,biMonomialSpanPowers,one,one_pow,pow_zero]
  apply vanishingLeftDegree linear
  intro a b _ _
  have f := coneScaleKernelDimension x y (a+1) b
  have g := coneScaleKernelDimension x y a b
  change conePieceDimension _ _ = _ at f g
  rw [Nat.cast_add_one] at f
  rw [f,g,hilbert,hilbert]

private theorem branchLeftEquationsAtConePrime (D : Branch K) (P : Ideal (BiPoly 5)) [P.IsPrime]
    (contains : RingHom.ker (coneScaleEval D.a D.b) ≤ P) :
    let E := FractionRing (BiPoly 5 ⧸ P)
    let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ P) E).comp (Ideal.Quotient.mkₐ ℂ P)
    let x (i : Fin 5) := ev (X (.inl i))
    ∀ p, x p ≠ 0 → fibreCentreSurfaceIdeal D.a ≤ fibreCentreSurfaceIdeal (fun i => x i/x p) := by
  intro E ev x p nz
  let g := coneScaleEval D.a D.b
  let V := MvPolynomial Bool K
  let A : K →ₐ[ℂ] V := IsScalarTower.toAlgHom ℂ K V
  let u (i : Fin 5) := A (D.a i)
  let ρ := rename (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) (R := ℂ)
  have comp : g.comp ρ.toRingHom = (aeval (R := ℂ) ((X false : V) • u)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [g,ρ,coneScaleEval,IsScalarTower.algebraMap_apply ℂ K V]
      rfl
    · intro i
      simp [g,ρ,coneScaleEval,u,A,Pi.smul_apply,smul_eq_mul,mul_comm]
      rfl
  intro F hF
  apply (componentCriterion _ F).mpr
  intro n
  let G := homogeneousComponent n F
  have hom : G.IsHomogeneous n := homogeneousComponent_isHomogeneous n F
  have van : aeval D.a G = 0 := (componentCriterion D.a F).mp hF n
  have member : ρ G ∈ P := contains (by
    change g (ρ G) = 0
    rw [show g (ρ G) = aeval ((X false : V) • u) G from DFunLike.congr_fun comp G,
      hom.aeval_smul_of_algebra]
    change (X false : V)^n • aeval (A ∘ D.a) G = 0
    have evG : aeval (A ∘ D.a) G = A (aeval D.a G) := (comp_aeval_apply D.a A G).symm
    rw [evG,van,map_zero,smul_zero])
  have val : aeval x G = 0 := by
    have eq : ev.comp ρ = aeval x := by apply algHom_ext; intro i; simp [ρ,x]
    rw [←eq]
    change algebraMap (BiPoly 5 ⧸ P) E (Ideal.Quotient.mk P (ρ G)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr member,map_zero]
  have normalize : (fun i => x i/x p) = (x p)⁻¹ • x := by
    funext i
    exact div_eq_inv_mul _ _
  rw [normalize,hom.aeval_smul_of_algebra,val,smul_zero]

/-- On the actual quadric, a positive-left-degree prime section has
at most one vanishing left coordinate. -/
theorem quadricSectionNoSecondLeftZero (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (P : Ideal (BiPoly 5)) [P.IsPrime]
    (hom : P.IsHomogeneous (coneDegreeSpace 5))
    (contains : RingHom.ker (coneScaleEval D.a D.b) ≤ P) {l r : ℕ}
    (linear : coneLinearHilbert P l r) (pos : 0<l) (i j : Fin 5)
    (hi : X (.inl i) ∈ P) (hj : X (.inl j) ∈ P) : i = j := by
  by_contra apart
  let E := FractionRing (BiPoly 5 ⧸ P)
  let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ P) E).comp (Ideal.Quotient.mkₐ ℂ P)
  let x (i : Fin 5) := ev (X (.inl i))
  let y (i : Fin 5) := ev (X (.inr i))
  have eq := normalizedOrRawPrimePoint P hom
  change RingHom.ker (coneScaleEval x y) = P at eq
  have val {i : Fin 5} : x i = 0 ↔ X (.inl i) ∈ P := by
    change algebraMap (BiPoly 5 ⧸ P) E (Ideal.Quotient.mk P _) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (BiPoly 5 ⧸ P) E),Ideal.Quotient.eq_zero_iff_mem]
  have live : ∃ p, x p ≠ 0 := by
    contrapose! pos
    exact (leftDegreeZeroOnMissingBlock linear (Or.inl (fun k => val.mp (pos k)))).le
  obtain ⟨p,hp⟩ := live
  let w (i : Fin 5) := x i/x p
  have on := branchLeftEquationsAtConePrime D P contains p hp
  have alg := quadricLeftDoubleZeroAlgebraic D full degree w p i j (div_self hp) apart
    on (by simp [w,val.mpr hi]) (by simp [w,val.mpr hj])
  exact pos.ne' (constantLeftRatios x y p hp alg (eq ▸ linear))

/-- Two zero left coordinates force a positive-left-degree component off
an actual branch. The condition is verified on the projected left image. -/
def branchSectionAtMostOneLeftZero (D : Branch K) : Prop :=
  ∀ (P : Ideal (BiPoly 5)) [P.IsPrime], P.IsHomogeneous (coneDegreeSpace 5) →
    RingHom.ker (coneScaleEval D.a D.b) ≤ P →
    ∀ {l r : ℕ}, coneLinearHilbert P l r → 0<l → ∀ i j : Fin 5,
      X (.inl i) ∈ P → X (.inl j) ∈ P → i=j

/-- For every positive-left-degree component of the time base, the left
coordinate that vanishes is unique. The right support is its single vertex. -/
theorem branchTimeBasePositiveLeftSupport (D : Branch K)
    (oneZero : branchSectionAtMostOneLeftZero D) (P : Ideal (BiPoly 5)) [P.IsPrime]
    (hom : P.IsHomogeneous (coneDegreeSpace 5)) (base : branchTimeBase D ≤ P)
    {l r : ℕ} (linear : coneLinearHilbert P l r) (pos : 0<l) :
    ∃ q : Fin 5, (∀ i, X (.inl i) ∈ P ↔ i = q) ∧ (∀ i, X (.inr i) ∈ P ↔ i ≠ q) := by
  have pair (i : Fin 5) : X (.inl i) ∈ P ∨ X (.inr i) ∈ P := by
    have product : productCoordinate i ∈ P := base (Ideal.mem_sup_right
      (Ideal.subset_span (Set.mem_range_self i)))
    rcases (inferInstance : P.IsPrime).mem_or_mem product with a|b
    · exact Or.inl ((inferInstance : P.IsPrime).mem_of_pow_mem _ a)
    · exact Or.inr b
  have right : ∃ q, X (.inr q) ∉ P := by
    contrapose! pos
    exact (leftDegreeZeroOnMissingBlock linear (Or.inr pos)).le
  obtain ⟨q,hq⟩ := right
  have left := (pair q).resolve_right hq
  have unique (i : Fin 5) : X (.inl i) ∈ P ↔ i=q :=
    ⟨fun hi => oneZero P hom (le_sup_left.trans base) linear pos i q hi left,
      fun e => e ▸ left⟩
  exact ⟨q,unique,fun i => ⟨fun hr eq => hq (eq ▸ hr),fun off =>
    (pair i).resolve_left (fun hi => off ((unique i).mp hi))⟩⟩

theorem quadricTimeBasePositiveLeftSupport (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (P : Ideal (BiPoly 5)) [P.IsPrime]
    (hom : P.IsHomogeneous (coneDegreeSpace 5)) (base : branchTimeBase D ≤ P)
    {l r : ℕ} (linear : coneLinearHilbert P l r) (pos : 0<l) :
    ∃ q : Fin 5, (∀ i, X (.inl i) ∈ P ↔ i = q) ∧ (∀ i, X (.inr i) ∈ P ↔ i ≠ q) :=
  branchTimeBasePositiveLeftSupport D (quadricSectionNoSecondLeftZero D full degree) P hom base linear pos

/-- Every omitted right coordinate set vanishes in the local time base
ideal at its fixed curves, with the left factors inverted in the actual cone. -/
theorem quadricTimeBaseOmittedRightLocal (D : Branch K) (P : Ideal (BiPoly 5)) [P.IsPrime]
    (I : Fin 3 ↪ Fin 5)
    (live : ∀ i, X (.inl (I i)) ∉ P) :
    let R := Localization.AtPrime P
    let f := algebraMap (BiPoly 5) R
    (Ideal.span (Set.range fun i => X (.inr (I i)))).map f ≤ (branchTimeBase D).map f := by
  intro R f
  rw [Ideal.map_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have unit : IsUnit (f (X (.inl (I i)))) :=
    IsLocalization.map_units R (⟨_,live i⟩ : P.primeCompl)
  have prod : f (productCoordinate (I i)) ∈ (branchTimeBase D).map f :=
    Ideal.mem_map_of_mem f (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self (I i))))
  rw [productCoordinate,map_mul,map_pow] at prod
  exact ((branchTimeBase D).map f).unit_mul_mem_iff_mem (unit.pow 2) |>.mp prod

open Classical in
/-- The time section on the actual surface has left degree `4+h`. Each
positive fixed contribution is assigned to one of the five left coordinates.
The remaining sum is the left degree of the moving components of that member. -/
theorem branchTimeSectionLeftCycle (D : Branch K) (full : fullProjections D 2)
    (oneZero : branchSectionAtMostOneLeftZero D) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (z : ℂ) :
    let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {branchTimeSection D.θ z}
    let T := coneMinimalComponents J
    let e (p : PrimeSpectrum (BiPoly 5)) :=
      (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
    let fixed (i : Fin 5) := ∑ p ∈ T with branchTimeBase D ≤ p.asIdeal ∧ X (.inl i) ∈ p.asIdeal, e p
    let moving := ∑ p ∈ T with ¬branchTimeBase D ≤ p.asIdeal, e p
    (∑ p ∈ T with branchTimeBase D ≤ p.asIdeal, e p) = (∑ i, fixed i) ∧
      4+d 1 = (∑ i, fixed i) + moving := by
  intro J T e fixed moving
  let f := branchTimeSection D.θ z
  have hom : J.IsHomogeneous (coneDegreeSpace 5) :=
    (coneScaleKernelHomogeneous D.a D.b).sup
      (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))
  have lin := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 f
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  obtain ⟨M,N,bound⟩ := coneLinearHilbertBound lin
  have total := congrArg Prod.fst ((branchTimeSectionDegrees D full mixed z).symm.trans
    (coneLinearHilbertCycle J hom M N bound))
  change (2*d 0+d 1) = ∑ p ∈ T, e p at total
  rw [endPoint] at total
  have left (p : PrimeSpectrum (BiPoly 5)) (hp : p∈T) :
      (∑ i : Fin 5, if branchTimeBase D ≤ p.asIdeal ∧ X (.inl i) ∈ p.asIdeal then e p else 0) =
        if branchTimeBase D ≤ p.asIdeal then e p else 0 := by
    by_cases base : branchTimeBase D ≤ p.asIdeal
    · by_cases positive : 0 < (coneLinearDegrees p.asIdeal).1
      · have min : p.asIdeal ∈ J.minimalPrimes := by simpa [T,coneMinimalComponents] using hp
        have pr := conePrimeLinearHilbertOfBound p.asIdeal (minimalHomogeneous hom min) M N
          (fun n hn => (dimensionAntitone min.le (n,n)).trans (bound n hn))
        obtain ⟨q,zeros,_⟩ := branchTimeBasePositiveLeftSupport D oneZero p.asIdeal
          (minimalHomogeneous hom min) base pr positive
        simp only [base,true_and,zeros,ite_true]
        rw [sum_eq_single q]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · have zero : e p = 0 := by simp [e,Nat.eq_zero_of_not_pos positive]
        simp [zero]
    · simp [base]
  have split : (∑ i, fixed i) = ∑ p ∈ T with branchTimeBase D ≤ p.asIdeal, e p := by
    simp only [fixed,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl left
  change 4+d 1 = ∑ p ∈ T, e p at total
  refine ⟨split.symm,?_⟩
  rw [total,split]
  exact (sum_filter_add_sum_filter_not T (fun p => branchTimeBase D ≤ p.asIdeal) (fun p => e p)).symm

open Classical in
theorem quadricTimeSectionLeftCycle (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) (z : ℂ) :
    let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {branchTimeSection D.θ z}
    let T := coneMinimalComponents J
    let e (p : PrimeSpectrum (BiPoly 5)) :=
      (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
    let fixed (i : Fin 5) := ∑ p ∈ T with branchTimeBase D ≤ p.asIdeal ∧ X (.inl i) ∈ p.asIdeal, e p
    let moving := ∑ p ∈ T with ¬branchTimeBase D ≤ p.asIdeal, e p
    (∑ p ∈ T with branchTimeBase D ≤ p.asIdeal, e p) = (∑ i, fixed i) ∧
      4+d 1 = (∑ i, fixed i) + moving :=
  branchTimeSectionLeftCycle D full (quadricSectionNoSecondLeftZero D full degree) mixed endPoint z


end
end SquareFreeQuintic
