/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicJetGrowth
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectionHilbert
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreInfinityChart
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceRightProjectionField
public import SquareFreeQuintic.Geometry.Hilbert.HilbertNormalization
import Mathlib.Tactic

/-! Independent projected sections and local jets at a point of the projection centre. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Submodule Module OAI.QuarticPowerFree
open scoped Pointwise
noncomputable section

private abbrev A₄ := MvPolynomial (Fin 4) ℂ

/-- Independent degree-bounded sections vanishing through the given jet
order contribute in addition to all jets at that order. -/
theorem fibreCentreHilbertWithJets {r : ℕ} (J : Ideal (MvPolynomial (Fin r) ℂ)) {ι : Type*}
    [Fintype ι] (n m : ℕ) (nm : n ≤ m) (P : ι → MvPolynomial (Fin r) ℂ)
    (bounds : ∀ i, (P i).totalDegree ≤ m) (orders : ∀ i, P i ∈ fibreCentreOrigin r ℂ ^ n)
    (ind : LinearIndependent ℂ (fun i => Ideal.Quotient.mk J (P i))) :
    Fintype.card ι + finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ (J ⊔ fibreCentreOrigin r ℂ ^ n)) ≤
      fibreCentreHilbert J m := by
  let L := J ⊔ fibreCentreOrigin r ℂ ^ n
  let q := Ideal.Quotient.mkₐ ℂ J
  let U := (totalSpace m).map q.toLinearMap
  let φ := (Ideal.Quotient.factorₐ ℂ (show J ≤ L from le_sup_left)).toLinearMap.domRestrict U
  have onto : Function.Surjective φ := by
    apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_domRestrict,←Submodule.map_comp]
    change (totalSpace m).map (Ideal.Quotient.mkₐ ℂ L).toLinearMap=⊤
    apply top_unique
    rw [←fibreCentreJetSpan J n]
    apply Submodule.map_mono
    intro p hp
    exact mem_totalSpace.mpr ((mem_restrictTotalDegree ..).mp hp |>.trans nm)
  let _ := totalSpace_finite (n := r) (K := ℂ) m
  let _ : Module.Finite ℂ U := Module.Finite.map _ _
  let S (i : ι) : φ.ker :=
    ⟨⟨q (P i),⟨P i,mem_totalSpace.mpr (bounds i),rfl⟩⟩,by
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (orders i))⟩
  have li : LinearIndependent ℂ S :=
    LinearIndependent.of_comp (U.subtype.comp φ.ker.subtype) ind
  have rank := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rank
  exact (Nat.add_le_add_right li.fintype_card_le_finrank _).trans (by
    rw [add_comm]
    exact rank.le)

private theorem chartAtOrigin {E : Type} [Field E] [Algebra ℂ E] (x : Fin 5 → E)
    (z : Fin 5 → ℂ) (p : Fin 5) (xp : x p ≠ 0) (zp : z p ≠ 0)
    (point : fibreCentreOnProjectedSurface x z) :
    RingHom.ker (aeval (R := ℂ) (fun j : Fin 4 =>
      x (p.succAbove j)/x p-algebraMap ℂ E (z (p.succAbove j)/z p))).toRingHom ≤
        fibreCentreOrigin 4 ℂ := by
  let b := fibreBoundaryBaseEvaluation x p
  let J := RingHom.ker b.toRingHom
  let c (j : Fin 4) := z (p.succAbove j)/z p
  let y (j : Fin 4) := x (p.succAbove j)/x p-algebraMap ℂ E (c j)
  let move : A₄ →ₐ[ℂ] A₄ := aeval (fun j => X j-C (c j))
  let q := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨ψ,val⟩ := fibreCentreChartPoint x z p xp zp point
  have eqn : ((blockField x).val.comp b).comp move=aeval y := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [b,move,y,fibreBoundaryBaseEvaluation]
  have atPoint : (ψ.comp q).comp move=aeval (0 : Fin 4 → ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    have h := val (p.succAbove j)
    rw [Fin.insertNth_apply_succAbove] at h
    change (ψ.comp q) (X j)=c j at h
    change (ψ.comp q) (move (X j))=aeval (0 : Fin 4 → ℂ) (X j)
    have const : (ψ.comp q) (C (c j))=c j := (ψ.comp q).commutes (c j)
    rw [show move (X j)=X j-C (c j) by simp [move],map_sub,h,const]
    simp
  have origin : fibreCentreOrigin 4 ℂ=RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom :=
    (fibreCentreOriginMaximal ..).eq_of_le (RingHom.ker_ne_top _) (Ideal.span_le.mpr
      (Set.range_subset_iff.mpr (fun j => show aeval (0 : Fin 4 → ℂ) (X j : A₄)=0 by simp)))
  intro P hP
  change aeval y P=0 at hP
  have m : move P ∈ J := by
    change b (move P)=0
    apply (blockField x).val.injective
    change (blockField x).val (b (move P))=(blockField x).val 0
    rw [map_zero]
    exact (DFunLike.congr_fun eqn P).trans hP
  rw [origin]
  change aeval (0 : Fin 4 → ℂ) P=0
  rw [←atPoint]
  change ψ (q (move P))=0
  have hq : q (move P)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr m
  rw [hq,map_zero]

private theorem chartDimension {E : Type} [Field E] [Algebra ℂ E] (y : Fin 4 → E)
    (gen : IntermediateField.adjoin ℂ (Set.range y)=⊤) (dim : Algebra.trdeg ℂ E=2) :
    affineDimension (RingHom.ker (aeval (R := ℂ) y).toRingHom)=2 := by
  let f := aeval (R := ℂ) y
  let J := RingHom.ker f.toRingHom
  let _ : J.IsPrime := RingHom.ker_isPrime f.toRingHom
  have alg : Algebra.IsAlgebraic f.range E := by
    rw [←Algebra.adjoin_range_eq_range_aeval ℂ y]
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [gen]
    exact ⟨fun v => isAlgebraic_algebraMap (R := (⊤ : IntermediateField ℂ E)) ⟨v,trivial⟩⟩
  have : FaithfulSMul ℂ f.range := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ f.range).injective
  have : FaithfulSMul f.range E := (faithfulSMul_iff_algebraMap_injective ..).mpr Subtype.val_injective
  have rank := trdeg_add_eq ℂ f.range (A := E)
  rw [trdeg_eq_zero_iff.mpr alg,add_zero,dim] at rank
  have same := (Ideal.quotientKerEquivRange f).trdeg_eq
  have hd := hilbert_natDegree_eq_trdeg J _ (coordinateHilbert_eventually J)
  change Algebra.trdeg ℂ (MvPolynomial (Fin 4) ℂ ⧸ J) = Algebra.trdeg ℂ f.range at same
  exact_mod_cast hd.trans (same.trans rank)

private theorem centredChartGenerates {E : Type} [Field E] [Algebra ℂ E] (x : Fin 5 → E)
    (one : x 0=1) (gen : IntermediateField.adjoin ℂ (Set.range x)=⊤)
    (p : Fin 5) (xp : x p ≠ 0) (c : Fin 4 → ℂ) :
    IntermediateField.adjoin ℂ (Set.range (fun j => x (p.succAbove j)/x p-algebraMap ℂ E (c j)))=⊤ := by
  let A := IntermediateField.adjoin ℂ (Set.range (fun j => x (p.succAbove j)/x p-algebraMap ℂ E (c j)))
  have mem (i : Fin 5) : x i/x p ∈ A := by
    cases i using Fin.succAboveCases p with
    | x => simp [xp]
    | p i =>
      have h := A.add_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
        (A.algebraMap_mem (c i))
      simpa [A] using h
  have inverse : (x p)⁻¹ ∈ A := by simpa only [one,one_div] using mem 0
  apply top_unique
  rw [←gen,IntermediateField.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  have hi := A.div_mem (mem i) inverse
  change x i ∈ A
  simpa only [div_inv_eq_mul,div_mul_cancel₀ _ xp] using hi

set_option maxHeartbeats 1800000 in
/-- If the centre of a triple projection meets the original image, its
local jets give a positive quadratic excess over the degree of the
projection field times the plane Hilbert function. The stride and the
fixed padding pertain to the original surface, centre and field degree. -/
theorem surfaceProjectionCentreRank {E : Type} [Field E] [Algebra ℂ E]
    (x : Fin 5 → E) (one : x 0=1) (gen : IntermediateField.adjoin ℂ (Set.range x)=⊤)
    (dim : Algebra.trdeg ℂ E=2) (live : ∀ i,x i ≠ 0) (I : Fin 3 ↪ Fin 5)
    [FiniteDimensional (surfaceRatioField (x ∘ I)) E]
    (cone : AlgebraicIndependent ℂ (fun i : Fin 3 => Polynomial.C (x (I i))*Polynomial.X))
    (z : Fin 5 → ℂ) (p : Fin 5) (zp : z p ≠ 0) (point : fibreCentreOnProjectedSurface x z)
    (centre : ∀ i,z (I i)=0) :
    let t := finrank (surfaceRatioField (x ∘ I)) E
    ∃ c : ℕ,0<c ∧ ∀ m : ℕ,2*(t*((c*m+2).choose 2))+m^2 ≤
      2*finrank ℂ ((span ℂ (Set.range x))^(c*m+(t-1)) : Submodule ℂ E) := by
  classical
  intro t
  let b := x ∘ I
  let F := surfaceRatioField b
  let y := adjoinedCoordinate (fun i => b i/b 0)
  let C₀ (j : Fin 4) := z (p.succAbove j)/z p
  let a (j : Fin 4) := x (p.succAbove j)/x p-algebraMap ℂ E (C₀ j)
  let f := aeval (R := ℂ) a
  let J := RingHom.ker f.toRingHom
  let _ : J.IsPrime := RingHom.ker_isPrime _
  let q := Ideal.Quotient.mkₐ ℂ J
  have genA := centredChartGenerates x one gen p (live p) C₀
  obtain ⟨c,cp,jets⟩ := minimalCubicPositiveJets J (chartDimension a genA dim)
    (chartAtOrigin x z p (live p) zp point)
  let w : Fin 5 → E := p.insertNth 1 a
  let r : Fin 5 → A₄ := p.insertNth 1 X
  have value (i : Fin 5) : f (r i)=w i := by
    cases i using Fin.succAboveCases p <;> simp [f,w,r]
  have deg (i : Fin 5) : (r i).totalDegree ≤ 1 := by
    cases i using Fin.succAboveCases p <;> simp [r]
  have all : IntermediateField.adjoin F (Set.range w)=⊤ := by
    let V := IntermediateField.adjoin F (Set.range w)
    have h : IntermediateField.adjoin ℂ (Set.range a) ≤ V.restrictScalars ℂ := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      change a i ∈ V
      exact IntermediateField.subset_adjoin F _ ⟨p.succAbove i,by simp [w]⟩
    apply top_unique
    rw [genA] at h
    exact fun v _ => h (show v ∈ ⊤ from trivial)
  obtain ⟨e,ei,emem⟩ := normalizationWordBasis w p (Fin.insertNth_apply_same ..) all
  choose u umem prod using fun j => Set.mem_pow_iff_prod.mp (emem j)
  choose index indexVal using umem
  let L (j : Fin t) := ∏ k : Fin (t-1),r (index j k)
  have lval (j : Fin t) : f (L j)=e j := by
    simp only [L,map_prod,value,indexVal]
    exact prod j
  have ldeg (j : Fin t) : (L j).totalDegree ≤ t-1 := by
    apply (totalDegree_finsetProd ..).trans
    calc
      ∑ i : Fin (t-1), (r (index j i)).totalDegree ≤ ∑ _ : Fin (t-1), (1:ℕ) :=
        Finset.sum_le_sum (fun i _ => deg (index j i))
      _ = t-1 := by simp
  have apart (i : Fin 3) : I i ≠ p := fun h => zp (h ▸ centre i)
  let s (i : Fin 3) := (finSuccAboveEquiv p).symm ⟨I i,apart i⟩
  have axes (i : Fin 3) : p.succAbove (s i)=I i :=
    congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨I i,apart i⟩)
  let μ := x (I 0)/x p
  have μn : μ ≠ 0 := div_ne_zero (live (I 0)) (live p)
  have scale : (fun i : Fin 3 => a (s i))=μ • (fun i => F.val (y i)) := by
    funext i
    change x (p.succAbove (s i))/x p-algebraMap ℂ E (z (p.succAbove (s i))/z p)=μ*(b i/b 0)
    rw [axes,centre,zero_div,map_zero,sub_zero]
    dsimp only [μ,b,Function.comp_apply]
    field_simp [live]
  have rank (n : ℕ) : fibreCentreHilbert J n =
      finrank ℂ ((span ℂ (Set.range w))^n : Submodule ℂ E) := by
    have range : Set.range w=Set.range (Fin.cons 1 a) := by
      change Set.range (p.insertNth 1 a)=_
      rw [Fin.range_insertNth,Fin.range_cons]
      rfl
    rw [range]
    exact (fibreCentreParallelImageHilbert a n).symm
  have fullRank (n : ℕ) :
      finrank ℂ ((span ℂ (Set.range w))^n : Submodule ℂ E) ≤
        finrank ℂ ((span ℂ (Set.range x))^n : Submodule ℂ E) := by
    let x' (i : Fin 5) := x i/x p
    let U := span ℂ (Set.range x')
    have unit : (1:E) ∈ U := by
      have h := (subset_span (Set.mem_range_self p) : x' p ∈ U)
      have hp : x' p=1 := div_self (live p)
      rwa [hp] at h
    have sub : span ℂ (Set.range w) ≤ U := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      cases i using Fin.succAboveCases p with
      | x => simpa [w] using unit
      | p j =>
        rw [show w (p.succAbove j)=a j from Fin.insertNth_apply_succAbove ..]
        change x' (p.succAbove j)-algebraMap ℂ E (C₀ j) ∈ U
        apply sub_mem (subset_span (Set.mem_range_self _))
        simpa [Algebra.smul_def] using smul_mem U (C₀ j) unit
    let _ : Module.Finite ℂ (U^n : Submodule ℂ E) :=
      Module.Finite.of_fg ((fg_span (Set.finite_range x')).pow n)
    have eq := biHilbertScaledImage (AlgHom.id ℂ E) Function.injective_id x (fun _ => (1:E))
      x' (fun _ => (1:E)) (x p) 1 (live p) one_ne_zero
      (fun i => (mul_div_cancel₀ _ (live p)).symm) (fun _ => (one_mul _).symm) n 0
    have same : finrank ℂ ((span ℂ (Set.range x))^n : Submodule ℂ E) =
        finrank ℂ (U^n : Submodule ℂ E) := by
      rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,pow_zero,mul_one,mul_one] at eq
      exact eq
    rw [same]
    exact Submodule.finrank_mono (pow_le_pow_left' sub n)
  refine ⟨c,cp,fun m => ?_⟩
  let n := c*m
  let H := homogeneousSubmodule (Fin 3) ℂ n
  let _ : Module.Finite ℂ H := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let B := Module.finBasis ℂ H
  let P (i : Fin (finrank ℂ H) × Fin t) : A₄ := L i.2 * rename s (B i.1).val
  have hom (i : Fin (finrank ℂ H)) : ((B i).val).IsHomogeneous n :=
    (mem_homogeneousSubmodule ..).mp (B i).property
  have deg' (i : Fin (finrank ℂ H) × Fin t) : (P i).totalDegree ≤ n+(t-1) := by
    apply (totalDegree_mul ..).trans
    simpa only [add_comm] using Nat.add_le_add (ldeg i.2)
      ((hom i.1).rename_isHomogeneous (f := s)).totalDegree_le
  have orders (i : Fin (finrank ℂ H) × Fin t) : P i ∈ fibreCentreOrigin 4 ℂ ^ n := by
    apply Ideal.mul_mem_left
    have h := fibreCentreHomogeneousPower (rename s (B i.1).val) n
    rwa [homogeneousComponent_eq_self ((hom i.1).rename_isHomogeneous (f := s))] at h
  let ev : H →ₗ[ℂ] F := (aeval y).toLinearMap.domRestrict H
  have evInj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    apply Subtype.ext
    exact surfaceRatioHomogeneousFaithful b (live (I 0)) cone
      ((mem_homogeneousSubmodule ..).mp v.property) hv
  have ind := (B.linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr evInj))
  have ens := (linearIndependent_smul ind ei).map' (LinearMap.mulLeft ℂ (μ^n))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (pow_ne_zero _ μn)))
  have eval (i : Fin (finrank ℂ H) × Fin t) : f (P i)=μ^n * (ev (B i.1) • e i.2) := by
    have term : f (rename s (B i.1).val) = μ^n * F.val (ev (B i.1)) := by
      change aeval a (rename s (B i.1).val)=_
      rw [aeval_rename]
      change aeval (fun j => a (s j)) (B i.1).val=_
      rw [scale,(hom i.1).aeval_smul_of_algebra,smul_eq_mul,←MvPolynomial.comp_aeval_apply]
      rfl
    simp only [P,map_mul,lval,term,Algebra.smul_def]
    change e i.2 * (μ^n * F.val (ev (B i.1)))=μ^n * (F.val (ev (B i.1)) * e i.2)
    ac_rfl
  have eqv : LinearIndependent ℂ (fun i => q (P i)) :=
    LinearIndependent.of_comp (Ideal.kerLiftAlg f).toLinearMap
      (by
        change LinearIndependent ℂ (fun i => f (P i))
        simp_rw [eval]
        exact ens)
  have count : finrank ℂ H=(n+2).choose 2 := by
    change finrank ℂ (homogeneousSubmodule (Fin 3) ℂ n)=_
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq,
      show 3+n-1=n+2 by omega]
    exact Nat.choose_symm_of_eq_add rfl
  have comp := fibreCentreHilbertWithJets J n (n+(t-1)) (by omega) P deg' orders eqv
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,count,rank] at comp
  change 2*(t*((n+2).choose 2))+m^2 ≤ _
  rw [Nat.mul_comm t ((n+2).choose 2)]
  calc
    _ ≤ 2*(((n+2).choose 2)*t+
        finrank ℂ (MvPolynomial (Fin 4) ℂ ⧸ (J ⊔ fibreCentreOrigin 4 ℂ ^ n))) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (jets m) _
    _ ≤ _ := Nat.mul_le_mul_left 2 (comp.trans (fullRank _))

end
end SquareFreeQuintic
