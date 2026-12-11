/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreProjectiveCone
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.Tactic

/-! The graded Hilbert increment of a homogeneous cone and its affine pivot chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- The dimension of a homogeneous degree piece is the first difference
of the affine cone's degree-filtered Hilbert function at every degree. -/
theorem fibreCentreGradedIncrement {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ))
    (hom : ∀ P∈I,∀ n,homogeneousComponent n P∈I) (n : ℕ) :
    let q := Ideal.Quotient.mkₐ ℂ I
    let W := (homogeneousSubmodule (Fin r) ℂ (n+1)).map q.toLinearMap
    fibreCentreHilbert I n+Module.finrank ℂ W=fibreCentreHilbert I (n+1) := by
  classical
  intro q W
  let U (d : ℕ) := (totalSpace d : Submodule ℂ (MvPolynomial (Fin r) ℂ)).map q.toLinearMap
  let _ : Module.Finite ℂ (totalSpace (σ := Fin r) (K := ℂ) n) := totalSpace_finite n
  let _ : Module.Finite ℂ (homogeneousSubmodule (Fin r) ℂ (n+1)) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have join : U n⊔W=U (n+1) := by
    apply le_antisymm
    · apply sup_le
      · exact Submodule.map_mono (fun P hp => mem_totalSpace.mpr ((mem_totalSpace.mp hp).trans (Nat.le_succ n)))
      · exact Submodule.map_mono (fun P hp => mem_totalSpace.mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le)
    · rintro _ ⟨P,hp,rfl⟩
      change q P∈_
      rw [show q P=∑ j∈range (P.totalDegree+1),q (homogeneousComponent j P) by rw [←map_sum,sum_homogeneousComponent]]
      apply Submodule.sum_mem
      intro j hj
      have hj' := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (mem_totalSpace.mp hp)
      by_cases small : j≤n
      · apply Submodule.mem_sup_left
        exact ⟨_,mem_totalSpace.mpr ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans small),rfl⟩
      · have eqn : j=n+1 := by omega
        exact Submodule.mem_sup_right ⟨_,eqn ▸ homogeneousComponent_isHomogeneous j P,rfl⟩
  have dis : U n⊓W=⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨a,ha,eqn⟩,⟨b,hb,rfl⟩⟩
    change q a=q b at eqn
    have mem : b-a∈I := Ideal.Quotient.eq_zero_iff_mem.mp (show q (b-a)=0 by rw [map_sub,eqn,sub_self])
    have top := hom (b-a) mem (n+1)
    rw [map_sub,homogeneousComponent_eq_self hb,homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le (mem_totalSpace.mp ha)),sub_zero] at top
    exact Ideal.Quotient.eq_zero_iff_mem.mpr top
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq (U n) W
  rw [join,dis,finrank_bot,add_zero] at ranks
  exact ranks.symm

/-- The degree-n homogeneous piece of the cone is linearly isomorphic
to the at-most-n filtered piece on any live centred pivot chart. -/
theorem fibreCentreCentredHilbert (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F∈I,∀ n,homogeneousComponent n F∈I) (o : Fin 5 → ℂ) (i : Fin 5)
    (live : genericPoint I i≠0) (n : ℕ) :
    Module.finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap)=
      fibreCentreHilbert (fibreCentreCentredIdeal I o i) n := by
  let x := genericPoint I
  let K := FractionRing (A₅ ⧸ I)
  let c (j : Fin 4) := o (i.succAbove j)/o i
  let y (j : Fin 4) := x (i.succAbove j)/x i - algebraMap ℂ K (c j)
  let J := fibreCentreCentredIdeal I o i
  let q := Ideal.Quotient.mkₐ ℂ I
  let q' := Ideal.Quotient.mkₐ ℂ J
  let H := (taylor c).comp (TauCeti.dehomogenize i)
  have ker (F : A₅) (d : ℕ) (deg : F.IsHomogeneous d) : H F∈J ↔ F∈I := by
    change aeval y (taylor c (TauCeti.dehomogenize i F))=0 ↔ _
    rw [taylor_apply]
    rw [comp_aeval_apply]
    simp only [map_add,aeval_X,aeval_C,y,K,sub_add_cancel,TauCeti.aeval_dehomogenize,
      Fin.insertNth_one_div_eq_inv_smul i x live,deg.aeval_smul_of_algebra,smul_eq_mul,mul_eq_zero,
      or_iff_right (pow_ne_zero d (inv_ne_zero (show x i≠0 from live)))]
    exact aeval_genericPoint_eq_zero_iff I F
  let h := q'.comp H
  have zero (F : A₅) (mem : F∈I) : h F=0 := by
    conv_lhs => rw [←sum_homogeneousComponent F,map_sum]
    apply sum_eq_zero
    intro j _
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ker _ j (homogeneousComponent_isHomogeneous j F)).mpr (hom F mem j))
  let φ := Ideal.Quotient.liftₐ I h zero
  let U := (homogeneousSubmodule (Fin 5) ℂ n).map q.toLinearMap
  let V := (totalSpace n : Submodule ℂ A₄).map q'.toLinearMap
  have eqn (F : A₅) : φ (q F)=q' (H F) := rfl
  have onto : U.map φ.toLinearMap=V := by
    apply le_antisymm
    · rintro _ ⟨_,⟨F,hF,rfl⟩,rfl⟩
      refine ⟨H F,mem_totalSpace.mpr ?_,rfl⟩
      change (taylor c (TauCeti.dehomogenize i F)).totalDegree≤n
      rw [totalDegree_taylor]
      exact (TauCeti.totalDegree_dehomogenize_le i F).trans ((mem_homogeneousSubmodule _ _).mp hF).totalDegree_le
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨F,deg,atChart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (p := taylor (-c) p)
        (by simpa only [totalDegree_taylor] using mem_totalSpace.mp hp)
      refine ⟨q F,⟨F,deg,rfl⟩,?_⟩
      change q' (taylor c (TauCeti.dehomogenize i F))=q' p
      simp [atChart,taylor_taylor]
  have inj : Function.Injective (φ.toLinearMap.domRestrict U) := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    rintro ⟨_,⟨F,deg,rfl⟩⟩ hz
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ker F n deg).mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show q' (H F)=0 from hz)))
  have range : (φ.toLinearMap.domRestrict U).range=V := by
    rw [←onto]
    ext z
    exact ⟨fun ⟨v,eq⟩ => ⟨v.val,v.property,eq⟩,fun ⟨v,hv,eq⟩ => ⟨⟨v,hv⟩,eq⟩⟩
  have ranks := (LinearEquiv.ofInjective _ inj).finrank_eq
  rwa [range] at ranks

private theorem cubicIncrement (p q : Polynomial ℚ) (degree : p.natDegree=3)
    (diff : ∀ᶠ n : ℕ in atTop,q.eval ((n:ℚ)+1)=p.eval ((n:ℚ)+1)-p.eval (n:ℚ)) :
    q.natDegree=2 ∧ q.coeff 2=3*p.coeff 3 := by
  let S : Polynomial ℚ := Polynomial.C (3*p.coeff 3)*Polynomial.X^2 +
    Polynomial.C (2*p.coeff 2-3*p.coeff 3)*Polynomial.X + Polynomial.C (p.coeff 1-p.coeff 2+p.coeff 3)
  have expansion (z : ℚ) : p.eval z=p.coeff 0+p.coeff 1*z+p.coeff 2*z^2+p.coeff 3*z^3 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
    simp [sum_range_succ]
  obtain ⟨N,beyond⟩ := eventually_atTop.mp diff
  have equal : q=S := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f (n : ℕ) : ℚ := ((n+N:ℕ):ℚ)+1
    have inj : Function.Injective f := by
      intro n m eqn
      exact Nat.add_right_cancel (by exact_mod_cast add_right_cancel eqn : n+N=m+N)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    change q.eval (((n+N:ℕ):ℚ)+1)=S.eval _
    rw [beyond _ (by omega),expansion,expansion]
    simp [S,f]
    ring
  have coeff : S.coeff 2=3*p.coeff 3 := by
    simp only [S,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
    norm_num
  have nz : p.coeff 3≠0 := by
    rw [←degree,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at degree)
  rw [equal]
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (coeff ▸ mul_ne_zero (by norm_num) nz),coeff⟩
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have k0 : k≠0 := by omega
  have k1 : k≠1 := by omega
  have k2 : k≠2 := by omega
  simp only [S,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
  simp [k0,k1,k2]

/-- In any live affine pivot chart, translating the origin to the
centre preserves the projective surface degree. Its Hilbert polynomial
has degree two by taking the first difference of the cone polynomial. -/
theorem fibreCentreCentredDegree (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I=3)
    (hom : ∀ F∈I,∀ n,homogeneousComponent n F∈I) (o : Fin 5 → ℂ) (i : Fin 5)
    (live : genericPoint I i≠0) :
    let J := fibreCentreCentredIdeal I o i
    affineDimension J=2 ∧ affineDegree J=affineDegree I := by
  intro J
  have hi : ∀ᶠ n : ℕ in atTop,(fibreCentreHilbert I n:ℚ)=(coordinateHilbert I).eval (n:ℚ) := coordinateHilbert_eventually I
  have hj : ∀ᶠ n : ℕ in atTop,(fibreCentreHilbert J n:ℚ)=(coordinateHilbert J).eval (n:ℚ) := coordinateHilbert_eventually J
  have shift : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have diff : ∀ᶠ n : ℕ in atTop,(coordinateHilbert J).eval ((n:ℚ)+1)=
      (coordinateHilbert I).eval ((n:ℚ)+1)-(coordinateHilbert I).eval (n:ℚ) := by
    filter_upwards [hi,shift.eventually hi,shift.eventually hj] with n now later small
    have inc := fibreCentreGradedIncrement I hom n
    dsimp only at inc
    rw [fibreCentreCentredHilbert I hom o i live (n+1)] at inc
    have eqn : (fibreCentreHilbert I n:ℚ)+fibreCentreHilbert J (n+1)=fibreCentreHilbert I (n+1) := by exact_mod_cast inc
    change (fibreCentreHilbert I (n+1):ℚ)=_ at later
    change (fibreCentreHilbert J (n+1):ℚ)=_ at small
    rw [now,later,small] at eqn
    push_cast at eqn
    linarith
  obtain ⟨dimJ,coeff⟩ := cubicIncrement _ _ dim diff
  refine ⟨dimJ,?_⟩
  rw [affineDegree,affineDegree,show affineDimension J=2 from dimJ,dim,coeff]
  norm_num [Nat.factorial]
  ring

end
end SquareFreeQuintic
