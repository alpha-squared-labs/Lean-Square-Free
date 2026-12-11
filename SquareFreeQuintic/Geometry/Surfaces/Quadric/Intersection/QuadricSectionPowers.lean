/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricSingleFixedModel
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricSingleFixedModel
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricAffineCofactorPencil
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCoordinateLayers
import Mathlib.Tactic

/-! Lifting the length of an affine coordinate cut to the original paired section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

/-- Independent classes modulo a regular element lift to independent layers
of any finite collection of its successive powers. -/
theorem linearIndependentModuloPowers {R : Type*} [CommRing R] [Algebra ℂ R]
    {ι : Type*} [Fintype ι] (x : R) (regular : Function.Injective (· * x)) (v : ι → R)
    (ind : LinearIndependent ℂ (fun i => Ideal.Quotient.mkₐ ℂ (Ideal.span {x}) (v i)))
    (n : ℕ) : LinearIndependent ℂ (fun p : Fin n × ι => v p.2*x^p.1.val) := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {x})
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have vanish (m : ℕ) (a : Fin m → ι → ℂ)
      (zero : ∑ k, (∑ i, a k i • v i)*x^k.val = 0) : ∀ k i, a k i = 0 := by
    induction m with
    | zero => exact fun k => k.elim0
    | succ m ih =>
      let s := ∑ i, a 0 i • v i
      let t := ∑ k : Fin m, (∑ i, a k.succ i • v i)*x^k.val
      have eq : s+t*x = 0 := by
        rw [Fin.sum_univ_succ] at zero
        simpa only [s,t,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,mul_assoc,sum_mul] using zero
      have first : ∀ i, a 0 i = 0 := by
        apply Fintype.linearIndependent_iff.mp ind
        have h := congrArg q eq
        simpa only [map_add,map_mul,qx,mul_zero,add_zero,map_zero,s,map_sum,map_smul] using h
      have tail : t = 0 := by
        apply regular
        simpa only [s,first,zero_smul,sum_const_zero,zero_add,zero_mul] using eq
      exact fun k i => Fin.cases (first i) (fun l => ih (fun j => a j.succ) tail l i) k
  apply Fintype.linearIndependent_iff.mpr
  intro c h p
  rw [Fintype.sum_prod_type] at h
  simp only [← smul_mul_assoc,← sum_mul] at h
  exact vanish n (fun k i => c (k,i)) h p.1 p.2

private theorem leftPowerGrade (n : ℕ) : n • ((1:ℤ),(0:ℤ)) = ((n:ℤ),0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul,ih]; simp [Nat.cast_succ]

private theorem leftProductGrade {f g : BiPoly 5} {a b : ℕ}
    (hf : f ∈ coneDegreeSpace 5 (a,0)) (hg : g ∈ coneDegreeSpace 5 (b,0)) :
    f*g ∈ coneDegreeSpace 5 (((a+b:ℕ):ℤ),0) := by
  change (f*g).IsWeightedHomogeneous coneBlockWeight (((a+b:ℕ):ℤ),0)
  simpa only [Nat.cast_add,Prod.mk_add_mk,add_zero] using hf.mul hg

private theorem leftPower {f : BiPoly 5} (hf : f ∈ coneDegreeSpace 5 (1,0)) (n : ℕ) :
    f^n ∈ coneDegreeSpace 5 ((n:ℤ),0) := leftPowerGrade n ▸ hf.pow n

set_option maxHeartbeats 1000000 in
private theorem leftChartLift (φ : BiPoly 5 →ₐ[ℂ] A)
    (one : (1:A) ∈ Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))))
    (axes : ∀ j : Fin 2, X j ∈ Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i))))) :
    ∃ U : BiPoly 5, U ∈ coneDegreeSpace 5 (1,0) ∧ φ U = 1 ∧
      ∀ P : A, ∃ (n : ℕ) (G : BiPoly 5), G ∈ coneDegreeSpace 5 ((n:ℤ),0) ∧ φ G = P := by
  have span : Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))) ≤
      (coneDegreeSpace 5 (1,0)).map φ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_map_of_mem (isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i))
  obtain ⟨U,u,unit⟩ := Submodule.mem_map.mp (span one)
  choose T grade value using fun j => Submodule.mem_map.mp (span (axes j))
  refine ⟨U,u,unit,fun P => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isWeightedHomogeneous_C _ _,φ.commutes c⟩
  | add P Q hP hQ =>
    obtain ⟨a,G,hG,valG⟩ := hP
    obtain ⟨b,H,hH,valH⟩ := hQ
    have g := leftProductGrade hG (leftPower u b)
    have h := leftProductGrade hH (leftPower u a)
    rw [add_comm b a] at h
    refine ⟨a+b,G*U^b+H*U^a,(coneDegreeSpace 5 _).add_mem g h,?_⟩
    simp only [map_add,map_mul,map_pow,show φ U = 1 from unit,
      show φ G=P from valG,show φ H=Q from valH,one_pow,mul_one]
  | mul_X P j hP =>
    obtain ⟨a,G,hG,valG⟩ := hP
    refine ⟨a+1,G*T j,leftProductGrade hG (grade j),?_⟩
    rw [map_mul,show φ G=P from valG,show φ (T j)=X j from value j]

set_option maxHeartbeats 1700000 in
/-- The length of an affine coordinate cut, measured by independent classes
in its quotient, is paid by the left degree of the original paired section. -/
theorem quadricAffineCutLeftDegree {J : Ideal (BiPoly 5)} {g r : ℕ} (linear : coneLinearHilbert J g r)
    (φ : BiPoly 5 →ₐ[ℂ] A) (F : A)
    (one : (1:A) ∈ Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))))
    (axes : ∀ j : Fin 2, X j ∈ Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))))
    (i j : Fin 5) (contain : J ≤ (Ideal.span {F}).comap φ.toRingHom)
    (left : IsRelPrime F (φ (X (.inl i)))) (right : IsRelPrime F (φ (X (.inr j))))
    (c : ℕ) (v : Fin c → A)
    (ind : let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
      LinearIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span {q (φ (X (.inl i)))}) (q (v k)))) :
    c ≤ g := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let x : BiPoly 5 := X (.inl i)
  let y : BiPoly 5 := X (.inr j)
  have dx : x ∈ coneDegreeSpace 5 (1,0) := isWeightedHomogeneous_X ℂ coneBlockWeight _
  have dy : y ∈ coneDegreeSpace 5 (0,1) := isWeightedHomogeneous_X ℂ coneBlockWeight _
  obtain ⟨U,u,unit,lift⟩ := leftChartLift φ one axes
  choose w G hG valG using fun k => lift (v k)
  let k := univ.sup w
  have lw (l : Fin c) : w l ≤ k := le_sup (mem_univ l)
  let H (l : Fin c) := G l*U^(k-w l)
  have gradeH (l : Fin c) : H l ∈ coneDegreeSpace 5 ((k:ℤ),0) := by
    have grade := leftProductGrade (hG l) (leftPower u (k-w l))
    rwa [Nat.add_sub_of_le (lw l)] at grade
  have valH (l : Fin c) : φ (H l) = v l := by simp [H,valG l,unit]
  let T := A ⧸ Ideal.span {F}
  let f : (BiPoly 5 ⧸ J) →ₐ[ℂ] T := Ideal.Quotient.liftₐ J (q.comp φ)
    (fun P hP => Ideal.Quotient.eq_zero_iff_mem.mpr (contain hP))
  apply linearHilbertLeftBound linear k c
  intro n b
  let W := coneQuotientPiece J (((n+k:ℕ):ℤ),b)
  let column (p : Fin (n+1) × Fin c) : BiPoly 5 := H p.2*x^p.1.val*U^(n-p.1.val)*y^b
  have grade (p : Fin (n+1) × Fin c) : column p ∈ coneDegreeSpace 5 (((n+k:ℕ):ℤ),b) := by
    have left := leftProductGrade (leftProductGrade (gradeH p.2) (leftPower dx p.1.val))
      (leftPower u (n-p.1.val))
    have sum : k+p.1.val+(n-p.1.val)=n+k := by have := p.1.isLt; omega
    rw [sum] at left
    have powY : b • ((0:ℤ),(1:ℤ)) = (0,(b:ℤ)) := by
      induction b with
      | zero => rfl
      | succ b ih => rw [succ_nsmul,ih]; simp [Nat.cast_succ]
    change (H p.2*x^p.1.val*U^(n-p.1.val)*y^b).IsWeightedHomogeneous coneBlockWeight (((n+k:ℕ):ℤ),b)
    simpa only [powY,Prod.mk_add_mk,add_zero,zero_add] using left.mul (dy.pow b)
  let cols (p : Fin (n+1) × Fin c) : W :=
    ⟨Ideal.Quotient.mkₐ ℂ J (column p),Submodule.mem_map_of_mem (grade p)⟩
  let h := f.toLinearMap.comp W.subtype
  have image (p : Fin (n+1) × Fin c) :
      h (cols p) = q (v p.2)*(q (φ x))^p.1.val*(q (φ y))^b := by
    change q (φ (column p)) = _
    simp [column,valH,unit]
  have leftReg : Function.Injective (fun w : T => w*q (φ x)) := by
    simpa only [q,Ideal.Quotient.mkₐ_eq_mk,pow_one] using quotientTimesPowerInjective F (φ x) left 1
  have hp := linearIndependentModuloPowers (q (φ x)) leftReg (fun l => q (v l)) ind (n+1)
  let mulY : T →ₗ[ℂ] T :=
    { toFun := fun a => a*(q (φ y))^b
      map_add' := fun a b => add_mul a b _
      map_smul' := fun a b => smul_mul_assoc a b _ }
  have hm : Function.Injective mulY := quotientTimesPowerInjective F (φ y) right b
  have independent : LinearIndependent ℂ cols := by
    apply LinearIndependent.of_comp h
    rw [show h ∘ cols = mulY ∘ (fun p : Fin (n+1) × Fin c => q (v p.2)*(q (φ x))^p.1.val)
      from funext image]
    exact hp.map' mulY (LinearMap.ker_eq_bot.mpr hm)
  have rank := independent.fintype_card_le_finrank
  simp only [Fintype.card_prod,Fintype.card_fin,mul_comm (n+1) c] at rank
  change (c:ℝ)*(n+1) ≤ (finrank ℂ W:ℝ)
  exact_mod_cast rank

set_option maxHeartbeats 1600000 in
/-- Independent classes on a coordinate cut of a primitive pencil member
give the corresponding lower bound for the left mixed degree of the paired section. -/
theorem quadricAffineTimeMemberColumnsDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p)
    (s : K) (a : Fin 5 → A) (value : ∀ k, aeval p (a k) = s*D.a k)
    (N L : A) (prim : IsRelPrime N L) (ratio : aeval p N = D.n*aeval p L)
    (root : ∀ k, (a k)^2 ∣ N-C (D.θ k)*L)
    (one : (1:A) ∈ Submodule.span ℂ (Set.range a))
    (axes : ∀ k : Fin 2, X k ∈ Submodule.span ℂ (Set.range a))
    (z : ℂ) (nz : ∀ k, z ≠ D.θ k) (i : Fin 5) (count : ℕ) (v : Fin count → A)
    (vind : let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {N-C z*L})
      LinearIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span {q (a i)}) (q (v k)))) :
    count ≤ 2*d 0+1*d 1 := by
  let G := N-C z*L
  let b := quadricAffineRightForm N L D.θ a
  let φ : BiPoly 5 →ₐ[ℂ] A := aeval (Sum.elim a b)
  obtain ⟨paired,_,member⟩ := quadricAffinePencilEvaluation D p ind s a value N L ratio
  have copA (k : Fin 5) : IsRelPrime G (a k) := by
    intro R hg hk
    exact primitiveMembers N L prim (nz k) hg (hk.trans ((dvd_pow_self _ two_ne_zero).trans (root k)))
  have copB : IsRelPrime G (b 0) := (primitiveMembers N L prim (nz 0)).mul_right
    (IsRelPrime.prod_right fun j _ => (copA j).pow_right)
  let time := branchTimeSection D.θ z
  let J := branchTimeSectionIdeal D z
  have contain : J ≤ (Ideal.span {G}).comap φ.toRingHom := by
    apply sup_le (paired.trans (Ideal.comap_mono bot_le))
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change φ time ∈ Ideal.span {G}
    rw [member z,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have linear := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 time
    (branchTimeSectionHomogeneous _ _) (branchTimeSectionLive D full.2.2.2 z)
  have img (k : Fin 5) : φ (X (.inl k)) = a k := aeval_X ..
  have right : φ (X (.inr (0:Fin 5))) = b 0 := aeval_X ..
  have indAt (x : A) (eq : x = a i) :
      let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {G})
      LinearIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span {q x}) (q (v k))) := by
    subst x
    exact vind
  exact quadricAffineCutLeftDegree linear φ G
    (by simpa only [img] using one) (fun k => by simpa only [img] using axes k)
    i 0 contain (by simpa only [img] using copA i) (by simpa only [right] using copB) count v
    (indAt _ (img i))

end
end SquareFreeQuintic
