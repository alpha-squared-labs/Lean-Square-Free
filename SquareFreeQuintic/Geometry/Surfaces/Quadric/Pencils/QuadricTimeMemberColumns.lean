/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricSectionPowers
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricPencilRestriction
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricSingleFixedModel
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic

/-! The four squared contributions to an affine coordinate cut of the pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

private theorem independentInSquareQuotient {R : Type*} [CommRing R] [Algebra ℂ R]
    {ι : Type*} [Fintype ι] (x : R) (regular : Function.Injective (· * x)) (v : ι → R)
    (ind : LinearIndependent ℂ (fun i => Ideal.Quotient.mkₐ ℂ (Ideal.span {x}) (v i))) :
    LinearIndependent ℂ (fun p : Fin 2 × ι => Ideal.Quotient.mkₐ ℂ (Ideal.span {x^2}) (v p.2*x^p.1.val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {x})
  let r := Ideal.Quotient.mkₐ ℂ (Ideal.span {x^2})
  let a := ∑ i, c (0,i) • v i
  let b := ∑ i, c (1,i) • v i
  rw [Fintype.sum_prod_type,Fin.sum_univ_two] at eq
  have zero : r (a+b*x) = 0 := by
    simpa only [a,b,map_add,map_mul,map_sum,map_smul,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,
      sum_mul,smul_mul_assoc] using eq
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have first : ∀ i, c (0,i) = 0 := by
    apply Fintype.linearIndependent_iff.mp ind
    have mapped := congrArg q hw
    simpa only [a,map_sum,map_smul,map_add,map_mul,map_pow,qx,mul_zero,zero_add,add_zero,
      show (0:R ⧸ Ideal.span {x})^2=0 by simp,zero_mul] using mapped
  have ax : a = 0 := by simp [a,first]
  have bw : b = x*w := by
    apply regular
    calc
      b*x = x^2*w := by simpa only [ax,zero_add] using hw
      _ = (x*w)*x := by ring
  have second : ∀ i, c (1,i) = 0 := by
    apply Fintype.linearIndependent_iff.mp ind
    have mapped := congrArg q bw
    simpa only [b,map_sum,map_smul,map_mul,qx,zero_mul] using mapped
  rintro ⟨k,i⟩
  fin_cases k
  · exact first i
  · exact second i

private theorem independentAcrossProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {ξ : Type*} [Fintype ξ]
    {R : ι → Type*} [∀ j, AddCommGroup (R j)] [∀ j, Module ℂ (R j)]
    (v : ∀ j, ξ → R j) (ind : ∀ j, LinearIndependent ℂ (v j)) :
    LinearIndependent ℂ (fun p : ι × ξ => Pi.single p.1 (v p.1 p.2)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a relation p
  have atP := congrFun relation p.1
  rw [Fintype.sum_prod_type] at atP
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at atP
  rw [Fintype.sum_eq_single p.1] at atP
  · apply Fintype.linearIndependent_iff.mp (ind p.1) (fun k => a (p.1,k)) _ p.2
    simpa only [Pi.single_eq_same] using atP
  · intro j off
    simp only [Pi.single_eq_of_ne off.symm,smul_zero,sum_const_zero]

private theorem liftIndependentCutColumns {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (g : R →ₐ[ℂ] S) (onto : Function.Surjective g)
    (F a : R) (killF : g F = 0) (killA : g a = 0)
    {ι : Type*} (b : ι → S) (ind : LinearIndependent ℂ b) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    ∃ v : ι → R, LinearIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span {q a}) (q (v k))) := by
  intro q
  let K : Ideal R := Ideal.span {F}
  have hF : K ≤ RingHom.ker g.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr killF)
  let g₁ := Ideal.Quotient.liftₐ K g hF
  let J : Ideal (R ⧸ K) := Ideal.span {q a}
  have hA : J ≤ RingHom.ker g₁.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr killA)
  let g₂ := Ideal.Quotient.liftₐ J g₁ hA
  let p := Ideal.Quotient.mkₐ ℂ J
  choose v hv using fun k => onto (b k)
  refine ⟨v,LinearIndependent.of_comp g₂.toLinearMap ?_⟩
  change LinearIndependent ℂ (fun k => g₂ (p (q (v k))))
  rw [show (fun k => g₂ (p (q (v k)))) = b from funext hv]
  exact ind

set_option maxHeartbeats 1100000 in
private theorem liftCoprimeSquareColumns {A' R : Type*} [CommRing A'] [CommRing R]
    [Algebra ℂ A'] [Algebra ℂ R] (q : A' →ₐ[ℂ] R) (surj : Function.Surjective q)
    (F a : A') (zeroA : q a = 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (coprime : Pairwise (Function.onFun IsCoprime x))
    (regular : ∀ j, Function.Injective (· * x j))
    (length : ∀ j, 2 ≤ finrank ℂ (R ⧸ Ideal.span {x j}))
    (divides : ∀ j, x j^2 ∣ q F) (k : ℕ) (card : Fintype.card ι * 4 = k) :
    let f := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    ∃ v : Fin k → A', LinearIndependent ℂ (fun l => Ideal.Quotient.mkₐ ℂ (Ideal.span {f a}) (f (v l))) := by
  let J (j : ι) : Ideal R := Ideal.span {x j^2}
  let R' := ∀ j : ι, R ⧸ J j
  let e : R →ₐ[ℂ] R' := AlgHom.pi (fun j : ι => Ideal.Quotient.mkₐ ℂ (J j))
  have comax : Pairwise (Function.onFun IsCoprime J) := by
    intro j l apart
    exact (Ideal.isCoprime_span_singleton_iff ..).mpr (coprime apart).pow_left.pow_right
  have lifted (j : ι) :
      ∃ v : Fin 2 → R, LinearIndependent ℂ (fun l => Ideal.Quotient.mkₐ ℂ (Ideal.span {x j}) (v l)) := by
    obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (length j)
    choose u hu using fun l => Ideal.Quotient.mk_surjective (v l)
    exact ⟨u,by simpa only [Ideal.Quotient.mkₐ_eq_mk,hu] using hv⟩
  choose v hv using lifted
  let b (j : ι) (p : Fin 2 × Fin 2) := Ideal.Quotient.mkₐ ℂ (J j) (v j p.2*x j^p.1.val)
  have ind (j : ι) : LinearIndependent ℂ (b j) :=
    independentInSquareQuotient (x j) (regular j) (v j) (hv j)
  let order : Fin k ≃ ι × (Fin 2 × Fin 2) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_prod,Fintype.card_fin,show 2*2=4 by decide] using card.symm)
  let basis (l : Fin k) : R' := Pi.single (order l).1 (b (order l).1 (order l).2)
  have independent : LinearIndependent ℂ basis :=
    (independentAcrossProduct b ind).comp order order.injective
  let g : A' →ₐ[ℂ] R' := e.comp q
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨r,hr⟩ := Ideal.pi_quotient_surjective comax y
    obtain ⟨p,hp⟩ := surj r
    refine ⟨p,funext (fun j => ?_)⟩
    change Ideal.Quotient.mk (J j) (q p) = y j
    rw [hp,hr j]
  have vanishA : g a = 0 := by
    change e (q a) = 0
    rw [zeroA,map_zero]
  have vanishF : g F = 0 := by
    funext j
    change Ideal.Quotient.mk (J j) (q F) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (divides j))
  exact liftIndependentCutColumns g onto F a vanishF vanishA basis independent

set_option maxHeartbeats 2000000 in
/-- In the absence of triple coordinate points, four pair lengths of at
least two yield sixteen independent classes on each general time member. -/
theorem quadricRestrictedTimeMemberColumns (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (a : Fin 5 → A) (N L : A) (square : ∀ i, (a i)^2 ∣ N-C (θ i)*L)
    (i : Fin 5) (z : ℂ)
    (coprime : ∀ j : Fin 5, i ≠ j → IsRelPrime (a i) (a j))
    (noTriple : ∀ j k, i ≠ j → i ≠ k → j ≠ k → ∀ x : Fin 2 → ℂ,
      aeval x (a i) = 0 → aeval x (a j) = 0 → aeval x (a k) ≠ 0)
    (length : ∀ j : Fin 5, i ≠ j → 2 ≤ finrank ℂ (A ⧸ Ideal.span {a i,a j})) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {N-C z*L})
    ∃ v : Fin 16 → A,
      LinearIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span {q (a i)}) (q (v k))) := by
  classical
  intro f
  let al : Ideal A := Ideal.span {a i}
  let R := A ⧸ al
  let q := Ideal.Quotient.mkₐ ℂ al
  let T := {j // j ∈ univ.erase i}
  let x (j : T) := q (a j.val)
  have apart (j : T) : i ≠ j.val := (mem_erase.mp j.property).1.symm
  have comax : Pairwise (Function.onFun IsCoprime x) := by
    intro j k jk
    exact quadricRestrictedCoordinatesCoprime a i noTriple j.val k.val (apart j) (apart k)
      (fun h => jk (Subtype.ext h))
  have images (j : T) : 2 ≤ finrank ℂ (R ⧸ Ideal.span {x j}) := by
    have Jmap : (Ideal.span {a j.val}).map q.toRingHom = Ideal.span {x j} := by
      rw [Ideal.map_span,Set.image_singleton]
      rfl
    have eq := (DoubleQuot.quotQuotEquivQuotSupₐ ℂ al (Ideal.span {a j.val})).toLinearEquiv.finrank_eq
    change finrank ℂ (R ⧸ (Ideal.span {a j.val}).map q.toRingHom) =
      finrank ℂ (A ⧸ (al ⊔ Ideal.span {a j.val})) at eq
    rw [Jmap,show al ⊔ Ideal.span {a j.val} = Ideal.span {a i,a j.val} from (Ideal.span_insert ..).symm] at eq
    exact eq ▸ length j.val (apart j)
  have regular (j : T) : Function.Injective (fun r : R => r*x j) := by
    simpa only [x,q,Ideal.Quotient.mkₐ_eq_mk,pow_one] using
      quotientTimesPowerInjective (a i) (a j.val) (coprime _ (apart j)) 1
  have card : Fintype.card T * 4 = 16 := by simp [T]
  have qi : q (a i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have root : q (N-C (θ i)*L) = 0 := by
    obtain ⟨Q,hQ⟩ := square i
    rw [hQ,map_mul,map_pow,qi,zero_pow two_ne_zero,zero_mul]
  have qN : q N = q (C (θ i))*q L := by
    rw [map_sub,map_mul] at root
    exact sub_eq_zero.mp root
  have divides (j : T) : x j^2 ∣ q (N-C z*L) := by
    have divL : x j^2 ∣ q L := (dvd_prod_of_mem _ j.property).trans
      (quadricRestrictedDenominatorProduct θ distinct a N L square i noTriple)
    rw [map_sub,map_mul,qN,← sub_mul]
    exact dvd_mul_of_dvd_right divL _
  exact liftCoprimeSquareColumns q Ideal.Quotient.mk_surjective (N-C z*L) (a i) qi
    x comax regular images divides 16 card

end
end SquareFreeQuintic
