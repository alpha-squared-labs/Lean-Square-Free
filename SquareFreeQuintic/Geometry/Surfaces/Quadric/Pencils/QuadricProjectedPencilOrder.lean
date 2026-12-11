/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateJets
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricProjectedConic
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricProjectedConic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

/-! Orders of the projected time pencil on the image line of a coordinate conic. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 3) ℂ
local notation "P" => Fin 2 → ℂ
local notation "U" => Polynomial ℂ

set_option maxHeartbeats 1700000 in
private theorem projectedPencilDenominator {h : Fin 2} {b : Fin 3 → ℂ} {u : Fin 3 → P} (i : Fin 3)
    (first : u i 1 ≠ 0) (both : h = 1 → u i 0 ≠ 0)
    (c v : Fin 3 → ℂ)
    (forms : ∀ j, projectedConicForms h b u i j = Polynomial.C (c j)+Polynomial.C (v j)*Polynomial.X)
    (span : ∀ z : Fin 3 → ℂ, z i=0 → ∃ a b : ℂ, z=a • c+b • v)
    (N L : A) (noFactor : ¬ quadricCentredForm h (b i) (u i) ∣ L)
    {m : ℕ} (G H : B) (homG : G.IsHomogeneous m) (homH : H.IsHomogeneous m) (cop : IsRelPrime G H)
    (ratio : let F := fun j => quadricCentredForm h (b j) (u j)
      L * aeval F G = N * aeval F H) :
    aeval (projectedConicForms h b u i) H ≠ 0 := by
  let F (j : Fin 3) := quadricCentredForm h (b j) (u j)
  let T := conicLead h (b i) (u i)
  let I : Ideal A := Ideal.span {F i}
  have prime : Prime (F i) := centredConicPrime h (b i) (u i) first both
  change L * aeval F G = N * aeval F H at ratio
  have specialize {J : B} (hom : J.IsHomogeneous m) (y : P) (atY : eval y (F i)=0) :
      T.eval (y 0)^m * eval y (aeval F J) =
        (y 0)^m * (aeval (projectedConicForms h b u i) J).eval (y 0) := by
    have eq := projectedConicEval (aeval y) h b u i (by simpa only [aeval_eq_eval] using atY) hom
    simpa only [aeval_eq_eval,eval_X,MvPolynomial.eval_toMvPolynomial] using eq
  intro vanish
  have divH : F i ∣ aeval F H := by
    have inside : aeval F H ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro y hy
      have atY := hy (F i) (Ideal.mem_span_singleton_self (F i))
      change eval y (F i) = 0 at atY
      change eval y (aeval F H) = 0
      have live := (conicPointNonzero h (b i) (u i) y first both atY).1
      have eq := specialize homH y atY
      rw [vanish,Polynomial.eval_zero,mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero m live)
    obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp inside
    exact prime.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hk)
  have divG : F i ∣ aeval F G :=
    (prime.dvd_mul.mp (ratio ▸ dvd_mul_of_dvd_right divH N)).resolve_left noFactor
  let V := aeval (projectedConicForms h b u i) G
  have tLive : T ≠ 0 := by
    intro z
    exact first (by simpa [T,conicLead] using congrArg (Polynomial.eval 0) z)
  have gZero : V = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have many : (Set.univ \ ({t : ℂ | T.IsRoot t} ∪ {0})).Infinite :=
      Set.infinite_univ.sdiff ((Polynomial.finite_setOfPred_isRoot tLive).union (Set.finite_singleton _))
    apply many.mono
    intro t ht
    have notRoot : T.eval t ≠ 0 := fun zero => ht.2 (Or.inl zero)
    have notZero : t ≠ 0 := fun zero => ht.2 (Or.inr zero)
    obtain ⟨y,xy,hy⟩ := conicPointWithAxis h (b i) (u i) t notRoot
    have val : eval y (aeval F G) = 0 := by
      obtain ⟨W,eq⟩ := divG
      rw [eq,map_mul,hy,zero_mul]
    have eq := specialize homG y hy
    rw [val,mul_zero,xy] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero m notZero)
  have dx (J : B) (hom : J.IsHomogeneous m) (dead : aeval (projectedConicForms h b u i) J=0) :
      X i ∣ J := by
    apply projectedConicLineFaithful c v i span hom
    rwa [← funext forms]
  exact (show Prime (X i : B) from MvPolynomial.prime_X).not_isUnit
    (cop (dx G homG gZero) (dx H homH vanish))

private theorem jetFirstAxisUnit {n : ℕ} (s : ℂ) (live : s ≠ 0) :
    IsUnit (quadricJetQuotient n (Polynomial.X+Polynomial.C s)) := by
  let q := quadricJetQuotient n
  have zero : (q Polynomial.X)^n=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_add]
  exact (show IsNilpotent (q Polynomial.X) from ⟨n,zero⟩).isUnit_add_right_of_commute
    (((IsUnit.mk0 _ live).map Polynomial.C).map q) (Commute.all ..)

private theorem shiftedJetDivisibility (n : ℕ) (s : ℂ) (g : U)
    (zero : quadricJetQuotient n (Polynomial.taylor s g)=0) :
    (Polynomial.X-Polynomial.C s)^n ∣ g := by
  have div : Polynomial.X^n ∣ Polynomial.taylor s g :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have translated := map_dvd (Polynomial.taylorAlgHom (-s)) div
  change Polynomial.taylor (-s) (Polynomial.X^n) ∣ Polynomial.taylor (-s) (Polynomial.taylor s g)
    at translated
  simpa only [Polynomial.taylor_pow,Polynomial.taylor_X,Polynomial.C_neg,
    ← sub_eq_add_neg,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero] using translated

private theorem jetAxisEval {n : ℕ} (s : ℂ) (ψ : A →ₐ[ℂ] quadricJetRing n)
    (axis : ψ (X 0) = quadricJetQuotient n (Polynomial.X+Polynomial.C s)) (g : U) :
    ψ (onFirstAxis g)=quadricJetQuotient n (Polynomial.taylor s g) := by
  have eq : ψ.comp onFirstAxis = (quadricJetQuotient n).comp (Polynomial.taylorAlgHom s) := by
    apply Polynomial.algHom_ext
    change ψ (onFirstAxis Polynomial.X) = quadricJetQuotient n (Polynomial.taylor s Polynomial.X)
    rw [Polynomial.toMvPolynomial_X,Polynomial.taylor_X]
    exact axis
  exact AlgHom.congr_fun eq g

set_option maxHeartbeats 1700000 in
/-- Away from the projection centre, the orders imposed on a coordinate
conic give the same total lower bound on the projected pencil degree. -/
theorem quadricProjectedPencilDegree {ι : Type*} [Fintype ι]
    (h : Fin 2) (b : Fin 3 → ℂ) (u : Fin 3 → P) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (first : u i 1 ≠ 0) (both : h = 1 → u i 0 ≠ 0)
    (s t : P) (st : s≠0) (tt : t≠0)
    (w : ι → P) (injective : Function.Injective w) (away : ∀ q,w q≠0) (n : ι → ℕ)
    (N L : A) {m : ℕ} (G H : B) (homG : G.IsHomogeneous m) (homH : H.IsHomogeneous m)
    (cop : IsRelPrime G H) :
    let F := fun j => quadricCentredForm h (b j) (u j)
    eval s (F i)=0 → eval s (F j)=0 → eval s (F k)≠0 →
    eval t (F i)=0 → eval t (F j)≠0 → eval t (F k)=0 →
    (∀ q,eval (w q) (F i)=0) →
    (¬ F i ∣ L) → (L ∣ aeval F H) → L*aeval F G=N*aeval F H →
    (∀ q,∃ ψ : A →ₐ[ℂ] quadricJetRing (n q), ψ (F i)=0 ∧ ψ L=0 ∧
      ψ (X 0)=quadricJetQuotient (n q) (Polynomial.X+Polynomial.C (w q 0))) →
    (∑ q,n q) ≤ m := by
  classical
  intro F si sj sk ti tj tk on noFactor divL ratio jets
  let T := conicLead h (b i) (u i)
  obtain ⟨c,v,ci,vi,forms⟩ := projectedConicFormsLinear h b u i
  have projAt {x : P} (atX : eval x (F i)=0) (nx : x≠0) (l : Fin 3) :
      c l+v l*x 0=0 ↔ eval x (F l)=0 := by
    have eq := congrArg (eval x) (projectedConicIdentity h b u i l)
    have live := conicPointNonzero h (b i) (u i) x first both atX
    change eval x (quadricCentredForm h (b i) (u i)) = 0 at atX
    simp only [atX,map_add,map_mul,mul_zero,add_zero,eval_X,
      MvPolynomial.eval_toMvPolynomial,forms,Polynomial.eval_C,Polynomial.eval_X] at eq
    constructor
    · intro zd
      rw [zd,mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left live.1
    · intro zd
      rw [zd,mul_zero] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left (live.2 nx)
  have span := lineSpansFromTwoPoints c v i j k ij ik jk ci vi (s 0) (t 0)
    ((projAt si st j).mpr sj) (mt (projAt si st k).mp sk)
    (mt (projAt ti tt j).mp tj) ((projAt ti tt k).mpr tk)
  let V := aeval (projectedConicForms h b u i) H
  have live : V ≠ 0 := projectedPencilDenominator i first both c v forms span N L noFactor G H homG homH cop ratio
  have upper : V.natDegree ≤ m := by
    rw [show V = _ from congrArg (fun a => aeval a H) (funext forms)]
    exact natDegree_aeval_C_add_C_mul_X_le_of_isHomogeneous homH c v
  have inject : Function.Injective (fun q => w q 0) := by
    intro q₁ q₂ eq
    change w q₁ 0 = w q₂ 0 at eq
    have liveT : T.eval (w q₁ 0) ≠ 0 := (conicPointNonzero h _ _ (w q₁) first both (on q₁)).1
    have linear (q : ι) :
        T.eval (w q 0)*(w q 1)+(w q 0)*(conicOffset h (b i) (u i)).eval (w q 0)=0 := by
      have hv : eval (w q) (quadricCentredForm h (b i) (u i)) = 0 := on q
      simpa [centredConicForm,MvPolynomial.eval_toMvPolynomial,T] using hv
    have xa := linear q₁
    have xb := linear q₂
    rw [← eq] at xb
    have ys : w q₁ 1=w q₂ 1 := by
      apply mul_left_cancel₀ liveT
      linear_combination xa-xb
    exact injective (funext fun j => by fin_cases j <;> assumption)
  have each (q : ι) : (Polynomial.X-Polynomial.C (w q 0))^(n q) ∣ V := by
    obtain ⟨ψ,hf,hl,axis⟩ := jets q
    have rhs : ψ (aeval F H)=0 := by
      obtain ⟨W,eq⟩ := divL
      rw [eq,map_mul,hl,zero_mul]
    have equal := projectedConicEval ψ h b u i hf homH
    change _ * ψ (aeval F H) = ψ (X 0)^m * ψ (onFirstAxis V) at equal
    rw [rhs,mul_zero] at equal
    have unit : IsUnit (ψ (X 0)) := axis ▸ jetFirstAxisUnit (w q 0)
      ((conicPointNonzero h _ _ (w q) first both (on q)).2 (away q))
    have zero := (unit.pow m).mul_left_cancel (equal.symm.trans (mul_zero _).symm)
    apply shiftedJetDivisibility
    exact (jetAxisEval (w q 0) ψ axis V).symm ▸ zero
  have div := Fintype.prod_dvd_of_coprime
    (fun a b apart => ((Polynomial.pairwise_coprime_X_sub_C inject) apart).pow_left.pow_right) each
  have deg := Polynomial.natDegree_le_of_dvd div live
  rw [Polynomial.natDegree_prod] at deg
  · simpa only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C, mul_one] using deg.trans upper
  · exact fun q _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

end
end SquareFreeQuintic
