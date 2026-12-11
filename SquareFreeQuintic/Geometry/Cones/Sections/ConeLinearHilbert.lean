/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientRay
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertCount
import Mathlib.Tactic

/-! Bigraded Hilbert coefficients of curve sections and their local cycle weights. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {h : ℕ}

/-- The two linear coefficients of the actual bigraded Hilbert function
above a fixed threshold in both degrees. Ideals with zero-dimensional
projective support are allowed. -/
def coneLinearHilbert (I : Ideal (BiPoly h)) (left right : ℕ) : Prop :=
  ∃ (M : ℤ) (C : ℝ), ∀ a b : ℤ, M < a → M < b →
    conePieceDimension I (a,b) = (left:ℝ)*a + (right:ℝ)*b + C

theorem coneLinearHilbertUnique {I : Ideal (BiPoly h)} {l r l' r' : ℕ}
    (one : coneLinearHilbert I l r) (two : coneLinearHilbert I l' r') :
    l = l' ∧ r = r' := by
  obtain ⟨M,C,h₁⟩ := one
  obtain ⟨N,E,h₂⟩ := two
  let t := max M N + 1
  have mt : M ≤ max M N := le_max_left _ _
  have nt : N ≤ max M N := le_max_right _ _
  have tm : M < t := by dsimp [t]; omega
  have tn : N < t := by dsimp [t]; omega
  have c₀ := (h₁ t t tm tm).symm.trans (h₂ t t tn tn)
  have c₁ := (h₁ (t+1) t (by omega) tm).symm.trans (h₂ (t+1) t (by omega) tn)
  have c₂ := (h₁ t (t+1) tm (by omega)).symm.trans (h₂ t (t+1) tn (by omega))
  push_cast at c₁ c₂
  constructor
  · exact_mod_cast (show (l:ℝ) = l' by linarith only [c₀,c₁])
  · exact_mod_cast (show (r:ℝ) = r' by linarith only [c₀,c₂])

/-- The unique pair of coefficients of an eventual linear Hilbert function,
with default `(0, 0)` when no such pair exists. -/
def coneLinearDegrees (I : Ideal (BiPoly h)) : ℕ × ℕ := by
  classical
  exact if p : ∃ e : ℕ × ℕ, coneLinearHilbert I e.1 e.2 then p.choose else (0,0)

theorem coneLinearDegreesOfHilbert {I : Ideal (BiPoly h)} {l r : ℕ}
    (p : coneLinearHilbert I l r) : coneLinearDegrees I = (l,r) := by
  classical
  have e : ∃ e : ℕ × ℕ, coneLinearHilbert I e.1 e.2 := ⟨(l,r),p⟩
  rw [coneLinearDegrees, dite_eq_left e]
  exact Prod.ext (coneLinearHilbertUnique e.choose_spec p).1 (coneLinearHilbertUnique e.choose_spec p).2

theorem coneLinearHilbertRay {I : Ideal (BiPoly h)} {l r : ℕ}
    (linear : coneLinearHilbert I l r) (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    Tendsto (fun n : ℕ => conePieceDimension I ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)) atTop
      (𝓝 ((l:ℝ)*A + (r:ℝ)*B)) := by
  obtain ⟨M,C,hilb⟩ := linear
  have rest := (tendsto_const_div_atTop_nhds_zero_nat C).const_add ((l:ℝ)*A + (r:ℝ)*B)
  rw [add_zero] at rest
  apply rest.congr'
  filter_upwards [eventually_gt_atTop (M.natAbs+1)] with n hn
  have big : M < (n:ℤ) := by omega
  have nA : (n:ℤ) ≤ (n:ℤ)*A := by exact_mod_cast Nat.le_mul_of_pos_right n ha
  have nB : (n:ℤ) ≤ (n:ℤ)*B := by exact_mod_cast Nat.le_mul_of_pos_right n hb
  rw [hilb _ _ (big.trans_le nA) (big.trans_le nB)]
  push_cast
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]

private theorem normalizedOrRawPrimePoint (P : Ideal (BiPoly h)) [P.IsPrime]
    (hom : P.IsHomogeneous (coneDegreeSpace h)) :
    let K := FractionRing (BiPoly h ⧸ P)
    let ev : BiPoly h →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (BiPoly h ⧸ P) K).comp (Ideal.Quotient.mkₐ ℂ P)
    let x (i : Fin h) := ev (X (.inl i))
    let y (i : Fin h) := ev (X (.inr i))
    RingHom.ker (coneScaleEval x y) = P := by
  intro K ev x y
  have vanish (F : BiPoly h) : ev F = 0 ↔ F ∈ P := by
    change algebraMap (BiPoly h ⧸ P) K (Ideal.Quotient.mk P F) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (BiPoly h ⧸ P) K), Ideal.Quotient.eq_zero_iff_mem]
  have evaluate : aeval (R := ℂ) (Sum.elim x y) = ev := by
    apply algHom_ext
    rintro (i|i) <;> simp only [aeval_X, Sum.elim_inl, Sum.elim_inr, x, y]
  have test {a b : ℕ} {F : BiPoly h} (deg : bidegree F a b) :
      F ∈ RingHom.ker (coneScaleEval x y) ↔ F ∈ P := by
    rw [scaleDegreeMem _ _ deg, evaluate]
    exact vanish _
  exact le_antisymm
    (homogeneousLe (coneScaleKernelHomogeneous _ _) fun _ _ _ d => (test d).mp)
    (homogeneousLe hom fun _ _ _ d => (test d).mpr)

private theorem affineCellSum {I : Ideal (BiPoly h)} {M N : ℕ} (p q u v : Fin N → ℕ)
    (cells : ∀ a b : ℕ, M<a → M<b →
      Module.finrank ℂ (coneQuotientPiece I (a,b)) =
        ∑ i, (a-u i+p i).choose (p i) * (b-v i+q i).choose (q i))
    (linear : ∀ i, p i+q i ≤ 1) :
    coneLinearHilbert I (∑ i, if p i=1 then 1 else 0) (∑ i, if q i=1 then 1 else 0) := by
  let U := univ.sup u
  let V := univ.sup v
  let k := (M+U+V:ℕ)
  let l (i : Fin N) : ℕ := if p i=1 then 1 else 0
  let r (i : Fin N) : ℕ := if q i=1 then 1 else 0
  let c (i : Fin N) : ℝ := 1-(p i:ℝ)*u i-(q i:ℝ)*v i
  refine ⟨(k:ℤ), ∑ i, c i, fun a b ha hb => ?_⟩
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (Int.natCast_nonneg k |>.trans ha.le)
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le (Int.natCast_nonneg k |>.trans hb.le)
  have sa : k < a := by exact_mod_cast ha
  have sb : k < b := by exact_mod_cast hb
  have hcell (i : Fin N) :
      (((a-u i+p i).choose (p i) * (b-v i+q i).choose (q i):ℕ):ℝ) =
        (l i:ℝ)*a + (r i:ℝ)*b + c i := by
    have ai : u i ≤ a := (le_sup (mem_univ i)).trans (by dsimp [k,U] at *; omega)
    have bi : v i ≤ b := (le_sup (mem_univ i)).trans (by dsimp [k,V] at *; omega)
    have sum := linear i
    have h' : (p i=0 ∧ q i=0) ∨ (p i=1 ∧ q i=0) ∨ (p i=0 ∧ q i=1) := by omega
    rcases h' with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ <;>
      simp [l,r,c,hp,hq,Nat.cast_sub ai,Nat.cast_sub bi] <;> ring
  change (Module.finrank ℂ (coneQuotientPiece I ((a:ℤ),(b:ℤ))):ℝ) = _
  rw [cells a b (by dsimp [k] at sa; omega) (by dsimp [k] at sb; omega)]
  rw [Nat.cast_sum]
  calc
    _ = ∑ i, ((l i:ℝ)*a + (r i:ℝ)*b + c i) := sum_congr rfl (fun i _ => hcell i)
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, Int.cast_natCast, l,r]

/-- A homogeneous prime quotient with at most linear diagonal growth has
an exact eventually affine-linear bigraded Hilbert function. -/
theorem conePrimeLinearHilbertOfBound (P : Ideal (BiPoly h)) [P.IsPrime]
    (hom : P.IsHomogeneous (coneDegreeSpace h)) (M D : ℕ)
    (bound : ∀ n : ℕ, M<n → conePieceDimension P (n,n) ≤ (D:ℝ)*n+D) :
    coneLinearHilbert P (coneLinearDegrees P).1 (coneLinearDegrees P).2 := by
  let K := FractionRing (BiPoly h ⧸ P)
  let ev : BiPoly h →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (BiPoly h ⧸ P) K).comp (Ideal.Quotient.mkₐ ℂ P)
  let x (i : Fin h) := ev (X (.inl i))
  let y (i : Fin h) := ev (X (.inr i))
  have kp : RingHom.ker (coneScaleEval x y) = P := normalizedOrRawPrimePoint P hom
  obtain ⟨W,N,p,q,u,v,cells⟩ := coneHilbertCells x y
  rw [kp] at cells
  let S (j : Fin N) := cellRay (p j) (q j) (u j) (v j) 1 1
  let F : Polynomial ℚ := Polynomial.C (D:ℚ) * Polynomial.X + Polynomial.C (D:ℚ)
  have fdeg : F.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le ..).trans
    have a : (Polynomial.C (D:ℚ) * Polynomial.X).natDegree ≤
        (Polynomial.C (D:ℚ)).natDegree + (Polynomial.X : Polynomial ℚ).natDegree :=
      Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C,Polynomial.natDegree_X,zero_add] at a
    exact max_le a (by simp)
  have values (j : Fin N) : ∀ᶠ n : ℕ in atTop, (S j).eval (n:ℚ) =
      ((n-u j+p j).choose (p j) * (n-v j+q j).choose (q j):ℕ) := by
    simpa only [one_mul] using cellRay_eventually (p j) (q j) (u j) (v j) 1 1 one_pos one_pos
  have linear (j : Fin N) : p j+q j ≤ 1 := by
    have pos : ∀ᶠ n : ℕ in atTop, 0 ≤ (S j).eval (n:ℚ) := (values j).mono (fun _ e => by rw [e]; positivity)
    have major : ∀ᶠ n : ℕ in atTop, (S j).eval (n:ℚ) ≤ F.eval (n:ℚ) := by
      filter_upwards [values j,eventually_gt_atTop M,eventually_gt_atTop W] with n vj m w
      have bnd := bound n m
      change (Module.finrank ℂ (coneQuotientPiece P (n,n)):ℝ) ≤ (D:ℝ)*n+D at bnd
      rw [cells n n w w] at bnd
      have first : (n-u j+p j).choose (p j)*(n-v j+q j).choose (q j) ≤
          ∑ i, (n-u i+p i).choose (p i)*(n-v i+q i).choose (q i) :=
        Finset.single_le_sum_of_canonicallyOrdered
          (f := fun i => (n-u i+p i).choose (p i)*(n-v i+q i).choose (q i)) (mem_univ j)
      have total : (∑ i, (n-u i+p i).choose (p i)*(n-v i+q i).choose (q i)) ≤ D*n+D := by
        exact_mod_cast bnd
      rw [vj]
      simp only [F,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact_mod_cast first.trans total
    exact (cellRay_degree _ _ _ _ _ _ one_pos one_pos).symm.trans_le
      ((natDegree_le_of_eventually_nat_eval_bounds _ _ pos major).trans fdeg)
  have out := affineCellSum p q u v cells linear
  rw [coneLinearDegreesOfHilbert out]
  exact out

private theorem sumShiftedLinearPieces
    (L : List (Ideal (BiPoly h) × (ℤ × ℤ)))
    (linear : ∀ t ∈ L, coneLinearHilbert t.1 (coneLinearDegrees t.1).1 (coneLinearDegrees t.1).2) :
    ∃ (M : ℤ) (C : ℝ), ∀ a b : ℤ, M<a → M<b →
      (L.map (fun t => conePieceDimension t.1 ((a,b)-t.2))).sum =
        ((L.map (fun t => (coneLinearDegrees t.1).1)).sum:ℝ)*a +
        ((L.map (fun t => (coneLinearDegrees t.1).2)).sum:ℝ)*b + C := by
  induction L with
  | nil => exact ⟨0,0,by simp⟩
  | cons t L ih =>
    obtain ⟨N,V,head⟩ := linear t List.mem_cons_self
    obtain ⟨M,U,tail⟩ := ih (fun t ht => linear t (List.mem_cons_of_mem _ ht))
    let e := coneLinearDegrees t.1
    refine ⟨max M (N+max t.2.1 t.2.2), V-(e.1:ℝ)*t.2.1-(e.2:ℝ)*t.2.2+U, fun a b ha hb => ?_⟩
    have aN : N < a-t.2.1 := by
      have := (le_max_right M (N+max t.2.1 t.2.2)).trans_lt ha
      have := le_max_left t.2.1 t.2.2
      omega
    have bN : N < b-t.2.2 := by
      have := (le_max_right M (N+max t.2.1 t.2.2)).trans_lt hb
      have := le_max_right t.2.1 t.2.2
      omega
    have shift : (a,b)-t.2 = (a-t.2.1,b-t.2.2) := rfl
    simp only [List.map_cons, List.sum_cons, shift, head _ _ aN bN,
      tail _ _ ((le_max_left _ _).trans_lt ha) ((le_max_left _ _).trans_lt hb)]
    dsimp only [e]
    push_cast
    ring

/-- Monotone linear diagonal growth passes to each factor of a prime
filtration and gives an exact eventually linear Hilbert function, also
for an unreduced scheme. -/
theorem coneLinearHilbertOfBound (I : Ideal (BiPoly h))
    (hom : I.IsHomogeneous (coneDegreeSpace h)) (M D : ℕ)
    (bound : ∀ n : ℕ, M<n → conePieceDimension I (n,n) ≤ (D:ℝ)*n+D) :
    coneLinearHilbert I (coneLinearDegrees I).1 (coneLinearDegrees I).2 := by
  obtain ⟨L,pr,pieces,_⟩ := conePrimeFiltration I hom
  have linear (t) (ht : t∈L) : coneLinearHilbert t.1 (coneLinearDegrees t.1).1 (coneLinearDegrees t.1).2 := by
    obtain ⟨le,prime,hp⟩ := pr t ht
    let _ : t.1.IsPrime := prime
    exact conePrimeLinearHilbertOfBound t.1 hp M D (fun n hn =>
      (dimensionAntitone le (n,n)).trans (bound n hn))
  obtain ⟨N,C,eq⟩ := sumShiftedLinearPieces L linear
  have result : coneLinearHilbert I ((L.map (fun t => (coneLinearDegrees t.1).1)).sum)
      ((L.map (fun t => (coneLinearDegrees t.1).2)).sum) :=
    ⟨N,C,fun a b ha hb => (pieces (a,b)).trans (eq a b ha hb)⟩
  rw [coneLinearDegreesOfHilbert result]
  exact result

/-- The two true linear coefficients are the component coefficients
weighted by the generic lengths of the section on the original cone. -/
theorem coneLinearHilbertCycle (I : Ideal (BiPoly h))
    (hom : I.IsHomogeneous (coneDegreeSpace h)) (M D : ℕ)
    (bound : ∀ n : ℕ, M<n → conePieceDimension I (n,n) ≤ (D:ℝ)*n+D) :
    coneLinearDegrees I =
      (∑ p ∈ coneMinimalComponents I, (coneLocalQuotientLength I p).toNat*(coneLinearDegrees p.asIdeal).1,
       ∑ p ∈ coneMinimalComponents I, (coneLocalQuotientLength I p).toNat*(coneLinearDegrees p.asIdeal).2) := by
  let T := coneMinimalComponents I
  let w (p : PrimeSpectrum (BiPoly h)) := (coneLocalQuotientLength I p).toNat
  let degree (p : PrimeSpectrum (BiPoly h)) := coneLinearDegrees p.asIdeal
  let l := ∑ p ∈ T, w p*(degree p).1
  let r := ∑ p ∈ T, w p*(degree p).2
  have hilb := coneLinearHilbertOfBound I hom M D bound
  have parts (p : PrimeSpectrum (BiPoly h)) (hp : p ∈ T) :
      coneLinearHilbert p.asIdeal (degree p).1 (degree p).2 := by
    have min : p.asIdeal ∈ I.minimalPrimes := by simpa [T,coneMinimalComponents] using hp
    exact conePrimeLinearHilbertOfBound p.asIdeal (minimalHomogeneous hom min) M D (fun n hn =>
      (dimensionAntitone min.le (n,n)).trans (bound n hn))
  have rays (A B : ℕ) (hA : 0<A) (hB : 0<B) :
      ((coneLinearDegrees I).1:ℝ)*A+((coneLinearDegrees I).2:ℝ)*B = (l:ℝ)*A+(r:ℝ)*B := by
    have sum := coneQuotientIntegralRayCycle I hom A B hA hB 1
      (fun p => ((degree p).1:ℝ)*A+((degree p).2:ℝ)*B)
      (fun p hp => by simpa only [pow_one] using coneLinearHilbertRay (parts p hp) A B hA hB) 0
    simp only [sub_zero,pow_one] at sum
    rw [tendsto_nhds_unique (coneLinearHilbertRay hilb A B hA hB) sum]
    simp only [l,r,Nat.cast_sum,Nat.cast_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    change (w p:ℝ)*_ = _
    ring
  have x := rays 1 1 one_pos one_pos
  have y := rays 2 1 (by decide) one_pos
  norm_num at x y
  apply Prod.ext
  · exact_mod_cast (show ((coneLinearDegrees I).1:ℝ) = l by linarith)
  · exact_mod_cast (show ((coneLinearDegrees I).2:ℝ) = r by linarith)

end
end SquareFreeQuintic
